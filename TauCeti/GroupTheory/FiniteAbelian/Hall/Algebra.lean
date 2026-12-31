/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.GroupTheory.FiniteAbelian.Hall.Number
import Mathlib.Data.List.Fold
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Card
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Data.Multiset.Sort

/-!
# The Hall algebra of finite abelian `p`-groups

The Hall algebra has the free abelian group on the partition classes of finite abelian
`p`-groups as underlying group, written here as finitely supported functions
`TauCeti.FinAbPGroupClass →₀ ℤ` with basis vectors `u_μ = Finsupp.single μ 1`. Its product,
`TauCeti.hallMul p`, is the bilinear map with `u_μ u_ν = ∑_β G^β_{μν}(p) u_β`, the sum running over
the partitions `β` of `|μ| + |ν|`: the coefficient of `u_β` counts the subgroups of `A_β` of
type `ν` and cotype `μ`. This file shows that it is a commutative, associative and unital product,
and that the product of the classes of elementary abelian groups along the columns of a partition
`λ` is `u_λ` plus classes dominated by `λ`. That unitriangularity is the step from which
Steinitz's theorem (the Hall algebra is the polynomial ring over `ℤ` in the classes `u_{(1^r)}`)
and the existence of Hall polynomials follow.

## Main definitions

* `TauCeti.hallMul p`: the Hall product, as a `ℤ`-bilinear map.
* `TauCeti.columnProduct p l`: the ordered product of the classes `u_{(1^c)}` of elementary abelian
  groups, `c` running over the list `l`.
* `TauCeti.elementaryProduct p λ`: the product `u_{(1^{λ'_1})} u_{(1^{λ'_2})} ⋯` of the classes of
  elementary abelian groups along the columns of `λ`.

## Main results

* `TauCeti.hallMul_apply`: the coefficient of `u_λ` in `f g` is
  `∑_{μ, ν} f(μ) g(ν) G^λ_{μν}(p)`.
* `TauCeti.hallMul_comm`, `TauCeti.hallMul_assoc`, `TauCeti.hallMul_single_zero_left`,
  `TauCeti.hallMul_single_zero_right`: the Hall product is commutative, associative (for `p`
  prime) and has the class `u_∅` of the trivial group as unit.
* `TauCeti.columnProduct_perm`, `TauCeti.columnProduct_append`: for `p` prime, `columnProduct p l`
  does not depend on the order of `l`, and concatenation of lists becomes the Hall product.
* `TauCeti.elementaryProduct_columnClass`, `TauCeti.elementaryProduct_indiscrete`: the column
  products of `(1^n)` and `(n)` are `u_{(1^n)}` and the `n`-th power of `u_{(1)}`.
* `TauCeti.elementaryProduct_unitriangular`: for `p` prime, the coefficient of `u_λ` in the column
  product of `λ` is `1`, and every class with a nonzero coefficient has size `|λ|` and is dominated
  by `λ`.

## Proof

Commutativity and associativity are the symmetry `TauCeti.hallCoeff_comm` and the associativity
`TauCeti.hallCoeff_assoc` of Hall numbers, read off coefficients.

For the column product, let `c ≥ 0` and let `H ≤ A_β` be a subgroup of type `(1^c)` with quotient
of type `γ`. As `p • H = 0`, every element of `A_β` that is killed by `p ^ k` modulo `H` is killed
by `p ^ (k + 1)`, so
`|H| |A_γ[p^k]| ≤ |A_β[p^(k+1)]|`, with equality when `H` is the whole `p`-torsion `A_β[p]`.
Writing `|A_β[p^k]| = p ^ (∑_i min k β_i)` (`TauCeti.FinAbPGroupClass.card_torsionBy_pow`), an
induction on the number of columns shows that a class `β` with a nonzero coefficient in a product
of classes `u_{(1^{c_1})} ⋯ u_{(1^{c_m})}` satisfies `c_1 + ⋯ + c_k ≤ ∑_i min k β_i` for every
`k`. For the columns of `λ` the left side is `∑_i min k λ_i`
(`Nat.Partition.sum_take_sort_conjugate_parts`), which is dominance of `β` by `λ`
(`Nat.Partition.dominates_iff_forall_sum_map_min_le`). For `β = λ` the inequalities are
equalities, which forces `H = A_λ[p]` at every step, so exactly one chain of subgroups contributes
and the coefficient of `u_λ` is `1`.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II, §§2–4.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Theorem 2.6 ii) and its proof.
-/

public section

namespace TauCeti

open Finsupp

open FinAbPGroupClass

/-- The **Hall product** on the free abelian group on the classes of finite abelian `p`-groups:
the `ℤ`-bilinear map with `u_μ u_ν = ∑_β G^β_{μν}(p) u_β`, where `u_μ = Finsupp.single μ 1` and
`β` runs over the partitions of `|μ| + |ν|`. -/
noncomputable def hallMul (p : ℕ) :
    (FinAbPGroupClass →₀ ℤ) →ₗ[ℤ] (FinAbPGroupClass →₀ ℤ) →ₗ[ℤ] FinAbPGroupClass →₀ ℤ :=
  linearCombination ℤ fun mu ↦ linearCombination ℤ fun nu ↦
    ∑ β : Nat.Partition (mu.1 + nu.1), single ⟨_, β⟩ (hallCoeff p ⟨_, β⟩ mu nu : ℤ)

/-- The Hall product of two multiples of basis vectors. -/
theorem hallMul_single_single (p : ℕ) (mu nu : FinAbPGroupClass) (a b : ℤ) :
    hallMul p (single mu a) (single nu b) =
      ∑ β : Nat.Partition (mu.1 + nu.1), single ⟨_, β⟩ (a * b * hallCoeff p ⟨_, β⟩ mu nu) := by
  simp only [hallMul, linearCombination_single, LinearMap.smul_apply, Finset.smul_sum,
    smul_single, smul_eq_mul, mul_assoc]

/-- The coefficient of `u_λ` in a sum of multiples of the basis vectors of the classes of size
`n`. -/
theorem sum_single_partition_apply {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : FinAbPGroupClass → M) (L : FinAbPGroupClass) :
    (∑ β : Nat.Partition n, single (⟨n, β⟩ : FinAbPGroupClass) (F ⟨n, β⟩)) L =
      if L.1 = n then F L else 0 := by
  obtain ⟨m, L⟩ := L
  rw [_root_.sum_apply]
  split_ifs with h
  · subst h
    simp [single_apply]
  · refine Finset.sum_eq_zero fun β _ ↦ single_eq_of_ne fun h' ↦ h ?_
    exact congrArg Sigma.fst h'

/-- The coefficient of `u_λ` in `(a u_μ) (b u_ν)`, before using that it vanishes unless
`|λ| = |μ| + |ν|`. -/
private theorem hallMul_single_single_apply_eq_ite (p : ℕ) (mu nu L : FinAbPGroupClass)
    (a b : ℤ) :
    hallMul p (single mu a) (single nu b) L =
      if L.1 = mu.1 + nu.1 then a * b * hallCoeff p L mu nu else 0 := by
  rw [hallMul_single_single, sum_single_partition_apply _ fun L ↦ a * b * (hallCoeff p L mu nu : ℤ)]

/-- The coefficient of `u_λ` in `(a u_μ) (b u_ν)` is `a b G^λ_{μν}(p)`. -/
@[simp]
theorem hallMul_single_single_apply {p : ℕ} (hp : 1 < p) (mu nu L : FinAbPGroupClass)
    (a b : ℤ) : hallMul p (single mu a) (single nu b) L = a * b * hallCoeff p L mu nu := by
  rw [hallMul_single_single_apply_eq_ite, ite_eq_left_iff]
  intro h
  rw [Nat.cast_eq_zero.2 (by_contra fun h' ↦ h (fst_eq_add_of_hallCoeff_ne_zero hp h')),
    mul_zero]

/-- **The coefficients of the Hall product.** The coefficient of `u_λ` in `f g` is
`∑_{μ, ν} f(μ) g(ν) G^λ_{μν}(p)`. -/
theorem hallMul_apply {p : ℕ} (hp : 1 < p) (f g : FinAbPGroupClass →₀ ℤ) (L : FinAbPGroupClass) :
    hallMul p f g L = f.sum fun mu a ↦ g.sum fun nu b ↦ a * b * hallCoeff p L mu nu := by
  conv_lhs => rw [← f.sum_single, ← g.sum_single]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, _root_.sum_apply,
    hallMul_single_single_apply hp]
  exact Finset.sum_comm

/-- **Commutativity of the Hall product**, from the symmetry `G^λ_{μν}(p) = G^λ_{νμ}(p)` of Hall
numbers. -/
theorem hallMul_comm (p : ℕ) [NeZero p] (f g : FinAbPGroupClass →₀ ℤ) :
    hallMul p f g = hallMul p g f := by
  suffices h : hallMul p = (hallMul p).flip from congr($h f g)
  ext mu nu L
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply,
    LinearMap.flip_apply, hallMul_single_single_apply_eq_ite, hallCoeff_comm p L mu nu,
    add_comm mu.1]

/-- **Associativity of the Hall product**, for a prime `p`, from the associativity of Hall
numbers. -/
theorem hallMul_assoc {p : ℕ} (hp : p.Prime) (f g h : FinAbPGroupClass →₀ ℤ) :
    hallMul p (hallMul p f g) h = hallMul p f (hallMul p g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | single mu a =>
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' => simp [hg, hg']
  | single nu b =>
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h h' hh hh' => simp [hh, hh']
  | single rho c =>
  ext L
  rw [hallMul_single_single p mu nu, hallMul_single_single p nu rho]
  simp only [map_sum, LinearMap.sum_apply, _root_.sum_apply,
    hallMul_single_single_apply hp.one_lt]
  have key := congrArg (Nat.cast : ℕ → ℤ) (hallCoeff_assoc hp L mu nu rho)
  push_cast at key
  calc _ = a * b * c * ∑ β : Nat.Partition (mu.1 + nu.1),
          (hallCoeff p ⟨_, β⟩ mu nu * hallCoeff p L ⟨_, β⟩ rho : ℤ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        rw [key, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For `p` prime the Hall product is right-commutative, so an ordered product, multiplied from the
left, does not depend on the order of its factors. -/
theorem rightCommutative_hallMul {p : ℕ} (hp : p.Prime) :
    RightCommutative fun f g : FinAbPGroupClass →₀ ℤ ↦ hallMul p f g := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨fun a x y ↦ by rw [hallMul_assoc hp, hallMul_comm p x y, ← hallMul_assoc hp]⟩

/-- The class `u_∅` of the trivial group is a left unit of the Hall product. -/
@[simp]
theorem hallMul_single_zero_left {p : ℕ} (hp : 1 < p) (a : ℤ) (f : FinAbPGroupClass →₀ ℤ) :
    hallMul p (single 0 a) f = a • f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | single nu b =>
  ext L
  simp only [hallMul_single_single_apply hp, hallCoeff_zero_left hp, smul_apply, smul_eq_mul,
    single_apply]
  split_ifs <;> simp

/-- The class `u_∅` of the trivial group is a right unit of the Hall product. -/
@[simp]
theorem hallMul_single_zero_right {p : ℕ} (hp : 1 < p) (a : ℤ) (f : FinAbPGroupClass →₀ ℤ) :
    hallMul p f (single 0 a) = a • f := by
  have : NeZero p := ⟨by omega⟩
  rw [hallMul_comm, hallMul_single_zero_left hp]

/-! ### Products of classes of elementary abelian groups -/

/-- The product of the classes `u_{(1^c)}`, `c ∈ l`, multiplied from the left in the order of
`l`, starting from the unit `u_∅`. -/
noncomputable def columnProduct (p : ℕ) (l : List ℕ) : FinAbPGroupClass →₀ ℤ :=
  (l.map fun c ↦ single (columnClass c) (1 : ℤ)).foldl (fun f g ↦ hallMul p f g) (single 0 1)

/-- The empty product is the unit `u_∅`. -/
@[simp]
theorem columnProduct_nil (p : ℕ) : columnProduct p [] = single 0 1 := by
  rw [columnProduct, List.map_nil, List.foldl_nil]

/-- The product with the single factor `u_{(1^c)}` is `u_{(1^c)}`. -/
@[simp]
theorem columnProduct_singleton {p : ℕ} (hp : 1 < p) (c : ℕ) :
    columnProduct p [c] = single (columnClass c) 1 := by
  rw [columnProduct, List.map_singleton, List.foldl_cons, List.foldl_nil,
    hallMul_single_zero_left hp, one_smul]

/-- For `p` prime, the first factor of a column product can be moved to the end. There its class is
the type of the subgroup in the Hall numbers that compute the product. -/
theorem columnProduct_cons {p : ℕ} (hp : p.Prime) (c : ℕ) (l : List ℕ) :
    columnProduct p (c :: l) = hallMul p (columnProduct p l) (single (columnClass c) 1) := by
  have := rightCommutative_hallMul hp
  rw [columnProduct, List.map_cons, List.foldl_cons_eq_apply_foldl, columnProduct]

/-- For `p` prime, the product of the classes `u_{(1^c)}`, `c ∈ l`, does not depend on the order
of `l`. -/
theorem columnProduct_perm {p : ℕ} (hp : p.Prime) {l m : List ℕ} (h : l.Perm m) :
    columnProduct p l = columnProduct p m := by
  have := rightCommutative_hallMul hp
  rw [columnProduct, columnProduct]
  exact (h.map _).foldl_eq _

/-- For `p` prime, the product along a concatenation of lists is the Hall product of the products
along the two lists. -/
theorem columnProduct_append {p : ℕ} (hp : p.Prime) (l m : List ℕ) :
    columnProduct p (l ++ m) = hallMul p (columnProduct p l) (columnProduct p m) := by
  induction l with
  | nil => rw [List.nil_append, columnProduct_nil, hallMul_single_zero_left hp.one_lt, one_smul]
  | cons c l ih =>
    rw [List.cons_append, columnProduct_cons hp, ih, columnProduct_cons hp,
      (rightCommutative_hallMul hp).right_comm]

/-- The product `u_{(1^{λ'_1})} u_{(1^{λ'_2})} ⋯ u_{(1^{λ'_k})}` of the classes of elementary
abelian groups along the columns of `λ`, where `λ'_j` is the length of the `j`-th column of the
Young diagram of `λ` and `k = λ_1` is the number of columns. It is multiplied from the left,
starting from the unit `u_∅`. -/
noncomputable def elementaryProduct (p : ℕ) (A : FinAbPGroupClass) : FinAbPGroupClass →₀ ℤ :=
  columnProduct p ((List.range ((YoungDiagram.ofPartition A.2).rowLen 0)).map
    (YoungDiagram.ofPartition A.2).colLen)

/-- The column product of `λ` is the product of the classes `u_{(1^c)}` over the parts `c` of the
conjugate partition of `λ`, in decreasing order: these parts are the column lengths of the Young
diagram of `λ`. -/
theorem elementaryProduct_eq_columnProduct (p : ℕ) (A : FinAbPGroupClass) :
    elementaryProduct p A = columnProduct p (A.2.conjugate.parts.sort (· ≥ ·)) := by
  rw [Nat.Partition.conjugate_parts_sort, elementaryProduct, YoungDiagram.rowLens,
    YoungDiagram.colLen_transpose]
  congr 2
  funext j
  rw [YoungDiagram.rowLen_transpose]

/-- The column product of `(1^n)` is the class `u_{(1^n)}` itself. For `n > 0` the diagram of
`(1^n)` has the single column `n`; for `n = 0` the diagram is empty, and the empty product is the
unit `u_∅ = u_{(1^0)}`. -/
@[simp]
theorem elementaryProduct_columnClass {p : ℕ} (hp : 1 < p) (n : ℕ) :
    elementaryProduct p (columnClass n) = single (columnClass n) 1 := by
  rw [columnClass_def, elementaryProduct_eq_columnProduct, TauCeti.Nat.Partition.conjugate_ones]
  obtain rfl | hn := eq_or_ne n 0
  · simp [← columnClass_def]
  · rw [Nat.Partition.indiscrete_parts hn, Multiset.sort_singleton, columnProduct_singleton hp,
      columnClass_def]

/-- Every column of the diagram of `(n)` has one cell, so the column product of `(n)` is the `n`-th
power of `u_{(1)}` for the Hall product. -/
theorem elementaryProduct_indiscrete (p n : ℕ) :
    elementaryProduct p ⟨n, .indiscrete n⟩ = columnProduct p (List.replicate n 1) := by
  rw [elementaryProduct_eq_columnProduct, TauCeti.Nat.Partition.conjugate_indiscrete,
    TauCeti.Nat.Partition.ones_parts, Multiset.sort_replicate]

/-! ### Unitriangularity of column products -/

/-- The coefficient of `u_β` in `f u_{(1^c)}`. -/
private theorem hallMul_single_columnClass_apply {p : ℕ} (hp : 1 < p) (f : FinAbPGroupClass →₀ ℤ)
    (c : ℕ) (B : FinAbPGroupClass) :
    hallMul p f (single (columnClass c) 1) B =
      f.sum fun γ x ↦ x * hallCoeff p B γ (columnClass c) := by
  rw [hallMul_apply hp]
  refine Finsupp.sum_congr fun γ _ ↦ ?_
  rw [sum_single_index (by simp), mul_one]

/-- The number `∑ᵢ min k βᵢ` of cells in the first `k` columns of the Young diagram of `β`; the
representative `A_β` has `p` to this power elements killed by `p ^ k`. -/
private abbrev colSum (B : FinAbPGroupClass) (k : ℕ) : ℕ :=
  (B.2.parts.map (min k)).sum

/-- `A_β` has `p ^ (∑ᵢ min (k + 1) βᵢ)` elements killed by `p * p ^ k`. -/
private theorem card_torsionBy_mul_pow {p : ℕ} [NeZero p] (B : FinAbPGroupClass) (k : ℕ) :
    Nat.card (AddSubgroup.torsionBy (toGroup p B) ((p : ℤ) * ((p ^ k : ℕ) : ℤ))) =
      p ^ colSum B (k + 1) := by
  rw [← Nat.cast_mul, ← pow_succ', card_torsionBy_pow]

/-- For a subgroup `H` of `A_β` with `p ^ c` elements and quotient of type `γ`,
`#H · #(A_β ⧸ H)[p^k] = p ^ (c + ∑ᵢ min k γᵢ)`. -/
private theorem card_mul_card_torsionBy_quotient {p : ℕ} [NeZero p] {B γ : FinAbPGroupClass}
    {H : AddSubgroup (toGroup p B)} (eQ : (toGroup p B ⧸ H) ≃+ toGroup p γ) {c : ℕ}
    (hcard : Nat.card H = p ^ c) (k : ℕ) :
    Nat.card H * Nat.card (AddSubgroup.torsionBy (toGroup p B ⧸ H) ((p ^ k : ℕ) : ℤ)) =
      p ^ (c + colSum γ k) := by
  rw [Nat.card_congr (eQ.torsionByCongr _).toEquiv, hcard, card_torsionBy_pow, ← pow_add]

/-- A subgroup of type `(1^c)` of `A_β` with quotient of type `γ` gives
`c + ∑ᵢ min k γᵢ ≤ ∑ᵢ min (k + 1) βᵢ`. -/
private theorem add_colSum_le {p : ℕ} (hp : p.Prime) {B γ : FinAbPGroupClass} {c : ℕ}
    (h : hallCoeff p B γ (columnClass c) ≠ 0) (k : ℕ) :
    c + colSum γ k ≤ colSum B (k + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [hallCoeff_def, hallNumber_def] at h
  obtain ⟨⟨H, ⟨eQ⟩, ⟨eH⟩⟩⟩ := (Nat.card_ne_zero.1 h).1
  obtain ⟨hcard, hH⟩ := card_eq_and_le_torsionBy_of_addEquiv_columnClass hp eH
  have hle := AddSubgroup.natCard_mul_natCard_torsionBy_quotient_le (n := ((p ^ k : ℕ) : ℤ)) hH
  rw [card_mul_card_torsionBy_quotient eQ hcard, card_torsionBy_mul_pow] at hle
  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hle

/-- In `A_β` with `c` parts, every subgroup of type `(1^c)` is the whole `p`-torsion. -/
private theorem eq_torsionBy_of_addEquiv_columnClass {p : ℕ} (hp : p.Prime)
    {B : FinAbPGroupClass} {H : AddSubgroup (toGroup p B)}
    (eH : H ≃+ toGroup p (columnClass (Multiset.card B.2.parts))) :
    H = AddSubgroup.torsionBy (toGroup p B) (p : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hcard, hH⟩ := card_eq_and_le_torsionBy_of_addEquiv_columnClass hp eH
  refine AddSubgroup.eq_of_le_of_card_ge hH ?_
  rw [hcard, card_torsionBy_prime]

/-- If `β` has `c` parts, the subgroups of type `(1^c)` of `A_β` single out one cotype `γ₀`, the
type of `A_β ⧸ A_β[p]`: `G^β_{γ₀ (1^c)}(p) = 1`, `G^β_{γ (1^c)}(p) = 0` for `γ ≠ γ₀`, and
`c + ∑ᵢ min k γ₀ᵢ = ∑ᵢ min (k + 1) βᵢ`. -/
private theorem exists_hallCoeff_columnClass {p : ℕ} (hp : p.Prime) (B : FinAbPGroupClass) :
    ∃ γ₀ : FinAbPGroupClass,
      hallCoeff p B γ₀ (columnClass (Multiset.card B.2.parts)) = 1 ∧
      (∀ γ, hallCoeff p B γ (columnClass (Multiset.card B.2.parts)) ≠ 0 → γ = γ₀) ∧
      ∀ k, Multiset.card B.2.parts + colSum γ₀ k = colSum B (k + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  set G := toGroup p B
  set T := AddSubgroup.torsionBy G (p : ℤ)
  set c := Multiset.card B.2.parts
  have hT : Nat.card T = p ^ c := card_torsionBy_prime B
  -- `T` is of type `(1^c)`, and the quotient `G ⧸ T` is a finite `p`-group, of some type `γ₀`.
  have eT : Nonempty (T ≃+ toGroup p (columnClass c)) :=
    (nonempty_addEquiv_toGroup_columnClass_iff hp c).2
      ⟨hT, fun x ↦ Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 x.property)⟩
  obtain ⟨γ₀, ⟨eQ⟩⟩ := exists_nonempty_addEquiv_toGroup hp (G ⧸ T)
    ((IsAddPGroup.of_card (card_toGroup p B)).to_quotient T)
  -- Every subgroup counted by `G^β_{γ (1^c)}(p)` is `T`, so `γ` is the type `γ₀` of `G ⧸ T`.
  have huniq (γ : FinAbPGroupClass)
      (H : {H : AddSubgroup G // Nonempty ((G ⧸ H) ≃+ toGroup p γ) ∧
        Nonempty (H ≃+ toGroup p (columnClass c))}) : H.val = T ∧ γ = γ₀ := by
    obtain ⟨H, ⟨e⟩, ⟨eH⟩⟩ := H
    have hHT : H = T := eq_torsionBy_of_addEquiv_columnClass hp eH
    subst hHT
    exact ⟨rfl, (nonempty_addEquiv_toGroup_iff hp.one_lt).1 ⟨e.symm.trans eQ⟩⟩
  refine ⟨γ₀, ?_, fun γ hγ ↦ ?_, fun k ↦ ?_⟩
  · rw [hallCoeff_def, hallNumber_def, Nat.card_eq_one_iff_exists]
    exact ⟨⟨T, ⟨eQ⟩, eT⟩, fun H ↦ Subtype.ext (huniq γ₀ H).1⟩
  · rw [hallCoeff_def, hallNumber_def] at hγ
    exact (huniq γ (Nat.card_ne_zero.1 hγ).1.some).2
  · have heq := AddSubgroup.natCard_torsionBy_mul_natCard_torsionBy_quotient (G := G) (p : ℤ)
      ((p ^ k : ℕ) : ℤ)
    rw [card_mul_card_torsionBy_quotient eQ hT, card_torsionBy_mul_pow] at heq
    exact Nat.pow_right_injective hp.two_le heq

/-- A class with a nonzero coefficient in the product of the classes `u_{(1^c)}`, `c ∈ l`, has
size `∑ l`, and the first `k` columns of its Young diagram hold at least as many cells as the
first `k` factors of `l`. -/
private theorem le_colSum_of_columnProduct_apply_ne_zero {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (B : FinAbPGroupClass) (h : columnProduct p l B ≠ 0) :
    B.1 = l.sum ∧ ∀ k, (l.take k).sum ≤ colSum B k := by
  induction l generalizing B with
  | nil =>
    have hB : B = 0 := by
      by_contra hB
      rw [columnProduct_nil] at h
      exact h (single_eq_of_ne' (Ne.symm hB))
    subst hB
    simp
  | cons c l ih =>
    rw [columnProduct_cons hp, hallMul_single_columnClass_apply hp.one_lt] at h
    obtain ⟨γ, -, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hγl, hγG⟩ := mul_ne_zero_iff.1 hγ
    obtain ⟨hsize, hcol⟩ := ih γ hγl
    have hG : hallCoeff p B γ (columnClass c) ≠ 0 := by exact_mod_cast hγG
    refine ⟨?_, fun k ↦ ?_⟩
    · rw [fst_eq_add_of_hallCoeff_ne_zero hp.one_lt hG, hsize, fst_columnClass, List.sum_cons,
        add_comm]
    · cases k with
      | zero => simp
      | succ k =>
        rw [List.take_succ_cons, List.sum_cons]
        exact (Nat.add_le_add_left (hcol k) c).trans (add_colSum_le hp hG k)

/-- A class whose column sums are exactly the partial sums of `l` has coefficient `1` in the
product of the classes `u_{(1^c)}`, `c ∈ l`. -/
private theorem columnProduct_apply_of_colSum_eq {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (B : FinAbPGroupClass) (h : ∀ k, colSum B k = (l.take k).sum) :
    columnProduct p l B = 1 := by
  induction l generalizing B with
  | nil =>
    have hB : B = 0 := by
      have h1 := h 1
      rw [colSum, Nat.Partition.sum_map_min_one, List.take_nil, List.sum_nil,
        Multiset.card_eq_zero] at h1
      rw [eq_zero_iff, ← B.2.parts_sum, h1, Multiset.sum_zero]
    subst hB
    simp
  | cons c l ih =>
    have hc : Multiset.card B.2.parts = c := by
      simpa using h 1
    obtain ⟨γ₀, h1, hγ, hcol⟩ := exists_hallCoeff_columnClass hp B
    rw [hc] at h1 hγ hcol
    rw [columnProduct_cons hp, hallMul_single_columnClass_apply hp.one_lt,
      Finsupp.sum_eq_single γ₀ (fun γ _ hne ↦ ?_) (by simp), h1, Nat.cast_one, mul_one]
    · refine ih γ₀ fun k ↦ ?_
      have := hcol k
      rw [h (k + 1), List.take_succ_cons, List.sum_cons] at this
      omega
    · rw [Nat.cast_eq_zero.2 (by_contra fun h' ↦ hne (hγ γ h')), mul_zero]

/-- **Unitriangularity of column products.** For a prime `p`, the coefficient of `u_λ` in the
product `u_{(1^{λ'_1})} u_{(1^{λ'_2})} ⋯` along the columns of `λ` is `1`, and every class with a
nonzero coefficient has size `|λ|` and is dominated by `λ`. -/
theorem elementaryProduct_unitriangular {p : ℕ} (hp : p.Prime) (A : FinAbPGroupClass) :
    elementaryProduct p A A = 1 ∧
      ∀ B : FinAbPGroupClass, elementaryProduct p A B ≠ 0 →
        ∃ h : B.1 = A.1, A.2.Dominates (h ▸ B.2) := by
  rw [elementaryProduct_eq_columnProduct]
  -- The first `k` columns of `λ` hold `∑ᵢ min k λᵢ` cells.
  have htake (k : ℕ) : ((A.2.conjugate.parts.sort (· ≥ ·)).take k).sum = colSum A k :=
    Nat.Partition.sum_take_sort_conjugate_parts A.2 k
  refine ⟨columnProduct_apply_of_colSum_eq hp _ A fun k ↦ (htake k).symm, fun B hB ↦ ?_⟩
  obtain ⟨hsize, hcol⟩ :=
    le_colSum_of_columnProduct_apply_ne_zero hp (A.2.conjugate.parts.sort (· ≥ ·)) B hB
  obtain ⟨n, α⟩ := A
  obtain ⟨m, β⟩ := B
  have hmn : m = n := hsize.trans (Nat.Partition.sum_sort_parts _)
  subst hmn
  exact ⟨rfl, Nat.Partition.dominates_iff_forall_sum_map_min_le.2 fun k ↦
    (htake k).symm.trans_le (hcol k)⟩

end TauCeti
