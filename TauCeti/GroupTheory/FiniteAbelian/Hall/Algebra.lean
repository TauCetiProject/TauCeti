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
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.GroupTheory.Index.Comap
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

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

* `TauCeti.FinAbPGroupClass.columnClass r`: the class `(1^r)` of the elementary abelian group of
  rank `r`.
* `TauCeti.hallMul p`: the Hall product, as a `ℤ`-bilinear map.
* `TauCeti.elementaryProduct p λ`: the product `u_{(1^{λ'_1})} u_{(1^{λ'_2})} ⋯` of the classes of
  elementary abelian groups along the columns of `λ`.

## Main results

* `TauCeti.FinAbPGroupClass.nonempty_addEquiv_toGroup_columnClass_iff`: a commutative group is of
  type `(1^r)` exactly when it has order `p ^ r` and is killed by `p`.
* `TauCeti.hallMul_apply`: the coefficient of `u_λ` in `f g` is
  `∑_{μ, ν} f(μ) g(ν) G^λ_{μν}(p)`.
* `TauCeti.hallMul_comm`, `TauCeti.hallMul_assoc`, `TauCeti.hallMul_single_zero_left`,
  `TauCeti.hallMul_single_zero_right`: the Hall product is commutative, associative (for `p`
  prime) and has the class `u_∅` of the trivial group as unit.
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

namespace FinAbPGroupClass

/-- The class `(1^r)` of the elementary abelian groups `(ZMod p)^r` of rank `r`: its partition
is `TauCeti.Nat.Partition.ones r`. -/
def columnClass (r : ℕ) : FinAbPGroupClass :=
  ⟨r, TauCeti.Nat.Partition.ones r⟩

/-- The class `(1^r)` has size `r`. -/
@[simp]
theorem fst_columnClass (r : ℕ) : (columnClass r).1 = r :=
  (rfl)

/-- Unfolds `TauCeti.FinAbPGroupClass.columnClass` to the pair `(r, (1^r))`. -/
theorem columnClass_def (r : ℕ) : columnClass r = ⟨r, TauCeti.Nat.Partition.ones r⟩ :=
  (rfl)

/-- All elements of a commutative group are killed by `n` exactly when its `n`-torsion has as many
elements as the group. -/
private theorem forall_nsmul_eq_zero_iff_natCard_torsionBy {G : Type*} [AddCommGroup G]
    [Finite G] (n : ℕ) :
    (∀ x : G, n • x = 0) ↔ Nat.card (AddSubgroup.torsionBy G (n : ℤ)) = Nat.card G := by
  rw [AddSubgroup.card_eq_iff_eq_top, AddSubgroup.eq_top_iff']
  simp only [AddSubgroup.torsionBy.nsmul_iff]

/-- **Elementary abelian groups.** For a prime `p`, a commutative group is isomorphic to the
representative of the class `(1^r)` exactly when it has order `p ^ r` and is killed by `p`. -/
theorem nonempty_addEquiv_toGroup_columnClass_iff {p : ℕ} (hp : p.Prime) {G : Type*}
    [AddCommGroup G] (r : ℕ) :
    Nonempty (G ≃+ toGroup p (columnClass r)) ↔ Nat.card G = p ^ r ∧ ∀ x : G, p • x = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  -- The representative of `(1^r)` has `p ^ (number of parts) = p ^ r` elements killed by `p`.
  have hcol : Nat.card (AddSubgroup.torsionBy (toGroup p (columnClass r)) (p : ℤ)) =
      Nat.card (toGroup p (columnClass r)) := by
    rw [card_torsionBy_prime, card_toGroup, columnClass_def]
    simp
  refine ⟨fun ⟨e⟩ ↦ ⟨by rw [Nat.card_congr e.toEquiv, card_toGroup, fst_columnClass], ?_⟩, ?_⟩
  · have : Finite G := Finite.of_equiv _ e.symm.toEquiv
    rw [forall_nsmul_eq_zero_iff_natCard_torsionBy, Nat.card_congr e.toEquiv,
      Nat.card_congr (e.torsionByCongr _).toEquiv, hcol]
  · rintro ⟨hcard, hkill⟩
    have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
    obtain ⟨⟨n, δ⟩, ⟨e⟩⟩ := exists_nonempty_addEquiv_toGroup hp G (IsAddPGroup.of_card hcard)
    have hn : n = r := Nat.pow_right_injective hp.two_le
      (by rw [← hcard, Nat.card_congr e.toEquiv, card_toGroup] : p ^ n = p ^ r)
    subst hn
    -- `A_δ` is killed by `p`, so `δ` has as many parts as its size, and all parts are `1`.
    rw [forall_nsmul_eq_zero_iff_natCard_torsionBy, Nat.card_congr e.toEquiv,
      Nat.card_congr (e.torsionByCongr _).toEquiv, card_torsionBy_prime, card_toGroup] at hkill
    have hδ : δ = TauCeti.Nat.Partition.ones n := by
      rw [← Nat.Partition.sum_pow_parts_eq_self_iff δ zero_ne_one]
      simpa using Nat.pow_right_injective hp.two_le hkill
    subst hδ
    rw [columnClass_def]
    exact ⟨e⟩

end FinAbPGroupClass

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
private theorem sum_single_apply (n : ℕ) (F : FinAbPGroupClass → ℤ) (L : FinAbPGroupClass) :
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
  rw [hallMul_single_single, sum_single_apply _ fun L ↦ a * b * (hallCoeff p L mu nu : ℤ)]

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

/-- The class `u_∅` of the trivial group is a left unit of the Hall product. -/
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
theorem hallMul_single_zero_right {p : ℕ} (hp : 1 < p) (a : ℤ) (f : FinAbPGroupClass →₀ ℤ) :
    hallMul p f (single 0 a) = a • f := by
  have : NeZero p := ⟨by omega⟩
  rw [hallMul_comm, hallMul_single_zero_left hp]

/-- The product `u_{(1^{λ'_1})} u_{(1^{λ'_2})} ⋯ u_{(1^{λ'_k})}` of the classes of elementary
abelian groups along the columns of `λ`, where `λ'_j` is the length of the `j`-th column of the
Young diagram of `λ` and `k = λ_1` is the number of columns. It is multiplied from the left,
starting from the unit `u_∅`. -/
noncomputable def elementaryProduct (p : ℕ) (A : FinAbPGroupClass) : FinAbPGroupClass →₀ ℤ :=
  ((List.range ((YoungDiagram.ofPartition A.2).rowLen 0)).map fun j ↦
      single (columnClass ((YoungDiagram.ofPartition A.2).colLen j)) (1 : ℤ)).foldl
    (fun f g ↦ hallMul p f g) (single 0 1)

/-! ### Unitriangularity of column products -/

/-- The product of the classes `u_{(1^c)}`, `c ∈ l`, multiplied from the left in the order of
`l`, starting from the unit `u_∅`. -/
private noncomputable def columnProduct (p : ℕ) (l : List ℕ) : FinAbPGroupClass →₀ ℤ :=
  (l.map fun c ↦ single (columnClass c) (1 : ℤ)).foldl (fun f g ↦ hallMul p f g) (single 0 1)

/-- In a commutative and associative product, the first factor of a left fold can be moved to
the end. -/
private theorem foldl_hallMul_eq {p : ℕ} (hp : p.Prime) (a x : FinAbPGroupClass →₀ ℤ)
    (l : List (FinAbPGroupClass →₀ ℤ)) :
    l.foldl (fun f g ↦ hallMul p f g) (hallMul p a x) =
      hallMul p (l.foldl (fun f g ↦ hallMul p f g) a) x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  induction l generalizing a with
  | nil => rfl
  | cons y l ih =>
    simp only [List.foldl_cons]
    rw [← ih, hallMul_assoc hp, hallMul_comm p x y, ← hallMul_assoc hp]

/-- Peeling off the first factor of a column product puts it at the bottom: its class is the
type of the subgroup. -/
private theorem columnProduct_cons {p : ℕ} (hp : p.Prime) (c : ℕ) (l : List ℕ) :
    columnProduct p (c :: l) = hallMul p (columnProduct p l) (single (columnClass c) 1) := by
  rw [columnProduct, List.map_cons, List.foldl_cons, foldl_hallMul_eq hp]
  rfl

/-- The coefficient of `u_β` in `f u_{(1^c)}`. -/
private theorem hallMul_single_columnClass_apply {p : ℕ} (hp : 1 < p) (f : FinAbPGroupClass →₀ ℤ)
    (c : ℕ) (B : FinAbPGroupClass) :
    hallMul p f (single (columnClass c) 1) B =
      f.sum fun γ x ↦ x * hallCoeff p B γ (columnClass c) := by
  rw [hallMul_apply hp]
  refine Finsupp.sum_congr fun γ _ ↦ ?_
  rw [sum_single_index (by simp), mul_one]

/-- The preimage in `G` of a subgroup of `G ⧸ H` has `|H|` times as many elements. -/
private theorem natCard_comap_mk' {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (K : AddSubgroup (G ⧸ H)) :
    Nat.card (K.comap (QuotientAddGroup.mk' H)) = Nat.card H * Nat.card K := by
  rw [AddSubgroup.natCard_comap, QuotientAddGroup.ker_mk',
    AddMonoidHom.range_eq_top_of_surjective _ (QuotientAddGroup.mk'_surjective H), top_inf_eq]

/-- The class of `x` modulo `H` is killed by `n` exactly when `n • x ∈ H`. -/
private theorem mem_comap_mk'_torsionBy_iff {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (n : ℕ) (x : G) :
    x ∈ (AddSubgroup.torsionBy (G ⧸ H) (n : ℤ)).comap (QuotientAddGroup.mk' H) ↔ n • x ∈ H := by
  rw [AddSubgroup.mem_comap, AddSubgroup.torsionBy.nsmul_iff, QuotientAddGroup.mk'_apply,
    ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]

/-- If `H` is killed by `p`, an element killed by `p ^ k` modulo `H` is killed by `p ^ (k + 1)`:
`|H| |(G ⧸ H)[p^k]| ≤ |G[p^(k+1)]|`. -/
private theorem natCard_mul_natCard_torsionBy_le {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} {H : AddSubgroup G} (hH : H ≤ AddSubgroup.torsionBy G (p : ℤ)) (k : ℕ) :
    Nat.card H * Nat.card (AddSubgroup.torsionBy (G ⧸ H) ((p ^ k : ℕ) : ℤ)) ≤
      Nat.card (AddSubgroup.torsionBy G ((p ^ (k + 1) : ℕ) : ℤ)) := by
  rw [← natCard_comap_mk']
  refine AddSubgroup.card_le_of_le fun x hx ↦ ?_
  rw [mem_comap_mk'_torsionBy_iff] at hx
  rw [AddSubgroup.torsionBy.nsmul_iff, pow_succ, mul_nsmul]
  exact AddSubgroup.torsionBy.nsmul_iff.1 (hH hx)

/-- Modulo the whole `p`-torsion, the elements killed by `p ^ k` are the classes of the elements
killed by `p ^ (k + 1)`: `|G[p]| |(G ⧸ G[p])[p^k]| = |G[p^(k+1)]|`. -/
private theorem natCard_mul_natCard_torsionBy_eq {G : Type*} [AddCommGroup G] (p k : ℕ) :
    Nat.card (AddSubgroup.torsionBy G (p : ℤ)) *
        Nat.card (AddSubgroup.torsionBy (G ⧸ AddSubgroup.torsionBy G (p : ℤ)) ((p ^ k : ℕ) : ℤ)) =
      Nat.card (AddSubgroup.torsionBy G ((p ^ (k + 1) : ℕ) : ℤ)) := by
  rw [← natCard_comap_mk']
  congr 2
  ext x
  rw [mem_comap_mk'_torsionBy_iff, AddSubgroup.torsionBy.nsmul_iff,
    AddSubgroup.torsionBy.nsmul_iff, pow_succ, mul_nsmul]

/-- The number `∑ᵢ min k βᵢ` of cells in the first `k` columns of the Young diagram of `β`; the
representative `A_β` has `p` to this power elements killed by `p ^ k`. -/
private abbrev colSum (B : FinAbPGroupClass) (k : ℕ) : ℕ :=
  (B.2.parts.map (min k)).sum

/-- The first column of `β` has one cell for each part. -/
private theorem colSum_one (B : FinAbPGroupClass) : colSum B 1 = Multiset.card B.2.parts := by
  rw [colSum, Multiset.map_congr rfl fun e he ↦ min_eq_left (B.2.parts_pos he),
    Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]

/-- A subgroup of type `(1^c)` of `A_β` with quotient of type `γ` gives
`c + ∑ᵢ min k γᵢ ≤ ∑ᵢ min (k + 1) βᵢ`. -/
private theorem add_colSum_le {p : ℕ} (hp : p.Prime) {B γ : FinAbPGroupClass} {c : ℕ}
    (h : hallCoeff p B γ (columnClass c) ≠ 0) (k : ℕ) :
    c + colSum γ k ≤ colSum B (k + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [hallCoeff_def, hallNumber_def] at h
  obtain ⟨⟨H, ⟨eQ⟩, ⟨eH⟩⟩⟩ := (Nat.card_ne_zero.1 h).1
  obtain ⟨hcard, hkill⟩ := (nonempty_addEquiv_toGroup_columnClass_iff hp c).1 ⟨eH⟩
  have hH : H ≤ AddSubgroup.torsionBy (toGroup p B) (p : ℤ) := fun x hx ↦
    AddSubgroup.torsionBy.nsmul_iff.2 (congrArg Subtype.val (hkill ⟨x, hx⟩))
  have hle := natCard_mul_natCard_torsionBy_le hH k
  rw [Nat.card_congr (eQ.torsionByCongr _).toEquiv, hcard, card_torsionBy_pow,
    card_torsionBy_pow, ← pow_add] at hle
  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hle

/-- In `A_β` with `c` parts, every subgroup of type `(1^c)` is the whole `p`-torsion. -/
private theorem eq_torsionBy_of_addEquiv_columnClass {p : ℕ} (hp : p.Prime)
    {B : FinAbPGroupClass} {H : AddSubgroup (toGroup p B)}
    (eH : H ≃+ toGroup p (columnClass (Multiset.card B.2.parts))) :
    H = AddSubgroup.torsionBy (toGroup p B) (p : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hcard, hkill⟩ := (nonempty_addEquiv_toGroup_columnClass_iff hp _).1 ⟨eH⟩
  refine AddSubgroup.eq_of_le_of_card_ge (fun x hx ↦ ?_) ?_
  · exact AddSubgroup.torsionBy.nsmul_iff.2 (congrArg Subtype.val (hkill ⟨x, hx⟩))
  · rw [hcard, card_torsionBy_prime]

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
  · have heq := natCard_mul_natCard_torsionBy_eq (G := G) p k
    rw [Nat.card_congr (eQ.torsionByCongr _).toEquiv, hT, card_torsionBy_pow,
      card_torsionBy_pow, ← pow_add] at heq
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
      rw [colSum_one, List.take_nil, List.sum_nil, Multiset.card_eq_zero] at h1
      rw [eq_zero_iff, ← B.2.parts_sum, h1, Multiset.sum_zero]
    subst hB
    simp [columnProduct]
  | cons c l ih =>
    have hc : Multiset.card B.2.parts = c := by
      simpa [colSum_one] using h 1
    obtain ⟨γ₀, h1, hγ, hcol⟩ := exists_hallCoeff_columnClass hp B
    rw [hc] at h1 hγ hcol
    rw [columnProduct_cons hp, hallMul_single_columnClass_apply hp.one_lt,
      Finsupp.sum_eq_single γ₀ (fun γ _ hne ↦ ?_) (by simp), h1, Nat.cast_one, mul_one]
    · refine ih γ₀ fun k ↦ ?_
      have := hcol k
      rw [h (k + 1), List.take_succ_cons, List.sum_cons] at this
      omega
    · rw [Nat.cast_eq_zero.2 (by_contra fun h' ↦ hne (hγ γ h')), mul_zero]

/-- The column product of `λ` is the product of the classes `u_{(1^c)}` over the parts `c` of the
conjugate partition of `λ`, in decreasing order: these parts are the column lengths of the Young
diagram of `λ`. -/
theorem elementaryProduct_eq_foldl (p : ℕ) (A : FinAbPGroupClass) :
    elementaryProduct p A = ((A.2.conjugate.parts.sort (· ≥ ·)).map fun c ↦
      single (columnClass c) (1 : ℤ)).foldl (fun f g ↦ hallMul p f g) (single 0 1) := by
  rw [Nat.Partition.conjugate_parts_sort, elementaryProduct, YoungDiagram.rowLens,
    YoungDiagram.colLen_transpose, List.map_map]
  simp only [Function.comp_def, YoungDiagram.rowLen_transpose]

/-- **Unitriangularity of column products.** For a prime `p`, the coefficient of `u_λ` in the
product `u_{(1^{λ'_1})} u_{(1^{λ'_2})} ⋯` along the columns of `λ` is `1`, and every class with a
nonzero coefficient has size `|λ|` and is dominated by `λ`. -/
theorem elementaryProduct_unitriangular {p : ℕ} (hp : p.Prime) (A : FinAbPGroupClass) :
    elementaryProduct p A A = 1 ∧
      ∀ B : FinAbPGroupClass, elementaryProduct p A B ≠ 0 →
        ∃ h : B.1 = A.1, A.2.Dominates (h ▸ B.2) := by
  rw [elementaryProduct_eq_foldl]
  -- The first `k` columns of `λ` hold `∑ᵢ min k λᵢ` cells.
  have htake (k : ℕ) : ((A.2.conjugate.parts.sort (· ≥ ·)).take k).sum = colSum A k :=
    Nat.Partition.sum_take_sort_conjugate_parts A.2 k
  refine ⟨columnProduct_apply_of_colSum_eq hp _ A fun k ↦ (htake k).symm, fun B hB ↦ ?_⟩
  obtain ⟨hsize, hcol⟩ :=
    le_colSum_of_columnProduct_apply_ne_zero hp (A.2.conjugate.parts.sort (· ≥ ·)) B hB
  have hsum : (A.2.conjugate.parts.sort (· ≥ ·)).sum = A.1 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, A.2.conjugate.parts_sum]
  obtain ⟨n, α⟩ := A
  obtain ⟨m, β⟩ := B
  have hmn : m = n := hsize.trans hsum
  subst hmn
  exact ⟨rfl, Nat.Partition.dominates_iff_forall_sum_map_min_le.2 fun k ↦
    (htake k).symm.trans_le (hcol k)⟩

end TauCeti
