/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.GroupTheory.FiniteAbelian.Hall.Number
import TauCeti.Algebra.Polynomial.Eval.Prime
import TauCeti.GroupTheory.FiniteAbelian.Hall.Algebra
import TauCeti.GroupTheory.FiniteAbelian.TypeCount

/-!
# Hall polynomials

For three partition classes `λ`, `μ`, `ν` of finite abelian `p`-groups there is exactly one
polynomial `g^λ_{μν}` with integer coefficients, the Hall polynomial, whose value at every prime
`p` is the Hall number `G^λ_{μν}(p)`: the number of subgroups of type `ν` and cotype `μ` in the
finite abelian `p`-group of type `λ`. So the structure constants of the Hall algebras of all primes
are specialisations of one family of polynomials.

## Main definitions

* `TauCeti.hallPolynomial λ μ ν`: the Hall polynomial `g^λ_{μν}`, an element of `ℤ[X]`.

## Main results

* `TauCeti.existsUnique_hallPolynomial`: **existence and uniqueness of Hall polynomials.**
* `TauCeti.eval_hallPolynomial`: `g^λ_{μν}(p) = G^λ_{μν}(p)` for every prime `p`.
* `TauCeti.hallPolynomial_eq_iff`: `g^λ_{μν}` is characterised by its values at the primes.
* `TauCeti.hallPolynomial_comm`, `TauCeti.hallPolynomial_assoc`,
  `TauCeti.hallPolynomial_zero_left`, `TauCeti.hallPolynomial_zero_right`: the Hall polynomials
  are the structure constants of a commutative and associative product with unit `u_∅`.

## Proof

Uniqueness holds because there are infinitely many primes. For existence, call a family `y_p` of
elements of the Hall algebras polynomial if every coefficient of every product `u_μ y_p` is an
integer polynomial in `p`. The claim is that every basis vector `u_ν` is such a family, and by
associativity the polynomial families are closed under products.

* The sum `E_k = ∑_{ν ⊢ k} u_ν` of all classes of size `k` is a polynomial family: the coefficient
  of `u_λ` in `u_μ E_k` is, by the symmetry of Hall numbers, the number of all subgroups of type
  `μ` in the group of type `λ`, which is a product of powers of `p` and Gaussian binomial
  coefficients (`TauCeti.FinAbPGroupClass.natCard_addSubgroup_addEquiv_toGroup`).
* The elementary classes satisfy `∑_{r ≤ n} (-1)^r p^(r choose 2) u_{(1^r)} E_{n-r} = 0` for
  `n ≥ 1`. The coefficient of `u_λ` is `∑_r (-1)^r p^(r choose 2) [d, r]_p`, where `d ≥ 1` is the
  number of parts of `λ`, and this is zero by the `q`-binomial theorem. Solving for the last term,
  `p^(n choose 2) u_{(1^n)}` is a polynomial family by induction on `n`. An integer polynomial
  whose value at every prime `p` is divisible by `p^m` is divisible by `X^m`, so `u_{(1^n)}` is a
  polynomial family too.
* The product of the elementary classes along the columns of `ν` is `u_ν` plus classes strictly
  dominated by `ν` (`TauCeti.elementaryProduct_unitriangular`), with coefficients that are
  integer polynomials in `p`. So `u_ν` is a polynomial family, by induction on the dominance order.

The usual proof uses an explicit formula for the Hall numbers `G^λ_{μ(1^m)}(p)` instead of the
first two steps. In terms of symmetric functions, `u_{(1^n)}` corresponds to
`p^(-(n choose 2)) e_n` and `E_k` to `h_k`, and the relation in the second step is
`∑_r (-1)^r e_r h_{n-r} = 0`.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapters II and III.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Proposition 2.7 and its proof,
  for nilpotent modules over `𝔽_q[t]`.
-/

public section

namespace TauCeti

open Finsupp Polynomial FinAbPGroupClass

/-! ### Functions of a prime given by an integer polynomial -/

/-- The functions on the primes that are given by an integer polynomial. -/
private noncomputable def primeValues : Subring (Nat.Primes → ℤ) :=
  (RingHom.pi fun p : Nat.Primes ↦ evalRingHom ((p : ℕ) : ℤ)).range

private theorem mem_primeValues {a : Nat.Primes → ℤ} :
    a ∈ primeValues ↔ ∃ g : ℤ[X], ∀ p : Nat.Primes, g.eval ((p : ℕ) : ℤ) = a p := by
  simp [primeValues, funext_iff]

/-- An integer function of `p` whose product with `p ^ n` is given by an integer polynomial is
itself given by an integer polynomial. -/
private theorem mem_primeValues_of_pow_mul {n : ℕ} {a : Nat.Primes → ℤ}
    (h : (fun p : Nat.Primes ↦ ((p : ℕ) : ℤ) ^ n * a p) ∈ primeValues) : a ∈ primeValues := by
  obtain ⟨g, hg⟩ := mem_primeValues.1 h
  obtain ⟨f, rfl⟩ := X_pow_dvd_iff_forall_prime_pow_dvd_eval.2
    fun p hp ↦ ⟨a ⟨p, hp⟩, hg ⟨p, hp⟩⟩
  refine mem_primeValues.2 ⟨f, fun p ↦ mul_left_cancel₀
    (pow_ne_zero n (Nat.cast_ne_zero.2 p.property.ne_zero)) ?_⟩
  simpa using hg p

/-- The number of subgroups of type `ν` in the group of type `λ` is an integer polynomial in the
prime. -/
private theorem natCard_addSubgroup_mem_primeValues (L N : FinAbPGroupClass) :
    (fun p : Nat.Primes ↦
      (Nat.card {H : AddSubgroup (toGroup p L) // Nonempty (H ≃+ toGroup p N)} : ℤ)) ∈
        primeValues := by
  simp only [fun p : Nat.Primes ↦ natCard_addSubgroup_addEquiv_toGroup p.property L N le_rfl,
    Nat.cast_prod, Nat.cast_mul, Nat.cast_pow]
  refine mem_primeValues.2 ⟨∏ i ∈ Finset.range ((YoungDiagram.ofPartition N.2).rowLen 0),
    X ^ (((YoungDiagram.ofPartition L.2).colLen i - (YoungDiagram.ofPartition N.2).colLen i) *
      (YoungDiagram.ofPartition N.2).colLen (i + 1)) *
    gaussianBinomial X
      ((YoungDiagram.ofPartition L.2).colLen i - (YoungDiagram.ofPartition N.2).colLen (i + 1))
      ((YoungDiagram.ofPartition N.2).colLen i - (YoungDiagram.ofPartition N.2).colLen (i + 1)),
    fun p ↦ ?_⟩
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_pow, eval_X, ← coe_evalRingHom, map_gaussianBinomial, coe_evalRingHom, eval_X]
  exact congrArg _ (map_gaussianBinomial (Nat.castRingHom ℤ) (p : ℕ) _ _).symm

/-! ### Multiplication by a family of elements of the Hall algebras -/

/-- The classes of size at most `n`. -/
private def classesLE (n : ℕ) : Finset FinAbPGroupClass :=
  (Finset.range (n + 1)).sigma fun _ ↦ Finset.univ

private theorem mem_classesLE {n : ℕ} {A : FinAbPGroupClass} : A ∈ classesLE n ↔ A.1 ≤ n := by
  simp [classesLE]

/-- Only the classes `μ` of size at most `|λ|` contribute to the coefficient of `u_λ` in a product
`f z = ∑_μ f(μ) u_μ z`. -/
private theorem hallMul_apply_eq_sum {p : ℕ} (hp : 1 < p) (f z : FinAbPGroupClass →₀ ℤ)
    (L : FinAbPGroupClass) :
    hallMul p f z L = ∑ mu ∈ classesLE L.1, f mu * hallMul p (single mu 1) z L := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, add_mul, Finset.sum_add_distrib]
  | single nu a =>
  have hsmul : hallMul p (single nu a) z L = a * hallMul p (single nu 1) z L := by
    rw [← smul_single_one nu a, map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul]
  simp only [hsmul, single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', mem_classesLE]
  split_ifs with h
  · rfl
  · rw [hallMul_apply hp, sum_single_index (by simp), Finsupp.sum, Finset.sum_eq_zero, mul_zero]
    intro rho _
    rw [Nat.cast_eq_zero.2 (by_contra fun h' ↦ h ?_), mul_zero]
    exact (Nat.le_add_right _ _).trans_eq (fst_eq_add_of_hallCoeff_ne_zero hp h').symm

/-- A family `y_p` of elements of the Hall algebras of the primes `p` such that every coefficient
of every product `u_μ y_p` is an integer polynomial in `p`. -/
private def IsPolynomialFamily (y : Nat.Primes → FinAbPGroupClass →₀ ℤ) : Prop :=
  ∀ mu L : FinAbPGroupClass, (fun p : Nat.Primes ↦ hallMul p (single mu 1) (y p) L) ∈ primeValues

namespace IsPolynomialFamily

variable {y z : Nat.Primes → FinAbPGroupClass →₀ ℤ}

/-- The coefficients of the members of a polynomial family are polynomials. -/
private theorem apply_mem (hy : IsPolynomialFamily y) (L : FinAbPGroupClass) :
    (fun p ↦ y p L) ∈ primeValues := by
  simpa [fun p : Nat.Primes ↦ hallMul_single_zero_left p.property.one_lt] using hy 0 L

/-- Polynomial families are closed under the Hall product. -/
private theorem mul (hy : IsPolynomialFamily y) (hz : IsPolynomialFamily z) :
    IsPolynomialFamily fun p ↦ hallMul p (y p) (z p) := by
  intro mu L
  simp only [fun p : Nat.Primes ↦ (hallMul_assoc p.property (single mu 1) (y p) (z p)).symm,
    fun p : Nat.Primes ↦
      hallMul_apply_eq_sum p.property.one_lt (hallMul p (single mu 1) (y p)) (z p) L]
  simpa only [Finset.sum_fn, Pi.mul_def] using
    sum_mem fun nu (_ : nu ∈ classesLE L.1) ↦ mul_mem (hy mu nu) (hz nu L)

/-- Combinations of polynomial families whose coefficients are integer polynomials in `p` are
polynomial families. -/
private theorem sum {ι : Type*} (s : Finset ι) {a : ι → Nat.Primes → ℤ}
    {y : ι → Nat.Primes → FinAbPGroupClass →₀ ℤ} (ha : ∀ i ∈ s, a i ∈ primeValues)
    (hy : ∀ i ∈ s, a i ≠ 0 → IsPolynomialFamily (y i)) :
    IsPolynomialFamily fun p ↦ ∑ i ∈ s, a i p • y i p := by
  intro mu L
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul]
  have key : (∑ i ∈ s, a i * fun p : Nat.Primes ↦ hallMul p (single mu 1) (y i p) L) ∈
      primeValues := sum_mem fun i hi ↦ by
    rcases eq_or_ne (a i) 0 with h0 | h0
    · simp [h0]
    · exact mul_mem (ha i hi) (hy i hi h0 mu L)
  simpa only [Finset.sum_fn, Pi.mul_def] using key

private theorem sub (hy : IsPolynomialFamily y) (hz : IsPolynomialFamily z) :
    IsPolynomialFamily fun p ↦ y p - z p := by
  intro mu L
  simpa only [map_sub, sub_apply, Pi.sub_def] using sub_mem (hy mu L) (hz mu L)

/-- A power of `p` can be divided out of a polynomial family. -/
private theorem of_pow_smul {n : ℕ}
    (h : IsPolynomialFamily fun p ↦ ((p : ℕ) : ℤ) ^ n • y p) : IsPolynomialFamily y :=
  fun mu L ↦ mem_primeValues_of_pow_mul (n := n) <| by
    simpa only [map_smul, smul_apply, smul_eq_mul] using h mu L

/-- The unit `u_∅` is a polynomial family. -/
private theorem unit : IsPolynomialFamily fun _ ↦ single 0 1 := by
  intro mu L
  simp only [fun p : Nat.Primes ↦ hallMul_single_zero_right p.property.one_lt, one_smul]
  exact mem_primeValues.2 ⟨C (single mu 1 L), by simp⟩

end IsPolynomialFamily

/-! ### The sum of all classes of a given size -/

/-- The sum `∑_{ν ⊢ k} u_ν` of all classes of size `k`. -/
private noncomputable def sizeSum (k : ℕ) : FinAbPGroupClass →₀ ℤ :=
  ∑ nu : Nat.Partition k, single ⟨k, nu⟩ 1

/-- The coefficient of `u_λ` in `u_μ ∑_{ν ⊢ k} u_ν` is the number of subgroups of type `μ` of the
group of type `λ` if `|λ| = k + |μ|`, and `0` otherwise. -/
private theorem hallMul_single_sizeSum_apply {p : ℕ} (hp : p.Prime) (k : ℕ)
    (mu L : FinAbPGroupClass) :
    hallMul p (single mu 1) (sizeSum k) L = if L.1 = k + mu.1 then
      (Nat.card {H : AddSubgroup (toGroup p L) // Nonempty (H ≃+ toGroup p mu)} : ℤ) else 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simp only [sizeSum, map_sum, _root_.sum_apply, hallMul_single_single_apply hp.one_lt, one_mul,
    hallCoeff_comm p L mu]
  split_ifs with h
  · rw [← sum_hallCoeff_eq_natCard_addSubgroup hp L mu h, Nat.cast_sum]
  · refine Finset.sum_eq_zero fun nu _ ↦ Nat.cast_eq_zero.2 (by_contra fun h' ↦ h ?_)
    exact fst_eq_add_of_hallCoeff_ne_zero hp.one_lt h'

/-- The sums of all classes of a given size form a polynomial family. -/
private theorem isPolynomialFamily_sizeSum (k : ℕ) : IsPolynomialFamily fun _ ↦ sizeSum k := by
  intro mu L
  simp only [fun p : Nat.Primes ↦ hallMul_single_sizeSum_apply p.property k mu L]
  split_ifs
  · exact natCard_addSubgroup_mem_primeValues L mu
  · exact zero_mem _

/-- The alternating sum of the numbers of elementary abelian subgroups `R`, weighted by the values
`(-1) ^ r p ^ (r choose 2)` of the Möbius function, vanishes for a nontrivial group. In the Hall
algebra this says that `∑_{r ≤ n} (-1) ^ r p ^ (r choose 2) u_{(1^r)} ∑_{ν ⊢ n - r} u_ν = 0` for
`n ≥ 1`. -/
private theorem sum_smul_hallMul_columnClass_sizeSum {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ∑ r ∈ Finset.range (n + 1), ((-1) ^ r * (p : ℤ) ^ r.choose 2) •
      hallMul p (single (columnClass r) 1) (sizeSum (n - r)) = 0 := by
  ext L
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul, hallMul_single_sizeSum_apply hp,
    fst_columnClass, _root_.zero_apply]
  by_cases hL : L.1 = n
  swap
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [ite_eq_right (by have := Finset.mem_range.1 hr; omega), mul_zero]
  set d := Multiset.card L.2.parts
  have hd : d ≤ n := L.2.card_parts_le.trans_eq hL
  have hd0 : d ≠ 0 := by
    intro h
    rw [Multiset.card_eq_zero] at h
    exact hn (by rw [← hL, ← L.2.parts_sum, h, Multiset.sum_zero])
  -- The subgroups of type `(1^r)` number `[d, r]_p`, which vanishes for `r > d`.
  have hterm : ∀ r ∈ Finset.range (n + 1), (-1) ^ r * (p : ℤ) ^ r.choose 2 *
      (if L.1 = n - r + r then (Nat.card {H : AddSubgroup (toGroup p L) //
        Nonempty (H ≃+ toGroup p (columnClass r))} : ℤ) else 0) =
      (p : ℤ) ^ r.choose 2 * gaussianBinomial (p : ℤ) d r * (-1) ^ r := by
    intro r hr
    rw [ite_eq_left (by have := Finset.mem_range.1 hr; omega), columnClass_def,
      natCard_addSubgroup_addEquiv_toGroup_ones hp L r,
      show ((gaussianBinomial p d r : ℕ) : ℤ) = gaussianBinomial (p : ℤ) d r from
        map_gaussianBinomial (Nat.castRingHom ℤ) p d r]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_subset
    (Finset.range_subset_range.2 (Nat.succ_le_succ hd)),
    ← prod_one_add_pow_mul_eq_sum_gaussianBinomial]
  · exact Finset.prod_eq_zero (Finset.mem_range.2 (Nat.pos_of_ne_zero hd0)) (by simp)
  · intro r _ hr
    rw [gaussianBinomial_eq_zero_of_lt _ (by simpa using hr)]
    simp

/-! ### Elementary classes, column products and all classes -/

/-- The elementary class `u_{(1^n)}` is a polynomial family. -/
private theorem isPolynomialFamily_columnClass (n : ℕ) :
    IsPolynomialFamily fun _ ↦ single (columnClass n) 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using IsPolynomialFamily.unit
  refine IsPolynomialFamily.of_pow_smul (n := n.choose 2) ?_
  -- Solve the relation between the elementary classes and the sums of all classes for `u_{(1^n)}`.
  have h0 : sizeSum 0 = single 0 1 := by
    rw [sizeSum, Fintype.sum_unique, (eq_zero_iff (A := ⟨0, default⟩)).2 rfl]
  have hsolve (p : Nat.Primes) : ((p : ℕ) : ℤ) ^ n.choose 2 • single (columnClass n) (1 : ℤ) =
      ∑ r ∈ Finset.range n, (-(-1) ^ n * (-1) ^ r * ((p : ℕ) : ℤ) ^ r.choose 2) •
        hallMul p (single (columnClass r) 1) (sizeSum (n - r)) := by
    have h := sum_smul_hallMul_columnClass_sizeSum p.property hn
    rw [Finset.sum_range_succ, Nat.sub_self, h0, hallMul_single_zero_right p.property.one_lt,
      one_smul, add_eq_zero_iff_eq_neg'] at h
    have h2 := congrArg (((-1 : ℤ) ^ n) • ·) h
    simp only [smul_smul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow] at h2
    rw [h2]
    simp only [Finset.smul_sum, smul_neg, smul_smul, neg_mul, neg_smul, Finset.sum_neg_distrib,
      mul_assoc]
  simp only [hsolve]
  refine IsPolynomialFamily.sum (Finset.range n)
    (a := fun r p ↦ -(-1) ^ n * (-1) ^ r * ((p : ℕ) : ℤ) ^ r.choose 2)
    (y := fun r p ↦ hallMul p (single (columnClass r) 1) (sizeSum (n - r))) (fun r _ ↦ ?_)
    fun r hr _ ↦ (ih r (Finset.mem_range.1 hr)).mul (isPolynomialFamily_sizeSum _)
  exact mem_primeValues.2 ⟨C (-(-1) ^ n * (-1) ^ r) * X ^ r.choose 2, by simp⟩

/-- The column products of a class form a polynomial family. -/
private theorem isPolynomialFamily_elementaryProduct (A : FinAbPGroupClass) :
    IsPolynomialFamily fun p ↦ elementaryProduct p A := by
  simp only [elementaryProduct_eq_foldl]
  induction A.2.conjugate.parts.sort (· ≥ ·) using List.reverseRecOn with
  | nil => simpa using IsPolynomialFamily.unit
  | append_singleton l c ih =>
    simpa only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil] using ih.mul (isPolynomialFamily_columnClass c)

/-- Unitriangularity, solved for `u_λ`: it is the column product of `λ` minus a combination of the
other classes of size `|λ|`. -/
private theorem single_eq_elementaryProduct_sub {p : ℕ} (hp : p.Prime) {n : ℕ}
    (nu : Nat.Partition n) :
    single ⟨n, nu⟩ 1 = elementaryProduct p ⟨n, nu⟩ -
      ∑ β ∈ Finset.univ.erase nu, elementaryProduct p ⟨n, nu⟩ ⟨n, β⟩ • single ⟨n, β⟩ (1 : ℤ) := by
  classical
  obtain ⟨hone, hdom⟩ := elementaryProduct_unitriangular hp ⟨n, nu⟩
  have hsum : elementaryProduct p ⟨n, nu⟩ =
      ∑ β : Nat.Partition n, elementaryProduct p ⟨n, nu⟩ ⟨n, β⟩ • single ⟨n, β⟩ (1 : ℤ) := by
    ext ⟨m, L⟩
    by_cases hL : elementaryProduct p ⟨n, nu⟩ ⟨m, L⟩ = 0
    · rw [hL, _root_.sum_apply]
      refine (Finset.sum_eq_zero fun β _ ↦ ?_).symm
      rw [smul_apply, single_apply]
      split_ifs with h
      · rw [← h, hL, zero_smul]
      · rw [smul_zero]
    · obtain ⟨h, -⟩ := hdom _ hL
      obtain rfl : m = n := h
      simp [_root_.sum_apply, single_apply]
  rw [eq_sub_iff_add_eq]
  conv_rhs => rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ nu), hone, one_smul]

/-- Every basis vector `u_λ` is a polynomial family. -/
private theorem isPolynomialFamily_single (A : FinAbPGroupClass) :
    IsPolynomialFamily fun _ ↦ single A 1 := by
  obtain ⟨n, nu⟩ := A
  have hwf : WellFounded fun α β : n.Partition ↦ β.StrictlyDominates α :=
    Finite.wellFounded_of_trans_of_irrefl (Function.swap Nat.Partition.StrictlyDominates)
  induction nu using hwf.induction with
  | _ nu ih =>
  rw [funext fun p : Nat.Primes ↦ single_eq_elementaryProduct_sub p.property nu]
  refine (isPolynomialFamily_elementaryProduct _).sub <| IsPolynomialFamily.sum _
    (a := fun β p ↦ elementaryProduct p ⟨n, nu⟩ ⟨n, β⟩) (y := fun β _ ↦ single ⟨n, β⟩ 1)
    (fun β _ ↦ (isPolynomialFamily_elementaryProduct _).apply_mem _) fun β hβ h ↦ ih β ?_
  -- A class whose coefficient is nonzero at some prime is dominated by `ν`.
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h
  obtain ⟨_, hdom⟩ := (elementaryProduct_unitriangular p.property ⟨n, nu⟩).2 ⟨n, β⟩ hp
  exact Nat.Partition.strictlyDominates_iff.2 ⟨hdom, (Finset.ne_of_mem_erase hβ).symm⟩

/-! ### Hall polynomials -/

/-- **Existence and uniqueness of Hall polynomials.** For all classes `λ`, `μ`, `ν` there is exactly
one polynomial with integer coefficients whose value at every prime `p` is the Hall number
`G^λ_{μν}(p)`. -/
theorem existsUnique_hallPolynomial (lam mu nu : FinAbPGroupClass) :
    ∃! g : ℤ[X], ∀ p : ℕ, p.Prime → (hallCoeff p lam mu nu : ℤ) = g.eval (p : ℤ) := by
  obtain ⟨g, hg⟩ := mem_primeValues.1 (isPolynomialFamily_single nu mu lam)
  have hg' (p : ℕ) (hp : p.Prime) : (hallCoeff p lam mu nu : ℤ) = g.eval (p : ℤ) := by
    simpa [hallMul_single_single_apply hp.one_lt] using (hg ⟨p, hp⟩).symm
  exact ⟨g, hg', fun f hf ↦ eq_of_forall_prime_eval_eq fun p hp ↦ (hf p hp).symm.trans (hg' p hp)⟩

/-- The **Hall polynomial** `g^λ_{μν}`: the polynomial with integer coefficients whose value at
every prime `p` is the Hall number `G^λ_{μν}(p)`, the number of subgroups of type `ν` and cotype
`μ` in the finite abelian `p`-group of type `λ`. -/
noncomputable def hallPolynomial (lam mu nu : FinAbPGroupClass) : ℤ[X] :=
  (existsUnique_hallPolynomial lam mu nu).choose

/-- The value of the Hall polynomial `g^λ_{μν}` at a prime `p` is the Hall number
`G^λ_{μν}(p)`. -/
@[simp]
theorem eval_hallPolynomial {p : ℕ} (hp : p.Prime) (lam mu nu : FinAbPGroupClass) :
    (hallPolynomial lam mu nu).eval (p : ℤ) = hallCoeff p lam mu nu :=
  ((existsUnique_hallPolynomial lam mu nu).choose_spec.1 p hp).symm

/-- The Hall polynomial `g^λ_{μν}` is characterised by its values at the primes. -/
theorem hallPolynomial_eq_iff {lam mu nu : FinAbPGroupClass} {g : ℤ[X]} :
    hallPolynomial lam mu nu = g ↔
      ∀ p : ℕ, p.Prime → (hallCoeff p lam mu nu : ℤ) = g.eval (p : ℤ) :=
  ⟨fun h _ hp ↦ h ▸ (eval_hallPolynomial hp lam mu nu).symm, fun h ↦
    eq_of_forall_prime_eval_eq fun p hp ↦
      (eval_hallPolynomial hp lam mu nu).trans (h p hp)⟩

/-- **Symmetry of Hall polynomials.** `g^λ_{μν} = g^λ_{νμ}`. -/
theorem hallPolynomial_comm (lam mu nu : FinAbPGroupClass) :
    hallPolynomial lam mu nu = hallPolynomial lam nu mu :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [hallCoeff_comm, eval_hallPolynomial hp]

/-- The Hall polynomial `g^λ_{μν}` vanishes unless `|λ| = |μ| + |ν|`. -/
theorem fst_eq_add_of_hallPolynomial_ne_zero {lam mu nu : FinAbPGroupClass}
    (h : hallPolynomial lam mu nu ≠ 0) : lam.1 = mu.1 + nu.1 := by
  by_contra hne
  refine h (hallPolynomial_eq_iff.2 fun p hp ↦ ?_)
  rw [eval_zero, Nat.cast_eq_zero]
  exact by_contra fun h' ↦ hne (fst_eq_add_of_hallCoeff_ne_zero hp.one_lt h')

/-- The Hall polynomial with trivial cotype: `g^λ_{∅ν}` is `1` if `λ = ν` and `0` otherwise. -/
@[simp]
theorem hallPolynomial_zero_left (lam nu : FinAbPGroupClass) :
    hallPolynomial lam 0 nu = if lam = nu then 1 else 0 :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by
    rw [hallCoeff_zero_left hp.one_lt]
    split_ifs <;> simp

/-- The Hall polynomial with trivial type: `g^λ_{μ∅}` is `1` if `λ = μ` and `0` otherwise. -/
@[simp]
theorem hallPolynomial_zero_right (lam mu : FinAbPGroupClass) :
    hallPolynomial lam mu 0 = if lam = mu then 1 else 0 := by
  rw [hallPolynomial_comm, hallPolynomial_zero_left]

/-- **Associativity of Hall polynomials.** `∑_β g^β_{μν} g^λ_{βρ} = ∑_γ g^λ_{μγ} g^γ_{νρ}`, where
`β` runs over the partitions of `|μ| + |ν|` and `γ` over those of `|ν| + |ρ|`. -/
theorem hallPolynomial_assoc (lam mu nu rho : FinAbPGroupClass) :
    ∑ β : Nat.Partition (mu.1 + nu.1),
        hallPolynomial ⟨_, β⟩ mu nu * hallPolynomial lam ⟨_, β⟩ rho =
      ∑ γ : Nat.Partition (nu.1 + rho.1),
        hallPolynomial lam mu ⟨_, γ⟩ * hallPolynomial ⟨_, γ⟩ nu rho := by
  refine eq_of_forall_prime_eval_eq fun p hp ↦ ?_
  simp only [eval_finsetSum, eval_mul, eval_hallPolynomial hp]
  exact_mod_cast hallCoeff_assoc hp lam mu nu rho

end TauCeti
