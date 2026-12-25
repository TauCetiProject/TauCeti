/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Geometry.Euclidean.SimplexTangent

/-!
# The tangent space of the simplex and the interface operator

`E^{(q−1)} = {x ∈ ℝ^q : Σ x_i = 0}` (`TauCeti.simplexTangent (Fin q)`) is the tangent space
of the probability simplex `Δ^{(q−1)}`, with the Euclidean structure of
`EuclideanSpace ℝ (Fin q)`. For numbers `A = (A_ij)_{i<j}` the interface operator is
`L_A = Σ_{i<j} A_ij (e_i − e_j)(e_i − e_j)ᵀ` (`TauCeti.interfaceOperator q A`), reading only the
entries with `i < j`. As a quadratic form, `⟨a, L_A a⟩ = Σ_{i<j} A_ij (a_i − a_j)²`.

For nonnegative `A` it is positive semidefinite, and it is positive definite on `E^{(q−1)}` as
soon as some connected graph on `{0, …, q − 1}` has `A_ij > 0` on each of its edges `{i, j}`,
`i < j`: a vector with `⟨a, L_A a⟩ = 0` has `a_i = a_j` along every edge, so it is constant, and
a constant vector with coordinate sum `0` vanishes. This follows the argument of Mathlib's
`SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable` for the unweighted
Laplacian of a graph.

## Main definitions

* `TauCeti.interfaceOperator q A`: the interface operator `L_A`.

## Main statements

* `TauCeti.interfaceOperator_zero`: `L_0 = 0`.
* `TauCeti.interfaceOperator_isSymmetric`: `L_A` is symmetric.
* `TauCeti.interfaceOperator_apply_mem_simplexTangent`: `L_A` takes values in `E^{(q−1)}`.
* `TauCeti.inner_interfaceOperator_self`: `⟨a, L_A a⟩ = Σ_{i<j} A_ij (a_i − a_j)²`.
* `TauCeti.sum_inner_interfaceOperator`: the trace of `L_A` on `E^{(q−1)}` is `2 Σ_{i<j} A_ij`.
* `TauCeti.inner_interfaceOperator_self_nonneg`: for nonnegative `A`, `⟨a, L_A a⟩ ≥ 0`.
* `TauCeti.inner_interfaceOperator_self_pos`: positive definiteness on `E^{(q−1)}` when the
  entries are nonnegative and positive along the edges of a connected graph.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*, Ann. of Math.
  (2022), Lemma 3.4.
-/

public section

noncomputable section

open Finset
open scoped InnerProductSpace

namespace TauCeti

variable {q : ℕ}

/-- The **interface operator** `L_A = Σ_{i<j} A_ij (e_i − e_j)(e_i − e_j)ᵀ` of numbers `A_ij`, as
a linear map of `EuclideanSpace ℝ (Fin q)`. Only the entries with `i < j` are read. -/
def interfaceOperator (q : ℕ) (A : Fin q → Fin q → ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  ∑ i : Fin q, ∑ j : Fin q, if i < j then
    A i j • (innerSL ℝ (EuclideanSpace.single i 1 - EuclideanSpace.single j 1 :
      EuclideanSpace ℝ (Fin q))).smulRight
        (EuclideanSpace.single i 1 - EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin q))
  else 0

/-- The interface operator applied to a vector:
`L_A a = Σ_{i<j} A_ij (a_i − a_j) (e_i − e_j)`. -/
theorem interfaceOperator_apply (A : Fin q → Fin q → ℝ) (a : EuclideanSpace ℝ (Fin q)) :
    interfaceOperator q A a = ∑ i : Fin q, ∑ j : Fin q, if i < j then
      (A i j * (a i - a j)) •
        (EuclideanSpace.single i 1 - EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin q))
      else 0 := by
  simp only [interfaceOperator, FunLike.coe_sum, Fintype.sum_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · simp [EuclideanSpace.inner_single_left, smul_smul]
  · rfl

/-- The coordinates of the interface operator of a symmetric matrix:
`(L_A a)_k = Σ_j A_kj (a_k − a_j)`. -/
theorem interfaceOperator_apply_apply {A : Fin q → Fin q → ℝ} (hA : ∀ i j, A i j = A j i)
    (a : EuclideanSpace ℝ (Fin q)) (k : Fin q) :
    interfaceOperator q A a k = ∑ j, A k j * (a k - a j) := by
  have hterm (i j : Fin q) : (if i < j then (A i j * (a i - a j)) •
      (EuclideanSpace.single i 1 - EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin q))
        else 0) k =
      (if i = k then if k < j then A k j * (a k - a j) else 0 else 0) +
        if j = k then if i < k then A k i * (a k - a i) else 0 else 0 := by
    by_cases hij : i < j
    · rcases eq_or_ne i k with rfl | hik
      · simp [hij, hij.ne']
      rcases eq_or_ne j k with rfl | hjk
      · -- Here `(e_i - e_j)_j = -1`, and the symmetry of `A` turns `A i j` into `A j i`.
        have h1 : (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin q)) j = 0 := by simp [hik.symm]
        have h2 : (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin q)) j = 1 := by simp
        simp only [hij, hik, ite_true, ite_false, PiLp.smul_apply, PiLp.sub_apply, h1, h2,
          smul_eq_mul, hA i j]
        ring
      · simp [hij, hik, hjk, hik.symm, hjk.symm]
    · have h1 (c : ℝ) : (if i = k then if k < j then c else 0 else 0) = 0 := by
        split_ifs with h h' <;> first | rfl | exact absurd (h ▸ h') hij
      have h2 (c : ℝ) : (if j = k then if i < k then c else 0 else 0) = 0 := by
        split_ifs with h h' <;> first | rfl | exact absurd (h ▸ h') hij
      rw [ite_eq_right hij, h1, h2]
      simp
  simp only [interfaceOperator_apply, WithLp.ofLp_sum, Finset.sum_apply, hterm, sum_add_distrib]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy k j with h | rfl | h
  · simp [h, h.not_gt]
  · simp
  · simp [h, h.not_gt]

/-- The interface operator of the zero matrix vanishes. -/
@[simp]
theorem interfaceOperator_zero (q : ℕ) : interfaceOperator q 0 = 0 := by
  ext a : 1
  simp [interfaceOperator_apply]

/-- The interface operator takes values in the tangent space `E^{(q−1)}` of the simplex. -/
theorem interfaceOperator_apply_mem_simplexTangent (A : Fin q → Fin q → ℝ)
    (a : EuclideanSpace ℝ (Fin q)) : interfaceOperator q A a ∈ simplexTangent (Fin q) := by
  rw [interfaceOperator_apply]
  exact sum_mem fun i _ => sum_mem fun j _ => by
    split_ifs
    · refine Submodule.smul_mem _ _ ?_
      simp [sum_sub_distrib]
    · exact zero_mem _

/-- The interface operator is symmetric:
`⟨L_A a, b⟩ = Σ_{i<j} A_ij (a_i − a_j)(b_i − b_j) = ⟨a, L_A b⟩`. -/
theorem interfaceOperator_isSymmetric (A : Fin q → Fin q → ℝ) :
    (interfaceOperator q A).toLinearMap.IsSymmetric := by
  intro a b
  simp only [ContinuousLinearMap.coe_coe, interfaceOperator_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul,
      RCLike.conj_to_real]
    ring
  · simp

/-- **The quadratic form of the interface operator**: `⟨a, L_A a⟩ = Σ_{i<j} A_ij (a_i − a_j)²`. -/
theorem inner_interfaceOperator_self (A : Fin q → Fin q → ℝ) (a : EuclideanSpace ℝ (Fin q)) :
    ⟪a, interfaceOperator q A a⟫_ℝ =
      ∑ i : Fin q, ∑ j : Fin q, if i < j then A i j * (a i - a j) ^ 2 else 0 := by
  simp only [interfaceOperator_apply, inner_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [inner_smul_right, inner_sub_right, EuclideanSpace.inner_single_right,
      one_mul, RCLike.conj_to_real]
    ring
  · simp

/-- **The trace of the interface operator on the tangent space of the simplex**: for an orthonormal
basis `b` of `E^{(q−1)}`, `Σ_k ⟨b_k, L_A b_k⟩ = 2 Σ_{i<j} A_ij`, since each `e_i − e_j` lies in
`E^{(q−1)}` and has squared norm `2`. -/
theorem sum_inner_interfaceOperator {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (simplexTangent (Fin q))) (A : Fin q → Fin q → ℝ) :
    ∑ k, ⟪(b k : EuclideanSpace ℝ (Fin q)), interfaceOperator q A (b k)⟫_ℝ =
      2 * ∑ i, ∑ j ∈ Ioi i, A i j := by
  have hij (i j : Fin q) (h : i < j) : ∑ k, ((b k).val i - (b k).val j) ^ 2 = 2 := by
    let n : simplexTangent (Fin q) := ⟨EuclideanSpace.single i 1 - EuclideanSpace.single j 1, by
      simp [sum_sub_distrib]⟩
    have hn (a : simplexTangent (Fin q)) : ⟪a, n⟫_ℝ = a.val i - a.val j := by
      simp only [n, Submodule.coe_inner, inner_sub_right, EuclideanSpace.inner_single_right,
        one_mul, conj_trivial]
    have hnn : ‖n‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, hn]
      simp [n, h.ne, h.ne']
      norm_num
    rw [← hnn, ← b.sum_sq_inner_right n]
    simp only [hn]
  simp only [inner_interfaceOperator_self]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum, ← filter_lt_eq_Ioi, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [← mul_sum, hij i j h, mul_comm]
  · exact sum_const_zero

private theorem interfaceOperator_term_nonneg {A : Fin q → Fin q → ℝ}
    (hA : ∀ i j, i < j → 0 ≤ A i j) (a : EuclideanSpace ℝ (Fin q)) (i j : Fin q) :
    0 ≤ if i < j then A i j * (a i - a j) ^ 2 else 0 := by
  split_ifs with hij
  · exact mul_nonneg (hA i j hij) (sq_nonneg _)
  · exact le_rfl

/-- For entries `A_ij ≥ 0`, `i < j`, the interface operator is positive semidefinite. -/
theorem inner_interfaceOperator_self_nonneg {A : Fin q → Fin q → ℝ}
    (hA : ∀ i j, i < j → 0 ≤ A i j) (a : EuclideanSpace ℝ (Fin q)) :
    0 ≤ ⟪a, interfaceOperator q A a⟫_ℝ := by
  rw [inner_interfaceOperator_self]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => interfaceOperator_term_nonneg hA a i j

/-- If `⟨a, L_A a⟩ = 0` for entries `A_ij ≥ 0`, then `a_i = a_j` whenever `i < j` and
`A_ij > 0`. -/
theorem eq_of_inner_interfaceOperator_self_eq_zero {A : Fin q → Fin q → ℝ}
    (hA : ∀ i j, i < j → 0 ≤ A i j) {a : EuclideanSpace ℝ (Fin q)}
    (ha : ⟪a, interfaceOperator q A a⟫_ℝ = 0) {i j : Fin q} (hij : i < j) (hpos : 0 < A i j) :
    a i = a j := by
  rw [inner_interfaceOperator_self] at ha
  have hnn : ∀ i ∈ (univ : Finset (Fin q)),
      0 ≤ ∑ j : Fin q, if i < j then A i j * (a i - a j) ^ 2 else 0 := fun i _ =>
    sum_nonneg fun j _ => interfaceOperator_term_nonneg hA a i j
  have hi := (sum_eq_zero_iff_of_nonneg hnn).1 ha i (mem_univ i)
  have hj := (sum_eq_zero_iff_of_nonneg fun j _ => interfaceOperator_term_nonneg hA a i j).1 hi j
    (mem_univ j)
  rw [ite_eq_left hij, mul_eq_zero] at hj
  have := hj.resolve_left hpos.ne'
  rwa [sq_eq_zero_iff, sub_eq_zero] at this

/-- **Positive definiteness of the interface operator on the tangent space of the simplex.** If
the entries `A_ij`, `i < j`, are nonnegative and positive along the edges of a connected graph,
then `⟨a, L_A a⟩ > 0` for every nonzero `a ∈ E^{(q−1)}`. -/
theorem inner_interfaceOperator_self_pos {A : Fin q → Fin q → ℝ}
    (hA : ∀ i j, i < j → 0 ≤ A i j) {G : SimpleGraph (Fin q)} (hG : G.Connected)
    (hGA : ∀ i j, i < j → G.Adj i j → 0 < A i j) {a : EuclideanSpace ℝ (Fin q)}
    (ha : a ∈ simplexTangent (Fin q)) (ha0 : a ≠ 0) :
    0 < ⟪a, interfaceOperator q A a⟫_ℝ := by
  refine (inner_interfaceOperator_self_nonneg hA a).lt_of_ne fun h => ha0 ?_
  have hadj : ∀ i j, G.Adj i j → a i = a j := fun i j hadj => by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact eq_of_inner_interfaceOperator_self_eq_zero hA h.symm hij (hGA i j hij hadj)
    · rfl
    · exact (eq_of_inner_interfaceOperator_self_eq_zero hA h.symm hij
        (hGA j i hij hadj.symm)).symm
  have hreach : ∀ i j, G.Reachable i j → a i = a j := by
    intro i j ⟨w⟩
    induction w with
    | nil => rfl
    | cons hA' _ h' => exact (hadj _ _ hA').trans h'
  obtain ⟨i₀⟩ := hG.nonempty
  have hconst : ∀ i, a i = a i₀ := fun i => hreach i i₀ (hG.preconnected i i₀)
  have hsum := mem_simplexTangent.1 ha
  simp only [hconst, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hq : (q : ℝ) ≠ 0 := by
    have : 0 < q := Fin.pos i₀
    positivity
  have h₀ : a i₀ = 0 := (mul_eq_zero.1 hsum).resolve_left hq
  ext i
  rw [hconst, h₀, PiLp.zero_apply]

end TauCeti
