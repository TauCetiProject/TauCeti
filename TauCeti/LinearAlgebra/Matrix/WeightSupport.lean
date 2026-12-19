/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Weight supports of matrix products

A square matrix `M` indexed by `ι` is *supported in weight `p`* for a weight function `w : ι → Γ`
into an additive group when `M a b = 0` unless `w a - w b = p`. The product of a matrix supported
in weight `p` with one supported in weight `q` is supported in weight `p + q`: in the entry
`(M * N) a b = ∑ c, M a c * N c b` every term has either `w a - w c ≠ p` or `w c - w b ≠ q` when
`w a - w b ≠ p + q`. This is the grading of matrices by weight differences, in the form used for
the raising and lowering matrices of a minuscule weight table
(`TauCeti.Algebra.Lie.Presentation.MinusculeWeightTable.Basic`), whose nonzero entries sit at the
weight differences given by a column of the Cartan matrix; the weights may be integers or vectors
of integers.

For a linearly ordered group of weights, this support condition also describes the matrices that
shift the filtration of `ι → R` by the weights. Let `w : ι → K` be a weight function. The matrix
`X` maps the span of the coordinate vectors of weight at least `a` into the span of those of weight
at least `a + t`, for every `a`, exactly when `X i j = 0` whenever `w i - w j < t`.

## Main results

* `Matrix.mul_apply_eq_zero_of_sub_ne_add`: the product of matrices supported in weights `p` and
  `q` vanishes off the entries of weight difference `p + q`.
* `Matrix.forall_mulVec_mem_span_single_iff`: a matrix maps the span of the coordinate vectors
  in one set into the span of those in another set exactly when it vanishes at the entries from
  the first set to the complement of the second.
* `Matrix.forall_mulVec_mem_span_single_le_add_iff`: the weight shift `t` of the span filtration
  is the vanishing of the entries `X i j` with `w i - w j < t`.
* `Matrix.forall_mulVec_mem_span_single_lt_add_iff`: the strict shift is the vanishing of the
  entries `X i j` with `w i - w j ≤ t`.
-/

public section

namespace Matrix

variable {ι α Γ : Type*} [Fintype ι] [NonUnitalNonAssocSemiring α] [AddGroup Γ]

/-- If `M` vanishes off the entries whose weight difference is `p` and `N` off those whose weight
difference is `q`, then `M * N` vanishes off the entries whose weight difference is `p + q`. -/
theorem mul_apply_eq_zero_of_sub_ne_add (w : ι → Γ) (p q : Γ) (M N : Matrix ι ι α)
    (hM : ∀ a b, w a - w b ≠ p → M a b = 0) (hN : ∀ a b, w a - w b ≠ q → N a b = 0) (a b : ι)
    (h : w a - w b ≠ p + q) : (M * N) a b = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : w a - w c = p
  · rw [hN c b (fun hq ↦ h (by rw [← hc, ← hq, sub_add_sub_cancel])), mul_zero]
  · rw [hM a c hc, zero_mul]

section SpanSingle

variable {I J R K : Type*} [Semiring R] [DecidableEq I] [DecidableEq J]

private lemma apply_eq_zero_of_mem_span_single {q : I → Prop} {v : I → R} {i : I} (hi : ¬ q i)
    (hv : v ∈ Submodule.span R ((fun k : I => (Pi.single k 1 : I → R)) '' {k | q k})) :
    v i = 0 := by
  have h : Submodule.span R ((fun k : I => (Pi.single k 1 : I → R)) '' {k | q k}) ≤
      LinearMap.ker (LinearMap.proj i : (I → R) →ₗ[R] R) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have hki : k ≠ i := by
      rintro rfl
      exact hi hk
    simp [hki]
  simpa using h hv

variable [Fintype J]

/-- A matrix maps the span of the coordinate vectors `Pi.single j 1` with `p j` into the span of
the coordinate vectors `Pi.single i 1` with `q i` exactly when its entry `X i j` vanishes
whenever `p j` holds and `q i` fails. -/
theorem forall_mulVec_mem_span_single_iff [Finite I] {p : J → Prop} {q : I → Prop}
    (X : Matrix I J R) :
    (∀ v ∈ Submodule.span R ((fun j : J => (Pi.single j 1 : J → R)) '' {j | p j}),
      X *ᵥ v ∈ Submodule.span R ((fun i : I => (Pi.single i 1 : I → R)) '' {i | q i})) ↔
    ∀ i j, p j → ¬ q i → X i j = 0 := by
  constructor
  · intro h i j hp hq
    have h1 := apply_eq_zero_of_mem_span_single hq
      (h (Pi.single j 1) (Submodule.subset_span ⟨j, hp, rfl⟩))
    rwa [mulVec_single_one, col_apply] at h1
  · intro h v hv
    have := Fintype.ofFinite I
    rw [pi_eq_sum_univ' (X *ᵥ v)]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hq : q i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hq, rfl⟩)
    · have h0 : (X *ᵥ v) i = 0 := by
        rw [mulVec_apply_eq_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hp : p j
        · rw [h i j hp hq, zero_mul]
        · rw [apply_eq_zero_of_mem_span_single hp hv, mul_zero]
      rw [h0, zero_smul]
      exact Submodule.zero_mem _

variable [Fintype I] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Weight shift of the span filtration.** A square matrix `X` maps the span of the coordinate
vectors of weight at least `a` into the span of those of weight at least `a + t`, for every `a`,
exactly when `X i j = 0` whenever `w i - w j < t`. -/
theorem forall_mulVec_mem_span_single_le_add_iff (w : I → K) (t : K) (X : Matrix I I R) :
    (∀ a : K, ∀ v ∈ Submodule.span R ((fun j : I => (Pi.single j 1 : I → R)) '' {j | a ≤ w j}),
      X *ᵥ v ∈ Submodule.span R
        ((fun i : I => (Pi.single i 1 : I → R)) '' {i | a + t ≤ w i})) ↔
    ∀ i j, w i - w j < t → X i j = 0 := by
  constructor
  · intro h i j hij
    refine (forall_mulVec_mem_span_single_iff (p := fun k => w j ≤ w k)
      (q := fun k => w j + t ≤ w k) X).1 (h (w j)) i j le_rfl fun hc => ?_
    have hc' : t + w j ≤ w i := by
      rw [add_comm]
      exact hc
    exact absurd hij (not_lt.2 (le_sub_iff_add_le.2 hc'))
  · intro h a
    refine (forall_mulVec_mem_span_single_iff (p := fun k => a ≤ w k)
      (q := fun k => a + t ≤ w k) X).2 fun i j hp hq => h i j ?_
    have hp' : a ≤ w j := hp
    have h1 : w i < a + t := not_le.1 hq
    have h2 : a + t ≤ t + w j := by
      rw [add_comm t (w j)]
      exact add_le_add hp' le_rfl
    exact sub_lt_iff_lt_add.2 (h1.trans_le h2)

/-- **Strict weight shift of the span filtration.** A square matrix `X` maps the span of the
coordinate vectors of weight at least `a` into the span of those of weight greater than `a + t`,
for every `a`, exactly when `X i j = 0` whenever `w i - w j ≤ t`. -/
theorem forall_mulVec_mem_span_single_lt_add_iff (w : I → K) (t : K) (X : Matrix I I R) :
    (∀ a : K, ∀ v ∈ Submodule.span R ((fun j : I => (Pi.single j 1 : I → R)) '' {j | a ≤ w j}),
      X *ᵥ v ∈ Submodule.span R
        ((fun i : I => (Pi.single i 1 : I → R)) '' {i | a + t < w i})) ↔
    ∀ i j, w i - w j ≤ t → X i j = 0 := by
  constructor
  · intro h i j hij
    refine (forall_mulVec_mem_span_single_iff (p := fun k => w j ≤ w k)
      (q := fun k => w j + t < w k) X).1 (h (w j)) i j le_rfl fun hc => ?_
    have hc' : t + w j < w i := by
      rw [add_comm]
      exact hc
    exact absurd hij (not_le.2 (lt_sub_iff_add_lt.2 hc'))
  · intro h a
    refine (forall_mulVec_mem_span_single_iff (p := fun k => a ≤ w k)
      (q := fun k => a + t < w k) X).2 fun i j hp hq => h i j ?_
    have hp' : a ≤ w j := hp
    have h1 : w i ≤ a + t := not_lt.1 hq
    have h2 : a + t ≤ t + w j := by
      rw [add_comm t (w j)]
      exact add_le_add hp' le_rfl
    exact sub_le_iff_le_add.2 (h1.trans h2)

end SpanSingle

end Matrix
