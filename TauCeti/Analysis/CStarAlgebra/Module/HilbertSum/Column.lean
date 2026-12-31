/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum

/-!
# Column isometries into Hilbert direct sums

Let `T i : F i → G` be a family of adjointable maps of Hilbert C⋆-modules such that
`∑ i, T i ∘ (T i)* = 1` strongly. Then `z ↦ ((T i)* z)_i` is an adjointable isometry of `G`
into the Hilbert sum of the `F i`, with adjoint `y ↦ ∑' i, T i (y i)`. This realizes a module
with a Parseval frame as a complemented submodule of a Hilbert sum.

## Main declarations

* `TauCeti.hilbertSum.hasSum_inner_adjoint` gives the two-vector Parseval identity.
* `TauCeti.hilbertSum.norm_sum_apply_sq_le` and `TauCeti.hilbertSum.summable_apply` only need
  a Bessel bound on the adjoints. Only the finite squared estimate requires `0 ≤ C`.
* `TauCeti.hilbertSum.column` is the column isometry of a family with strong reconstruction.
* `TauCeti.hilbertSum.adjoint_column_comp_single` and
  `TauCeti.hilbertSum.adjoint_column_comp_column` identify its adjoint on summands and its range.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

open CStarModule Filter Topology

namespace TauCeti.hilbertSum

/-- Reconstruction at `y` gives Parseval's identity against any `x`, without completeness or
compatibility of the order with the star operation. -/
theorem hasSum_inner_adjoint {A : Type*} [NonUnitalSeminormedRing A] [StarRing A]
    [NormedSpace ℂ A] [StarModule ℂ A] [PartialOrder A]
    {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    [∀ i, SMul A (F i)] [∀ i, CStarModule A (F i)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]
    (T : ∀ i, AdjointableMap A (F i) G)
    {y : G} (hy : HasSum (fun i ↦ T i ((T i).adjoint y)) y) (x : G) :
    HasSum (fun i ↦ inner A ((T i).adjoint x) ((T i).adjoint y)) (inner A x y) := by
  simpa only [Function.comp_def, innerₛₗ_apply, AdjointableMap.adjoint_inner_left] using
    hy.map (innerₛₗ (A := A) x) (continuous_inner_right x)

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
  [∀ i, SMul A (F i)] [∀ i, CStarModule A (F i)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]
  (T : ∀ i, AdjointableMap A (F i) G)

section Bessel

variable {C : ℝ}

/-- A Bessel bound on a single finite set `s` bounds the squared norm of synthesis on `s`
for arbitrary coordinates, without any summability assumption on `y`. -/
theorem norm_sum_apply_sq_le (hC : 0 ≤ C) {s : Finset ι}
    (hB : ∀ z : G, ‖∑ i ∈ s, inner A ((T i).adjoint z) ((T i).adjoint z)‖ ≤ C * ‖z‖ ^ 2)
    (y : ∀ i, F i) :
    ‖∑ i ∈ s, T i (y i)‖ ^ 2 ≤ C * ‖∑ i ∈ s, inner A (y i) (y i)‖ := by
  set w := ∑ i ∈ s, T i (y i) with hw
  have h : inner A w w = ∑ i ∈ s, inner A ((T i).adjoint w) (y i) := by
    conv_lhs => arg 2; rw [hw]
    rw [inner_sum_right]
    exact Finset.sum_congr rfl fun i _ ↦ ((T i).adjoint_inner_left (y i) w).symm
  have hcs := norm_sum_inner_sq_le (A := A) (E := F) s (fun i ↦ (T i).adjoint w) y
  rw [← h, ← norm_sq_eq A (x := w)] at hcs
  have hsq := hcs.trans (mul_le_mul_of_nonneg_right (hB w) (norm_nonneg _))
  rcases (sq_nonneg ‖w‖).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hC (norm_nonneg _)
  · rw [sq (‖w‖ ^ 2), mul_comm C, mul_assoc] at hsq
    exact le_of_mul_le_mul_left hsq h0

variable (hB : ∀ (z : G) (s : Finset ι),
  ‖∑ i ∈ s, inner A ((T i).adjoint z) ((T i).adjoint z)‖ ≤ C * ‖z‖ ^ 2)

include hB

-- A negative bound is possible for a zero target. Its nonnegative part still bounds the sums.
omit [StarOrderedRing A] in
private theorem bessel_max_zero (s : Finset ι) (z : G) :
    ‖∑ i ∈ s, inner A ((T i).adjoint z) ((T i).adjoint z)‖ ≤ max C 0 * ‖z‖ ^ 2 :=
  (hB z s).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))

/-- Under a Bessel bound, synthesis converges on the Hilbert sum whenever
the target is complete. -/
theorem summable_apply [CompleteSpace G] (y : hilbertSum A F) :
    Summable fun i ↦ T i (y i) := by
  refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (summable_inner_self y)
    (ε ^ 2 / (max C 0 + 1)) (by positivity)
  refine ⟨s, fun t ht ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  exact (norm_sum_apply_sq_le T (le_max_right C 0) (bessel_max_zero T hB t) y).trans_lt <|
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀' (by positivity : 0 < max C 0 + 1)).mp (hs t ht))

/-- A Bessel bound `C` gives the synthesis estimate with constant `√C`. -/
theorem norm_tsum_apply_le (y : hilbertSum A F) :
    ‖∑' i, T i (y i)‖ ≤ √C * ‖y‖ := by
  by_cases hy : Summable fun i ↦ T i (y i)
  · refine le_of_tendsto' hy.hasSum.norm fun s ↦ ?_
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt']
    exact (norm_sum_apply_sq_le T (le_max_right C 0) (bessel_max_zero T hB s) y).trans
      (mul_le_mul_of_nonneg_left (norm_sum_inner_self_le y s) (le_max_right C 0))
  · rw [tsum_eq_zero_of_not_summable hy, norm_zero]
    positivity

end Bessel

/-- Reconstruction at `z` implies the contractive Bessel bound for `z`. -/
theorem norm_sum_inner_adjoint_le {z : G} (hz : HasSum (fun i ↦ T i ((T i).adjoint z)) z)
    (s : Finset ι) :
    ‖∑ i ∈ s, inner A ((T i).adjoint z) ((T i).adjoint z)‖ ≤ ‖z‖ ^ 2 := by
  rw [norm_sq_eq A (x := z)]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (sum_le_hasSum s (fun _ _ ↦ inner_self_nonneg) (hasSum_inner_adjoint T hz z))
    (Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg)

variable (hT : ∀ z : G, HasSum (fun i ↦ T i ((T i).adjoint z)) z)

include hT

private theorem bessel_one (z : G) (s : Finset ι) :
    ‖∑ i ∈ s, inner A ((T i).adjoint z) ((T i).adjoint z)‖ ≤ 1 * ‖z‖ ^ 2 := by
  rw [one_mul]
  exact norm_sum_inner_adjoint_le T (hT z) s

private theorem mem_column (z : G) :
    ((fun i ↦ (T i).adjoint z : ∀ i, F i) : HilbertSumCarrier F) ∈ hilbertSum A F :=
  mem_hilbertSum_iff.mpr (hasSum_inner_adjoint T (hT z) z).summable

private theorem norm_column (z : G) : ‖(⟨_, mem_column T hT z⟩ : hilbertSum A F)‖ = ‖z‖ := by
  simp only [norm_def, hilbertSum.mk_apply, (hasSum_inner_adjoint T (hT z) z).tsum_eq,
    ← norm_eq_sqrt_norm_inner_self (A := A) (x := z)]

variable [CompleteSpace G]

private theorem inner_column (z : G) (y : hilbertSum A F) :
    inner A (⟨_, mem_column T hT z⟩ : hilbertSum A F) y = inner A z (∑' i, T i (y i)) := by
  refine (hasSum_inner (⟨_, mem_column T hT z⟩ : hilbertSum A F) y).unique ?_
  simpa only [hilbertSum.mk_apply, innerSL_apply, AdjointableMap.adjoint_inner_left] using
    (innerSL (A := A) z).hasSum (summable_apply T (bessel_one T hT) y).hasSum

/-- The **column isometry** `z ↦ ((T i)* z)_i` of a family `T i : F i → G` of adjointable maps
with `∑ i, T i ∘ (T i)* = 1` strongly. -/
noncomputable def column : AdjointableMap A G (hilbertSum A F) :=
  have h := CStarModule.isAdjointPair_inner_iff.mpr (inner_column T hT)
  { toContinuousLinearMap := h.toLinearMapCStarModule.mkContinuous 1 fun z ↦ by
      simpa only [LinearMap.IsAdjointPair.toLinearMapCStarModule_apply, one_mul] using
        (norm_column T hT z).le
    adjoint' := h.symm_cstarModule.toLinearMapCStarModule.mkContinuous 1 fun y ↦ by
      simpa only [LinearMap.IsAdjointPair.toLinearMapCStarModule_apply, Real.sqrt_one, one_mul]
        using norm_tsum_apply_le T (bessel_one T hT) y
    inner_map_eq' x y := by
      simpa only [LinearMap.mkContinuous_apply,
        LinearMap.IsAdjointPair.toLinearMapCStarModule_apply] using inner_column T hT x y }

@[simp]
theorem column_apply (z : G) (i : ι) : column T hT z i = (T i).adjoint z := by
  simp only [column, AdjointableMap.mk_apply, LinearMap.mkContinuous_apply,
    LinearMap.IsAdjointPair.toLinearMapCStarModule_apply, hilbertSum.mk_apply]

/-- The column preserves the inner product. -/
@[simp]
theorem inner_column_column (x y : G) :
    inner A (column T hT x) (column T hT y) = inner A x y := by
  simp only [inner_def, column_apply, (hasSum_inner_adjoint T (hT y) x).tsum_eq]

@[simp]
theorem norm_column_apply (x : G) : ‖column T hT x‖ = ‖x‖ :=
  norm_eq_of_inner_self_eq (A := A) (inner_column_column T hT x x)

/-- The adjoint acts by synthesis. -/
theorem adjoint_column_apply (y : hilbertSum A F) :
    (column T hT).adjoint y = ∑' i, T i (y i) := by
  simp only [column, AdjointableMap.adjoint_mk_apply, LinearMap.mkContinuous_apply,
    LinearMap.IsAdjointPair.toLinearMapCStarModule_apply]

/-- The series defining the adjoint converges unconditionally. -/
theorem hasSum_adjoint_column (y : hilbertSum A F) :
    HasSum (fun i ↦ T i (y i)) ((column T hT).adjoint y) := by
  rw [adjoint_column_apply]
  exact (summable_apply T (bessel_one T hT) y).hasSum

/-- The adjoint of the column is a contraction. -/
theorem norm_adjoint_column_apply_le (y : hilbertSum A F) :
    ‖(column T hT).adjoint y‖ ≤ ‖y‖ := by
  rw [adjoint_column_apply]
  simpa only [Real.sqrt_one, one_mul] using norm_tsum_apply_le T (bessel_one T hT) y

@[simp]
theorem adjoint_column_single [DecidableEq ι] (i : ι) (v : F i) :
    (column T hT).adjoint (single A F i v) = T i v := by
  refine (hasSum_adjoint_column T hT _).unique ?_
  have h := _root_.hasSum_single (L := SummationFilter.unconditional ι) i
    (f := fun j ↦ T j (single A F i v j)) fun j hj ↦ by rw [single_apply_ne hj, map_zero]
  simpa only [single_apply_self] using h

/-- The adjoint of the column isometry restricts to `T i` on the `i`-th summand. -/
@[simp]
theorem adjoint_column_comp_single [DecidableEq ι] (i : ι) :
    (column T hT).adjoint.comp (single A F i) = T i :=
  AdjointableMap.ext fun v ↦ by rw [AdjointableMap.comp_apply, adjoint_column_single]

@[simp]
theorem adjoint_column_column (z : G) : (column T hT).adjoint (column T hT z) = z := by
  rw [adjoint_column_apply]
  simpa only [column_apply] using (hT z).tsum_eq

/-- The adjoint of the column isometry is a left inverse. -/
@[simp]
theorem adjoint_column_comp_column : (column T hT).adjoint.comp (column T hT) = .id A G :=
  AdjointableMap.ext fun z ↦ by
    rw [AdjointableMap.comp_apply, adjoint_column_column, AdjointableMap.id_apply]

end TauCeti.hilbertSum
