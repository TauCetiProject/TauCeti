/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
public import TauCeti.Analysis.Normed.Module.BoundedCoefficients
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Multipliers of unconditional decompositions

On a real or complex Banach space, every bounded scalar family defines a bounded multiplier
of an unconditional projection family:
the vector `x` is sent to the unconditional sum of `a i • D.component i x`. The construction is
continuous and bilinear in the coefficients and vector. Its components are the original
components multiplied by their coefficients, and composition corresponds to multiplication
of coefficient families.

The operator norm inherits every uniform estimate on finite multiplied sums, without loss
of the constant. A bound on the unweighted finite projections also supplies an estimate with
factor four over real or complex scalars.

The bilinear summation construction generalizes the rank-one coordinate multiplier from
`TauCeti.Analysis.Normed.Module.Bases.Unconditional`, with arbitrary projection ranges in place
of one-dimensional components. The finite scalar phase tests and the bounded multipliers have
the same admissible bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.1, pp. 273–275.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal lp

namespace TauCeti.ProjectionFamily

section General

variable {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] (D : ProjectionFamily ι 𝕜 E)

/-- A closed-unit-ball coefficient bound controls finite integer-unit sign transforms with
exactly the same constant. -/
theorem norm_sum_units_smul_component_le_of_coefficient_bound {C : ℝ≥0}
    (hC : ∀ (s : Finset ι) (x : E) (a : ι → 𝕜), (∀ i, ‖a i‖ ≤ 1) →
      ‖∑ i ∈ s, a i • D.component i x‖ ≤ C * ‖D.partialSum s x‖)
    (s : Finset ι) (x : E) (ε : s → ℤˣ) :
    ‖∑ i : s, ε i • D.component i x‖ ≤ C * ‖D.partialSum s x‖ := by
  classical
  let a : ι → 𝕜 := fun i ↦ if hi : i ∈ s then ((ε ⟨i, hi⟩ : ℤ) : 𝕜) else 1
  have ha (i : ι) : ‖a i‖ ≤ 1 := by
    dsimp only [a]
    split_ifs with hi
    · rcases Int.units_eq_one_or (ε ⟨i, hi⟩) with h | h <;> simp [h]
    · simp
  have heq : ∑ i : s, ε i • D.component i x = ∑ i ∈ s, a i • D.component i x := by
    rw [← s.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro i _
    simp [a, i.property, Units.smul_def, Int.cast_smul_eq_zsmul]
  rw [heq]
  exact hC s x a ha

end General

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  (D : ProjectionFamily ι 𝕜 E)

/-- A bound on all finite projections controls finite multipliers with bounded coefficients. -/
theorem norm_sum_smul_le_of_partialSum_bound {C : ℝ}
    (hC : ∀ s : Finset ι, ‖D.partialSum s‖ ≤ C) (s : Finset ι) {a : ι → 𝕜} {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ i ∈ s, ‖a i‖ ≤ M) (x : E) :
    ‖∑ i ∈ s, a i • D.component i x‖ ≤ 4 * C * M * ‖x‖ := by
  have h := norm_sum_smul_le_four_mul
    (fun t _ ↦ by simpa using (D.partialSum t).le_of_opNorm_le (hC t) x) hM ha
  exact h.trans_eq (by ring)

/-- A bound on all finite projections controls the operator norms of finite signed sums. -/
theorem norm_sum_units_smul_component_le_of_partialSum_bound {C : ℝ}
    (hC : ∀ s : Finset ι, ‖D.partialSum s‖ ≤ C) (s : Finset ι) (ε : s → ℤˣ) :
    ‖∑ i : s, ε i • D.component i‖ ≤ 4 * C := by
  classical
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC ∅)
  let a : ι → 𝕜 := fun i ↦ if hi : i ∈ s then ((ε ⟨i, hi⟩ : ℤ) : 𝕜) else 0
  have ha (i : ι) (hi : i ∈ s) : ‖a i‖ ≤ 1 := by
    rcases Int.units_eq_one_or (ε ⟨i, hi⟩) with h | h <;> simp [a, hi, h]
  have heq : ∑ i : s, ε i • D.component i = ∑ i ∈ s, a i • D.component i := by
    calc
      _ = ∑ i : s, a i • D.component i := by
        apply Finset.sum_congr rfl
        intro i _
        simp [a, i.property, Units.smul_def, Int.cast_smul_eq_zsmul]
      _ = _ := Finset.sum_coe_sort s (fun i ↦ a i • D.component i)
  rw [heq]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  simpa only [sum_apply, smul_apply, mul_one] using
    D.norm_sum_smul_le_of_partialSum_bound hC s zero_le_one ha x

/-- Density and a finite closed-unit-ball coefficient bound imply unconditionality, without
completeness. The denominator is the norm of the unweighted sum over the same finite set. -/
theorem unconditional_of_dense_of_coefficient_bound (hd : Dense D.finiteSumsOfRanges) {C : ℝ≥0}
    (hC : ∀ (s : Finset ι) (x : E) (a : ι → 𝕜), (∀ i, ‖a i‖ ≤ 1) →
      ‖∑ i ∈ s, a i • D.component i x‖ ≤ C * ‖D.partialSum s x‖) : D.Unconditional :=
  D.unconditional_of_dense_of_bound hd (D.norm_partialSum_le_of_coefficient_bound hd hC)

/-- Density and a finite real-sign bound imply unconditionality over real or complex scalars,
without completeness. -/
theorem unconditional_of_dense_of_sign_bound (hd : Dense D.finiteSumsOfRanges) {C : ℝ≥0}
    (hC : ∀ (s : Finset ι) (x : E) (ε : ι → ℝ), (∀ i, |ε i| = 1) →
      ‖∑ i ∈ s, (ε i : 𝕜) • D.component i x‖ ≤ C * ‖D.partialSum s x‖) : D.Unconditional := by
  refine D.unconditional_of_dense_of_coefficient_bound hd (C := 2 * C) fun s x a ha ↦ ?_
  have h := norm_sum_smul_le_two_mul_of_forall_abs_eq_one (hC s x) zero_le_one
    (fun i _ ↦ ha i)
  exact h.trans_eq (by simp; ring)

/-- Density and a finite scalar-phase bound imply unconditionality without completeness. -/
theorem unconditional_of_dense_of_phase_bound (hd : Dense D.finiteSumsOfRanges) {C : ℝ≥0}
    (hC : ∀ (s : Finset ι) (x : E) (ε : ι → 𝕜), (∀ i, ‖ε i‖ = 1) →
      ‖∑ i ∈ s, ε i • D.component i x‖ ≤ C * ‖D.partialSum s x‖) : D.Unconditional := by
  refine D.unconditional_of_dense_of_coefficient_bound hd (C := C) fun s x a ha ↦ ?_
  simpa only [one_mul] using norm_sum_smul_le_of_forall_norm_eq_one (hC s x)
    zero_le_one (fun i _ ↦ ha i)

/-- In a complete space, finite coefficient tests and density characterize unconditionality. The
denominator is the norm of the unweighted sum over the same finite set. -/
theorem unconditional_iff_dense_and_coefficient_bound [CompleteSpace E] :
    D.Unconditional ↔ Dense D.finiteSumsOfRanges ∧ ∃ C : ℝ≥0,
      ∀ (s : Finset ι) (x : E) (a : ι → 𝕜), (∀ i, ‖a i‖ ≤ 1) →
        ‖∑ i ∈ s, a i • D.component i x‖ ≤ C * ‖D.partialSum s x‖ := by
  classical
  constructor
  · intro hD
    obtain ⟨C, hC⟩ := hD.exists_norm_partialSum_le
    have hC0 : 0 ≤ C := by simpa using hC ∅
    let K : ℝ≥0 := (4 * C).toNNReal
    refine ⟨hD.dense, K, fun s x a ha ↦ ?_⟩
    have heq : (∑ i ∈ s, a i • D.component i (D.partialSum s x)) =
        ∑ i ∈ s, a i • D.component i x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [D.component_partialSum]
      simp [hi]
    simpa [heq, K, max_eq_left (mul_nonneg (by positivity : 0 ≤ (4 : ℝ)) hC0)] using
      D.norm_sum_smul_le_of_partialSum_bound hC s zero_le_one (fun i _ ↦ ha i)
        (D.partialSum s x)
  · rintro ⟨hd, C, hC⟩
    exact D.unconditional_of_dense_of_coefficient_bound hd hC

/-- In a complete space, real sign tests on finite sums together with density characterize
unconditional decompositions over both real and complex scalars. -/
theorem unconditional_iff_dense_and_sign_bound [CompleteSpace E] :
    D.Unconditional ↔ Dense D.finiteSumsOfRanges ∧ ∃ C : ℝ≥0,
      ∀ (s : Finset ι) (x : E) (ε : ι → ℝ), (∀ i, |ε i| = 1) →
        ‖∑ i ∈ s, (ε i : 𝕜) • D.component i x‖ ≤ C * ‖D.partialSum s x‖ := by
  constructor
  · intro hD
    obtain ⟨hd, C, hC⟩ := D.unconditional_iff_dense_and_coefficient_bound.1 hD
    exact ⟨hd, C, fun s x ε hε ↦ hC s x _ fun i ↦ by simp [hε i]⟩
  · rintro ⟨hd, C, hC⟩
    exact D.unconditional_of_dense_of_sign_bound hd hC

/-- In a complete space, a uniform finite scalar-phase bound together with density of finite
sums of component ranges characterizes unconditionality. For same-constant transfer,
see `norm_sum_smul_le_of_forall_norm_eq_one` and
`Unconditional.norm_multiplier_le_of_phase_bound`. -/
theorem unconditional_iff_dense_and_phase_bound [CompleteSpace E] :
    D.Unconditional ↔ Dense D.finiteSumsOfRanges ∧ ∃ C : ℝ≥0,
      ∀ (s : Finset ι) (x : E) (ε : ι → 𝕜), (∀ i, ‖ε i‖ = 1) →
        ‖∑ i ∈ s, ε i • D.component i x‖ ≤ C * ‖D.partialSum s x‖ := by
  constructor
  · intro hD
    obtain ⟨hd, C, hC⟩ := D.unconditional_iff_dense_and_coefficient_bound.1 hD
    exact ⟨hd, C, fun s x ε hε ↦ hC s x ε fun i ↦ (hε i).le⟩
  · rintro ⟨hd, C, hC⟩
    exact D.unconditional_of_dense_of_phase_bound hd hC

namespace Unconditional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {D : ProjectionFamily ι 𝕜 E} (hD : D.Unconditional)

include hD

/-- In a complete space, bounded coefficients preserve unconditional convergence of a
projection decomposition. -/
theorem summable_smul (a : ℓ^∞(ι, 𝕜)) (x : E) :
    Summable fun i ↦ a i • D.component i x :=
  (hD.hasSum x).summable.smul_of_norm_bounded fun i ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero a i

/-- Every uniform bound on the finite multiplied sums also bounds their unconditional sum. -/
theorem norm_tsum_smul_le (a : ℓ^∞(ι, 𝕜)) {M : ℝ}
    (hM : ∀ (s : Finset ι) (x : E), ‖∑ i ∈ s, a i • D.component i x‖ ≤ M * ‖x‖) (x : E) :
    ‖∑' i, a i • D.component i x‖ ≤ M * ‖x‖ :=
  le_of_tendsto' (hD.summable_smul a x).hasSum.norm fun s ↦ hM s x

/-- The multiplier of an unconditional projection family on a real or complex Banach space,
continuous and bilinear in its bounded scalar coefficients and its vector argument. -/
def multiplier : ℓ^∞(ι, 𝕜) →L[𝕜] E →L[𝕜] E :=
  let C := hD.exists_norm_partialSum_le.choose
  have hC := hD.exists_norm_partialSum_le.choose_spec
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun a x ↦ ∑' i, a i • D.component i x)
      (fun a b x ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hD.summable_smul a x).tsum_add (hD.summable_smul b x))
      (fun c a x ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        exact (hD.summable_smul a x).tsum_const_smul c)
      (fun a x y ↦ by
        simp only [map_add, smul_add]
        exact (hD.summable_smul a x).tsum_add (hD.summable_smul a y))
      (fun c a x ↦ by
        simp only [map_smul, smul_comm (a _) c]
        exact (hD.summable_smul a x).tsum_const_smul c))
    (4 * C) (fun a x ↦ (norm_tsum_smul_le_of_forall_norm_sum_le
      (fun s ↦ by simpa using (D.partialSum s).le_of_opNorm_le (hC s) x)
      (norm_nonneg a) (lp.norm_apply_le_norm ENNReal.top_ne_zero a)).trans_eq (by ring))

/-- The multiplier acts by the unconditional sum of its multiplied components. -/
theorem multiplier_apply (a : ℓ^∞(ι, 𝕜)) (x : E) :
    hD.multiplier a x = ∑' i, a i • D.component i x := (rfl)

/-- The finite multiplied sums converge to the multiplier. -/
theorem hasSum_multiplier (a : ℓ^∞(ι, 𝕜)) (x : E) :
    HasSum (fun i ↦ a i • D.component i x) (hD.multiplier a x) :=
  (hD.summable_smul a x).hasSum

/-- The multiplier inherits a uniform estimate on its finite partial sums with the same constant. -/
theorem norm_multiplier_le_of_forall_sum_le (a : ℓ^∞(ι, 𝕜)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (s : Finset ι) (x : E), ‖∑ i ∈ s, a i • D.component i x‖ ≤ M * ‖x‖) :
    ‖hD.multiplier a‖ ≤ M :=
  (hD.multiplier a).opNorm_le_bound hM0 fun x ↦ hD.norm_tsum_smul_le a hM x

/-- A bound on the finite projections gives an operator norm estimate for every multiplier. -/
theorem norm_multiplier_le_of_partialSum_bound {C : ℝ}
    (hC : ∀ s : Finset ι, ‖D.partialSum s‖ ≤ C) (a : ℓ^∞(ι, 𝕜)) :
    ‖hD.multiplier a‖ ≤ 4 * C * ‖a‖ := by
  have hC0 : 0 ≤ C := by simpa using hC ∅
  exact hD.norm_multiplier_le_of_forall_sum_le a (by positivity) fun s x ↦
    D.norm_sum_smul_le_of_partialSum_bound hC s (norm_nonneg a)
      (fun i _ ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero a i) x

/-- Every finite scalar phase bound relative to the unweighted sum bounds all bounded
multipliers with exactly the same constant. This includes suppression of components. -/
theorem norm_multiplier_le_of_phase_bound {C : ℝ≥0}
    (hC : ∀ (s : Finset ι) (x : E) (ε : ι → 𝕜), (∀ i, ‖ε i‖ = 1) →
      ‖∑ i ∈ s, ε i • D.component i x‖ ≤ C * ‖D.partialSum s x‖) (a : ℓ^∞(ι, 𝕜)) :
    ‖hD.multiplier a‖ ≤ C * ‖a‖ := by
  refine (hD.multiplier a).opNorm_le_bound (by positivity) fun x ↦ ?_
  refine le_of_tendsto_of_tendsto' (hD.hasSum_multiplier a x).norm
    ((hD.hasSum x).norm.const_mul (C * ‖a‖)) fun s ↦ ?_
  have h := norm_sum_smul_le_of_forall_norm_eq_one (hC s x) (norm_nonneg a)
    (fun i _ ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero a i)
  exact h.trans_eq (by simp only [partialSum_apply]; ring)

/-- A component of the multiplier is the original component times its coefficient. -/
@[simp]
theorem component_multiplier (a : ℓ^∞(ι, 𝕜)) (i : ι) (x : E) :
    D.component i (hD.multiplier a x) = a i • D.component i x := by
  classical
  rw [hD.multiplier_apply, (D.component i).map_tsum (hD.summable_smul a x),
    tsum_eq_single i fun j hj ↦ by simp [D.component_component, hj.symm]]
  simp

/-- On the range of an individual projection the multiplier is scalar multiplication. -/
@[simp]
theorem multiplier_component (a : ℓ^∞(ι, 𝕜)) (i : ι) (x : E) :
    hD.multiplier a (D.component i x) = a i • D.component i x := by
  classical
  rw [hD.multiplier_apply, tsum_eq_single i fun j hj ↦ by simp [D.component_component, hj]]
  simp

/-- The multiplier is uniquely determined by its action on the component ranges. -/
theorem multiplier_eq_iff {a : ℓ^∞(ι, 𝕜)} {T : E →L[𝕜] E} :
    hD.multiplier a = T ↔ ∀ i x, T (D.component i x) = a i • D.component i x := by
  exact ⟨fun h i x ↦ h ▸ hD.multiplier_component a i x,
    fun h ↦ D.ext_of_dense hD.dense fun i x ↦ (hD.multiplier_component a i x).trans (h i x).symm⟩

/-- Coefficients equal to the indicator of a finite set give its finite projection. -/
theorem multiplier_eq_partialSum [DecidableEq ι] (a : ℓ^∞(ι, 𝕜)) (s : Finset ι)
    (ha : ∀ i, a i = if i ∈ s then 1 else 0) : hD.multiplier a = D.partialSum s := by
  refine hD.multiplier_eq_iff.2 fun i x ↦ ?_
  rw [D.partialSum_component, ha]
  split_ifs <;> simp

/-- On a real or complex Banach space, the bilinear multiplier norm has exactly the same
admissible bounds as the finite scalar-phase test relative to the unweighted sum. -/
theorem norm_multiplier_le_iff_phase_bound {C : ℝ≥0} :
    ‖hD.multiplier‖ ≤ C ↔
      ∀ (s : Finset ι) (x : E) (ε : ι → 𝕜), (∀ i, ‖ε i‖ = 1) →
        ‖∑ i ∈ s, ε i • D.component i x‖ ≤ C * ‖D.partialSum s x‖ := by
  constructor
  · intro hn s x ε hε
    let a : ℓ^∞(ι, 𝕜) := ⟨ε, memℓp_infty ⟨1, by
      rintro _ ⟨i, rfl⟩
      exact (hε i).le⟩⟩
    have ha : ‖a‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun i ↦ (hε i).le
    have hnorm : ‖hD.multiplier a‖ ≤ C := calc
      ‖hD.multiplier a‖ ≤ ‖hD.multiplier‖ * ‖a‖ := hD.multiplier.le_opNorm a
      _ ≤ C * 1 := by gcongr
      _ = C := mul_one _
    have h := (hD.multiplier a).le_of_opNorm_le hnorm (D.partialSum s x)
    simpa only [partialSum_apply, map_sum, hD.multiplier_component] using h
  · intro hC
    exact hD.multiplier.opNorm_le_bound C.coe_nonneg (hD.norm_multiplier_le_of_phase_bound hC)

/-- Constant coefficient one gives the identity operator. -/
@[simp]
theorem multiplier_one : hD.multiplier 1 = ContinuousLinearMap.id 𝕜 E :=
  hD.multiplier_eq_iff.2 fun i x ↦ by simp [lp.infty_coeFn_one]

/-- Multipliers compose by multiplying their bounded coefficient families. -/
theorem multiplier_mul (a b : ℓ^∞(ι, 𝕜)) :
    hD.multiplier (a * b) = (hD.multiplier a).comp (hD.multiplier b) :=
  hD.multiplier_eq_iff.2 fun i x ↦ by
    simp only [ContinuousLinearMap.comp_apply, hD.multiplier_component, map_smul,
      lp.infty_coeFn_mul, Pi.mul_apply, mul_smul]
    exact smul_comm _ _ _

end Unconditional

end TauCeti.ProjectionFamily
