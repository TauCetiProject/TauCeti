/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Polar.Vector
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Distribution.TestFunction.Integral.Basic

/-!
# Examples of the Riesz representation for vector fields

The Riesz representation theorem for vector fields
(`Distribution.massMeasure_eq_of_apply_eq_integral_inner`, `Distribution.ae_eq_polarVector`)
computes the mass measure `‖L‖` and the polar field `η` of a functional `L` on compactly supported
vector fields from any representation `L(X) = ∫ ⟪η, X⟫ dμ` with `|η| = 1` almost everywhere.
Three families of examples:

* `L(X) = ⟪X(a), v⟫` (`evalInner`): `‖L‖ = |v| δ_a` (`massMeasure_evalInner`) and, for `v ≠ 0`,
  `η(a) = v / |v|` (`polarVector_evalInner`). On `ℝ^N` with `v = 2eᵢ` this is `‖L‖ = 2δ₀` and
  `η(0) = eᵢ` (`massMeasure_evalInner_single_two`, `polarVector_evalInner_single_two`);
  for `v = 0`, `L = 0` and `‖L‖ = 0` (`massMeasure_evalInner_zero`), so no value of `η` is
  determined.
* `L(X) = ∫ ⟪u, X⟫ dμ` (`integralInner`): `‖L‖ = |u| μ` (`massMeasure_integralInner`) and
  `η = u / |u|` almost everywhere (`ae_polarVector_integralInner_eq`). On `ℝ²` with
  `u = (1, 1)`, `L(X) = ∫ (X¹ + X²) dμ` has `‖L‖ = √2 μ` (for example `√2` times Lebesgue measure)
  and `η = (e₁ + e₂) / √2` (`massMeasure_integralInner_oneOne`,
  `ae_polarVector_integralInner_oneOne_eq`), not the `2 μ` that a coordinatewise total variation
  would give.
* Cancellation: `L(X) = ∫ ⟪u, X⟫ dμ - ∫ ⟪u, X⟫ dμ` is zero, so `‖L‖ = 0`
  (`massMeasure_integralInner_sub_self`), while the mass measures of its two terms add up to
  `2 |u| μ` (`massMeasure_integralInner_add_massMeasure_integralInner_neg`). On `ℝ²`, for
  `L(X) = ∫₀¹ X¹(t, 0) dt - ∫₀¹ X¹(t, 0) dt` (`integralInner_segmentMeasure_apply`) this is
  `‖L‖ = 0` (`massMeasure_integralInner_segmentMeasure_sub_self`) against twice the arclength
  measure of `[0, 1] × {0}`
  (`massMeasure_integralInner_segmentMeasure_add_massMeasure_integralInner_neg`).
-/

@[expose] public section

noncomputable section

namespace TauCeti.Examples.PolarVector

open MeasureTheory TopologicalSpace Distribution
open scoped ENNReal NNReal Distributions RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {Ω : Opens E} {n : ℕ∞}

/-! ### Point evaluation -/

/-- The functional `L(X) = ⟪X(a), v⟫` on the `F`-valued test functions of class `C^n` on `Ω`. -/
def evalInner (n : ℕ∞) (a : Ω) (v : F) : 𝓓^{n}(Ω, F) →ₗ[ℝ] ℝ where
  toFun φ := ⟪φ a, v⟫
  map_add' φ ψ := by simp [inner_add_left]
  map_smul' c φ := by simp [real_inner_smul_left]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
theorem evalInner_apply (a : Ω) (v : F) (φ : 𝓓^{n}(Ω, F)) : evalInner n a v φ = ⟪φ a, v⟫ :=
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The evaluation `⟪X(a), v⟫` is `∫ ⟪v / |v|, X⟫ d(|v| δ_a)`. -/
private theorem evalInner_eq_integral_inner_normalize (a : Ω) (v : F) (φ : 𝓓^{n}(Ω, F)) :
    evalInner n a v φ = ∫ x, ⟪‖v‖⁻¹ • v, φ x⟫ ∂(‖v‖₊ • Measure.dirac a) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [evalInner_apply]
  · simp [integral_smul_nnreal_measure, evalInner_apply, real_inner_smul_left, NNReal.smul_def,
      hv, real_inner_comm]

omit [FiniteDimensional ℝ F] in
/-- The unit vector `v / |v|` has norm `1` almost everywhere for the measure `|v| μ`, which is zero
when `v = 0`. -/
private theorem ae_norm_inv_norm_smul_eq_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : F) : ∀ᵐ _ ∂(‖v‖₊ • μ), ‖‖v‖⁻¹ • v‖ = 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact Filter.Eventually.of_forall fun _ => norm_smul_inv_norm hv

/-- The functional `L(X) = ⟪X(a), v⟫` has mass measure `|v| δ_a`. -/
theorem massMeasure_evalInner (a : Ω) (v : F) :
    massMeasure (evalInner n a v) = ‖v‖₊ • Measure.dirac a :=
  massMeasure_eq_of_apply_eq_integral_inner (η := fun _ => ‖v‖⁻¹ • v)
    aestronglyMeasurable_const (ae_norm_inv_norm_smul_eq_one _ v)
    (evalInner_eq_integral_inner_normalize a v)

/-- For `v ≠ 0`, the polar vector field of `L(X) = ⟪X(a), v⟫` at `a` is `v / |v|`. -/
theorem polarVector_evalInner (a : Ω) {v : F} (hv : v ≠ 0) :
    polarVector (evalInner n a v) a = ‖v‖⁻¹ • v := by
  have h : ∀ᵐ x ∂massMeasure (evalInner n a v),
      (fun _ => ‖v‖⁻¹ • v) x = polarVector (evalInner n a v) x :=
    ae_eq_polarVector (by rw [massMeasure_evalInner]; exact locallyIntegrable_const _) fun φ => by
      rw [massMeasure_evalInner]; exact evalInner_eq_integral_inner_normalize a v φ
  rw [massMeasure_evalInner, Measure.ae_smul_measure_iff (by simpa using hv), ae_dirac_eq] at h
  exact (Filter.eventually_pure.1 h).symm

/-- For `v = 0` the functional is zero and so is its mass measure. -/
theorem massMeasure_evalInner_zero (a : Ω) :
    massMeasure (evalInner n a (0 : F)) = 0 := by
  simp [massMeasure_evalInner]

/-- On `ℝ^N` with `v = 2eᵢ`, `‖L‖ = 2δ₀`. -/
theorem massMeasure_evalInner_single_two {N : ℕ} (i : Fin N) :
    massMeasure (evalInner n (⟨0, trivial⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin N))))
      (EuclideanSpace.single i (2 : ℝ))) = (2 : ℝ≥0) • Measure.dirac ⟨0, trivial⟩ := by
  rw [massMeasure_evalInner]
  congr 1
  ext
  simp

/-- On `ℝ^N` with `v = 2eᵢ`, `η(0) = eᵢ`. -/
theorem polarVector_evalInner_single_two {N : ℕ} (i : Fin N) :
    polarVector (evalInner n (⟨0, trivial⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin N))))
      (EuclideanSpace.single i (2 : ℝ))) ⟨0, trivial⟩ = EuclideanSpace.single i 1 := by
  rw [polarVector_evalInner _ (by simp)]
  ext j
  by_cases hj : j = i <;> simp [hj]

/-! ### Integration against a constant vector -/

variable [OpensMeasurableSpace E]

/-- The functional `L(X) = ∫ ⟪u, X⟫ dμ` on the `F`-valued test functions of class `C^n` on `Ω`. -/
def integralInner (n : ℕ∞) (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] (u : F) :
    𝓓^{n}(Ω, F) →ₗ[ℝ] ℝ where
  toFun φ := ∫ x, ⟪u, φ x⟫ ∂μ
  map_add' φ ψ := by
    have := Ω.isOpen.locallyCompactSpace
    have hint (χ : 𝓓^{n}(Ω, F)) : Integrable (fun x : Ω => ⟪u, χ x⟫) μ :=
      (χ.integrable_inner_subtype (locallyIntegrable_const u)).congr
        (Filter.Eventually.of_forall fun _ => real_inner_comm _ _)
    simp only [FunLike.coe_add, Pi.add_apply, inner_add_right]
    exact integral_add (hint φ) (hint ψ)
  map_smul' c φ := by
    simp [inner_smul_right, integral_const_mul]

omit [BorelSpace E] [FiniteDimensional ℝ F] in
theorem integralInner_apply (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] (u : F)
    (φ : 𝓓^{n}(Ω, F)) :
    integralInner n μ u φ = ∫ x, ⟪u, φ x⟫ ∂μ :=
  rfl

omit [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The pairing `∫ ⟪u, X⟫ dμ` is `∫ ⟪u / |u|, X⟫ d(|u| μ)`. -/
private theorem integralInner_eq_integral_inner_normalize (μ : Measure Ω)
    [IsFiniteMeasureOnCompacts μ] (u : F) (φ : 𝓓^{n}(Ω, F)) :
    integralInner n μ u φ = ∫ x, ⟪‖u‖⁻¹ • u, φ x⟫ ∂(‖u‖₊ • μ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [integralInner_apply]
  · simp [integral_smul_nnreal_measure, integralInner_apply, real_inner_smul_left,
      integral_const_mul, NNReal.smul_def, hu]

/-- The functional `L(X) = ∫ ⟪u, X⟫ dμ`, for a measure `μ` finite on compact sets, has mass
measure `|u| μ`. -/
theorem massMeasure_integralInner (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] (u : F) :
    massMeasure (integralInner n μ u) = ‖u‖₊ • μ :=
  massMeasure_eq_of_apply_eq_integral_inner (η := fun _ => ‖u‖⁻¹ • u)
    aestronglyMeasurable_const (ae_norm_inv_norm_smul_eq_one μ u)
    (integralInner_eq_integral_inner_normalize μ u)

/-- The polar vector field of `L(X) = ∫ ⟪u, X⟫ dμ` is `u / |u|` at `‖L‖`-almost every point. -/
theorem ae_polarVector_integralInner_eq (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] (u : F) :
    ∀ᵐ x ∂massMeasure (integralInner n μ u),
      polarVector (integralInner n μ u) x = ‖u‖⁻¹ • u := by
  have := Ω.isOpen.locallyCompactSpace
  refine (ae_eq_polarVector (by rw [massMeasure_integralInner]; exact locallyIntegrable_const _)
    fun φ => ?_).mono fun _ hx => hx.symm
  rw [integralInner_eq_integral_inner_normalize, massMeasure_integralInner]

/-- The vector `(1, 1)` of `ℝ²`. -/
def oneOne : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]

/-- The vector `(1, 1)` of `ℝ²` has norm `√2`. -/
theorem norm_oneOne : ‖oneOne‖ = √2 := by
  rw [oneOne, EuclideanSpace.norm_eq]
  norm_num [Fin.sum_univ_two]

/-- The pairing with `(1, 1)` is the sum of the coordinates. -/
theorem inner_oneOne (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪oneOne, y⟫ = y 0 + y 1 := by
  simp [oneOne, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

/-- On `ℝ²`, `L(X) = ∫ (X¹ + X²) dμ`, for a measure `μ` finite on compact sets, has mass measure
`√2 μ`; for Lebesgue measure this is `√2` times Lebesgue measure, not `2` times it. -/
theorem massMeasure_integralInner_oneOne {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] :
    massMeasure (integralInner n μ oneOne) = NNReal.sqrt 2 • μ := by
  rw [massMeasure_integralInner]
  congr 1
  ext
  simp [norm_oneOne]

/-- On `ℝ²`, the polar vector field of `L(X) = ∫ (X¹ + X²) dμ`, for a measure `μ` finite on
compact sets, is `(e₁ + e₂) / √2` almost everywhere. -/
theorem ae_polarVector_integralInner_oneOne_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] :
    ∀ᵐ x ∂massMeasure (integralInner n μ oneOne),
      polarVector (integralInner n μ oneOne) x = (√2)⁻¹ • oneOne := by
  simpa [norm_oneOne] using ae_polarVector_integralInner_eq (n := n) μ oneOne

/-! ### Cancellation -/

/-- The functional `L(X) = ∫ ⟪u, X⟫ dμ - ∫ ⟪u, X⟫ dμ` is zero, and so is its mass measure, although
the mass measures of its two terms add up to `2 |u| μ`: the mass measure of a difference is not the
sum of the mass measures of its terms. -/
theorem massMeasure_integralInner_sub_self (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] (u : F) :
    massMeasure (integralInner n μ u - integralInner n μ u) = 0 := by
  have h0 : integralInner n μ u - integralInner n μ u = integralInner n μ (0 : F) := by
    ext φ
    simp [integralInner_apply]
  rw [h0, massMeasure_integralInner, nnNorm_zero, zero_smul]

/-- The two terms of `∫ ⟪u, X⟫ dμ - ∫ ⟪u, X⟫ dμ`, the functionals `∫ ⟪u, X⟫ dμ` and
`-∫ ⟪u, X⟫ dμ = ∫ ⟪-u, X⟫ dμ`, have mass measures adding up to `2 |u| μ`. -/
theorem massMeasure_integralInner_add_massMeasure_integralInner_neg (μ : Measure Ω)
    [IsFiniteMeasureOnCompacts μ] (u : F) :
    massMeasure (integralInner n μ u) + massMeasure (integralInner n μ (-u)) =
      (2 * ‖u‖₊) • μ := by
  rw [massMeasure_integralInner, massMeasure_integralInner, nnNorm_neg, ← add_smul, two_mul]

/-- The embedding `t ↦ (t, 0)` of `ℝ` into `ℝ²`, as a map into `⊤ : Opens ℝ²`. -/
def segmentEmbedding (t : ℝ) : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) :=
  ⟨!₂[t, 0], trivial⟩

/-- The embedding `t ↦ (t, 0)` is continuous. -/
theorem continuous_segmentEmbedding : Continuous segmentEmbedding :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (by fun_prop)) _

/-- The arclength measure of the segment `[0, 1] × {0}` of `ℝ²`: the push-forward of Lebesgue
measure on `[0, 1]` along `t ↦ (t, 0)`. -/
def segmentMeasure : Measure (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map segmentEmbedding

instance instIsFiniteMeasureSegmentMeasure : IsFiniteMeasure segmentMeasure := by
  unfold segmentMeasure
  infer_instance

/-- The segment measure has total mass `1`. -/
theorem segmentMeasure_univ : segmentMeasure Set.univ = 1 := by
  rw [segmentMeasure, Measure.map_apply continuous_segmentEmbedding.measurable
    MeasurableSet.univ]
  simp

/-- `L(X) = ∫ ⟪e₁, X⟫ d(segment measure)` is `∫₀¹ X¹(t, 0) dt`. -/
theorem integralInner_segmentMeasure_apply (φ : 𝓓^{n}((⊤ : Opens (EuclideanSpace ℝ (Fin 2))),
      EuclideanSpace ℝ (Fin 2))) :
    integralInner n segmentMeasure (EuclideanSpace.single 0 1) φ =
      ∫ t in Set.Icc (0 : ℝ) 1, φ (segmentEmbedding t) 0 := by
  rw [integralInner_apply, segmentMeasure, integral_map
    continuous_segmentEmbedding.measurable.aemeasurable
    (continuous_const.inner (φ.continuous.comp continuous_subtypeVal)).aestronglyMeasurable]
  simp [EuclideanSpace.inner_single_left, segmentEmbedding]

/-- **The cancelling pair on `[0, 1] × {0}`.** On `ℝ²`, the functional
`L(X) = ∫₀¹ X¹(t, 0) dt - ∫₀¹ X¹(t, 0) dt` is zero, so `‖L‖ = 0`. -/
theorem massMeasure_integralInner_segmentMeasure_sub_self :
    massMeasure (integralInner n segmentMeasure (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
      integralInner n segmentMeasure (EuclideanSpace.single 0 1)) = 0 :=
  massMeasure_integralInner_sub_self _ _

/-- Adding the mass measures of the two terms of the cancelling pair on `[0, 1] × {0}` would give
twice the arclength measure of the segment instead, a nonzero measure. -/
theorem massMeasure_integralInner_segmentMeasure_add_massMeasure_integralInner_neg :
    massMeasure (integralInner n segmentMeasure (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +
      massMeasure (integralInner n segmentMeasure (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      (2 : ℝ≥0) • segmentMeasure := by
  rw [massMeasure_integralInner_add_massMeasure_integralInner_neg]
  simp

end TauCeti.Examples.PolarVector
