/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Differential entropy

`TauCeti.differentialEntropy` is the negative of `TauCeti.boltzmannEntropy` relative to `volume`,
which is Lebesgue measure on finite-dimensional real Euclidean spaces. The codomain `EReal`
retains both infinite values; a measure without a density has entropy `⊥`
(`TauCeti.differentialEntropy_of_not_absolutelyContinuous`).
`TauCeti.differentialEntropy_map_of_measurePreserving` gives
invariance under volume-preserving measurable equivalences via internal energy.
`TauCeti.differentialEntropy_map_add_right` specializes this to right translation.

Two kinds of laws have explicit entropies. The uniform law `volume[|s]` on a set `s` has entropy
`log (volume s)` (`TauCeti.differentialEntropy_cond`); so the uniform law on `[0, 2]` has entropy
`log 2`, and the uniform law on a set of volume less than `1` has negative entropy. When `volume`
vanishes on points, a nonzero measure concentrated on a countable set, such as a point mass or a
finite mixture of point masses, has entropy `⊥` (`TauCeti.differentialEntropy_eq_bot_of_countable`,
`TauCeti.differentialEntropy_dirac`).

On a finite-dimensional real normed space `E` whose `volume` is an additive Haar measure, an
invertible affine map `x ↦ c + A x` shifts the differential entropy of a finite measure `μ` by
`μ(E) log |det A|`, again including the infinite values
(`TauCeti.differentialEntropy_map_affine`); for a probability measure the shift is
`log |det A|`. Scaling by `a ≠ 0` shifts it by `μ(E) d log |a|` with `d` the dimension
(`TauCeti.differentialEntropy_map_smul`). The proof transports the entropy to the pushed-forward
reference `|det A|⁻¹ • volume` and rescales it with `TauCeti.boltzmannEntropy_smul_left`.

More generally, a differentiable measurable equivalence `e` of `E` whose Jacobian determinant
`J = det De` is nonzero almost everywhere shifts the differential entropy of a σ-finite measure
`μ` by `∫ log |J| dμ`, provided this integral converges
(`TauCeti.differentialEntropy_map_of_differentiable`). The change of variables formula says that
`e` pushes `|J| volume` forward to `volume`, so the entropy of `e₊μ` against `volume` is the entropy
of `μ` against the reference `|J| volume`, which is
`TauCeti.boltzmannEntropy_withDensity_ofReal_left`.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2024, Definition 2.6 and Theorem 2.7 (b).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace TauCeti

/-- The differential entropy of `μ` relative to the canonical measure `volume`, with values
in `EReal`. For probability densities `p` on Euclidean space with `p log p` integrable this
agrees with Polyanskiy–Wu, Definition 2.6. -/
noncomputable def differentialEntropy {X : Type*} [MeasureSpace X] (μ : Measure X) : EReal :=
  -boltzmannEntropy volume μ

/-- Differential entropy is the negative of Boltzmann entropy relative to `volume`. -/
theorem differentialEntropy_eq_neg_boltzmannEntropy {X : Type*} [MeasureSpace X]
    {μ : Measure X} : differentialEntropy μ = -boltzmannEntropy volume μ := (rfl)

/-- A measure that is not absolutely continuous with respect to `volume`, for instance a point
mass on Euclidean space of positive dimension, has differential entropy `⊥`. -/
theorem differentialEntropy_of_not_absolutelyContinuous {X : Type*} [MeasureSpace X]
    {μ : Measure X} [μ.HaveLebesgueDecomposition volume] (h : ¬ μ ≪ volume) :
    differentialEntropy μ = ⊥ := by
  rw [differentialEntropy_eq_neg_boltzmannEntropy,
    boltzmannEntropy_of_not_absolutelyContinuous h, EReal.neg_top]

/-- A measurable equivalence preserving σ-finite `volume` preserves differential entropy,
including infinite values. -/
theorem differentialEntropy_map_of_measurePreserving {X : Type*} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] (e : X ≃ᵐ X)
    (he : MeasurePreserving e volume volume) (μ : Measure X) :
    differentialEntropy (μ.map e) = differentialEntropy μ := by
  have h : internalEnergy (fun r ↦ r * Real.log r) (volume.map e) (μ.map e) =
      internalEnergy (fun r ↦ r * Real.log r) volume μ := e.internalEnergy_map
  rw [he.map_eq] at h
  simp only [differentialEntropy_eq_neg_boltzmannEntropy, boltzmannEntropy_def, h]

/-- Right translation preserves differential entropy for a σ-finite right-invariant `volume`,
in particular Lebesgue measure on finite-dimensional Euclidean space, without any finiteness
assumption on the entropy (Polyanskiy–Wu, Theorem 2.7 (b)). -/
theorem differentialEntropy_map_add_right {G : Type*} [AddGroup G] [MeasureSpace G]
    [MeasurableAdd G] [SigmaFinite (volume : Measure G)]
    [Measure.IsAddRightInvariant (volume : Measure G)]
    (a : G) (μ : Measure G) :
    differentialEntropy (μ.map (· + a)) = differentialEntropy μ :=
  differentialEntropy_map_of_measurePreserving (MeasurableEquiv.addRight a)
    (measurePreserving_add_right volume a) μ

/-! ### Uniform laws and laws without a density -/

/-- **The differential entropy of a uniform law.** The uniform law `volume[|s]` on a set `s` has
differential entropy `log (volume s)`: its density is the constant `(volume s)⁻¹` on `s`. No
hypothesis on `s` is needed: when `volume s` is `0` or `∞` the uniform law is the zero measure,
with entropy `0 = log 0`, the junk value of `Real.log`. -/
theorem differentialEntropy_cond {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    (s : Set X) : differentialEntropy (volume[|s]) = Real.log (volume.real s) := by
  have hs : volume.real s = volume.real (toMeasurable volume s) := by
    simp [measureReal_def, measure_toMeasurable]
  rw [← ProbabilityTheory.cond_toMeasurable_eq, hs]
  set t := toMeasurable volume s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  rcases eq_or_ne (volume t) 0 with h0 | h0
  · simp [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0, measureReal_def, h0,
      differentialEntropy_eq_neg_boltzmannEntropy]
  rcases eq_or_ne (volume t) ∞ with htop | htop
  · simp [ProbabilityTheory.cond, htop, measureReal_def,
      differentialEntropy_eq_neg_boltzmannEntropy]
  -- The uniform law has the density `c = (volume t)⁻¹` on `t` and `0` off `t`.
  set c : ℝ≥0 := (volume t)⁻¹.toNNReal
  have hc : (c : ℝ) = (volume.real t)⁻¹ := by
    simp [c, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]
  have hμ : volume[|t] =
      volume.withDensity fun x ↦ ((t.indicator (fun _ ↦ c) x : ℝ≥0) : ℝ≥0∞) := by
    simp_rw [ENNReal.coe_indicator, withDensity_indicator ht, withDensity_const,
      ProbabilityTheory.cond, c, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 h0)]
  have hf : (fun x ↦ ((t.indicator (fun _ ↦ c) x : ℝ≥0) : ℝ) *
      Real.log (t.indicator (fun _ ↦ c) x : ℝ≥0)) =
      t.indicator fun _ ↦ (c : ℝ) * Real.log c := by
    ext x
    by_cases hx : x ∈ t <;> simp [hx]
  have hpos : 0 < volume.real t := ENNReal.toReal_pos h0 htop
  have hi : Integrable (t.indicator fun _ ↦ (c : ℝ) * Real.log c) volume :=
    (integrableOn_const htop).integrable_indicator ht
  rw [hμ, differentialEntropy_eq_neg_boltzmannEntropy,
    boltzmannEntropy_withDensity (by fun_prop), hf, potentialEnergy_of_integrable hi,
    integral_indicator_const _ ht, smul_eq_mul, hc, Real.log_inv, ← mul_assoc,
    mul_inv_cancel₀ hpos.ne', one_mul, ← EReal.coe_neg, neg_neg]

/-- A nonzero measure concentrated on a countable set, such as a finite mixture of point masses,
has differential entropy `⊥` when `volume` vanishes on points, for instance on Euclidean space
of positive dimension: it has no density. -/
theorem differentialEntropy_eq_bot_of_countable {X : Type*} [MeasureSpace X]
    [NullSingletonClass (volume : Measure X)] {μ : Measure X} [μ.HaveLebesgueDecomposition volume]
    {s : Set X} (hs : s.Countable) (hμs : μ sᶜ = 0) (hμ : μ ≠ 0) :
    differentialEntropy μ = ⊥ := by
  refine differentialEntropy_of_not_absolutelyContinuous fun hac ↦ hμ ?_
  rw [← Measure.measure_univ_eq_zero, ← union_compl_self s]
  exact measure_union_null (hac (hs.measure_zero volume)) hμs

/-- A point mass has differential entropy `⊥` when `volume` vanishes on points, for instance on
Euclidean space of positive dimension. -/
@[simp]
theorem differentialEntropy_dirac {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    [NullSingletonClass (volume : Measure X)] (a : X) :
    differentialEntropy (Measure.dirac a) = ⊥ :=
  differentialEntropy_of_not_absolutelyContinuous fun h ↦ by simpa using h (measure_singleton a)

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Affine change of variables for the differential entropy.** The image of a finite measure
`μ` under an invertible affine map `x ↦ c + A x` has differential entropy
`h(μ) + μ(E) log |det A|`, including the infinite values `±∞`. For a probability measure the
shift is `log |det A|` (Polyanskiy–Wu, Theorem 2.7 (b)). -/
theorem differentialEntropy_map_affine (μ : Measure E) [IsFiniteMeasure μ] (A : E ≃L[ℝ] E)
    (c : E) :
    differentialEntropy (μ.map fun x ↦ c + A x) = differentialEntropy μ +
      ((μ.real univ * Real.log |LinearMap.det (A : E →ₗ[ℝ] E)| : ℝ) : EReal) := by
  let e : E ≃ᵐ E := A.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft c)
  have he : (e : E → E) = fun x ↦ c + A x := by
    funext x
    simp [e]
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := ((A : E ≃ₗ[ℝ] E).isUnit_det').ne_zero
  -- The entropy against `volume` equals that of the image against the image of `volume`, which
  -- is `volume` rescaled by `|det A|⁻¹`.
  have h := e.internalEnergy_map (U := fun r ↦ r * Real.log r) (m := volume) (μ := μ)
  rw [← boltzmannEntropy_def, ← boltzmannEntropy_def, he,
    Measure.map_affine_addHaar_eq_smul volume A c,
    boltzmannEntropy_smul_left (by simpa using hdet) ENNReal.ofReal_ne_top] at h
  -- The image has the same mass, and the logarithm of the rescaling factor is `-log |det A|`.
  have hscalar : -(((μ.map fun x ↦ c + A x).real univ *
      Real.log (ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹|).toReal : ℝ) : EReal) =
      ((μ.real univ * Real.log |LinearMap.det (A : E →ₗ[ℝ] E)| : ℝ) : EReal) := by
    rw [← EReal.coe_neg, EReal.coe_eq_coe_iff]
    simp [map_measureReal_apply (by fun_prop : Measurable fun x ↦ c + A x) MeasurableSet.univ]
  rw [sub_eq_add_neg, hscalar] at h
  rw [differentialEntropy_eq_neg_boltzmannEntropy, differentialEntropy_eq_neg_boltzmannEntropy]
  exact EReal.add_coe_eq_iff_neg_eq_neg_add_coe.mp h

/-- **Scaling the differential entropy.** For `a ≠ 0`, the image of a finite measure `μ` under
`x ↦ a • x` has differential entropy `h(μ) + μ(E) d log |a|`, with `d` the dimension of `E`,
including the infinite values (Polyanskiy–Wu, Theorem 2.7 (b)). -/
theorem differentialEntropy_map_smul (μ : Measure E) [IsFiniteMeasure μ] {a : ℝ} (ha : a ≠ 0) :
    differentialEntropy (μ.map fun x ↦ a • x) = differentialEntropy μ +
      ((μ.real univ * (Module.finrank ℝ E * Real.log |a|) : ℝ) : EReal) := by
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
  have hf : (fun x ↦ 0 + A x) = fun x ↦ a • x := by
    ext x
    simp [A]
  have hA : (A : E →ₗ[ℝ] E) = a • LinearMap.id := by
    ext x
    simp [A]
  have h := differentialEntropy_map_affine μ A 0
  rwa [hf, hA, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, Real.log_pow] at h

/-- **Change of variables for the differential entropy.** Let `e` be a differentiable measurable
equivalence of `E` whose Jacobian determinant is nonzero almost everywhere. If `log |det De|` is
integrable against a σ-finite measure `μ`, the image of `μ` under `e` has differential entropy
`h(μ) + ∫ log |det De x| dμ(x)`, including the infinite values `±∞`. -/
theorem differentialEntropy_map_of_differentiable (μ : Measure E) [SigmaFinite μ] (e : E ≃ᵐ E)
    (he : Differentiable ℝ e) (hdet : ∀ᵐ x, (fderiv ℝ e x).det ≠ 0)
    (hμ : Integrable (fun x ↦ Real.log |(fderiv ℝ e x).det|) μ) :
    differentialEntropy (μ.map e) =
      differentialEntropy μ + ((∫ x, Real.log |(fderiv ℝ e x).det| ∂μ : ℝ) : EReal) := by
  -- `e` pushes `|det De| volume` forward to `volume`.
  have hmap : (volume.withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ e x).det|).map e = volume := by
    simpa using he.map_withDensity_eq_withDensity volume e.bijective (q := 1) fun x ↦ by simp
  have h := e.internalEnergy_map (U := fun r ↦ r * Real.log r)
    (m := volume.withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ e x).det|) (μ := μ)
  rw [← boltzmannEntropy_def, ← boltzmannEntropy_def, hmap,
    boltzmannEntropy_withDensity_ofReal_left
      (by fun_prop : Measurable fun x ↦ |(fderiv ℝ e x).det|).aemeasurable
      (hdet.mono fun x hx ↦ abs_pos.2 hx) hμ] at h
  rw [differentialEntropy_eq_neg_boltzmannEntropy, differentialEntropy_eq_neg_boltzmannEntropy, h,
    EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))]

end Affine

end TauCeti
