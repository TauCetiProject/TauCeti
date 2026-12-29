/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Measure.Weighted
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The size-bias identity characterizes the size-biased law

Let `X ≥ 0` be a random variable with positive finite mean `μ`. Its *size-biased law* is the law of
`X` weighted by the value, `(P.map X).weighted Real.toNNReal`, with density `x / μ` with respect to
the law of `X`. In Stein's method the size-biased law enters through a coupling: a random variable
`Y`, usually on the same probability space, with

  `E[X f(X)] = μ E[f(Y)]`

for all `f` in a class of bounded test functions. This file proves that the identity holds exactly
when `Y` has the size-biased law of `X`, for bounded continuous and for bounded measurable test
functions on `ℝ`, and for all bounded test functions on `ℕ`. For counts it also gives the pointwise
form `μ P(Y = k) = k P(X = k)`.

So the hypotheses of the normal approximation `TauCeti.Probability.wassersteinEDist_le_of_sizeBias`
and of the Poisson approximation `TauCeti.Probability.tvDist_le_of_sizeBias` can be checked by
finding the law of `Y`, and conversely a law computed by weighting, such as
`TauCeti.Probability.weighted_poissonMeasure`, gives a coupling identity.

The mean must not be `0`. If `μ = 0` then `X = 0` almost surely, the identity reads `0 = 0` for
every `Y`, and the weighted law is the zero measure.

## Main statements

* `ProbabilityTheory.HasLaw.integral_smul_comp_of_weighted`: if `Y` has the law of `X` weighted by
  `w`, then `E[w(X) f(X)] = E[w(X)] E[f(Y)]`, for `f` with values in a real normed space and with no
  integrability assumed.
* `TauCeti.Probability.hasLaw_weighted_iff_forall_boundedContinuous`: the converse for a general
  weight, from the bounded continuous functions `f`.
* `TauCeti.Probability.hasLaw_weighted_toNNReal_iff_forall_boundedContinuous`,
  `TauCeti.Probability.hasLaw_weighted_toNNReal_iff_forall_bounded_measurable`: the two forms of the
  size-bias identity for a real random variable.
* `TauCeti.Probability.hasLaw_weighted_natCast_iff_forall_bounded`: the size-bias identity for a
  count.
* `TauCeti.Probability.hasLaw_weighted_natCast_iff_forall_singleton`: its pointwise form.

## Implementation notes

In the forms with test functions on `ℝ` and `ℕ`, `Y` is not assumed almost everywhere measurable,
and the measure on its space is not assumed finite: both follow from the identity. If `f(Y)` were
not integrable for a bounded `f`, then the integrals of `f(Y)` and `f(Y) + 1` would both be `0` by
convention, and the identity for `f` and for `f + 1` would give `μ = 0`.

## References

* R. Arratia, L. Goldstein and F. Kochman, *Size bias for one and all*, Probability Surveys 16
  (2019), 1–61, §2.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Definition 3.7.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal

variable {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
  {P : Measure Ω} {P' : Measure Ω'}

/-- If `Y` has the law of `X` weighted by `w`, where `w(X)` is integrable, then
`E[w(X) f(X)] = E[w(X)] E[f(Y)]`. The function `f` need not be integrable for either law. -/
theorem ProbabilityTheory.HasLaw.integral_smul_comp_of_weighted {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Ω → α} {Y : Ω' → α} {w : α → ℝ≥0}
    (hY : HasLaw Y ((P.map X).weighted w) P') (hX : AEMeasurable X P)
    (hw : AEMeasurable w (P.map X)) (hint : Integrable (fun ω ↦ (w (X ω) : ℝ)) P) {f : α → E}
    (hf : AEStronglyMeasurable f (P.map X)) :
    ∫ ω, (w (X ω) : ℝ) • f (X ω) ∂P = (∫ ω, (w (X ω) : ℝ) ∂P) • ∫ ω, f (Y ω) ∂P' := by
  have h0 : 0 ≤ ∫ ω, (w (X ω) : ℝ) ∂P := integral_nonneg fun ω ↦ (w (X ω)).coe_nonneg
  have hZ : ∫⁻ x, (w x : ℝ≥0∞) ∂P.map X = ENNReal.ofReal (∫ ω, (w (X ω) : ℝ) ∂P) := by
    rw [lintegral_map' hw.coe_nnreal_ennreal hX, lintegral_coe_eq_integral _ hint]
  have hmap : ∫ x, w x • f x ∂P.map X = ∫ ω, (w (X ω) : ℝ) • f (X ω) ∂P :=
    integral_map hX (hw.aestronglyMeasurable.smul hf)
  rw [← Function.comp_def f Y,
    hY.integral_comp (hf.mono_ac Measure.weighted_absolutelyContinuous),
    Measure.integral_weighted hw, hZ, ENNReal.toReal_ofReal h0, hmap]
  rcases eq_or_ne (∫ ω, (w (X ω) : ℝ) ∂P) 0 with hc | hc
  · -- if the total weight is `0`, then `w(X) = 0` almost surely
    rw [hc, zero_smul]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ (w (X ω)).coe_nonneg) hint).1 hc]
      with ω hω
    simp_all
  · rw [smul_inv_smul₀ hc]

/-- If `Y` has the size-biased law of `X ≥ 0`, the law of `X` weighted by its value, and `X` is
integrable, then `E[X f(X)] = E[X] E[f(Y)]`. The function `f` need not be integrable for either
law. -/
theorem ProbabilityTheory.HasLaw.integral_smul_comp_of_weighted_toNNReal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hY : HasLaw Y ((P.map X).weighted Real.toNNReal) P') (hX : 0 ≤ᵐ[P] X)
    (hint : Integrable X P) {f : ℝ → E} (hf : AEStronglyMeasurable f (P.map X)) :
    ∫ ω, X ω • f (X ω) ∂P = P[X] • ∫ ω, f (Y ω) ∂P' := by
  have hwX : (fun ω ↦ ((X ω).toNNReal : ℝ)) =ᵐ[P] X := hX.mono fun ω ↦ Real.coe_toNNReal _
  have h := hY.integral_smul_comp_of_weighted hint.aemeasurable
    measurable_real_toNNReal.aemeasurable (hint.congr hwX.symm) hf
  have hmul : (fun ω ↦ ((X ω).toNNReal : ℝ) • f (X ω)) =ᵐ[P] fun ω ↦ X ω • f (X ω) :=
    hwX.smul .rfl
  rwa [integral_congr_ae hwX, integral_congr_ae hmul] at h

namespace TauCeti.Probability

section BoundedContinuous

variable [TopologicalSpace α] {X : Ω → α} {Y : Ω' → α} {w : α → ℝ≥0}

omit [MeasurableSpace α] in
/-- If the weighted identity holds for the constant function `1` and the total weight is not `0`,
then the measure on the space of `Y` is finite. -/
private theorem isFiniteMeasure_of_forall_boundedContinuous
    (hc : ∫ ω, (w (X ω) : ℝ) ∂P ≠ 0)
    (h : ∀ f : α →ᵇ ℝ,
      ∫ ω, w (X ω) * f (X ω) ∂P = (∫ ω, (w (X ω) : ℝ) ∂P) * ∫ ω, f (Y ω) ∂P') :
    IsFiniteMeasure P' := by
  have h1 := h 1
  simp only [FunLike.coe_one, Pi.one_apply, mul_one] at h1
  have : ∫ _ : Ω', (1 : ℝ) ∂P' ≠ 0 := fun h0 ↦ hc (by rw [h1, h0, mul_zero])
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (.of_integral_ne_zero this)

/-- **The weighted law is characterized by its integral identity.** If `E[w(X)] ≠ 0`, then `Y` has
the law of `X` weighted by `w` exactly when `E[w(X) f(X)] = E[w(X)] E[f(Y)]` for every bounded
continuous `f`. -/
theorem hasLaw_weighted_iff_forall_boundedContinuous [HasOuterApproxClosed α] [BorelSpace α]
    (hX : AEMeasurable X P) (hw : AEMeasurable w (P.map X)) (hc : ∫ ω, (w (X ω) : ℝ) ∂P ≠ 0)
    (hY : AEMeasurable Y P') :
    HasLaw Y ((P.map X).weighted w) P' ↔ ∀ f : α →ᵇ ℝ,
      ∫ ω, w (X ω) * f (X ω) ∂P = (∫ ω, (w (X ω) : ℝ) ∂P) * ∫ ω, f (Y ω) ∂P' := by
  have hint := Integrable.of_integral_ne_zero hc
  refine ⟨fun hlaw f ↦ hlaw.integral_smul_comp_of_weighted hX hw hint
    f.continuous.aestronglyMeasurable, fun h ↦ ⟨hY, ?_⟩⟩
  have := isFiniteMeasure_of_forall_boundedContinuous hc h
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  -- compare with the identity for a variable that has the weighted law
  have hid := HasLaw.integral_smul_comp_of_weighted (P := P) (f := f)
    (HasLaw.id (μ := (P.map X).weighted w)) hX hw hint f.continuous.aestronglyMeasurable
  rw [integral_map hY f.continuous.aestronglyMeasurable]
  exact mul_left_cancel₀ hc ((h f).symm.trans hid)

/-- If the weighted identity holds, the total weight is not `0`, and some bounded continuous `g` is
a measurable embedding, then `Y` is almost everywhere measurable: otherwise `g(Y)` and `g(Y) + 1`
are not integrable, and the identity for `g` and for `g + 1` gives total weight `0`. -/
private theorem aemeasurable_of_forall_boundedContinuous [OpensMeasurableSpace α]
    (hX : AEMeasurable X P) (hc : ∫ ω, (w (X ω) : ℝ) ∂P ≠ 0)
    (h : ∀ f : α →ᵇ ℝ,
      ∫ ω, w (X ω) * f (X ω) ∂P = (∫ ω, (w (X ω) : ℝ) ∂P) * ∫ ω, f (Y ω) ∂P')
    (g : α →ᵇ ℝ) (hg : MeasurableEmbedding g) : AEMeasurable Y P' := by
  have := isFiniteMeasure_of_forall_boundedContinuous hc h
  refine hg.aemeasurable_comp_iff.1 ?_
  by_contra hgY
  have hg0 : ¬Integrable (fun ω ↦ g (Y ω)) P' := fun hi ↦ hgY hi.aemeasurable
  have hg1 : ¬Integrable (fun ω ↦ g (Y ω) + 1) P' := fun hi ↦
    hg0 ((integrable_add_const_iff (c := (1 : ℝ))).1 hi)
  have hint := Integrable.of_integral_ne_zero hc
  have hintg : Integrable (fun ω ↦ w (X ω) * g (X ω)) P :=
    hint.mul_bdd (c := ‖g‖) (g.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable
      (.of_forall fun ω ↦ g.norm_coe_le_norm _)
  have e0 := h g
  have e1 := h (g + 1)
  simp only [FunLike.coe_add, FunLike.coe_one, Pi.add_apply, Pi.one_apply, mul_add, mul_one] at e1
  rw [integral_undef hg0, mul_zero] at e0
  rw [integral_undef hg1, mul_zero, integral_add hintg hint, e0, zero_add] at e1
  exact hc e1

end BoundedContinuous

section Real

variable {X : Ω → ℝ} {Y : Ω' → ℝ}

/-- **The size-bias identity characterizes the size-biased law.** Let `X ≥ 0` have mean
`μ ≠ 0`. Then `Y` has the size-biased law of `X`, the law of `X` weighted by its value, exactly when
`E[X f(X)] = μ E[f(Y)]` for every bounded continuous `f`. -/
theorem hasLaw_weighted_toNNReal_iff_forall_boundedContinuous (hX : 0 ≤ᵐ[P] X) (hμ : P[X] ≠ 0) :
    HasLaw Y ((P.map X).weighted Real.toNNReal) P' ↔
      ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = P[X] * ∫ ω, f (Y ω) ∂P' := by
  have hint := Integrable.of_integral_ne_zero hμ
  refine ⟨fun h f ↦ h.integral_smul_comp_of_weighted_toNNReal hX hint
    f.continuous.aestronglyMeasurable, fun h ↦ ?_⟩
  have hXm := hint.aemeasurable
  have hw : AEMeasurable Real.toNNReal (P.map X) := measurable_real_toNNReal.aemeasurable
  -- replace `X` by `max X 0`, the weight of the general statement
  have hwX : (fun ω ↦ ((X ω).toNNReal : ℝ)) =ᵐ[P] X := hX.mono fun ω ↦ Real.coe_toNNReal _
  have hc : ∫ ω, ((X ω).toNNReal : ℝ) ∂P ≠ 0 := (integral_congr_ae hwX).trans_ne hμ
  have h' (f : ℝ →ᵇ ℝ) : ∫ ω, ((X ω).toNNReal : ℝ) * f (X ω) ∂P =
      (∫ ω, ((X ω).toNNReal : ℝ) ∂P) * ∫ ω, f (Y ω) ∂P' := by
    have hmul : (fun ω ↦ ((X ω).toNNReal : ℝ) * f (X ω)) =ᵐ[P] fun ω ↦ X ω * f (X ω) :=
      hwX.mul .rfl
    rw [integral_congr_ae hwX, integral_congr_ae hmul, h f]
  refine (hasLaw_weighted_iff_forall_boundedContinuous hXm hw hc ?_).2 h'
  exact aemeasurable_of_forall_boundedContinuous hXm hc h'
    (.ofNormedAddCommGroup Real.arctan Real.continuous_arctan (Real.pi / 2) fun x ↦
      abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩)
    (Real.continuous_arctan.measurable.measurableEmbedding Real.arctan_injective)

/-- **The size-bias identity characterizes the size-biased law**, with bounded measurable test
functions. Let `X ≥ 0` have mean `μ ≠ 0`. Then `Y` has the size-biased law of `X` exactly when
`E[X f(X)] = μ E[f(Y)]` for every bounded measurable `f`. -/
theorem hasLaw_weighted_toNNReal_iff_forall_bounded_measurable (hX : 0 ≤ᵐ[P] X)
    (hμ : P[X] ≠ 0) :
    HasLaw Y ((P.map X).weighted Real.toNNReal) P' ↔
      ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        ∫ ω, X ω * f (X ω) ∂P = P[X] * ∫ ω, f (Y ω) ∂P' :=
  ⟨fun h _ hf _ ↦ h.integral_smul_comp_of_weighted_toNNReal hX
      (.of_integral_ne_zero hμ) hf.aestronglyMeasurable,
    fun h ↦ (hasLaw_weighted_toNNReal_iff_forall_boundedContinuous hX hμ).2 fun f ↦
      h f f.continuous.measurable ⟨‖f‖, f.norm_coe_le_norm⟩⟩

end Real

section Nat

variable {W : Ω → ℕ} {Y : Ω' → ℕ}

omit [MeasurableSpace Ω'] in
/-- A count with nonzero mean is almost everywhere measurable, since it is integrable. -/
private theorem aemeasurable_of_integral_natCast_ne_zero (hμ : ∫ ω, (W ω : ℝ) ∂P ≠ 0) :
    AEMeasurable W P :=
  (MeasurableEmbedding.natCast (α := ℝ)).aemeasurable_comp_iff.1
    (Integrable.of_integral_ne_zero hμ).aemeasurable

/-- **The size-bias identity characterizes the size-biased law of a count.** Let the count `W`
have mean `λ ≠ 0`. Then `Y` has the law of `W` weighted by the count exactly when
`E[W f(W)] = λ E[f(Y)]` for every bounded `f : ℕ → ℝ`. -/
theorem hasLaw_weighted_natCast_iff_forall_bounded (hμ : ∫ ω, (W ω : ℝ) ∂P ≠ 0) :
    HasLaw Y ((P.map W).weighted fun k ↦ (k : ℝ≥0)) P' ↔
      ∀ f : ℕ → ℝ, (∃ C, ∀ k, |f k| ≤ C) →
        ∫ ω, (W ω : ℝ) * f (W ω) ∂P = (∫ ω, (W ω : ℝ) ∂P) * ∫ ω, f (Y ω) ∂P' := by
  have hW := aemeasurable_of_integral_natCast_ne_zero hμ
  have hw : AEMeasurable (fun k : ℕ ↦ (k : ℝ≥0)) (P.map W) :=
    (measurable_of_countable _).aemeasurable
  refine ⟨fun h f _ ↦ h.integral_smul_comp_of_weighted hW hw
    (by simpa using Integrable.of_integral_ne_zero hμ)
    (measurable_of_countable f).aestronglyMeasurable, fun h ↦ ?_⟩
  have hbc (f : ℕ →ᵇ ℝ) := h f ⟨‖f‖, f.norm_coe_le_norm⟩
  refine (hasLaw_weighted_iff_forall_boundedContinuous hW hw hμ ?_).2 hbc
  have hinj : Function.Injective fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ := fun a b hab ↦ by simpa using hab
  exact aemeasurable_of_forall_boundedContinuous (w := fun k : ℕ ↦ (k : ℝ≥0)) hW hμ hbc
    (.ofNormedAddCommGroup (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) continuous_of_discreteTopology 1 fun k ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by simp))
    ((measurable_of_countable _).measurableEmbedding hinj)

/-- The size-biased law of a count, pointwise. Let the count `W` have mean `λ ≠ 0`. Then
`Y` has the law of `W` weighted by the count exactly when `λ P(Y = k) = k P(W = k)` for every `k`.
Here `Y` is assumed almost everywhere measurable, on a space of finite measure. -/
theorem hasLaw_weighted_natCast_iff_forall_singleton [IsFiniteMeasure P']
    (hμ : ∫ ω, (W ω : ℝ) ∂P ≠ 0) (hY : AEMeasurable Y P') :
    HasLaw Y ((P.map W).weighted fun k ↦ (k : ℝ≥0)) P' ↔
      ∀ k : ℕ, (∫ ω, (W ω : ℝ) ∂P) * P'.real {ω | Y ω = k} = k * P.real {ω | W ω = k} := by
  have hW := aemeasurable_of_integral_natCast_ne_zero hμ
  -- the masses of the weighted law, from the identity for the indicator of `{k}`
  have hmass (k : ℕ) : (k : ℝ) * P.real {ω | W ω = k} = (∫ ω, (W ω : ℝ) ∂P) *
      ((P.map W).weighted fun k ↦ (k : ℝ≥0)).real {k} := by
    have hf := (measurable_of_countable (Set.indicator {k} (1 : ℕ → ℝ))).aestronglyMeasurable
      (μ := P.map W)
    have h := (HasLaw.id (μ := (P.map W).weighted fun k ↦ (k : ℝ≥0))).integral_smul_comp_of_weighted
      hW (measurable_of_countable _).aemeasurable
      (by simpa using Integrable.of_integral_ne_zero hμ) hf
    have hmapW : (P.map W).real {k} = P.real {ω | W ω = k} :=
      map_measureReal_apply_of_aemeasurable hW .of_discrete
    have hl : ∫ ω, (W ω : ℝ) * Set.indicator {k} (1 : ℕ → ℝ) (W ω) ∂P =
        k * P.real {ω | W ω = k} := by
      rw [← integral_map (f := fun n : ℕ ↦ (n : ℝ) * Set.indicator {k} (1 : ℕ → ℝ) n) hW
        (measurable_of_countable _).aestronglyMeasurable]
      simp_rw [← Set.indicator_mul_right, Pi.one_apply, mul_one]
      rw [integral_indicator .of_discrete, integral_singleton, hmapW, smul_eq_mul, mul_comm]
    simpa only [smul_eq_mul, id, NNReal.coe_natCast, hl,
      integral_indicator_one (measurableSet_singleton k)] using h
  have hmap (k : ℕ) : (P'.map Y).real {k} = P'.real {ω | Y ω = k} :=
    map_measureReal_apply_of_aemeasurable hY .of_discrete
  rw [show HasLaw Y ((P.map W).weighted fun k ↦ (k : ℝ≥0)) P' ↔
    P'.map Y = (P.map W).weighted fun k ↦ (k : ℝ≥0) from ⟨fun h ↦ h.map_eq, fun h ↦ ⟨hY, h⟩⟩,
    ext_iff_measureReal_singleton]
  refine forall_congr' fun k ↦ ?_
  rw [hmass, hmap, mul_right_inj' hμ]

end Nat

end TauCeti.Probability
