/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Ultrametric
public import TauCeti.MeasureTheory.Measure.ChangeOfVariables
import TauCeti.MeasureTheory.Constructions.BorelSpace.Ultra

/-!
# Change of variables for Haar measure over ultrametric spaces

Let `f` be a map between finite-dimensional normed spaces over a nonarchimedean field, injective
on a Borel set `s` and strictly differentiable at every point of `s` with an invertible derivative
`f' x`. If each `f' x` multiplies Haar measure by `J x`, then

```text
ν (f '' s) = ∫⁻ x in s, J x ∂μ.
```

Over `ℝ` this is Mathlib's `MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image`, with `J x =
|det f' x|`. Over a nonarchimedean local field `K`, for `μ = ν` an additive Haar measure on `K ^ d`,
the linear scaling law gives `J x = |det f' x|_K`, the normalized absolute value. The ultrametric
argument is simpler than the real one, since no error term survives on small balls.

A map approximating a linear equivalence `A` on an ultrametric closed ball maps it onto a
translate of the linear image of a ball
(`ApproximatesLinearOn.image_closedBall_eq_vadd_image_of_isUltrametricDist`), so it multiplies
the Haar measure of that ball and of each of its closed sub-balls by the scaling factor of `A`
(`ApproximatesLinearOn.measure_image_closedBall_eq_mul_of_isUltrametricDist`). By strict
differentiability, `f` approximates `f' x` on a small closed ball around each point `x` of `s`,
and is injective there. On such a ball the scaling factor `J` is constant along `s`, and since
closed balls of an ultrametric space are nested or disjoint, they form a π-system generating the
Borel sets (`IsUltrametricDist.borel_eq_generateFrom_closedBall`), so the image measure agrees
with `J x • μ` on the whole ball
(`HasStrictFDerivAt.exists_mem_nhds_measure_image_eq_mul_of_isUltrametricDist`). Countably many such
balls cover `s`, so the integral formula follows from the general
`MeasureTheory.Measure.lintegral_eq_measure_image_of_forall_exists_mem_nhdsWithin`.

The same local constancy makes `J` continuous on `s`, which turns the measure identity into the
change of variables formulas for integrals,

```text
∫⁻ y in f '' s, g y ∂ν = ∫⁻ x in s, J x * g (f x) ∂μ,
∫ y in f '' s, g y ∂ν = ∫ x in s, (J x).toReal • g (f x) ∂μ,
```

with no measurability assumption on `J` or `g`. These statements and their proofs, through
`MeasurableEmbedding` and `map_comap_subtypeVal`, are adapted from Mathlib's real
`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar`,
`MeasureTheory.restrict_map_withDensity_abs_det_fderiv_eq_addHaar`,
`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`,
`MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul` and
`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`
(`Mathlib.MeasureTheory.Function.Jacobian`).
The pushforward and integral proofs use the abstract density transport lemmas in
`TauCeti.MeasureTheory.Measure.ChangeOfVariables`.

## Main results

* `ApproximatesLinearOn.measure_image_closedBall_eq_mul_of_isUltrametricDist`: the measure of the
  image of an ultrametric closed ball under a map approximating a linear equivalence.
* `HasStrictFDerivAt.exists_measure_image_closedBall_eq_mul_of_isUltrametricDist`: a map with an
  invertible strict derivative at `x` scales the measure of small closed balls around `x` as its
  derivative does.
* `HasStrictFDerivAt.exists_mem_nhds_measure_image_eq_mul_of_isUltrametricDist`: near `x` it scales
  the measure of every measurable set in this way.
* `MeasureTheory.lintegral_eq_addHaar_image_of_isUltrametricDist`: the change of variables
  formula for a map injective on a Borel set, with invertible strict derivatives on it.
* `MeasureTheory.lintegral_eq_addHaar_image_of_isUltrametricDist_of_analyticOnNhd`: the same
  for an analytic map with invertible derivatives.
* `MeasureTheory.map_withDensity_eq_addHaar_of_isUltrametricDist`: the same as an equality of
  measures, the pushforward of `μ` with density `J` on `s` being `ν` on `f '' s`.
* `MeasureTheory.lintegral_image_eq_lintegral_mul_of_isUltrametricDist`,
  `MeasureTheory.integrableOn_image_iff_integrableOn_toReal_smul_of_isUltrametricDist`,
  `MeasureTheory.integral_image_eq_integral_toReal_smul_of_isUltrametricDist`: change of
  variables in lower Lebesgue and Bochner integrals.

## References

* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic Groups and Number Theory*, 2nd ed.,
  Vol. I (2023), §3.1, Theorem 3.2 and Proposition 3.3.
* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. **58** (2012),
  §4.
-/

public section

open Set Metric Filter Topology MeasureTheory Measure
open scoped NNReal ENNReal Pointwise

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace ApproximatesLinearOn

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- **The Haar measure of the image of an ultrametric closed ball.** If `f` approximates a linear
equivalence `A` on `closedBall x r` as in `image_closedBall_eq_vadd_image_of_isUltrametricDist`,
and `A` multiplies the Haar measure of `closedBall 0 r` by `J`, then `f` multiplies the Haar
measure of `closedBall x r` by `J`. -/
theorem measure_image_closedBall_eq_mul_of_isUltrametricDist [IsUltrametricDist E] [CompleteSpace E]
    (μ : Measure E) [μ.IsAddLeftInvariant] (ν : Measure F) [ν.IsAddLeftInvariant] {f : E → F}
    {A : E ≃L[𝕜] F} {x : E} {r : ℝ} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f (A : E →L[𝕜] F) (closedBall x r) c)
    (hc : ‖(A.symm : F →L[𝕜] E)‖₊ * c < 1) {J : ℝ≥0∞}
    (hJ : ν (A '' closedBall 0 r) = J * μ (closedBall 0 r)) :
    ν (f '' closedBall x r) = J * μ (closedBall x r) := by
  rw [hf.image_closedBall_eq_vadd_image_of_isUltrametricDist hc, measure_vadd, hJ,
    ← vadd_closedBall_zero r x, measure_vadd]

end ApproximatesLinearOn

namespace MeasureTheory

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

section ChangeOfVariables

variable [IsUltrametricDist E] [ProperSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (ν : Measure F) [ν.IsAddHaarMeasure] {f : E → F} {f' : E → E ≃L[𝕜] F} {J : E → ℝ≥0∞}

/-- A closed ball around `x` of positive radius on which `f` approximates `f' x` closely enough
for `ApproximatesLinearOn.image_closedBall_eq_vadd_image_of_isUltrametricDist`. -/
private def IsGoodBall (f : E → F) (f' : E → E ≃L[𝕜] F) (x : E) (r : ℝ) : Prop :=
  0 < r ∧ ∃ c : ℝ≥0, ‖((f' x).symm : F →L[𝕜] E)‖₊ * c < 1 ∧
    ApproximatesLinearOn f (f' x : E →L[𝕜] F) (closedBall x r) c

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [IsUltrametricDist E]
  [ProperSpace E] in
/-- Every point with an invertible strict derivative is the centre of a good ball. -/
private theorem exists_isGoodBall {x : E} (hf' : HasStrictFDerivAt f (f' x : E →L[𝕜] F) x) :
    ∃ r, IsGoodBall f f' x r := by
  set N := ‖((f' x).symm : F →L[𝕜] E)‖₊
  have hN : 0 < N + 1 := by positivity
  obtain ⟨s, hs, hfs⟩ := hf'.approximates_deriv_on_nhds (Or.inr (inv_pos.2 hN))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨ε / 2, half_pos hε, (N + 1)⁻¹, ?_,
    hfs.mono_set ((closedBall_subset_ball (half_lt_self hε)).trans hεs)⟩
  rw [← div_eq_mul_inv]
  exact (div_lt_one hN).2 (lt_add_one N)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [IsUltrametricDist E]
  [ProperSpace E] in
/-- A map is injective on a good ball. -/
private theorem injOn_of_isGoodBall {x : E} {r : ℝ} (hgood : IsGoodBall f f' x r) :
    InjOn f (closedBall x r) := by
  obtain ⟨-, c, hc, hf⟩ := hgood
  exact hf.injOn ((f' x).subsingleton_or_nnNorm_symm_pos.imp id fun hpos ↦
    (NNReal.lt_inv_iff_mul_lt hpos.ne').2 (mul_comm c _ ▸ hc))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [IsUltrametricDist E]
  [ProperSpace E] in
/-- A map is continuous on a good ball. -/
private theorem continuousOn_of_isGoodBall {x : E} {r : ℝ} (hgood : IsGoodBall f f' x r) :
    ContinuousOn f (closedBall x r) :=
  hgood.2.choose_spec.2.continuousOn

omit [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] in
include μ ν in
/-- On a good ball around `x`, every closed sub-ball has image measure `J x` times its measure. -/
private theorem image_closedBall_of_isGoodBall [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] {x : E}
    (hJ : ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t))
    {r : ℝ} (hgood : IsGoodBall f f' x r) {y : E} (hy : y ∈ closedBall x r) {t : ℝ}
    (ht : t ≤ r) : ν (f '' closedBall y t) = J x * μ (closedBall y t) := by
  obtain ⟨-, c, hc, hf⟩ := hgood
  have hsub : closedBall y t ⊆ closedBall x r :=
    (closedBall_subset_closedBall ht).trans (IsUltrametricDist.closedBall_eq_of_mem hy).symm.subset
  exact (hf.mono_set hsub).measure_image_closedBall_eq_mul_of_isUltrametricDist μ ν hc (hJ _)

include μ ν in
/-- The scaling factor at a point `y` of a good ball around `x` is the one at `x`. -/
private theorem scale_eq_of_isGoodBall {x y : E}
    (hJx : ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t))
    (hJy : ∀ t, ν (f' y '' closedBall 0 t) = J y * μ (closedBall 0 t))
    (hf' : HasStrictFDerivAt f (f' y : E →L[𝕜] F) y) {r : ℝ}
    (hgood : IsGoodBall f f' x r) (hy : y ∈ closedBall x r) : J y = J x := by
  obtain ⟨r', hgood'⟩ := exists_isGoodBall hf'
  have ht : 0 < min r r' := lt_min hgood.1 hgood'.1
  have h1 := image_closedBall_of_isGoodBall μ ν hJx hgood hy (min_le_left r r')
  have h2 := image_closedBall_of_isGoodBall μ ν hJy hgood'
    (mem_closedBall_self hgood'.1.le) (min_le_right r r')
  rw [h2] at h1
  exact (ENNReal.mul_left_inj (measure_closedBall_pos μ y ht).ne'
    measure_closedBall_lt_top.ne).1 h1

/-- The image measure `s ↦ ν (f '' (s ∩ U))` on `E`, for `f` continuous and injective on a
measurable set `U`. -/
private noncomputable def imageMeasure (U : Set E) (f : E → F) : Measure E :=
  (ν.comap (U.domRestrict f)).map ((↑) : U → E)

omit [IsUltrametricDist E] [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] in
private theorem imageMeasure_apply {U : Set E} (hU : MeasurableSet U) (hcont : ContinuousOn f U)
    (hinj : InjOn f U) (s : Set E) : imageMeasure ν U f s = ν (f '' (s ∩ U)) := by
  have he := hcont.measurableEmbedding hU hinj
  rw [imageMeasure, (MeasurableEmbedding.subtypeVal hU).map_apply, he.comap_apply,
    image_domRestrict]

omit [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] in
include μ in
/-- On a good ball `D` around `x`, the image measure of `f` on `D` is `J x • μ` on `D`. -/
private theorem imageMeasure_of_isGoodBall [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
    [IsFiniteMeasureOnCompacts ν] {x : E}
    (hJ : ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t)) {r : ℝ}
    (hgood : IsGoodBall f f' x r) :
    imageMeasure ν (closedBall x r) f = (J x • μ).restrict (closedBall x r) := by
  set D := closedBall x r
  have hcont : ContinuousOn f D := continuousOn_of_isGoodBall hgood
  have happly : ∀ s, imageMeasure ν D f s = ν (f '' (s ∩ D)) :=
    imageMeasure_apply ν measurableSet_closedBall hcont (injOn_of_isGoodBall hgood)
  -- On a closed ball `B`, the intersection `B ∩ D` is empty, `D`, or a sub-ball of `D`.
  have hball : ∀ y t, 0 < t → ν (f '' (closedBall y t ∩ D)) = J x * μ (closedBall y t ∩ D) := by
    intro y t ht
    by_cases hy : y ∈ D
    · have hinter : closedBall y t ∩ D = closedBall y (min t r) := by
        simp only [D, IsUltrametricDist.closedBall_eq_of_mem hy]
        ext z
        simp [mem_closedBall, le_min_iff]
      rw [hinter]
      exact image_closedBall_of_isGoodBall μ ν hJ hgood hy (min_le_right t r)
    rcases IsUltrametricDist.closedBall_subset_trichotomy (x := y) (y := x) (r := t) (s := r)
      with h | h | h
    · exact absurd (h (mem_closedBall_self ht.le)) hy
    · rw [inter_eq_right.2 h]
      exact image_closedBall_of_isGoodBall μ ν hJ hgood (mem_closedBall_self hgood.1.le) le_rfl
    · have hD : closedBall y t ∩ D = ∅ := h.inter_eq
      simp [hD]
  have : IsFiniteMeasure (imageMeasure ν D f) := by
    refine ⟨?_⟩
    rw [happly univ, univ_inter]
    exact ((isCompact_closedBall x r).image_of_continuousOn hcont).measure_lt_top
  refine ext_of_generate_finite _
    ((BorelSpace.measurable_eq).trans IsUltrametricDist.borel_eq_generateFrom_closedBall)
    IsUltrametricDist.isPiSystem_closedBall ?_ ?_
  · rintro _ ⟨y, t, ht, rfl⟩
    rw [happly, hball y t ht, Measure.restrict_apply measurableSet_closedBall, smul_apply,
      smul_eq_mul]
  · rw [happly, Measure.restrict_apply MeasurableSet.univ, smul_apply, smul_eq_mul, univ_inter]
    exact image_closedBall_of_isGoodBall μ ν hJ hgood (mem_closedBall_self hgood.1.le) le_rfl

omit [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] in
include μ ν in
/-- On a good ball around `x`, `f` multiplies the measure of every measurable set by `J x`. -/
private theorem measure_image_of_isGoodBall [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
    [IsFiniteMeasureOnCompacts ν] {x : E}
    (hJ : ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t)) {r : ℝ}
    (hgood : IsGoodBall f f' x r) {t : Set E} (ht : t ⊆ closedBall x r) (htm : MeasurableSet t) :
    ν (f '' t) = J x * μ t := by
  have h := congrArg (· t) (imageMeasure_of_isGoodBall μ ν hJ hgood)
  simpa only [imageMeasure_apply ν measurableSet_closedBall (continuousOn_of_isGoodBall hgood)
    (injOn_of_isGoodBall hgood), Measure.restrict_apply htm, inter_eq_left.2 ht, smul_apply,
    smul_eq_mul] using h

/-- **Change of variables for Haar measure over an ultrametric space.** Let `f` be injective on a
measurable subset `s` of a proper ultrametric normed space `E`, with an invertible strict
derivative `f' x` at every `x ∈ s`, and let `f' x` multiply Haar measure by `J x`, in the sense
that `ν (f' x '' t) = J x * μ t` for every closed ball `t` around `0`. Then
`∫⁻ x in s, J x ∂μ = ν (f '' s)`.

Over a nonarchimedean local field `K`, with `μ = ν` an additive Haar measure on `K ^ d`, the
linear scaling law makes `J x = |det f' x|_K`; for two different normalizations, `J x` also
carries their ratio. -/
theorem lintegral_eq_addHaar_image_of_isUltrametricDist {s : Set E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[𝕜] F) x) (hinj : InjOn f s)
    (hJ : ∀ x ∈ s, ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t)) :
    ∫⁻ x in s, J x ∂μ = ν (f '' s) := by
  have hcont : ContinuousOn f s := fun z hz ↦ (hf' z hz).continuousAt.continuousWithinAt
  refine lintegral_eq_measure_image_of_forall_exists_mem_nhdsWithin μ ν hs hinj
    (fun t hts ht ↦ ht.image_of_continuousOn_injOn (hcont.mono hts) (hinj.mono hts)) fun x hx ↦ ?_
  obtain ⟨r, hr⟩ := exists_isGoodBall (hf' x hx)
  exact ⟨closedBall x r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr.1), fun t ht htm ↦
    measure_image_of_isGoodBall μ ν (hJ x hx) hr ht htm⟩

/-- **Change of variables for Haar measure under an analytic map over an ultrametric space.**
Let `f` be analytic and injective on a measurable subset `s` of a proper ultrametric normed space
`E`, with invertible derivative `f' x` at every `x ∈ s`, and let `f' x` multiply Haar measure by
`J x`. Then `∫⁻ x in s, J x ∂μ = ν (f '' s)`. -/
theorem lintegral_eq_addHaar_image_of_isUltrametricDist_of_analyticOnNhd {s : Set E}
    (hs : MeasurableSet s) (hf : AnalyticOnNhd 𝕜 f s)
    (hf' : ∀ x ∈ s, HasFDerivAt f (f' x : E →L[𝕜] F) x) (hinj : InjOn f s)
    (hJ : ∀ x ∈ s, ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t)) :
    ∫⁻ x in s, J x ∂μ = ν (f '' s) :=
  lintegral_eq_addHaar_image_of_isUltrametricDist μ ν hs
    (fun x hx ↦ (hf' x hx).fderiv ▸ (hf x hx).hasStrictFDerivAt) hinj hJ

omit [BorelSpace E] [BorelSpace F] [IsUltrametricDist E] [ν.IsAddHaarMeasure] in
include μ in
/-- A scaling factor of a linear equivalence is finite. -/
private theorem scale_lt_top [IsFiniteMeasureOnCompacts ν] {x : E}
    (hJ : ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t)) : J x < ∞ := by
  have h : ν (f' x '' closedBall 0 1) < ∞ :=
    ((isCompact_closedBall 0 1).image (f' x).continuous).measure_lt_top
  rw [hJ] at h
  exact ENNReal.lt_top_of_mul_ne_top_left h.ne (measure_closedBall_pos μ 0 one_pos).ne'

include μ ν in
/-- The scaling factor is locally constant along `s`, hence continuous on `s`. -/
private theorem continuousOn_scale {s : Set E}
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[𝕜] F) x)
    (hJ : ∀ x ∈ s, ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t)) :
    ContinuousOn J s := by
  intro x hx
  obtain ⟨r, hr⟩ := exists_isGoodBall (hf' x hx)
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds x hr.1), self_mem_nhdsWithin]
    with y hy hys
  exact scale_eq_of_isGoodBall μ ν (hJ x hx) (hJ y hys) (hf' y hys) hr hy

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [IsUltrametricDist E]
  [ProperSpace E] in
/-- A map with a strict derivative at every point of `s` is continuous on `s`. -/
private theorem continuousOn_of_hasStrictFDerivAt {s : Set E}
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[𝕜] F) x) : ContinuousOn f s :=
  continuousOn_of_forall_continuousAt fun x hx ↦ (hf' x hx).continuousAt

include μ ν in
/-- On `s`, the scaling factor is a.e.-measurable and a.e. finite, the side conditions of
Mathlib's change of density lemmas. -/
private theorem aemeasurable_scale_and_ae_scale_lt_top {s : Set E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[𝕜] F) x)
    (hJ : ∀ x ∈ s, ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t)) :
    AEMeasurable J (μ.restrict s) ∧ ∀ᵐ x ∂μ.restrict s, J x < ∞ :=
  ⟨(continuousOn_scale μ ν hf' hJ).aemeasurable hs,
    (ae_restrict_iff' hs).2 (ae_of_all _ fun x hx ↦ scale_lt_top μ ν (hJ x hx))⟩

/-- **Change of variables for Haar measure over an ultrametric space, pushforward form.** Under
the hypotheses of `MeasureTheory.lintegral_eq_addHaar_image_of_isUltrametricDist`, the
pushforward under `f` of the measure with density `J` on `s` is `ν` on `f '' s`. -/
theorem map_withDensity_eq_addHaar_of_isUltrametricDist {s : Set E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[𝕜] F) x) (hinj : InjOn f s)
    (hJ : ∀ x ∈ s, ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t)) :
    ((μ.restrict s).withDensity J).map f = ν.restrict (f '' s) := by
  have hcont := continuousOn_of_hasStrictFDerivAt hf'
  exact Measure.map_withDensity_eq_restrict_image μ ν hs
    (hcont.measurableEmbedding hs hinj).measurable fun t ht hts ↦
      (lintegral_eq_addHaar_image_of_isUltrametricDist μ ν ht (fun x hx ↦ hf' x (hts hx))
        (hinj.mono hts) (fun x hx ↦ hJ x (hts hx))).symm

/-- **Change of variables for lower Lebesgue integrals over an ultrametric space.** Let `f` be
injective on a measurable subset `s` of a proper ultrametric normed space `E`, with an invertible
strict derivative `f' x` at every `x ∈ s` multiplying Haar measure by `J x`. Then for every
`g : F → ℝ≥0∞`, `∫⁻ y in f '' s, g y ∂ν = ∫⁻ x in s, J x * g (f x) ∂μ`. -/
theorem lintegral_image_eq_lintegral_mul_of_isUltrametricDist {s : Set E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[𝕜] F) x) (hinj : InjOn f s)
    (hJ : ∀ x ∈ s, ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t)) (g : F → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂ν = ∫⁻ x in s, J x * g (f x) ∂μ := by
  have hcont := continuousOn_of_hasStrictFDerivAt hf'
  obtain ⟨hJm, hJt⟩ := aemeasurable_scale_and_ae_scale_lt_top μ ν hs hf' hJ
  exact setLIntegral_image_eq_of_map_withDensity hs (hcont.measurableEmbedding hs hinj) hJm hJt
    (map_withDensity_eq_addHaar_of_isUltrametricDist μ ν hs hf' hinj hJ) g

/-- **Integrability in the change of variables over an ultrametric space.** Under the
hypotheses of `MeasureTheory.lintegral_image_eq_lintegral_mul_of_isUltrametricDist`, a function
`g` is integrable on `f '' s` if and only if `x ↦ (J x).toReal • g (f x)` is integrable on `s`. -/
theorem integrableOn_image_iff_integrableOn_toReal_smul_of_isUltrametricDist {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[𝕜] F) x) (hinj : InjOn f s)
    (hJ : ∀ x ∈ s, ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t)) (g : F → G) :
    IntegrableOn g (f '' s) ν ↔ IntegrableOn (fun x ↦ (J x).toReal • g (f x)) s μ := by
  have hcont := continuousOn_of_hasStrictFDerivAt hf'
  obtain ⟨hJm, hJt⟩ := aemeasurable_scale_and_ae_scale_lt_top μ ν hs hf' hJ
  exact integrableOn_image_iff_of_map_withDensity hs (hcont.measurableEmbedding hs hinj) hJm hJt
    (map_withDensity_eq_addHaar_of_isUltrametricDist μ ν hs hf' hinj hJ) g

/-- **Change of variables for Bochner integrals over an ultrametric space.** Under the
hypotheses of `MeasureTheory.lintegral_image_eq_lintegral_mul_of_isUltrametricDist`, for every
`g : F → G`, `∫ y in f '' s, g y ∂ν = ∫ x in s, (J x).toReal • g (f x) ∂μ`. -/
theorem integral_image_eq_integral_toReal_smul_of_isUltrametricDist {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[𝕜] F) x) (hinj : InjOn f s)
    (hJ : ∀ x ∈ s, ∀ t, ν (f' x '' closedBall 0 t) = J x * μ (closedBall 0 t)) (g : F → G) :
    ∫ y in f '' s, g y ∂ν = ∫ x in s, (J x).toReal • g (f x) ∂μ := by
  have hcont := continuousOn_of_hasStrictFDerivAt hf'
  obtain ⟨hJm, hJt⟩ := aemeasurable_scale_and_ae_scale_lt_top μ ν hs hf' hJ
  exact setIntegral_image_eq_of_map_withDensity hs (hcont.measurableEmbedding hs hinj) hJm hJt
    (map_withDensity_eq_addHaar_of_isUltrametricDist μ ν hs hf' hinj hJ) g

end ChangeOfVariables

/-- **Local scaling of Haar measure over an ultrametric space.** If `f` has the invertible strict
derivative `A` at `x`, and `A` multiplies the Haar measure of closed balls around `0` by `J`, then
near `x` the map `f` is continuous and injective and multiplies the measure of every measurable set
by `J`. -/
theorem _root_.HasStrictFDerivAt.exists_mem_nhds_measure_image_eq_mul_of_isUltrametricDist
    [IsUltrametricDist E] [ProperSpace E] (μ : Measure E) [μ.IsAddLeftInvariant] (ν : Measure F)
    [ν.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts ν] {f : E → F} {A : E ≃L[𝕜] F} {x : E}
    (hf : HasStrictFDerivAt f (A : E →L[𝕜] F) x) {J : ℝ≥0∞}
    (hJ : ∀ t, ν (A '' closedBall 0 t) = J * μ (closedBall 0 t)) :
    ∃ U ∈ 𝓝 x, ContinuousOn f U ∧ InjOn f U ∧
      ∀ t ⊆ U, MeasurableSet t → ν (f '' t) = J * μ t := by
  obtain ⟨r, hr⟩ := exists_isGoodBall (f' := fun _ ↦ A) hf
  exact ⟨closedBall x r, closedBall_mem_nhds x hr.1, continuousOn_of_isGoodBall hr,
    injOn_of_isGoodBall hr, fun t ht htm ↦
      measure_image_of_isGoodBall (J := fun _ ↦ J) μ ν hJ hr ht htm⟩

/-- **Haar measure of the images of small ultrametric balls.** If `f` has the invertible strict
derivative `A` at `x`, and `A` multiplies the Haar measure of closed balls around `0` by `J`, then
`f` multiplies the Haar measure of all sufficiently small closed balls around `x` by `J`. -/
theorem _root_.HasStrictFDerivAt.exists_measure_image_closedBall_eq_mul_of_isUltrametricDist
    [IsUltrametricDist E] [CompleteSpace E] (μ : Measure E) [μ.IsAddLeftInvariant] (ν : Measure F)
    [ν.IsAddLeftInvariant] {f : E → F} {A : E ≃L[𝕜] F} {x : E}
    (hf : HasStrictFDerivAt f (A : E →L[𝕜] F) x) {J : ℝ≥0∞}
    (hJ : ∀ t, ν (A '' closedBall 0 t) = J * μ (closedBall 0 t)) :
    ∃ r > 0, ∀ t ≤ r, ν (f '' closedBall x t) = J * μ (closedBall x t) := by
  obtain ⟨r, hr, c, hc, hfr⟩ := exists_isGoodBall (f' := fun _ ↦ A) hf
  exact ⟨r, hr, fun t ht ↦ (hfr.mono_set
    (closedBall_subset_closedBall ht)).measure_image_closedBall_eq_mul_of_isUltrametricDist
      μ ν hc (hJ t)⟩

end MeasureTheory
