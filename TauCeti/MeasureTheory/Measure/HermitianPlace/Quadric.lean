/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Disintegration
public import TauCeti.Topology.Algebra.Star.SkewAdjoint
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.Integral.CompactlySupported
import TauCeti.MeasureTheory.Measure.Disintegration.Continuous
import TauCeti.Probability.Kernel.Randomization
import TauCeti.Topology.Instances.ENNReal
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Quadric measures and disintegrations at a place

Let `A` be a place (`TauCeti.HermitianPlace`) and `T` a matrix on `A^ι`. The form `h` of a
hyperbolic plane `(e, e')` plus `T` lives on `A^{e ⊔ ι ⊔ e'}`, with Gram matrix
`TauCeti.splitGram 1 T`, so `h(v, v) = star x * t + star t * x + w*Tw` for `v = xe + w + te'`.
For a skew element `β`, the **quadric measure** of `h(v, v) = δ⁻¹β` is the image of
`dt · dw · dν(a)` under the chart

`(t, w, a) ↦ ((star t)⁻¹ τ (δ⁻¹β - w*Tw) + t a) e + w + t e'`,

with `(star t)⁻¹ = 0` when `star t` is not a unit (`TauCeti.HermitianPlace.quadricMeasure`). For
a hermitian `T` the chart lands on the quadric whenever `t` is a unit, so the quadric measure is
carried by the quadric (`TauCeti.HermitianPlace.ae_quadricMeasure`).

A family `(l_β)` of measures on `A^ι` indexed by the skew elements **disintegrates** a measure `μ`
along a matrix `J` (`TauCeti.HermitianPlace.IsDisintegration`) if the integrals of compactly
supported continuous `f ≥ 0` against `l_β` are finite and continuous in `β`, and
`∫ f(x*Jx, x) dμ(x) = ∫∫ f(δ⁻¹β, x) dl_β(x) dν(β)` for measurable `f ≥ 0`. So `l_β` lives on the
quadric `x*Jx = δ⁻¹β`, and the continuity makes the family unique at every `β`
(`TauCeti.HermitianPlace.IsDisintegration.unique`).

## Main definitions

* `TauCeti.HermitianPlace.quadricChart`, `TauCeti.HermitianPlace.quadricMeasure`: the chart of a
  quadric of a hyperbolic plane plus `T`, and the quadric measure.
* `TauCeti.HermitianPlace.IsDisintegration`: disintegration of a measure along a form.

## Main results

* `TauCeti.HermitianPlace.star_quadricChart_dotProduct_splitGram_mulVec`: the chart lands on the
  quadric over units.
* `TauCeti.HermitianPlace.lintegral_quadricMeasure`, `TauCeti.HermitianPlace.ae_quadricMeasure`:
  integration against the quadric measure, and its support.
* `TauCeti.HermitianPlace.exists_kernel_eq_quadricMeasure`: the quadric measures are an s-finite
  kernel in the skew level.
* `TauCeti.HermitianPlace.lintegral_splitGram_eq_lintegral_quadricMeasure`: for hermitian `T`,
  the disintegration integral formula for `TauCeti.HermitianPlace.quadricMeasure` along
  `TauCeti.splitGram 1 T`.
* `TauCeti.HermitianPlace.isDisintegration_quadricMeasure`: for hermitian `T`, the quadric
  measures disintegrate `volume` along `TauCeti.splitGram 1 T`.
* `TauCeti.HermitianPlace.IsDisintegration.map`: pushing a disintegration forward along a
  left-invertible matrix that pulls the form back.
* `TauCeti.HermitianPlace.IsDisintegration.map_withDensity`: the image of `f μ` under the form,
  read in the skew elements, has density `β ↦ ∫ f dl_β`.
* `TauCeti.HermitianPlace.IsDisintegration.integral_smul_comp_quadricIndex`: the integral of
  `f(x) φ(quadricIndex(x*Jx))` as an integral over the skew elements.
* `TauCeti.HermitianPlace.IsDisintegration.integrable_toReal_lintegral`: the fibre integrals are
  integrable over the skew elements, if `μ` is finite on compact sets.
* `TauCeti.HermitianPlace.IsDisintegration.regular`: the fibres of a disintegration are regular.
* `TauCeti.HermitianPlace.IsDisintegration.continuous_integral`: the integral of a continuous
  function of compact support against the fibre at `β` is continuous in `β`.
* `TauCeti.HermitianPlace.IsDisintegration.unique`: a measure has at most one disintegration
  along a form.
* `TauCeti.HermitianPlace.IsDisintegration.lintegral_eq_zero`,
  `TauCeti.HermitianPlace.IsDisintegration.ae_star_dotProduct_mulVec`: the member at `β` of a
  disintegration along `J` is carried by the quadric `x*Jx = δ⁻¹β`, for every `β`.

## References

The definitions and disintegration results (`quadricMeasure`, `IsDisintegration`,
`IsDisintegration.map`, `lintegral_splitGram_eq_lintegral_quadricMeasure`,
`isDisintegration_quadricMeasure`) follow
`New.Floors.Place.quadricMeasure`, `New.Floors.Place.IsDisintegration`,
`New.Floors.Place.IsDisintegration.map`, `New.Floors.Place.lintegral_form_eq_lintegral_flatChart`,
and `New.Floors.Place.isDisintegration_quadricMeasure` in the Lean project
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Measure/QuadricDisintegration.lean`. `IsDisintegration.ae_star_dotProduct_mulVec`
generalises `New.Floors.IntegralPlace.ae_normFiberMeasure_dotProduct_eq`, in
`src/New/Spanning/Frames/FiberMeasures.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0), which
descends from grh-lean, from the standard form to every `J`; the proof is different.
-/

public section

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] {ι : Type*} [Fintype ι]

/-! ### Quadric measures -/

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  (P : HermitianPlace A)

/-- The chart `(t, w, a) ↦ ((star t)⁻¹ τ (δ⁻¹β - w*Tw) + t a) e + w + t e'` of the quadric
`h(v, v) = δ⁻¹β` of a hyperbolic plane `(e, e')` plus `T`, with `(star t)⁻¹ = 0` when `star t`
is not a unit. -/
noncomputable def quadricChart (T : Matrix ι ι A) (β : skewAdjoint A)
    (p : A × (ι → A) × skewAdjoint A) : SplitIndex 1 ι → A :=
  Sum.elim (fun _ ↦ Ring.inverse (star p.1) * P.τ * (↑P.δ⁻¹ * β - star p.2.1 ⬝ᵥ T *ᵥ p.2.1) +
    p.1 * p.2.2) (Sum.elim p.2.1 fun _ ↦ p.1)

variable (T : Matrix ι ι A) (β : skewAdjoint A) (p : A × (ι → A) × skewAdjoint A)

@[simp]
theorem quadricChart_inl (a : Fin 1) : P.quadricChart T β p (.inl a) =
    Ring.inverse (star p.1) * P.τ * (↑P.δ⁻¹ * β - star p.2.1 ⬝ᵥ T *ᵥ p.2.1) + p.1 * p.2.2 :=
  (rfl)

@[simp]
theorem quadricChart_inr_inl (i : ι) : P.quadricChart T β p (.inr (.inl i)) = p.2.1 i := (rfl)

@[simp]
theorem quadricChart_inr_inr (a : Fin 1) : P.quadricChart T β p (.inr (.inr a)) = p.1 := (rfl)

/-- The chart lands on the quadric `h(v, v) = δ⁻¹β` over the units `t`, for hermitian `T`. -/
theorem star_quadricChart_dotProduct_splitGram_mulVec {T : Matrix ι ι A} (hT : T.IsHermitian) {p}
    (hp : IsUnit p.1) :
    star (P.quadricChart T β p) ⬝ᵥ splitGram 1 T *ᵥ P.quadricChart T β p = ↑P.δ⁻¹ * β := by
  obtain ⟨t, w, a⟩ := p
  have hr : star t * Ring.inverse (star t) = 1 := Ring.mul_inverse_cancel _ hp.star
  have hr' : star (Ring.inverse (star t)) * t = 1 := by simpa [mul_comm] using congrArg star hr
  have hc : star (↑P.δ⁻¹ * (β : A)) = ↑P.δ⁻¹ * β := by
    simp [skewAdjoint.star_val_eq, mul_comm]
  have ha : star (a : A) = -a := skewAdjoint.star_val_eq
  rw [star_dotProduct_splitGram_mulVec]
  simp only [quadricChart_inl, quadricChart_inr_inl, quadricChart_inr_inr, star_add, star_mul,
    star_sub, hc, hT.star_dotProduct_mulVec_comm, ha]
  linear_combination (↑P.δ⁻¹ * (β : A) - star w ⬝ᵥ T *ᵥ w) *
    (P.τ_add_star + star P.τ * hr' + P.τ * hr)

/-- The **quadric measure** of `h(v, v) = δ⁻¹β` for a hyperbolic plane plus `T`: the image of
`dt · dw · dν(a)` under `TauCeti.HermitianPlace.quadricChart`. -/
noncomputable def quadricMeasure : Measure (SplitIndex 1 ι → A) :=
  ((volume : Measure A).prod ((volume : Measure (ι → A)).prod P.ν)).map (P.quadricChart T β)

/-- The quadric measure is the image of `dt · dw · dν(a)` under the chart. -/
theorem quadricMeasure_def : P.quadricMeasure T β =
    ((volume : Measure A).prod ((volume : Measure (ι → A)).prod P.ν)).map (P.quadricChart T β) :=
  (rfl)

section Measurability

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

/-- Joint measurability of `TauCeti.HermitianPlace.quadricChart` in the skew level and chart
parameters. -/
theorem measurable_quadricChart_uncurry :
    Measurable fun q : skewAdjoint A × A × (ι → A) × skewAdjoint A ↦
      P.quadricChart T q.1 q.2 := by
  have hr : Measurable fun q : skewAdjoint A × A × (ι → A) × skewAdjoint A ↦
      Ring.inverse (star q.2.1) :=
    Ring.measurable_inverse.comp
      (continuous_star.comp (continuous_fst.comp continuous_snd)).measurable
  have hx : Continuous fun q : skewAdjoint A × A × (ι → A) × skewAdjoint A ↦
      ↑P.δ⁻¹ * (q.1 : A) - star q.2.2.1 ⬝ᵥ T *ᵥ q.2.2.1 := by fun_prop
  have ha : Continuous fun q : skewAdjoint A × A × (ι → A) × skewAdjoint A ↦
      q.2.1 * (q.2.2.2 : A) := by fun_prop
  refine measurable_pi_iff.2 fun i ↦ ?_
  rcases i with _ | i | _
  · exact ((hr.mul_const _).mul hx.measurable).add ha.measurable
  · exact ((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).measurable
  · exact (continuous_fst.comp continuous_snd).measurable

/-- The chart of a quadric is measurable. -/
theorem measurable_quadricChart : Measurable (P.quadricChart T β) :=
  (P.measurable_quadricChart_uncurry T).comp (measurable_const.prodMk measurable_id)

/-- For hermitian `T`, the quadric measure is carried by the quadric `h(v, v) = δ⁻¹β`. -/
theorem ae_quadricMeasure {T : Matrix ι ι A} (hT : T.IsHermitian) :
    ∀ᵐ v ∂P.quadricMeasure T β, star v ⬝ᵥ splitGram 1 T *ᵥ v = ↑P.δ⁻¹ * β := by
  have hs : MeasurableSet {v : SplitIndex 1 ι → A | star v ⬝ᵥ splitGram 1 T *ᵥ v = ↑P.δ⁻¹ * β} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [quadricMeasure_def, ae_map_iff (P.measurable_quadricChart T β).aemeasurable hs]
  exact (Measure.quasiMeasurePreserving_fst.ae P.ae_isUnit).mono fun p hp ↦
    P.star_quadricChart_dotProduct_splitGram_mulVec β hT hp

/-- The quadric measure of a measurable set is the measure of its preimage under the chart. -/
theorem quadricMeasure_apply {s : Set (SplitIndex 1 ι → A)} (hs : MeasurableSet s) :
    P.quadricMeasure T β s = ((volume : Measure A).prod ((volume : Measure (ι → A)).prod P.ν))
      (P.quadricChart T β ⁻¹' s) := by
  rw [quadricMeasure_def, Measure.map_apply (P.measurable_quadricChart T β) hs]

open ProbabilityTheory in
/-- The quadric measures are an s-finite kernel in the skew level `β`. -/
theorem exists_kernel_eq_quadricMeasure :
    ∃ q : Kernel (skewAdjoint A) (SplitIndex 1 ι → A),
      IsSFiniteKernel q ∧ ⇑q = P.quadricMeasure T := by
  have := P.isAddHaarMeasure_volume
  refine ⟨(Kernel.id ×ₖ Kernel.const _ ((volume : Measure A).prod
    ((volume : Measure (ι → A)).prod P.ν))).map fun r ↦ P.quadricChart T r.1 r.2,
    inferInstance, funext fun β ↦ ?_⟩
  rw [Kernel.map_id_prod_const_apply _ _ (P.measurable_quadricChart_uncurry T), quadricMeasure_def]

variable [(volume : Measure A).IsAddHaarMeasure]

/-- Integration against the quadric measure: `∫ f dl = ∫∫∫ f(chart(t, w, a)) dν(a) dw dt`. -/
theorem lintegral_quadricMeasure {f : (SplitIndex 1 ι → A) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂P.quadricMeasure T β =
      ∫⁻ t, ∫⁻ w, ∫⁻ a, f (P.quadricChart T β (t, w, a)) ∂P.ν ∂volume ∂volume := by
  have hfc : Measurable fun p ↦ f (P.quadricChart T β p) :=
    hf.comp (P.measurable_quadricChart T β)
  rw [quadricMeasure_def, lintegral_map hf (P.measurable_quadricChart T β),
    lintegral_prod _ hfc.aemeasurable]
  exact lintegral_congr fun t ↦ lintegral_prod _ (hfc.comp measurable_prodMk_left).aemeasurable

end Measurability

/-! ### Disintegrations along a form -/

/-- A family `(l_β)` of measures on `A^ι`, indexed by the skew elements `β`, **disintegrates** `μ`
along the matrix `J` if the integrals of every compactly supported continuous `f ≥ 0` against
`l_β` are finite and continuous in `β`, and `∫ f(x*Jx, x) dμ(x) = ∫∫ f(δ⁻¹β, x) dl_β(x) dν(β)`
for every measurable `f ≥ 0`. Then `l_β` lives on the quadric `x*Jx = δ⁻¹β`. -/
structure IsDisintegration (J : Matrix ι ι A) (μ : Measure (ι → A))
    (l : skewAdjoint A → Measure (ι → A)) : Prop where
  lintegral_lt_top (f : C_c(ι → A, ℝ≥0)) (β : skewAdjoint A) : ∫⁻ x, f x ∂l β < ∞
  continuous_lintegral (f : C_c(ι → A, ℝ≥0)) : Continuous fun β ↦ ∫⁻ x, f x ∂l β
  lintegral_eq (f : A × (ι → A) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (star x ⬝ᵥ J *ᵥ x, x) ∂μ = ∫⁻ β, ∫⁻ x, f (↑P.δ⁻¹ * β, x) ∂l β ∂P.ν

/-- The fibres of a disintegration are regular: the integrals of compactly supported continuous
functions against them are finite, so they are finite on compact sets. -/
theorem IsDisintegration.regular [PolishSpace A] [BorelSpace A] {J : Matrix ι ι A}
    {μ : Measure (ι → A)} {l : skewAdjoint A → Measure (ι → A)} (hl : P.IsDisintegration J μ l)
    (β : skewAdjoint A) : (l β).Regular :=
  have := isFiniteMeasureOnCompacts_of_lintegral_lt_top fun f ↦ hl.lintegral_lt_top f β
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- A continuous function of compact support is integrable against each fibre of a
disintegration. -/
theorem IsDisintegration.integrable_of_hasCompactSupport [PolishSpace A] [BorelSpace A]
    {E : Type*} [NormedAddCommGroup E] {J : Matrix ι ι A} {μ : Measure (ι → A)}
    {l : skewAdjoint A → Measure (ι → A)} (hl : P.IsDisintegration J μ l) {f : (ι → A) → E}
    (hf : Continuous f) (hs : HasCompactSupport f) (β : skewAdjoint A) : Integrable f (l β) :=
  have := hl.regular P β
  hf.integrable_of_hasCompactSupport hs

/-- For a continuous real function `u` of compact support, the integral of `u⁺` against the fibre
at `β` of a disintegration is finite and continuous in `β`. -/
theorem IsDisintegration.continuous_toReal_lintegral {J : Matrix ι ι A} {μ : Measure (ι → A)}
    {l : skewAdjoint A → Measure (ι → A)} (hl : P.IsDisintegration J μ l) {u : (ι → A) → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u) :
    Continuous fun β ↦ (∫⁻ x, ENNReal.ofReal (u x) ∂l β).toReal := by
  let g : C_c(ι → A, ℝ≥0) := ⟨⟨fun x ↦ (u x).toNNReal, by fun_prop⟩,
    hs.comp_left Real.toNNReal_zero⟩
  exact (hl.continuous_lintegral g).ennreal_toReal fun β ↦ (hl.lintegral_lt_top g β).ne

/-- For a continuous complex function `f` of compact support, the integral of `f` against the fibre
at `β` of a disintegration is continuous in `β`. -/
theorem IsDisintegration.continuous_integral [PolishSpace A] [BorelSpace A] {J : Matrix ι ι A}
    {μ : Measure (ι → A)} {l : skewAdjoint A → Measure (ι → A)} (hl : P.IsDisintegration J μ l)
    {f : (ι → A) → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous fun β ↦ ∫ x, f x ∂l β := by
  -- Split `f` into real and imaginary parts, and each of these into positive and negative parts.
  have real_part (φ : ℂ →L[ℝ] ℝ) : Continuous fun β ↦ φ (∫ x, f x ∂l β) := by
    have hu : Continuous (φ ∘ f) := φ.continuous.comp hf
    have hus : HasCompactSupport (φ ∘ f) := hs.comp_left φ.map_zero
    refine ((hl.continuous_toReal_lintegral P hu hus).sub
      (hl.continuous_toReal_lintegral P hu.neg hus.neg)).congr fun β ↦ ?_
    rw [← φ.integral_comp_comm (hl.integrable_of_hasCompactSupport P hf hs β)]
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (hl.integrable_of_hasCompactSupport P hu hus β)).symm
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((real_part Complex.reCLM).prodMk (real_part Complex.imCLM))

/-- **Disintegrations are unique**: two families that disintegrate the same measure along the
same form agree at every skew element. -/
theorem IsDisintegration.unique [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    {J : Matrix ι ι A} {μ : Measure (ι → A)} {l l' : skewAdjoint A → Measure (ι → A)}
    (hl : P.IsDisintegration J μ l) (hl' : P.IsDisintegration J μ l') : l = l' := by
  have := hl.regular
  have := hl'.regular
  exact eq_of_continuous_lintegral_of_disintegration hl.continuous_lintegral
    hl'.continuous_lintegral (fun _ hF ↦ P.lintegral_quadricIndex hl.lintegral_eq hF)
    (fun _ hF ↦ P.lintegral_quadricIndex hl'.lintegral_eq hF)

/-- A compactly supported continuous `f ≥ 0` whose support does not meet the quadric `x*Jx = δ⁻¹β`
has integral zero against the member at `β` of a disintegration along `J`. -/
theorem IsDisintegration.lintegral_eq_zero [ContinuousStar A] [T2Space A]
    [SecondCountableTopology A] [BorelSpace A] {J : Matrix ι ι A} {μ : Measure (ι → A)}
    {l : skewAdjoint A → Measure (ι → A)} (hl : P.IsDisintegration J μ l) {β : skewAdjoint A}
    {f : C_c(ι → A, ℝ≥0)} (hf : ∀ x ∈ tsupport f, star x ⬝ᵥ J *ᵥ x ≠ ↑P.δ⁻¹ * β) :
    ∫⁻ x, f x ∂l β = 0 := by
  have := P.isAddHaarMeasure_ν
  let q : (ι → A) → A := fun x ↦ star x ⬝ᵥ J *ᵥ x
  have hq : Continuous q :=
    continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)
  -- the values of the form on the support of `f` stay away from `δ⁻¹β`
  let C : Set A := q '' tsupport f
  have hC : IsClosed C := (f.hasCompactSupport.isCompact.image hq).isClosed
  let W : Set (skewAdjoint A) := {γ | (↑P.δ⁻¹ * γ : A) ∉ C}
  have hW : IsOpen W := hC.isOpen_compl.preimage (by fun_prop)
  have hβ : β ∈ W := fun ⟨x, hx, hxβ⟩ ↦ hf x hx hxβ
  let g : skewAdjoint A → ℝ≥0∞ := fun γ ↦ ∫⁻ x, f x ∂l γ
  have hg : Continuous g := hl.continuous_lintegral f
  -- so the integral of `f` vanishes for almost every parameter in the open set `W`
  have h_int : ∫⁻ γ, W.indicator g γ ∂P.ν = 0 := by
    have h := hl.lintegral_eq (fun p ↦ Cᶜ.indicator 1 p.1 * f p.2)
      (((measurable_one.indicator hC.measurableSet.compl).comp measurable_fst).mul (by fun_prop))
    have h_left (x : ι → A) : Cᶜ.indicator (1 : A → ℝ≥0∞) (q x) * f x = 0 := by
      by_cases hx : x ∈ tsupport f
      · simp [C, Set.mem_image_of_mem q hx]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have h_right (γ : skewAdjoint A) :
        ∫⁻ x, Cᶜ.indicator (1 : A → ℝ≥0∞) (↑P.δ⁻¹ * γ) * f x ∂l γ = W.indicator g γ := by
      by_cases hγ : (↑P.δ⁻¹ * γ : A) ∈ C <;> simp [W, g, hγ]
    simpa only [q, h_left, h_right, lintegral_zero, eq_comm] using h
  have h_ae : g =ᵐ[P.ν.restrict W] 0 := (lintegral_eq_zero_iff hg.measurable).1
    ((lintegral_indicator hW.measurableSet _).symm.trans h_int)
  -- and by continuity for every parameter in `W`
  exact Measure.eqOn_open_of_ae_eq h_ae hW hg.continuousOn continuousOn_const hβ

/-- The members of a disintegration along `J` are carried by the quadrics of `J`: for **every** skew
`β`, almost every `x` for `l β` satisfies `x*Jx = δ⁻¹β`. -/
theorem IsDisintegration.ae_star_dotProduct_mulVec [ContinuousStar A] [T2Space A]
    [SecondCountableTopology A] [BorelSpace A] {J : Matrix ι ι A} {μ : Measure (ι → A)}
    {l : skewAdjoint A → Measure (ι → A)} (hl : P.IsDisintegration J μ l) (β : skewAdjoint A) :
    ∀ᵐ x ∂l β, star x ⬝ᵥ J *ᵥ x = ↑P.δ⁻¹ * β := by
  have := polishSpace_of_weaklyLocallyCompactSpace A
  have := hl.regular P β
  have h_open : IsOpen {x : ι → A | ¬ star x ⬝ᵥ J *ᵥ x = ↑P.δ⁻¹ * β} :=
    isOpen_ne_fun (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id))
      continuous_const
  exact ae_iff.2 (h_open.measure_eq_zero_of_forall_lintegral_eq_zero fun f hf ↦
    hl.lintegral_eq_zero P fun x hx ↦ hf hx)

/-- If `M` has a left inverse `L` and pulls the form `J` back to `T`, then the pushforwards of a
disintegration `(l_β)` of `μ` along `T` disintegrate `μ.map M.mulVec` along `J`. -/
theorem IsDisintegration.map [T2Space A] [SecondCountableTopology A] [BorelSpace A] [DecidableEq ι]
    {κ : Type*} [Fintype κ] {T : Matrix ι ι A} {J : Matrix κ κ A} {M : Matrix κ ι A}
    {L : Matrix ι κ A} {μ : Measure (ι → A)} {l : skewAdjoint A → Measure (ι → A)}
    (hl : P.IsDisintegration T μ l) (hJ : Mᴴ * J * M = T) (hL : L * M = 1) :
    P.IsDisintegration J (μ.map M.mulVec) fun β ↦ (l β).map M.mulVec := by
  have hMcont : Continuous M.mulVec := continuous_const.matrix_mulVec continuous_id
  have hLcont : Continuous L.mulVec := continuous_const.matrix_mulVec continuous_id
  have h_emb : Topology.IsClosedEmbedding M.mulVec :=
    Function.LeftInverse.isClosedEmbedding (f := L.mulVec) (fun x ↦ by simp [hL]) hLcont hMcont
  have h_form (x : ι → A) : star (M *ᵥ x) ⬝ᵥ J *ᵥ M *ᵥ x = star x ⬝ᵥ T *ᵥ x := by
    rw [← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec, hJ]
  let pull (f : C_c(κ → A, ℝ≥0)) : C_c(ι → A, ℝ≥0) :=
    f.comp ⟨⟨M.mulVec, hMcont⟩, h_emb.tendsto_cocompact⟩
  refine ⟨fun f β ↦ ?_, fun f ↦ ?_, fun f hf ↦ ?_⟩
  · simpa [pull, h_emb.measurableEmbedding.lintegral_map] using hl.lintegral_lt_top (pull f) β
  · simpa [pull, h_emb.measurableEmbedding.lintegral_map] using hl.continuous_lintegral (pull f)
  · simp only [h_emb.measurableEmbedding.lintegral_map, h_form]
    exact hl.lintegral_eq (fun p ↦ f (p.1, M *ᵥ p.2))
      (hf.comp (measurable_fst.prodMk (hMcont.measurable.comp measurable_snd)))

/-! ### The image of a measure under the form -/

section Image

variable [ContinuousStar A] [SecondCountableTopology A] [BorelSpace A] {P}
  {E : Type*} [NormedAddCommGroup E] {J : Matrix ι ι A} {μ : Measure (ι → A)}
  {l : skewAdjoint A → Measure (ι → A)}

variable (P J) in
private theorem measurable_quadricIndex_form :
    Measurable fun x : ι → A ↦ P.quadricIndex (star x ⬝ᵥ J *ᵥ x) :=
  P.measurable_quadricIndex.comp
    (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)).measurable

/-- **The density of the form.** If `(l_β)` disintegrates `μ` along `x ↦ x*Jx`, then for a
measurable `f ≥ 0` the image of `f μ` under the form, read in the skew elements, has density
`β ↦ ∫ f dl_β` with respect to `ν`. -/
theorem IsDisintegration.map_withDensity (hl : P.IsDisintegration J μ l) {f : (ι → A) → ℝ≥0∞}
    (hf : Measurable f) :
    (μ.withDensity f).map (fun x ↦ P.quadricIndex (star x ⬝ᵥ J *ᵥ x)) =
      P.ν.withDensity fun β ↦ ∫⁻ x, f x ∂l β := by
  have hq := measurable_quadricIndex_form P J
  ext s hs
  have h := P.lintegral_quadricIndex hl.lintegral_eq (G := fun p ↦ s.indicator 1 p.1 * f p.2)
    (((measurable_one.indicator hs).comp measurable_fst).mul (hf.comp measurable_snd))
  rw [Measure.map_apply hq hs, withDensity_apply _ (hq hs), withDensity_apply _ hs,
    ← lintegral_indicator (hq hs), ← lintegral_indicator hs]
  calc _ = _ := lintegral_congr fun x ↦ by
        by_cases hx : P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ s <;> simp [Set.indicator, hx]
    _ = _ := h
    _ = _ := lintegral_congr fun β ↦ by by_cases hβ : β ∈ s <;> simp [hβ]

/-- If `(l_β)` disintegrates `μ` along `x ↦ x*Jx`, then `∫ f(x) φ(quadricIndex(x*Jx)) dμ(x)`, for
`f ≥ 0` continuous with compact support and `φ` a function on the skew elements, is the integral
over the skew elements of `φ(β) ∫ f dl_β`. For hermitian `J` the skew element `quadricIndex(x*Jx)`
is `δ x*Jx`. -/
theorem IsDisintegration.integral_smul_comp_quadricIndex [NormedSpace ℝ E]
    (hl : P.IsDisintegration J μ l) (f : C_c(ι → A, ℝ≥0)) {φ : skewAdjoint A → E}
    (hφ : StronglyMeasurable φ) :
    ∫ x, (f x : ℝ) • φ (P.quadricIndex (star x ⬝ᵥ J *ᵥ x)) ∂μ =
      ∫ β, (∫⁻ x, f x ∂l β).toReal • φ β ∂P.ν := by
  have hf : Measurable fun x ↦ (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  rw [← integral_withDensity_eq_integral_toReal_smul (hl.continuous_lintegral f).measurable
      (ae_of_all _ (hl.lintegral_lt_top f)), ← hl.map_withDensity hf,
    integral_map (measurable_quadricIndex_form P J).aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
  simp

omit [ContinuousStar A] in
/-- The fibre integrals `β ↦ ∫ f dl_β` of a continuous `f ≥ 0` with compact support are integrable
over the skew elements, if `μ` is finite on compact sets. -/
theorem IsDisintegration.integrable_toReal_lintegral [IsFiniteMeasureOnCompacts μ]
    (hl : P.IsDisintegration J μ l) (f : C_c(ι → A, ℝ≥0)) :
    Integrable (fun β ↦ (∫⁻ x, f x ∂l β).toReal) P.ν := by
  have hf : Measurable fun x ↦ (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hint : Integrable (fun x ↦ (f x : ℝ)) μ :=
    (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_left NNReal.coe_zero)
  refine integrable_toReal_of_lintegral_ne_top
    (hl.continuous_lintegral f).measurable.aemeasurable ?_
  rw [← hl.lintegral_eq (fun p ↦ f p.2) (hf.comp measurable_snd)]
  simpa using hint.lintegral_lt_top.ne

end Image

/-! ### Disintegration integral formula for quadric measures -/

section QuadricDisintegration

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

private theorem lintegral_form_eq_lintegral_quadricChart {T : Matrix ι ι A} (hT : T.IsHermitian)
    {f : A × (SplitIndex 1 ι → A) → ℝ≥0∞} (t : Aˣ) (w : ι → A)
    (hG : Measurable fun s : A ↦
      let v : SplitIndex 1 ι → A := Sum.elim (fun _ ↦ s) (Sum.elim w fun _ ↦ (t : A))
      f (star v ⬝ᵥ splitGram 1 T *ᵥ v, v)) :
    (∫⁻ s : A,
      let v : SplitIndex 1 ι → A := Sum.elim (fun _ ↦ s) (Sum.elim w fun _ ↦ (t : A))
      f (star v ⬝ᵥ splitGram 1 T *ᵥ v, v)) =
      ∫⁻ β : skewAdjoint A, ∫⁻ a : skewAdjoint A,
        f (↑P.δ⁻¹ * β, P.quadricChart T β (t, w, a)) ∂P.ν ∂P.ν := by
  have h_point (β a : skewAdjoint A) :
      Sum.elim (fun _ ↦ (↑(star t)⁻¹ : A) * (P.skewSplitEquiv
        (β, (IsSelfAdjoint.mul_star_self (t : A)).mulSkewAdjoint a) -
        P.τ * (star w ⬝ᵥ T *ᵥ w))) (Sum.elim w fun _ ↦ (t : A)) =
        P.quadricChart T β (t, w, a) := by
    ext i
    rcases i with _ | i | _
    · simp only [Sum.elim_inl, quadricChart_inl, skewSplitEquiv_apply,
        IsSelfAdjoint.coe_mulSkewAdjoint, ← Units.coe_star, Ring.inverse_unit]
      linear_combination (t : A) * (a : A) * Units.inv_mul (star t)
    · simp
    · simp
  rw [P.lintegral_eq_lintegral_skewSplit hG t (P.τ * (star w ⬝ᵥ T *ᵥ w))]
  refine lintegral_congr fun β ↦ lintegral_congr fun a ↦ ?_
  simp only [h_point,
    P.star_quadricChart_dotProduct_splitGram_mulVec β hT (p := (↑t, w, a)) t.isUnit]

/-- For hermitian `T`, integrating `f (star x ⬝ᵥ splitGram 1 T *ᵥ x, x)` against `volume` on
`SplitIndex 1 ι → A` equals integrating `f (P.δ⁻¹ * β, x)` against `P.quadricMeasure T β` and
then `P.ν`. -/
theorem lintegral_splitGram_eq_lintegral_quadricMeasure {T : Matrix ι ι A} (hT : T.IsHermitian)
    {f : A × (SplitIndex 1 ι → A) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : SplitIndex 1 ι → A, f (star x ⬝ᵥ splitGram 1 T *ᵥ x, x) =
      ∫⁻ β : skewAdjoint A, ∫⁻ x, f (↑P.δ⁻¹ * β, x) ∂P.quadricMeasure T β ∂P.ν := by
  have := P.isAddHaarMeasure_volume
  have h_unit : ∀ᵐ p : A × (ι → A), IsUnit p.1 := Measure.quasiMeasurePreserving_fst.ae P.ae_isUnit
  let Φ (x : SplitIndex 1 ι → A) : ℝ≥0∞ := f (star x ⬝ᵥ splitGram 1 T *ᵥ x, x)
  have hΦ : Measurable Φ :=
    hf.comp (((continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)).prodMk
      continuous_id).measurable)
  have hfiber_meas : Measurable fun q : (A × (ι → A)) × skewAdjoint A ↦
      ∫⁻ a : skewAdjoint A, f (↑P.δ⁻¹ * q.2, P.quadricChart T q.2 (q.1.1, q.1.2, a)) ∂P.ν :=
    (hf.comp ((measurable_const_mul _ |>.comp (measurable_subtypeVal.comp
      (measurable_snd.comp measurable_fst))).prodMk
      ((P.measurable_quadricChart_uncurry T).comp
        ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
              measurable_snd)))))).lintegral_prod_right'
  calc ∫⁻ x, Φ x
      = ∫⁻ r : A × A × (ι → A),
          Φ (Sum.elim (fun _ ↦ r.1) (Sum.elim r.2.2 fun _ ↦ r.2.1)) :=
        (volume_preserving_sumFinOne.lintegral_comp hΦ).symm
    _ = ∫⁻ p : A × (ι → A), ∫⁻ s : A,
          Φ (Sum.elim (fun _ ↦ s) (Sum.elim p.2 fun _ ↦ p.1)) :=
        lintegral_prod_symm' _ (hΦ.comp volume_preserving_sumFinOne.measurable)
    _ = ∫⁻ p : A × (ι → A), ∫⁻ β : skewAdjoint A, ∫⁻ a : skewAdjoint A,
          f (↑P.δ⁻¹ * β, P.quadricChart T β (p.1, p.2, a)) ∂P.ν ∂P.ν :=
        lintegral_congr_ae (h_unit.mono fun ⟨p1, w⟩ hp ↦ by
          obtain ⟨t, rfl⟩ := hp
          exact P.lintegral_form_eq_lintegral_quadricChart hT t w
            ((hΦ.comp volume_preserving_sumFinOne.measurable).comp
              (measurable_prodMk_right (y := ((t : A), w)))))
    _ = ∫⁻ β : skewAdjoint A, ∫⁻ p : A × (ι → A), ∫⁻ a : skewAdjoint A,
          f (↑P.δ⁻¹ * β, P.quadricChart T β (p.1, p.2, a)) ∂P.ν ∂volume ∂P.ν :=
        lintegral_lintegral_swap hfiber_meas.aemeasurable
    _ = ∫⁻ β : skewAdjoint A, ∫⁻ x, f (↑P.δ⁻¹ * β, x) ∂P.quadricMeasure T β ∂P.ν := by
        refine lintegral_congr fun β ↦ ?_
        rw [P.lintegral_quadricMeasure T β (f := fun x ↦ f (↑P.δ⁻¹ * β, x))
            (hf.comp measurable_prodMk_left), Measure.volume_eq_prod]
        exact lintegral_prod _ (hfiber_meas.comp (measurable_prodMk_right (y := β))).aemeasurable

end QuadricDisintegration

section QuadricDisintegrationComplete

variable [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A]

private theorem lintegral_iSup_quadricChart_mem_lt_top (T : Matrix ι ι A)
    {K : Set (SplitIndex 1 ι → A)} (hK : IsCompact K) :
    ∫⁻ p : A × (ι → A), ⨆ β : skewAdjoint A,
      P.ν {a : skewAdjoint A | P.quadricChart T β (p.1, p.2, a) ∈ K} < ∞ := by
  have := P.isAddHaarMeasure_volume
  obtain ⟨g, hg_int, hg⟩ := P.exists_locallyIntegrable
  let C : Set A :=
    (fun q : ((SplitIndex 1 ι → A) × (SplitIndex 1 ι → A)) ×
        ((SplitIndex 1 ι → A) × (SplitIndex 1 ι → A)) ↦
      P.τ * ↑P.δ⁻¹ * (q.1.1 (.inl 0) - q.2.1 (.inl 0)) +
        (q.1.2 (.inl 0) - q.2.2 (.inl 0))) '' ((K ×ˢ K) ×ˢ (K ×ˢ K))
  have hC : IsCompact C := (((hK.prod hK).prod (hK.prod hK)).image (by fun_prop))
  let M : ℝ≥0 := NNReal.sqrt (volume C).toNNReal
  have hM : volume C = (M : ℝ≥0∞) ^ 2 := by
    rw [← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_toNNReal hC.measure_ne_top]
  let K₁ : Set A := (fun v : SplitIndex 1 ι → A ↦ v (.inr (.inr 0))) '' K
  let K₂ : Set (ι → A) := (fun v : SplitIndex 1 ι → A ↦ fun i ↦ v (.inr (.inl i))) '' K
  have hK₁ : IsCompact K₁ := hK.image (continuous_apply _)
  have hK₂ : IsCompact K₂ := hK.image (continuous_pi fun _ ↦ continuous_apply _)
  have h_fin : ∫⁻ p : A × (ι → A), (K₁ ×ˢ K₂).indicator (fun p ↦ ‖g p.1‖ₑ * M) p < ∞ := by
    rw [lintegral_indicator (hK₁.isClosed.measurableSet.prod hK₂.isClosed.measurableSet),
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul (hg_int.aestronglyMeasurable.eNorm.restrict) aemeasurable_const,
      setLIntegral_const]
    exact ENNReal.mul_lt_top (hg_int.integrableOn_isCompact hK₁).hasFiniteIntegral
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hK₂.measure_lt_top)
  refine (lintegral_mono_ae ?_).trans_lt h_fin
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.ae_isUnit] with p hp
  refine iSup_le fun β ↦ ?_
  let x (a : skewAdjoint A) : SplitIndex 1 ι → A := P.quadricChart T β (p.1, p.2, a)
  rcases Set.eq_empty_or_nonempty {a | x a ∈ K} with h_empty | ⟨a₀, ha₀⟩
  · simp [x, h_empty]
  · have hpK : p ∈ K₁ ×ˢ K₂ :=
      ⟨⟨x a₀, ha₀, by simp [x]⟩, ⟨x a₀, ha₀, by ext i; simp [x]⟩⟩
    have hgu : (distribHaarChar A hp.unit : ℝ≥0∞)⁻¹ ≤ ‖g p.1‖ₑ ^ 2 := by
      rw [← ENNReal.coe_inv distribHaarChar_pos.ne', eNorm_eq_nnNorm, ← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.2 (by simpa [IsUnit.unit_spec] using hg hp.unit)
    rw [Set.indicator_of_mem hpK, ← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, ← hM]
    refine (P.ν_sq_le_of_sub_mem hp.unit (a₀, a₀) fun a ha ↦ ?_).trans (mul_le_mul_left hgu _)
    refine ⟨((x a.1, x a.2), (x a₀, x a₀)), ⟨ha, ⟨ha₀, ha₀⟩⟩, ?_⟩
    simp only [x, quadricChart_inl, skewSplitEquiv_apply, Prod.fst_sub, Prod.snd_sub,
      AddSubgroup.coe_sub, IsUnit.unit_spec]
    ring

omit [T2Space A] [SecondCountableTopology A] [BorelSpace A] in
private theorem exists_proj_quadricChart (T : Matrix ι ι A) {p : A × (ι → A)} (hp : IsUnit p.1) :
    ∃ π : (SplitIndex 1 ι → A) → skewAdjoint A, Continuous π ∧
      ∀ β a : skewAdjoint A, π (P.quadricChart T β (p.1, p.2, a)) = a := by
  obtain ⟨t, ht⟩ := hp
  let c : A := Ring.inverse (star p.1) * P.τ * (star p.2 ⬝ᵥ T *ᵥ p.2)
  refine ⟨fun x ↦ (P.skewSplitEquiv.symm ((↑t⁻¹ : A) * (x (.inl 0) + c))).2,
    continuous_snd.comp (P.skewSplitEquiv.symm.continuous.comp
      (continuous_const.mul ((continuous_apply _).add continuous_const))), fun β a ↦ ?_⟩
  have harg : (↑t⁻¹ : A) * (P.quadricChart T β (p.1, p.2, a) (.inl 0) + c) =
      P.skewSplitEquiv ((IsSelfAdjoint.mul_star_self (↑t⁻¹ : A)).mulSkewAdjoint β, a) := by
    simp only [quadricChart_inl, c, ← ht, Ring.inverse_star, Ring.inverse_unit,
      skewSplitEquiv_apply, IsSelfAdjoint.coe_mulSkewAdjoint]
    linear_combination (a : A) * Units.inv_mul t
  dsimp only
  rw [harg, P.skewSplitEquiv.symm_apply_apply]

private theorem continuous_lintegral_quadricChart_fiber (T : Matrix ι ι A)
    (f : C_c(SplitIndex 1 ι → A, ℝ≥0)) (p : A × (ι → A)) :
    Continuous fun β : skewAdjoint A ↦
      ∫⁻ a : skewAdjoint A, f (P.quadricChart T β (p.1, p.2, a)) ∂P.ν := by
  by_cases hp : IsUnit p.1
  · obtain ⟨π, hπ_cont, hπ⟩ := P.exists_proj_quadricChart T hp
    have hK : IsCompact (π '' tsupport f) := f.hasCompactSupport.image hπ_cont
    obtain ⟨C, hC⟩ := (f.hasCompactSupport.isCompact_range f.continuous).bddAbove
    let bound : skewAdjoint A → ℝ≥0∞ := (π '' tsupport f).indicator fun _ ↦ (C : ℝ≥0∞)
    have hbound_fin : ∫⁻ a, bound a ∂P.ν ≠ ∞ := by
      rw [lintegral_indicator hK.isClosed.measurableSet, setLIntegral_const]
      exact (ENNReal.mul_lt_top ENNReal.coe_lt_top hK.measure_lt_top).ne
    have hle (β a : skewAdjoint A) : (f (P.quadricChart T β (p.1, p.2, a)) : ℝ≥0∞) ≤ bound a := by
      by_cases ha : a ∈ π '' tsupport f
      · simpa [bound, ha] using ENNReal.coe_le_coe.2 (hC ⟨_, rfl⟩)
      · have hnot : P.quadricChart T β (p.1, p.2, a) ∉ tsupport f := fun hmem ↦
          ha ⟨_, hmem, hπ β a⟩
        simp [bound, ha, image_eq_zero_of_notMem_tsupport hnot]
    have h_chart : Continuous fun q : skewAdjoint A × skewAdjoint A ↦
        P.quadricChart T q.1 (p.1, p.2, q.2) := by
      refine continuous_pi fun i ↦ ?_
      rcases i with _ | i | _
      · simp only [quadricChart_inl]; fun_prop
      · simp only [quadricChart_inr_inl]; exact continuous_const
      · simp only [quadricChart_inr_inr]; exact continuous_const
    refine continuous_iff_continuousAt.2 fun β₀ ↦
      tendsto_lintegral_filter_of_dominated_convergence bound
        (.of_forall fun β ↦ ((ENNReal.continuous_coe.comp f.continuous).comp
          (h_chart.comp (continuous_const.prodMk continuous_id))).measurable)
        (.of_forall fun β ↦ .of_forall (hle β)) hbound_fin
        (.of_forall fun a ↦ ((ENNReal.continuous_coe.comp f.continuous).comp
          (h_chart.comp (continuous_id.prodMk continuous_const))).continuousAt)
  · have hinv : Ring.inverse (star p.1) = 0 :=
      Ring.inverse_non_unit _ fun h ↦ hp (by simpa using h.star)
    have hconst (β a : skewAdjoint A) :
        P.quadricChart T β (p.1, p.2, a) = P.quadricChart T 0 (p.1, p.2, a) := by
      ext i; rcases i with _ | i | _ <;> simp [hinv]
    simp_rw [hconst]
    exact continuous_const

omit [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] in
private theorem lintegral_quadricChart_le_iSup (T : Matrix ι ι A)
    (f : C_c(SplitIndex 1 ι → A, ℝ≥0)) :
    ∃ C : ℝ≥0, ∀ β : skewAdjoint A, ∀ p : A × (ι → A),
      ∫⁻ a : skewAdjoint A, f (P.quadricChart T β (p.1, p.2, a)) ∂P.ν ≤
        (C : ℝ≥0∞) * ⨆ γ : skewAdjoint A,
          P.ν {a | P.quadricChart T γ (p.1, p.2, a) ∈ tsupport f} := by
  obtain ⟨C, hC⟩ := (f.hasCompactSupport.isCompact_range f.continuous).bddAbove
  refine ⟨C, fun β p ↦ ?_⟩
  let S (γ : skewAdjoint A) : Set (skewAdjoint A) :=
    {a | P.quadricChart T γ (p.1, p.2, a) ∈ tsupport f}
  calc ∫⁻ a, f (P.quadricChart T β (p.1, p.2, a)) ∂P.ν
      = ∫⁻ a in S β, f (P.quadricChart T β (p.1, p.2, a)) ∂P.ν :=
        (setLIntegral_eq_of_support_subset
          (f := fun a ↦ (f (P.quadricChart T β (p.1, p.2, a)) : ℝ≥0∞)) fun a ha ↦
          subset_tsupport (f := f) (by simpa [Function.mem_support] using ha)).symm
    _ ≤ ∫⁻ _ in S β, (C : ℝ≥0∞) ∂P.ν :=
        lintegral_mono fun a ↦ ENNReal.coe_le_coe.2 (hC ⟨_, rfl⟩)
    _ ≤ (C : ℝ≥0∞) * ⨆ γ, P.ν (S γ) := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (le_iSup (fun γ ↦ P.ν (S γ)) β) _

/-- For hermitian `T`, the quadric measures `TauCeti.HermitianPlace.quadricMeasure` disintegrate
`volume` on `SplitIndex 1 ι → A` along `TauCeti.splitGram 1 T`. -/
theorem isDisintegration_quadricMeasure {T : Matrix ι ι A} (hT : T.IsHermitian) :
    P.IsDisintegration (splitGram 1 T) volume (P.quadricMeasure T) := by
  have := P.isAddHaarMeasure_volume
  have := polishSpace_of_weaklyLocallyCompactSpace A
  have hmeas (f : C_c(SplitIndex 1 ι → A, ℝ≥0)) (β : skewAdjoint A) :
      Measurable (fun p : A × (ι → A) ↦
        ∫⁻ a : skewAdjoint A, (f (P.quadricChart T β (p.1, p.2, a)) : ℝ≥0∞) ∂P.ν) :=
    (((ENNReal.continuous_coe.comp f.continuous).measurable.comp
      (P.measurable_quadricChart T β)).comp
      MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  have hprod (f : C_c(SplitIndex 1 ι → A, ℝ≥0)) (β : skewAdjoint A) :
      ∫⁻ x, (f x : ℝ≥0∞) ∂P.quadricMeasure T β =
        ∫⁻ p : A × (ι → A), ∫⁻ a, (f (P.quadricChart T β (p.1, p.2, a)) : ℝ≥0∞) ∂P.ν := by
    rw [P.lintegral_quadricMeasure T β (f := fun x ↦ (f x : ℝ≥0∞))
        (ENNReal.continuous_coe.comp f.continuous).measurable,
      Measure.volume_eq_prod, ← lintegral_prod _ (hmeas f β).aemeasurable]
  have hbound (f : C_c(SplitIndex 1 ι → A, ℝ≥0)) :
      ∃ bound : A × (ι → A) → ℝ≥0∞, (∫⁻ p, bound p < ∞) ∧
        ∀ β p, ∫⁻ a : skewAdjoint A, (f (P.quadricChart T β (p.1, p.2, a)) : ℝ≥0∞) ∂P.ν ≤
          bound p := by
    obtain ⟨C, hC⟩ := P.lintegral_quadricChart_le_iSup T f
    refine ⟨fun p ↦ (C : ℝ≥0∞) * ⨆ γ, P.ν {a | P.quadricChart T γ (p.1, p.2, a) ∈ tsupport f},
      ?_, hC⟩
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (P.lintegral_iSup_quadricChart_mem_lt_top T f.hasCompactSupport)
  refine ⟨fun f β ↦ ?_, fun f ↦ ?_, fun f hf ↦
    P.lintegral_splitGram_eq_lintegral_quadricMeasure hT hf⟩
  · obtain ⟨bound, hfin, hle⟩ := hbound f
    rw [hprod f β]
    exact (lintegral_mono (hle β)).trans_lt hfin
  · obtain ⟨bound, hfin, hle⟩ := hbound f
    refine continuous_iff_continuousAt.2 fun β₀ ↦ ?_
    simp_rw [hprod f]
    exact tendsto_lintegral_filter_of_dominated_convergence bound (.of_forall (hmeas f))
      (.of_forall fun β ↦ .of_forall (hle β)) hfin.ne
      (.of_forall fun p ↦ (P.continuous_lintegral_quadricChart_fiber T f p).continuousAt)

end QuadricDisintegrationComplete

end TauCeti.HermitianPlace
