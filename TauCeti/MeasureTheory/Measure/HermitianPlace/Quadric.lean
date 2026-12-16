/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Basic
public import TauCeti.Topology.Algebra.Star.SkewAdjoint
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.Integral.CompactlySupported
import TauCeti.MeasureTheory.Measure.Disintegration.Continuous
import TauCeti.MeasureTheory.Measure.Haar.DistribChar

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
* `TauCeti.HermitianPlace.lintegral_splitGram_eq_lintegral_quadricMeasure`: for hermitian `T`,
  the disintegration integral formula for `TauCeti.HermitianPlace.quadricMeasure` along
  `TauCeti.splitGram 1 T`.
* `TauCeti.HermitianPlace.IsDisintegration.map`: pushing a disintegration forward along a
  left-invertible matrix that pulls the form back.
* `TauCeti.HermitianPlace.IsDisintegration.regular`: the fibres of a disintegration are regular.
* `TauCeti.HermitianPlace.IsDisintegration.unique`: a measure has at most one disintegration
  along a form.

## References

The definitions and disintegration results (`quadricMeasure`, `IsDisintegration`,
`IsDisintegration.map`, `lintegral_splitGram_eq_lintegral_quadricMeasure`) follow
`New.Floors.Place.quadricMeasure`, `New.Floors.Place.IsDisintegration`,
`New.Floors.Place.IsDisintegration.map`, `New.Floors.Place.lintegral_form_eq_lintegral_flatChart`,
and the integral identity of `New.Floors.Place.isDisintegration_quadricMeasure` in the Lean project
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Measure/QuadricDisintegration.lean`.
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

/-- **Disintegrations are unique**: two families that disintegrate the same measure along the
same form agree at every skew element. -/
theorem IsDisintegration.unique [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    {J : Matrix ι ι A} {μ : Measure (ι → A)} {l l' : skewAdjoint A → Measure (ι → A)}
    (hl : P.IsDisintegration J μ l) (hl' : P.IsDisintegration J μ l') : l = l' := by
  have := hl.regular
  have := hl'.regular
  -- The skew element `β` with `δ⁻¹β = c`, read off measurably from `c` through a measurable
  -- retraction `r` of `A` onto the skew elements.
  obtain ⟨r, hr, hr_id⟩ := TauCeti.isClosed_skewAdjoint.measurableSet.exists_measurable_proj
    ⟨0, zero_mem (skewAdjoint A)⟩
  set π : A → skewAdjoint A := fun c ↦ r (↑P.δ * c)
  have hπ : Measurable π := hr.comp (measurable_const_mul _)
  have hπδ (β : skewAdjoint A) : π (↑P.δ⁻¹ * β) = β := by
    simpa only [π, Units.mul_inv_cancel_left] using hr_id β
  have key (m : skewAdjoint A → Measure (ι → A)) (hm : P.IsDisintegration J μ m)
      (F : skewAdjoint A × (ι → A) → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ x, F (π (star x ⬝ᵥ J *ᵥ x), x) ∂μ = ∫⁻ β, ∫⁻ x, F (β, x) ∂m β ∂P.ν := by
    simpa [hπδ] using hm.lintegral_eq (fun p ↦ F (π p.1, p.2)) (hF.comp (hπ.prodMap measurable_id))
  exact eq_of_continuous_lintegral_of_disintegration hl.continuous_lintegral
    hl'.continuous_lintegral (key l hl) (key l' hl')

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
    ⟨f.toContinuousMap.comp ⟨M.mulVec, hMcont⟩, f.hasCompactSupport.comp_isClosedEmbedding h_emb⟩
  refine ⟨fun f β ↦ ?_, fun f ↦ ?_, fun f hf ↦ ?_⟩
  · simpa [pull, h_emb.measurableEmbedding.lintegral_map] using hl.lintegral_lt_top (pull f) β
  · simpa [pull, h_emb.measurableEmbedding.lintegral_map] using hl.continuous_lintegral (pull f)
  · simp only [h_emb.measurableEmbedding.lintegral_map, h_form]
    exact hl.lintegral_eq (fun p ↦ f (p.1, M *ᵥ p.2))
      (hf.comp (measurable_fst.prodMk (hMcont.measurable.comp measurable_snd)))

/-! ### Quadric measures disintegrate volume -/

section QuadricDisintegration

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

omit [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
private theorem measurePreserving_splitIndexOne [SigmaFinite (volume : Measure A)] :
    MeasurePreserving
      (fun r : A × A × (ι → A) ↦
        (Sum.elim (fun _ : Fin 1 ↦ r.1) (Sum.elim r.2.2 fun _ : Fin 1 ↦ r.2.1) :
          SplitIndex 1 ι → A))
      volume volume := by
  have h₁ := (volume_preserving_funUnique (Fin 1) A).symm
  have h₂ := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ Fin 1 ↦ A
  have h₃ := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : SplitIndex 1 ι ↦ A
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  convert (h₃.comp (h₁.prod (h₂.comp ((MeasurePreserving.id _).prod h₁)))).comp
    ((MeasurePreserving.id _).prod Measure.measurePreserving_swap) using 1
  ext r i
  rcases i with a | i | a <;> simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

private theorem lintegral_quadricMeasure_prod (T : Matrix ι ι A)
    {F : (SplitIndex 1 ι → A) → ℝ≥0∞} (hF : Measurable F) (β : skewAdjoint A) :
    ∫⁻ x, F x ∂P.quadricMeasure T β =
      ∫⁻ p : A × (ι → A), ∫⁻ a : skewAdjoint A, F (P.quadricChart T β (p.1, p.2, a)) ∂P.ν := by
  have := P.isAddHaarMeasure_volume
  have hm : Measurable fun q : (A × (ι → A)) × skewAdjoint A ↦
      F (P.quadricChart T β (q.1.1, q.1.2, q.2)) :=
    (hF.comp (P.measurable_quadricChart T β)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [P.lintegral_quadricMeasure T β hF, Measure.volume_eq_prod,
    ← lintegral_prod (fun p : A × (ι → A) ↦ ∫⁻ a, F (P.quadricChart T β (p.1, p.2, a)) ∂P.ν)
      hm.lintegral_prod_right'.aemeasurable]

omit [PolishSpace A] in
private theorem lintegral_eq_lintegral_skewSplit [T2Space A] [SecondCountableTopology A]
    {G : A → ℝ≥0∞} (hG : Measurable G) (t : Aˣ) (shift : A) :
    ∫⁻ y, G y = ∫⁻ β : skewAdjoint A, ∫⁻ a : skewAdjoint A,
      G ((↑(star t)⁻¹ : A) * (P.skewSplitEquiv
        (β, ⟨((t * star t : Aˣ) : A) * a,
          by simp [skewAdjoint.mem_iff, Units.coe_star, mul_comm]⟩) - shift)) ∂P.ν ∂P.ν := by
  have := P.isAddHaarMeasure_volume
  let starInv : Aˣ := (star t)⁻¹
  let s (β a : skewAdjoint A) : A := (starInv : A) * (P.skewSplitEquiv (β, a) - shift)
  let scale : skewAdjoint A → skewAdjoint A := fun a ↦
    ⟨((t * star t : Aˣ) : A) * a, by simp [skewAdjoint.mem_iff, Units.coe_star, mul_comm]⟩
  have hscale_meas : Measurable scale :=
    ((continuous_const.mul continuous_subtypeVal).subtype_mk _).measurable
  have hs_meas : Measurable fun p : skewAdjoint A × skewAdjoint A ↦ s p.1 p.2 :=
    (continuous_const.mul (P.skewSplitEquiv.continuous.sub continuous_const)).measurable
  have hGs : Measurable fun y : A ↦ G ((starInv : A) * (y - shift)) :=
    hG.comp (continuous_const.mul (continuous_id.sub continuous_const)).measurable
  calc ∫⁻ y, G y
      = (distribHaarChar A starInv : ℝ≥0∞) * ∫⁻ y, G ((starInv : A) * (y - shift)) := by
        rw [lintegral_sub_right_eq_self (fun y ↦ G ((starInv : A) * y)) shift]
        have h := lintegral_map hG (continuous_const_smul starInv).measurable (μ := volume)
        rw [Measure.map_smul_eq_inv_distribHaarChar_smul, lintegral_smul_measure, ENNReal.smul_def,
          smul_eq_mul, ENNReal.coe_inv distribHaarChar_pos.ne'] at h
        simp only [Units.smul_def, smul_eq_mul] at h
        rw [← h, ← mul_assoc, ENNReal.mul_inv_cancel
          (ENNReal.coe_ne_zero.2 distribHaarChar_pos.ne') ENNReal.coe_ne_top, one_mul]
    _ = (distribHaarChar A starInv : ℝ≥0∞) * ∫⁻ a, ∫⁻ β, G (s β a) ∂P.ν ∂P.ν := by
        rw [← P.measurePreserving_skewSplitEquiv.lintegral_comp hGs]
        exact congrArg _ (lintegral_prod_symm
          (fun p : skewAdjoint A × skewAdjoint A ↦ G (s p.1 p.2))
          (hG.comp hs_meas).aemeasurable)
    _ = ∫⁻ a, ∫⁻ β, G (s β (scale a)) ∂P.ν ∂P.ν := by
        have hinner : Measurable fun a : skewAdjoint A ↦ ∫⁻ β, G (s β a) ∂P.ν :=
          (hG.comp (hs_meas.comp measurable_swap)).lintegral_prod_right'
        have hchar : (distribHaarChar A (t * star t) : ℝ≥0∞) ^ (-(1 / 2 : ℝ)) =
            (distribHaarChar A starInv : ℝ≥0∞) := by
          have hst : distribHaarChar A (star t) = distribHaarChar A t := by simp
          have hmul : (distribHaarChar A (t * star t) : ℝ≥0∞) = (distribHaarChar A t : ℝ≥0∞) ^ 2 :=
            by rw [map_mul, hst, ENNReal.coe_mul, sq]
          rw [hmul, ← ENNReal.rpow_natCast_mul]
          norm_num
          rw [ENNReal.rpow_neg_one, ← ENNReal.coe_inv distribHaarChar_pos.ne', ← hst, ← map_inv]
        have hstep := lintegral_map hinner hscale_meas (μ := P.ν)
        rw [P.map_mul_ν (t * star t) (by simp [mul_comm]), lintegral_smul_measure, smul_eq_mul,
          hchar] at hstep
        exact hstep
    _ = ∫⁻ β, ∫⁻ a, G (s β (scale a)) ∂P.ν ∂P.ν :=
        lintegral_lintegral_swap
          (hG.comp (hs_meas.comp
            (measurable_snd.prodMk (hscale_meas.comp measurable_fst)))).aemeasurable

private theorem lintegral_form_eq_lintegral_quadricChart {T : Matrix ι ι A} (hT : T.IsHermitian)
    {f : A × (SplitIndex 1 ι → A) → ℝ≥0∞} (hf : Measurable f) (t : Aˣ) (w : ι → A) :
    (∫⁻ s : A,
      let v : SplitIndex 1 ι → A := Sum.elim (fun _ ↦ s) (Sum.elim w fun _ ↦ (t : A))
      f (star v ⬝ᵥ splitGram 1 T *ᵥ v, v)) =
      ∫⁻ β : skewAdjoint A, ∫⁻ a : skewAdjoint A,
        f (↑P.δ⁻¹ * β, P.quadricChart T β (t, w, a)) ∂P.ν ∂P.ν := by
  let v (s : A) : SplitIndex 1 ι → A := Sum.elim (fun _ ↦ s) (Sum.elim w fun _ ↦ (t : A))
  let G (s : A) : ℝ≥0∞ := f (star (v s) ⬝ᵥ splitGram 1 T *ᵥ v s, v s)
  have hG : Measurable G := by
    have hv : Continuous v := continuous_pi fun i ↦ by
      rcases i with _ | i | _
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    exact hf.comp ((((continuous_star.comp hv).dotProduct
      (continuous_const.matrix_mulVec hv)).prodMk hv).measurable)
  have h_point (β a : skewAdjoint A) :
      v ((↑(star t)⁻¹ : A) * (P.skewSplitEquiv
        (β, ⟨((t * star t : Aˣ) : A) * a,
          by simp [skewAdjoint.mem_iff, Units.coe_star, mul_comm]⟩) -
        P.τ * (star w ⬝ᵥ T *ᵥ w))) = P.quadricChart T β (t, w, a) := by
    ext i
    rcases i with _ | i | _
    · simp only [v, Sum.elim_inl, quadricChart_inl, skewSplitEquiv_apply,
        Units.val_mul, ← Units.coe_star, Ring.inverse_unit]
      linear_combination (t : A) * (a : A) * Units.inv_mul (star t)
    · simp [v]
    · simp [v]
  rw [P.lintegral_eq_lintegral_skewSplit hG t (P.τ * (star w ⬝ᵥ T *ᵥ w))]
  refine lintegral_congr fun β ↦ lintegral_congr fun a ↦ ?_
  simp only [G, h_point,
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
        (measurePreserving_splitIndexOne.lintegral_comp hΦ).symm
    _ = ∫⁻ p : A × (ι → A), ∫⁻ s : A,
          Φ (Sum.elim (fun _ ↦ s) (Sum.elim p.2 fun _ ↦ p.1)) :=
        lintegral_prod_symm' _ (hΦ.comp measurePreserving_splitIndexOne.measurable)
    _ = ∫⁻ p : A × (ι → A), ∫⁻ β : skewAdjoint A, ∫⁻ a : skewAdjoint A,
          f (↑P.δ⁻¹ * β, P.quadricChart T β (p.1, p.2, a)) ∂P.ν ∂P.ν :=
        lintegral_congr_ae (h_unit.mono fun p hp ↦
          P.lintegral_form_eq_lintegral_quadricChart hT hf hp.unit p.2)
    _ = ∫⁻ β : skewAdjoint A, ∫⁻ p : A × (ι → A), ∫⁻ a : skewAdjoint A,
          f (↑P.δ⁻¹ * β, P.quadricChart T β (p.1, p.2, a)) ∂P.ν ∂volume ∂P.ν :=
        lintegral_lintegral_swap hfiber_meas.aemeasurable
    _ = ∫⁻ β : skewAdjoint A, ∫⁻ x, f (↑P.δ⁻¹ * β, x) ∂P.quadricMeasure T β ∂P.ν :=
        lintegral_congr fun β ↦
          (P.lintegral_quadricMeasure_prod T
            (hf.comp (measurable_const.prodMk measurable_id)) β).symm

end QuadricDisintegration

end TauCeti.HermitianPlace
