/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Iic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.VectorMeasure.DistributionFunction
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.MeasureTheory.VectorMeasure.Operations
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Topology.Order.Cadlag

/-!
# The Lebesgue-Stieltjes integral up to a point

Let `ι` be a linear order with a bottom element `⊥`, for instance `ℕ` or `ℝ≥0`, let `f : ι → F` be a
right-continuous function of locally bounded variation with values in a Banach space, and let
`B : E →L[ℝ] F →L[ℝ] G` be a continuous bilinear map. This file defines the Lebesgue-Stieltjes
integral `∫_{(⊥, t]} B (v s) (df s)` of a function `v : ι → E` against `f`, as a function of the
upper bound `t`, and develops its basic theory. Applied to each path of a process of finite
variation, it gives the pathwise integral against that process.

The measure `df` need not have finite variation on `ι`, so the integral up to `t` is taken against
the vector measure `TauCeti.stieltjesMeasureIic f t` of `f` stopped at `t`. The index need not be
densely ordered: on `ℕ` the integral is the sum `∑ k ∈ (0, n], B (v k) (f k - f (k - 1))`.

## Main definitions

* `TauCeti.stieltjesIntegral B v f t`: the integral of `v` over `(⊥, t]` against
  `TauCeti.stieltjesMeasureIic f t`, paired by `B`.

## Main results

* `LocallyBoundedVariationOn.stieltjesIntegral_indicator_Ioc`,
  `LocallyBoundedVariationOn.stieltjesIntegral_const` and
  `LocallyBoundedVariationOn.stieltjesIntegral_indicator_bot_add_sum_indicator_Ioc`: integrals of
  step functions.
* `ContinuousLinearMap.stieltjesIntegral_comp_right_eq_stieltjesIntegral_comp`: exchanging
  continuous linear maps on the integrator and on the integrand. Its consequences include
  `ContinuousLinearMap.stieltjesIntegral_continuousLinearMap_comp` and
  `ContinuousLinearMap.stieltjesIntegral_continuousLinearMap_comp_right` (composing the integrand,
  respectively the integrator, with a continuous linear map),
  `ContinuousLinearMap.stieltjesIntegral_apply_comp_right` and
  `BoundedVariationOn.stieltjesIntegral_apply_smul_const` (integrators with values in a space of
  continuous linear maps, such as a dual space, paired with the integrand by evaluation).
* `TauCeti.norm_stieltjesIntegral_le`: the norm of the integral is at most `‖B‖` times the integral
  of `‖v‖` against the variation of `df`.
* `TauCeti.tendsto_stieltjesIntegral_of_dominated_convergence` and
  `LocallyBoundedVariationOn.tendstoUniformlyOn_stieltjesIntegral_of_dominated_convergence`:
  dominated convergence, at a point and uniformly on `Iic T`.
* `TauCeti.stieltjesIntegral_comp_min` and
  `LocallyBoundedVariationOn.stieltjesIntegral_indicator_Iic`: stopping `f` at `a`, or multiplying
  `v` by the indicator of `Iic a`, stops the integral at `a`.
* `LocallyBoundedVariationOn.isCadlag_stieltjesIntegral`,
  `LocallyBoundedVariationOn.locallyBoundedVariationOn_stieltjesIntegral` and
  `LocallyBoundedVariationOn.eVariationOn_stieltjesIntegral_Icc_le`: the integral is a càdlàg
  function of `t`, of locally bounded variation, with an explicit bound on its variation.
* `LocallyBoundedVariationOn.stieltjesMeasureIic_stieltjesIntegral`: the Stieltjes vector measure of
  the integral is the vector measure with density `v` with respect to `df`.
* `Monotone.stieltjesIntegral_eq_setIntegral`: against a nondecreasing real function, the
  integral is the Bochner integral with respect to the positive Stieltjes measure.
* `TauCeti.stieltjesIntegral_nat`: the integral on `ℕ`.

## Implementation

The integral is over `(⊥, t]`, so that it vanishes at `⊥` for every `f`. For a right-continuous `f`
the measure does not charge `⊥`, so that this is also the integral over the whole order
(`LocallyBoundedVariationOn.stieltjesIntegral_eq_integral`).

Integrability of `v` is `MeasureTheory.VectorMeasure.Integrable`, that is Bochner integrability with
respect to the variation. In particular `E` is not assumed to be separable.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §2 and §15.1.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/StieltjesIntegral.lean` by Rémy Degenne, declaration
`stieltjesIntegral` and the lemmas about it, including
`stieltjesIntegral_continuousLinearMap_comp`, `stieltjesIntegral_continuousLinearMap_comp_right`,
`stieltjesIntegral_apply_comp_right` and `stieltjesIntegral_apply_smul_const`, but except those on
jumps and on associativity. Here the convergence theorems are stated along countably generated
filters, and the identities for continuous linear maps only require the integrand to be integrable
up to `t`. The convergence theorems at a point, the linearity in `f`, `stieltjesIntegral_comp_min`
and the identities which compose the integrator with a continuous linear map do not assume that `f`
is right-continuous; the uniform convergence theorem does.
-/

public section

open Filter Function MeasureTheory MeasureTheory.VectorMeasure Set TauCeti
open scoped ENNReal Topology

variable {ι E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B C : E →L[ℝ] F →L[ℝ] G} {f g : ι → F} {v w : ι → E} {s t T a b : ι}

namespace TauCeti

/-- The Lebesgue-Stieltjes integral `∫_{(⊥, t]} B (v s) (df s)` of `v : ι → E` against `f : ι → F`,
paired by a continuous bilinear map `B`. It is the integral of `v` over `(⊥, t]` against the
Stieltjes vector measure `TauCeti.stieltjesMeasureIic f t` of `f` up to `t`. It is `0` if `v` is not
integrable. -/
noncomputable def stieltjesIntegral (B : E →L[ℝ] F →L[ℝ] G) (v : ι → E) (f : ι → F) (t : ι) : G :=
  ∫ᵛ s in Ioc ⊥ t, v s ∂[B; stieltjesMeasureIic f t]

/-- The Stieltjes integral is an integral over `(⊥, t]` against a vector measure. -/
theorem stieltjesIntegral_def (B : E →L[ℝ] F →L[ℝ] G) (v : ι → E) (f : ι → F) (t : ι) :
    stieltjesIntegral B v f t = ∫ᵛ s in Ioc ⊥ t, v s ∂[B; stieltjesMeasureIic f t] :=
  (rfl)

/-- The Stieltjes integral vanishes at the bottom element. -/
@[simp]
theorem stieltjesIntegral_bot : stieltjesIntegral B v f ⊥ = 0 := by
  simp [stieltjesIntegral]

/-- The Stieltjes integral is zero when the integrand is not integrable over `(⊥, t]`. -/
theorem stieltjesIntegral_undef
    (h : ¬ ((stieltjesMeasureIic f t).restrict (Ioc ⊥ t)).Integrable v) :
    stieltjesIntegral B v f t = 0 :=
  integral_undef h

/-! ### Linearity in the integrand and in the bilinear map -/

/-- The Stieltjes integral of the zero function is zero. -/
@[simp]
theorem stieltjesIntegral_zero_left : stieltjesIntegral B (0 : ι → E) f t = 0 := by
  simp [stieltjesIntegral]

/-- The Stieltjes integral up to `t` only depends on the values of the integrand on `(⊥, t]`. -/
theorem stieltjesIntegral_congr (h : EqOn v w (Ioc ⊥ t)) :
    stieltjesIntegral B v f t = stieltjesIntegral B w f t :=
  setIntegral_congr_fun h

/-- The Stieltjes integral up to `t` only depends on the integrand up to equality almost everywhere
on `(⊥, t]` for the variation of `df`. -/
theorem stieltjesIntegral_congr_ae
    (h : v =ᵐ[(stieltjesMeasureIic f t).variation.restrict (Ioc ⊥ t)] w) :
    stieltjesIntegral B v f t = stieltjesIntegral B w f t :=
  setIntegral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).1 h)

/-- The Stieltjes integral is additive in the integrand. -/
theorem stieltjesIntegral_add (hv : (stieltjesMeasureIic f t).Integrable v)
    (hw : (stieltjesMeasureIic f t).Integrable w) :
    stieltjesIntegral B (v + w) f t = stieltjesIntegral B v f t + stieltjesIntegral B w f t :=
  integral_add hv.restrict hw.restrict

/-- The Stieltjes integral of `-v` is the opposite of that of `v`. -/
@[simp]
theorem stieltjesIntegral_neg : stieltjesIntegral B (-v) f t = -stieltjesIntegral B v f t :=
  integral_neg _ _ _

/-- The Stieltjes integral of a difference is the difference of the integrals. -/
theorem stieltjesIntegral_sub (hv : (stieltjesMeasureIic f t).Integrable v)
    (hw : (stieltjesMeasureIic f t).Integrable w) :
    stieltjesIntegral B (v - w) f t = stieltjesIntegral B v f t - stieltjesIntegral B w f t :=
  integral_sub hv.restrict hw.restrict

/-- The Stieltjes integral commutes with scalar multiplication of the integrand. -/
@[simp]
theorem stieltjesIntegral_const_smul (c : ℝ) :
    stieltjesIntegral B (c • v) f t = c • stieltjesIntegral B v f t :=
  integral_smul _ _ _ c

/-- The Stieltjes integral of a finite sum is the sum of the integrals. -/
theorem stieltjesIntegral_finsetSum {κ : Type*} (S : Finset κ) {v : κ → ι → E}
    (hv : ∀ i ∈ S, (stieltjesMeasureIic f t).Integrable (v i)) :
    stieltjesIntegral B (fun s ↦ ∑ i ∈ S, v i s) f t = ∑ i ∈ S, stieltjesIntegral B (v i) f t :=
  integral_finsetSum S fun i hi ↦ (hv i hi).restrict

/-- The Stieltjes integral of `s ↦ c s • y`, for a real function `c` and a fixed vector `y`, is
`B y (∫ c df)`. -/
theorem stieltjesIntegral_smul_const [CompleteSpace G] {c : ι → ℝ}
    (hc : (stieltjesMeasureIic f t).Integrable c) (y : E) :
    stieltjesIntegral B (fun s ↦ c s • y) f t =
      B y (stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) c f t) := by
  have hc' := hc.restrict (s := Ioc ⊥ t)
  have h : (fun s ↦ c s • y) = fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ y (c s) := by
    ext s
    simp
  rw [stieltjesIntegral, stieltjesIntegral, continuousLinearMap_apply_integral hc', h,
    integral_continuousLinearMap_comp hc']
  congr 1
  ext x
  simp

/-- The Stieltjes integral for the zero bilinear map is zero. -/
@[simp]
theorem stieltjesIntegral_zero_cbm :
    stieltjesIntegral (0 : E →L[ℝ] F →L[ℝ] G) v f t = 0 :=
  integral_zero_cbm _ _

/-- The Stieltjes integral is additive in the bilinear map. -/
theorem stieltjesIntegral_add_cbm (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral (B + C) v f t = stieltjesIntegral B v f t + stieltjesIntegral C v f t :=
  integral_add_cbm hv.restrict

/-- The Stieltjes integral for `-B` is the opposite of that for `B`. -/
@[simp]
theorem stieltjesIntegral_neg_cbm : stieltjesIntegral (-B) v f t = -stieltjesIntegral B v f t :=
  integral_neg_cbm

/-- The Stieltjes integral for a difference of bilinear maps is the difference of the integrals. -/
theorem stieltjesIntegral_sub_cbm (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral (B - C) v f t = stieltjesIntegral B v f t - stieltjesIntegral C v f t :=
  integral_sub_cbm hv.restrict

/-- The Stieltjes integral commutes with scalar multiplication of the bilinear map. -/
@[simp]
theorem stieltjesIntegral_const_smul_cbm (c : ℝ) :
    stieltjesIntegral (c • B) v f t = c • stieltjesIntegral B v f t :=
  integral_smul_cbm c v

/-! ### Linearity in the integrator -/

/-- The Stieltjes integral up to `t` only depends on the values of the integrator on `Iic t`. -/
theorem stieltjesIntegral_congr_right (h : EqOn f g (Iic t)) :
    stieltjesIntegral B v f t = stieltjesIntegral B v g t := by
  rw [stieltjesIntegral, stieltjesMeasureIic_congr h, stieltjesIntegral]

/-- The Stieltjes integral against a constant function is zero. -/
@[simp]
theorem stieltjesIntegral_const_right (c : F) : stieltjesIntegral B v (fun _ ↦ c) t = 0 := by
  simp [stieltjesIntegral]

/-- The Stieltjes integral against the zero function is zero. -/
@[simp]
theorem stieltjesIntegral_zero_right : stieltjesIntegral B v (0 : ι → F) t = 0 :=
  stieltjesIntegral_const_right 0

/-- The Stieltjes integral against `-f` is the opposite of the integral against `f`. -/
@[simp]
theorem stieltjesIntegral_neg_right :
    stieltjesIntegral B v (-f) t = -stieltjesIntegral B v f t := by
  rw [stieltjesIntegral, stieltjesMeasureIic_neg, restrict_neg, integral_neg_vectorMeasure,
    stieltjesIntegral]

/-- The Stieltjes integral commutes with scalar multiplication of the integrator. -/
@[simp]
theorem stieltjesIntegral_const_smul_right (c : ℝ) :
    stieltjesIntegral B v (c • f) t = c • stieltjesIntegral B v f t := by
  rw [stieltjesIntegral, stieltjesMeasureIic_const_smul, restrict_smul,
    integral_smul_vectorMeasure, stieltjesIntegral]

/-- Adding a constant to the integrator does not change the Stieltjes integral. -/
@[simp]
theorem stieltjesIntegral_add_const_right (c : F) :
    stieltjesIntegral B v (fun s ↦ f s + c) t = stieltjesIntegral B v f t := by
  rw [stieltjesIntegral, stieltjesMeasureIic_add_const, stieltjesIntegral]

/-- The Stieltjes integral up to `t` against `f` stopped at `a` is the integral against `f` up to
`min t a`. -/
theorem stieltjesIntegral_comp_min (B : E →L[ℝ] F →L[ℝ] G) (v : ι → E) (f : ι → F) (a t : ι) :
    stieltjesIntegral B v (fun s ↦ f (min s a)) t = stieltjesIntegral B v f (min t a) := by
  rw [stieltjesIntegral, stieltjesMeasureIic_comp_min, ← restrict_Iic_stieltjesMeasureIic,
    restrict_restrict _ measurableSet_Ioc measurableSet_Iic, Ioc_inter_Iic,
    min_eq_right (min_le_left t a), stieltjesIntegral]

/-! ### Bounds and convergence theorems -/

/-- The norm of the Stieltjes integral is at most `‖B‖` times the integral of `‖v‖` against the
variation of `df`. -/
theorem norm_stieltjesIntegral_le :
    ‖stieltjesIntegral B v f t‖ ≤
      ‖B‖ * ∫ x in Ioc ⊥ t, ‖v x‖ ∂(stieltjesMeasureIic f t).variation := by
  rw [stieltjesIntegral, ← variation_restrict measurableSet_Ioc]
  exact norm_integral_le_integral_norm

/-- The extended norm of the Stieltjes integral is at most `‖B‖ₑ` times the lower integral of `‖v‖ₑ`
against the variation of `df`. -/
theorem eNorm_stieltjesIntegral_le :
    ‖stieltjesIntegral B v f t‖ₑ ≤
      ‖B‖ₑ * ∫⁻ x in Ioc ⊥ t, ‖v x‖ₑ ∂(stieltjesMeasureIic f t).variation :=
  eNorm_setIntegral_le_lintegral_eNorm

/-- **Dominated convergence theorem** for the Stieltjes integral. The hypotheses only concern the
functions on `(⊥, t]`. -/
theorem tendsto_stieltjesIntegral_of_dominated_convergence {κ : Type*} {l : Filter κ}
    [l.IsCountablyGenerated] {V : κ → ι → E} (bound : ι → ℝ)
    (hV_meas : ∀ᶠ n in l,
      AEStronglyMeasurable (V n) ((stieltjesMeasureIic f t).variation.restrict (Ioc ⊥ t)))
    (h_le : ∀ᶠ n in l,
      ∀ᵐ x ∂(stieltjesMeasureIic f t).variation.restrict (Ioc ⊥ t), ‖V n x‖ ≤ bound x)
    (h_bound : Integrable bound ((stieltjesMeasureIic f t).variation.restrict (Ioc ⊥ t)))
    (h_lim : ∀ᵐ x ∂(stieltjesMeasureIic f t).variation.restrict (Ioc ⊥ t),
      Tendsto (V · x) l (𝓝 (v x))) :
    Tendsto (fun n ↦ stieltjesIntegral B (V n) f t) l (𝓝 (stieltjesIntegral B v f t)) := by
  rw [← variation_restrict measurableSet_Ioc] at h_bound h_lim
  simp only [← variation_restrict measurableSet_Ioc] at hV_meas h_le
  exact tendsto_integral_filter_of_dominated_convergence bound hV_meas h_le h_bound h_lim

/-- **Bounded convergence theorem** for the Stieltjes integral. The hypotheses only concern the
functions on `(⊥, t]`. -/
theorem tendsto_stieltjesIntegral_of_norm_le {κ : Type*} {l : Filter κ} [l.IsCountablyGenerated]
    {V : κ → ι → E}
    (hV : ∀ᶠ n in l,
      AEStronglyMeasurable (V n) ((stieltjesMeasureIic f t).variation.restrict (Ioc ⊥ t)))
    {K : ℝ} (hK : ∀ᶠ n in l, ∀ s ∈ Ioc ⊥ t, ‖V n s‖ ≤ K)
    (h_lim : ∀ s ∈ Ioc ⊥ t, Tendsto (V · s) l (𝓝 (v s))) :
    Tendsto (fun n ↦ stieltjesIntegral B (V n) f t) l (𝓝 (stieltjesIntegral B v f t)) := by
  have h_var := variation_restrict (μ := stieltjesMeasureIic f t)
    (measurableSet_Ioc (a := ⊥) (b := t))
  have : IsFiniteMeasure ((stieltjesMeasureIic f t).restrict (Ioc ⊥ t)).variation := by
    rw [h_var]
    infer_instance
  refine tendsto_integral_filter_of_norm_le_const ?_ ⟨K, ?_⟩ ?_ <;> rw [h_var]
  · exact hV
  · exact hK.mono fun n hn ↦ ae_restrict_of_forall_mem measurableSet_Ioc hn
  · exact ae_restrict_of_forall_mem measurableSet_Ioc h_lim

end TauCeti

/-! ### Continuous linear maps -/

namespace ContinuousLinearMap

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']

/-- A continuous linear map applied to the integrand can be moved into the bilinear map:
`∫ B (L ∘ v, df) = ∫ (B ∘ L) (v, df)`. -/
theorem stieltjesIntegral_continuousLinearMap_comp (B : E →L[ℝ] F →L[ℝ] G)
    (L : E' →L[ℝ] E) {v : ι → E'} (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral B (fun s ↦ L (v s)) f t = stieltjesIntegral (B ∘L L) v f t := by
  rw [stieltjesIntegral_def, stieltjesIntegral_def]
  exact integral_continuousLinearMap_comp hv.restrict

/-- Exchanging continuous linear maps on the integrator and on the integrand: if
`B (L x) z = B' x (M z)`, then `∫ B' (v, d(M ∘ f)) = ∫ B (L ∘ v, df)`. No right continuity is
needed. -/
theorem stieltjesIntegral_comp_right_eq_stieltjesIntegral_comp (L : E' →L[ℝ] E) (M : F →L[ℝ] F')
    {B' : E' →L[ℝ] F' →L[ℝ] G} (hB : ∀ x z, B (L x) z = B' x (M z)) {v : ι → E'}
    (hf : BoundedVariationOn (fun s ↦ f (min s t)) univ)
    (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral B' v (fun s ↦ M (f s)) t = stieltjesIntegral B (fun s ↦ L (v s)) f t := by
  by_cases hG : CompleteSpace G
  swap
  · rw [stieltjesIntegral_def, stieltjesIntegral_def,
      VectorMeasure.integral_of_not_completeSpace hG,
      VectorMeasure.integral_of_not_completeSpace hG]
  have h : (mapRangeL M (stieltjesMeasureIic f t)).restrict (Ioc ⊥ t) =
      mapRangeL M ((stieltjesMeasureIic f t).restrict (Ioc ⊥ t)) := by
    simp only [mapRangeL_eq_mapRange, restrict_mapRange]
  rw [stieltjesIntegral_def, stieltjesIntegral_def,
    hf.stieltjesMeasureIic_continuousLinearMap_comp M, h]
  exact (map_integral_comp_eq_integral_mapRangeL _ hv.restrict L M (.id ℝ G) hB).symm

/-- A continuous linear map applied to the integrator can be moved into the bilinear map:
`∫ B (v, d(M ∘ f)) = ∫ B' (v, df)`, where `B' x y = B x (M y)`. No right continuity is needed. -/
theorem stieltjesIntegral_continuousLinearMap_comp_right (B : E →L[ℝ] F' →L[ℝ] G)
    (M : F →L[ℝ] F') {v : ι → E} (hf : BoundedVariationOn (fun s ↦ f (min s t)) univ)
    (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral B v (fun s ↦ M (f s)) t =
      stieltjesIntegral (M.precomp G ∘L B) v f t :=
  (ContinuousLinearMap.id ℝ E).stieltjesIntegral_comp_right_eq_stieltjesIntegral_comp M
    (B := M.precomp G ∘L B) (fun _ _ ↦ by simp) hf hv

/-- For an integrator `A` with values in a space of continuous linear maps, paired with the
integrand by evaluation, `∫ v d(A ∘ L) = ∫ (L ∘ v) dA`. -/
theorem stieltjesIntegral_apply_comp_right {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {A : ι → E →L[ℝ] W} (L : E' →L[ℝ] E) {v : ι → E'}
    (hA : BoundedVariationOn (fun s ↦ A (min s t)) univ)
    (hv : (stieltjesMeasureIic A t).Integrable v) :
    stieltjesIntegral (ContinuousLinearMap.apply ℝ W) v (fun s ↦ A s ∘L L) t =
      stieltjesIntegral (ContinuousLinearMap.apply ℝ W) (fun s ↦ L (v s)) A t := by
  simpa only [precomp_apply] using
    L.stieltjesIntegral_comp_right_eq_stieltjesIntegral_comp (L.precomp W)
      (B := ContinuousLinearMap.apply ℝ W) (B' := ContinuousLinearMap.apply ℝ W)
      (fun _ _ ↦ by simp) hA hv

end ContinuousLinearMap

namespace BoundedVariationOn

/-- For a fixed vector `y`, integrating `s ↦ φ s • y` against `df` is integrating the real function
`φ` against `d(s ↦ B y (f s))`. No right continuity is needed. -/
theorem stieltjesIntegral_smul_const_eq_stieltjesIntegral_comp [CompleteSpace G] {φ : ι → ℝ}
    (hf : BoundedVariationOn (fun s ↦ f (min s t)) univ)
    (hφ : (stieltjesMeasureIic f t).Integrable φ) (y : E) :
    stieltjesIntegral B (fun s ↦ φ s • y) f t =
      stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) φ (fun s ↦ B y (f s)) t := by
  have h := (ContinuousLinearMap.toSpanSingleton ℝ y)
    |>.stieltjesIntegral_comp_right_eq_stieltjesIntegral_comp (B y) (B := B)
      (B' := ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ by simp) hf hφ
  simpa only [ContinuousLinearMap.toSpanSingleton_apply] using h.symm

/-- For an integrator `A` with values in a space of continuous linear maps and a fixed vector `y`,
integrating `s ↦ φ s • y` against `dA` is integrating the real function `φ` against
`d(s ↦ A s y)`. -/
theorem stieltjesIntegral_apply_smul_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {A : ι → E →L[ℝ] W} {φ : ι → ℝ}
    (hA : BoundedVariationOn (fun s ↦ A (min s t)) univ)
    (hφ : (stieltjesMeasureIic A t).Integrable φ) (y : E) :
    stieltjesIntegral (ContinuousLinearMap.apply ℝ W) (fun s ↦ φ s • y) A t =
      stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) φ (fun s ↦ A s y) t := by
  simpa only [ContinuousLinearMap.apply_apply] using
    hA.stieltjesIntegral_smul_const_eq_stieltjesIntegral_comp
      (B := ContinuousLinearMap.apply ℝ W) hφ y

end BoundedVariationOn

namespace LocallyBoundedVariationOn

/-- The Stieltjes integral is additive in the integrator. -/
theorem stieltjesIntegral_add_right (hf : LocallyBoundedVariationOn f univ)
    (hg : LocallyBoundedVariationOn g univ) (hvf : (stieltjesMeasureIic f t).Integrable v)
    (hvg : (stieltjesMeasureIic g t).Integrable v) :
    stieltjesIntegral B v (f + g) t = stieltjesIntegral B v f t + stieltjesIntegral B v g t := by
  simp only [stieltjesIntegral_def, hf.stieltjesMeasureIic_add hg, restrict_add]
  exact integral_add_vectorMeasure hvf.restrict hvg.restrict

/-- The Stieltjes integral against a difference is the difference of the integrals. -/
theorem stieltjesIntegral_sub_right (hf : LocallyBoundedVariationOn f univ)
    (hg : LocallyBoundedVariationOn g univ) (hvf : (stieltjesMeasureIic f t).Integrable v)
    (hvg : (stieltjesMeasureIic g t).Integrable v) :
    stieltjesIntegral B v (f - g) t = stieltjesIntegral B v f t - stieltjesIntegral B v g t := by
  rw [sub_eq_add_neg, hf.stieltjesIntegral_add_right hg.neg hvf
    (by rw [stieltjesMeasureIic_neg]; exact hvg.neg_vectorMeasure), stieltjesIntegral_neg_right,
    sub_eq_add_neg]

/-! ### Comparison of the measures up to two points -/

/-- For a right-continuous `f`, the Stieltjes integral up to `t` is the integral over the whole
order against the Stieltjes vector measure of `f` up to `t`. -/
theorem stieltjesIntegral_eq_integral (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) :
    stieltjesIntegral B v f t = ∫ᵛ x, v x ∂[B; stieltjesMeasureIic f t] := by
  rw [stieltjesIntegral_def, hf.restrict_Ioc_bot_stieltjesMeasureIic hf_rc]

/-- For `t ≤ T`, the Stieltjes integral up to `t` is an integral against the Stieltjes vector
measure of `f` up to `T`. -/
theorem stieltjesIntegral_eq_setIntegral (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (htT : t ≤ T) :
    stieltjesIntegral B v f t = ∫ᵛ x in Ioc ⊥ t, v x ∂[B; stieltjesMeasureIic f T] := by
  rw [stieltjesIntegral_def, ← hf.restrict_Iic_stieltjesMeasureIic_of_le hf_rc htT,
    restrict_restrict _ measurableSet_Ioc measurableSet_Iic, Ioc_inter_Iic, min_self]

/-- For `t ≤ T`, the Stieltjes integral of `v` up to `t` is the mass of `Iic t` for the vector
measure with density `v` with respect to the Stieltjes vector measure of `f` up to `T`. -/
theorem stieltjesIntegral_eq_withDensity_Iic (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hv : (stieltjesMeasureIic f T).Integrable v) (htT : t ≤ T) :
    stieltjesIntegral B v f t = (stieltjesMeasureIic f T).withDensity v B (Iic t) := by
  rw [VectorMeasure.withDensity_apply hv, hf.restrict_Iic_stieltjesMeasureIic_of_le hf_rc htT,
    ← hf.stieltjesIntegral_eq_integral hf_rc]

/-- The increment of the Stieltjes integral between `s` and `t`, for `s ≤ t`, is the integral over
`(s, t]`. -/
theorem stieltjesIntegral_sub_stieltjesIntegral (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hst : s ≤ t) (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral B v f t - stieltjesIntegral B v f s =
      ∫ᵛ x in Ioc s t, v x ∂[B; stieltjesMeasureIic f t] := by
  rw [hf.stieltjesIntegral_eq_withDensity_Iic hf_rc hv le_rfl,
    hf.stieltjesIntegral_eq_withDensity_Iic hf_rc hv hst, apply_Iic_sub_apply_Iic hst,
    VectorMeasure.withDensity_apply hv]

/-- Multiplying the integrand by the indicator of `Iic a` stops the Stieltjes integral at `a`. -/
theorem stieltjesIntegral_indicator_Iic (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (a : ι) :
    stieltjesIntegral B ((Iic a).indicator v) f t = stieltjesIntegral B v f (min t a) := by
  rw [stieltjesIntegral_def, setIntegral_indicator measurableSet_Ioc measurableSet_Iic,
    Ioc_inter_Iic, hf.stieltjesIntegral_eq_setIntegral hf_rc (min_le_left t a)]

/-! ### Step functions -/

/-- The Stieltjes integral up to `t` of the function equal to `e` on `(a, b]` and `0` elsewhere is
`B e (f (min b t) - f (min a t))`. -/
theorem stieltjesIntegral_indicator_Ioc [CompleteSpace G] (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (e : E) (hab : a ≤ b) :
    stieltjesIntegral B ((Ioc a b).indicator fun _ ↦ e) f t =
      B e (f (min b t) - f (min a t)) := by
  rw [hf.stieltjesIntegral_eq_integral hf_rc, integral_indicator_const e measurableSet_Ioc,
    hf.stieltjesMeasureIic_Ioc hf_rc hab]

/-- The Stieltjes integral of a constant `e` up to `t` is `B e (f t - f ⊥)`. -/
theorem stieltjesIntegral_const [CompleteSpace G] (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (e : E) :
    stieltjesIntegral B (fun _ ↦ e) f t = B e (f t - f ⊥) := by
  rw [stieltjesIntegral_def, VectorMeasure.setIntegral_const,
    hf.stieltjesMeasureIic_Ioc hf_rc bot_le, min_self, min_eq_left bot_le]

/-- The Stieltjes integral up to `t` of a step function `e₀ 1_{⊥} + ∑ p ∈ S, e p 1_{(a p, b p]}` is
`∑ p ∈ S, B (e p) (f (min (b p) t) - f (min (a p) t))`. The value at `⊥` does not contribute. -/
theorem stieltjesIntegral_indicator_bot_add_sum_indicator_Ioc [CompleteSpace G] {κ : Type*}
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f) (S : Finset κ)
    {a b : κ → ι} (hab : ∀ p ∈ S, a p ≤ b p) (e : κ → E) (e₀ : E) :
    stieltjesIntegral B (fun x ↦ ({⊥} : Set ι).indicator (fun _ ↦ e₀) x +
        ∑ p ∈ S, (Ioc (a p) (b p)).indicator (fun _ ↦ e p) x) f t =
      ∑ p ∈ S, B (e p) (f (min (b p) t) - f (min (a p) t)) := by
  have h : EqOn (fun x ↦ ({⊥} : Set ι).indicator (fun _ ↦ e₀) x +
      ∑ p ∈ S, (Ioc (a p) (b p)).indicator (fun _ ↦ e p) x)
      (fun x ↦ ∑ p ∈ S, (Ioc (a p) (b p)).indicator (fun _ ↦ e p) x) (Ioc ⊥ t) := fun x hx ↦ by
    simp [hx.1.ne']
  rw [stieltjesIntegral_congr h, stieltjesIntegral_finsetSum S fun p _ ↦
    (integrable_const (e p)).indicator measurableSet_Ioc]
  exact Finset.sum_congr rfl fun p hp ↦ hf.stieltjesIntegral_indicator_Ioc hf_rc (e p) (hab p hp)

/-! ### The integral as a function of its upper bound -/

/-- The Stieltjes integral is right-continuous in its upper bound. -/
theorem isRightContinuous_stieltjesIntegral (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) :
    IsRightContinuous (stieltjesIntegral B v f) := by
  intro s
  rcases (Ioi s).eq_empty_or_nonempty with h | ⟨T, hT⟩
  · simp [ContinuousWithinAt, h]
  refine (continuousWithinAt_Ioi_apply_Iic _ s).congr_of_eventuallyEq ?_
    (hf.stieltjesIntegral_eq_withDensity_Iic hf_rc (hv T) (le_of_lt hT))
  filter_upwards [Ioo_mem_nhdsGT hT] with x hx
    using hf.stieltjesIntegral_eq_withDensity_Iic hf_rc (hv T) hx.2.le

/-- The left limit at `s` of the Stieltjes integral is the integral over `(⊥, s)`, expressed as the
mass of `Iio s` for the vector measure with density `v`. -/
theorem tendsto_stieltjesIntegral_nhdsLT (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hv : (stieltjesMeasureIic f s).Integrable v) :
    Tendsto (stieltjesIntegral B v f) (𝓝[<] s)
      (𝓝 ((stieltjesMeasureIic f s).withDensity v B (Iio s))) := by
  refine (tendsto_apply_Iic_nhdsLT _ s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
    using (hf.stieltjesIntegral_eq_withDensity_Iic hf_rc hv (le_of_lt hx)).symm

/-- The Stieltjes integral is càdlàg in its upper bound. -/
theorem isCadlag_stieltjesIntegral (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) :
    IsCadlag (stieltjesIntegral B v f) where
  isRightContinuous := hf.isRightContinuous_stieltjesIntegral hf_rc hv
  tendsto_nhdsLT s := ⟨_, hf.tendsto_stieltjesIntegral_nhdsLT hf_rc (hv s)⟩

/-- For `b ≤ T`, the variation on `[a, b]` of the Stieltjes integral is at most the variation on
`(a, b]` of the vector measure with density `v` with respect to `df`. -/
private theorem eVariationOn_stieltjesIntegral_Icc_le_variation_withDensity
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
    (hv : (stieltjesMeasureIic f T).Integrable v) (hbT : b ≤ T) :
    eVariationOn (stieltjesIntegral B v f) (Icc a b) ≤
      ((stieltjesMeasureIic f T).withDensity v B).variation (Ioc a b) := by
  have h : EqOn (stieltjesIntegral B v f)
      (fun x ↦ (stieltjesMeasureIic f T).withDensity v B (Iic x)) (Icc a b) := fun x hx ↦
    hf.stieltjesIntegral_eq_withDensity_Iic hf_rc hv (hx.2.trans hbT)
  rw [eVariationOn.eq_of_eqOn h]
  exact eVariationOn_apply_Iic_Icc_le _ a b

/-- For `b ≤ T`, the variation on `[a, b]` of the Stieltjes integral is at most `‖B‖ₑ` times the
integral of `‖v‖ₑ` over `(a, b]` against the variation of `df`. -/
theorem eVariationOn_stieltjesIntegral_Icc_le (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hv : (stieltjesMeasureIic f T).Integrable v) (hbT : b ≤ T) :
    eVariationOn (stieltjesIntegral B v f) (Icc a b) ≤
      ‖B‖ₑ * ∫⁻ x in Ioc a b, ‖v x‖ₑ ∂(stieltjesMeasureIic f T).variation := by
  refine (hf.eVariationOn_stieltjesIntegral_Icc_le_variation_withDensity hf_rc hv hbT).trans
    ((variation_withDensity_le_smul _ v B _).trans_eq ?_)
  rw [smul_apply, MeasureTheory.withDensity_apply _ measurableSet_Ioc, ENNReal.smul_def,
    smul_eq_mul, eNorm_eq_nnNorm]

/-- The Stieltjes integral has locally bounded variation. -/
theorem locallyBoundedVariationOn_stieltjesIntegral (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) :
    LocallyBoundedVariationOn (stieltjesIntegral B v f) univ := by
  intro a b _ _
  rw [univ_inter]
  exact ne_top_of_le_ne_top (measure_ne_top _ _)
    (hf.eVariationOn_stieltjesIntegral_Icc_le_variation_withDensity hf_rc (hv b) le_rfl)

/-- Auxiliary version of `stieltjesMeasureIic_stieltjesIntegral`, for a function `v` which is
integrable up to every point. -/
private theorem stieltjesMeasureIic_stieltjesIntegral_of_forall_integrable [CompleteSpace G]
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
    (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) (t : ι) :
    stieltjesMeasureIic (stieltjesIntegral B v f) t =
      (stieltjesMeasureIic f t).withDensity v B := by
  have hI := hf.locallyBoundedVariationOn_stieltjesIntegral (B := B) hf_rc hv
  have hI_rc := hf.isRightContinuous_stieltjesIntegral (B := B) hf_rc hv
  have h_restrict : ((stieltjesMeasureIic f t).withDensity v B).restrict (Iic t) =
      (stieltjesMeasureIic f t).withDensity v B := by
    rw [restrict_withDensity (hv t), restrict_Iic_stieltjesMeasureIic]
  refine ext_of_Ioc (fun a b hab ↦ ?_) ?_
  · rw [hI.stieltjesMeasureIic_Ioc hI_rc hab,
      hf.stieltjesIntegral_eq_withDensity_Iic hf_rc (hv t) (min_le_right _ _),
      hf.stieltjesIntegral_eq_withDensity_Iic hf_rc (hv t) (min_le_right _ _),
      apply_Iic_sub_apply_Iic (min_le_min_right t hab), ← h_restrict,
      restrict_apply _ measurableSet_Iic measurableSet_Ioc,
      restrict_apply _ measurableSet_Iic measurableSet_Ioc]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff, min_lt_iff]
    grind
  · rw [hI.stieltjesMeasureIic_botSet hI_rc, botSet_eq_singleton_of_isBot isBot_bot,
      VectorMeasure.withDensity_apply (hv t), VectorMeasure.integral_singleton,
      hf.stieltjesMeasureIic_singleton_bot hf_rc, _root_.map_zero]

/-- The Stieltjes vector measure up to `t` of the Stieltjes integral `∫ B (v, df)` is the vector
measure with density `v` with respect to the Stieltjes vector measure of `f` up to `t`. -/
theorem stieltjesMeasureIic_stieltjesIntegral [CompleteSpace G]
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
    (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesMeasureIic (stieltjesIntegral B v f) t =
      (stieltjesMeasureIic f t).withDensity v B := by
  -- `v` is integrable up to every point against `f` stopped at `t`
  have h := (hf.comp_min_const t).stieltjesMeasureIic_stieltjesIntegral_of_forall_integrable
    (B := B) (v := v) (hf_rc.comp_min_const t) (fun s ↦ by
      rw [stieltjesMeasureIic_comp_min]
      exact hf.integrable_stieltjesMeasureIic_of_le hf_rc (min_le_right s t) hv) t
  rwa [funext (stieltjesIntegral_comp_min B v f t), stieltjesMeasureIic_comp_min,
    stieltjesMeasureIic_comp_min, min_self] at h

/-- **Dominated convergence theorem** for the Stieltjes integral, uniformly in the upper bound: if
`V n → v` almost everywhere and `‖V n‖ ≤ bound` with `bound` integrable against the variation of
`df` up to `T`, then the Stieltjes integrals of `V n` converge to that of `v` uniformly on
`Iic T`. -/
theorem tendstoUniformlyOn_stieltjesIntegral_of_dominated_convergence
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f) {κ : Type*} {l : Filter κ}
    [l.IsCountablyGenerated] {V : κ → ι → E} (bound : ι → ℝ)
    (hV_meas : ∀ᶠ n in l, AEStronglyMeasurable (V n) (stieltjesMeasureIic f T).variation)
    (h_le : ∀ᶠ n in l, ∀ᵐ x ∂(stieltjesMeasureIic f T).variation, ‖V n x‖ ≤ bound x)
    (h_bound : Integrable bound (stieltjesMeasureIic f T).variation)
    (h_lim : ∀ᵐ x ∂(stieltjesMeasureIic f T).variation, Tendsto (V · x) l (𝓝 (v x))) :
    TendstoUniformlyOn (fun n ↦ stieltjesIntegral B (V n) f) (stieltjesIntegral B v f) l
      (Iic T) := by
  rcases eq_or_neBot l with rfl | hl
  · simp [TendstoUniformlyOn]
  set μ := (stieltjesMeasureIic f T).variation
  have hV_int : ∀ᶠ n in l, Integrable (V n) μ := by
    filter_upwards [hV_meas, h_le] with n hn hn' using h_bound.mono' hn hn'
  have hv_meas : AEStronglyMeasurable v μ :=
    aestronglyMeasurable_of_tendsto_ae_of_eventually l hV_meas h_lim
  have h_L1 : Tendsto (fun n ↦ ∫⁻ x, ‖V n x - v x‖ₑ ∂μ) l (𝓝 0) :=
    (tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le ENNReal.one_ne_top hV_meas
      (memLp_one_iff_integrable.2 h_bound).eNorm (h_le.mono fun n hn ↦ hn.mono fun x hx ↦
        eNorm_le_iff_norm_le.2 (hx.trans (le_abs_self _))) h_lim).congr'
      (hV_meas.mono fun n hn ↦ eLpNorm_one_eq_lintegral_eNorm (hn.sub hv_meas))
  have h := (tendstoUniformly_setIntegral_of_L1 (B := B) hv_meas hV_int h_L1).comp (Ioc (⊥ : ι))
  refine (h.tendstoUniformlyOn (s := Iic T)).congr ?_ |>.congr_right ?_
  · exact .of_forall fun n t ht ↦ (hf.stieltjesIntegral_eq_setIntegral hf_rc ht).symm
  · exact fun t ht ↦ (hf.stieltjesIntegral_eq_setIntegral hf_rc ht).symm

end LocallyBoundedVariationOn

/-! ### Nondecreasing integrators and integrators on `ℕ` -/

/-- Against a nondecreasing right-continuous real function `f`, the Stieltjes integral of a function
with values in a normed space is its Bochner integral over `(⊥, t]` with respect to the positive
Stieltjes measure of `f`. -/
theorem Monotone.stieltjesIntegral_eq_setIntegral {f : ι → ℝ} (hf : Monotone f)
    (hf_rc : IsRightContinuous f) (v : ι → E) (t : ι) :
    stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip v f t =
      ∫ s in Ioc ⊥ t, v s ∂(stieltjesMeasureOfMono f) := by
  rw [stieltjesIntegral_def, hf.stieltjesMeasureIic_eq_toSignedMeasure hf_rc,
    setIntegral_toSignedMeasure measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Iic, min_self]

/-- On `ℕ`, the Stieltjes integral of `v` against `f` is `∑ k ∈ (0, n], B (v k) (f k - f (k - 1))`,
the discrete integral of `v` against `f`. -/
theorem TauCeti.stieltjesIntegral_nat [CompleteSpace G] (B : E →L[ℝ] F →L[ℝ] G) (v : ℕ → E)
    (f : ℕ → F) (n : ℕ) :
    stieltjesIntegral B v f n = ∑ k ∈ Finset.Ioc 0 n, B (v k) (f k - f (k - 1)) := by
  induction n with
  | zero => exact stieltjesIntegral_bot
  | succ n ih =>
    have hf := locallyBoundedVariationOn_of_locallyFiniteOrder f univ
    have h := hf.stieltjesIntegral_sub_stieltjesIntegral
      (continuous_of_discreteTopology (f := f)).isRightContinuous (B := B) n.le_succ
      (integrable_stieltjesMeasureIic_nat v f _)
    rw [Nat.succ_eq_add_one, (Order.covBy_add_one n).Ioc_eq, VectorMeasure.integral_singleton,
      stieltjesMeasureIic_nat_singleton f le_rfl, sub_eq_iff_eq_add'] at h
    rw [h, ih, Finset.sum_Ioc_succ_top n.zero_le]
