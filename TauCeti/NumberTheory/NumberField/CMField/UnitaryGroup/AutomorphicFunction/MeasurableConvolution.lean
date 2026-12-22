/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType

import TauCeti.MeasureTheory.Function.Lp.LeftTranslation

/-!
# Right convolution over the real points of bounded measurable functions

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with adelic
unitary group `G(s) = G_∞(s) × G_f`, and let `μ` be a left invariant, locally finite measure on
`G_∞(s)`. For `k` integrable on `G_∞(s)` and `F` bounded and measurable on `G(s)`, right convolution
over the real points `R(k)F(g) = ∫ k(z) F(g (z, 1)) dμ(z)`
(`TauCeti.adelicUnitaryGroup.infiniteConv`) is continuous as soon as `F` is right invariant under an
open subgroup `K` of `G_f`, since translation is continuous on `L¹(G_∞(s), μ)`
(`MeasureTheory.Integrable.tendsto_integral_norm_comp_inv_mul_sub`). If moreover `F` is invariant
under the rational points, `R(k)F` is a bounded automorphic function of level `K`, and if `k` is an
idempotent kernel it is a form of type `k`.

Convolution can be computed term by term on a series `∑ i, W i` of countably many measurable
functions with `∑ i, ‖W i g‖ ≤ C` for all `g`. So if the sum is invariant under the rational points
and of level `K`, then `∑ i, R(e)(W i)` is a form of type `e` and level `K` for an idempotent kernel
`e`, although the single `W i` need not be invariant. This applies in particular when `∑ i, W i g`
is equal to the Poincaré series `∑ γ, c(γ g)` over the rational points, for `c` of level `K`. For
these forms `μ` need only be left invariant, since a left invariant measure with an idempotent
kernel is locally finite (`TauCeti.IsIdempotentKernel.isLocallyFiniteMeasure`).

## Main definitions

* `TauCeti.FramedHermitianSpace.infiniteConvOfMeasurable`: `R(k)F` as a bounded automorphic
  function, for bounded measurable `F` invariant under the rational points and of level `K`.

## Main results

* `TauCeti.adelicUnitaryGroup.continuous_infiniteConv_of_measurable`: `R(k)F` is continuous for
  bounded measurable `F` of level `K`.
* `TauCeti.adelicUnitaryGroup.infiniteConv_infiniteConv_of_measurable`: for an idempotent kernel
  `e` and bounded measurable `F`, `R(e)R(e)F = R(e)F`.
* `TauCeti.FramedHermitianSpace.infiniteConvOfMeasurable_mem_boundedAutomorphicFunctionsOfLevel`:
  `R(k)F` has level `K`.
* `TauCeti.FramedHermitianSpace.infiniteConvOfMeasurable_mem_formsOfTypeOfLevel`: for an
  idempotent kernel `e`, `R(e)F` is a form of type `e` and level `K`.
* `TauCeti.adelicUnitaryGroup.integrable_prod_mul_comp_mul_ofInfinite_of_measurable`: joint
  integrability of `(z, x) ↦ k(z) w(x) F(m(x) (z, 1))` for an integrable weight `w`.
* `TauCeti.adelicUnitaryGroup.hasSum_infiniteConv`: termwise convolution of a bounded series.
* `TauCeti.FramedHermitianSpace.exists_mem_formsOfTypeOfLevel_hasSum_infiniteConv`: for an
  idempotent kernel `e`, `∑ i, R(e)(W i)` is a form of type `e` and level `K`.
* `TauCeti.FramedHermitianSpace.exists_mem_formsOfTypeOfLevel_hasSum_infiniteConv_of_tsum_eq`:
  the case where `∑ i, W i g` is a sum `∑ γ, c(γ g)` over the rational points.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean`, declarations
`New.continuous_realConv`, `New.Space.isAutomorphic_realConv`, `New.Space.exists_form_eq_realConv`,
`New.Space.exists_form_eq_tsum_of_fixesLeft` and `New.Space.exists_form_eq_tsum`. There the measure
is the Haar measure; here it is a parameter.
-/

public section

noncomputable section

open MeasureTheory Filter Topology NumberField

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  {μ : Measure (infiniteAdelicUnitaryGroup E s)} {k : infiniteAdelicUnitaryGroup E s → ℂ}
  {F : adelicUnitaryGroup E s → ℂ} {C : ℝ}

namespace adelicUnitaryGroup

variable [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]

/-- For integrable `k` and bounded measurable `F`, the integrand of `R(k)F(g)` is integrable. -/
theorem integrable_mul_comp_mul_ofInfinite_of_measurable (hk : Integrable k μ)
    (hF : Measurable F) (hC : ∀ g, ‖F g‖ ≤ C) (g : adelicUnitaryGroup E s) :
    Integrable (fun z ↦ k z * F (g * ofInfinite E s z)) μ :=
  hk.mul_bdd
    (hF.comp (continuous_const.mul (continuous_ofInfinite s)).measurable).aestronglyMeasurable
    (.of_forall fun _ ↦ hC _)

/-- For integrable `k` on the real points, an integrable `w` on a measure space `Z`, a measurable
map `m : Z → G(s)` and a bounded measurable `F` on `G(s)`, the function
`(z, x) ↦ k(z) w(x) F(m(x) (z, 1))` is integrable for the product measure. -/
theorem integrable_prod_mul_comp_mul_ofInfinite_of_measurable
    [MeasurableMul₂ (adelicUnitaryGroup E s)] [SFinite μ] {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} [SFinite ν] (hk : Integrable k μ) {w : Z → ℂ} (hw : Integrable w ν)
    {m : Z → adelicUnitaryGroup E s} (hm : Measurable m) (hF : Measurable F)
    (hC : ∀ g, ‖F g‖ ≤ C) :
    Integrable (fun p : infiniteAdelicUnitaryGroup E s × Z ↦
      k p.1 * (w p.2 * F (m p.2 * ofInfinite E s p.1))) (μ.prod ν) := by
  have hmap : Measurable fun p : infiniteAdelicUnitaryGroup E s × Z ↦ m p.2 * ofInfinite E s p.1 :=
    (hm.comp measurable_snd).mul ((continuous_ofInfinite s).measurable.comp measurable_fst)
  simpa only [mul_assoc, Function.comp_apply] using
    (hk.mul_prod hw).mul_bdd (hF.comp hmap).aestronglyMeasurable (.of_forall fun _ ↦ hC _)

/-- **Termwise convolution of a bounded series.** For integrable `k` and countably many measurable
`W i` with `∑ i, ‖W i g‖ ≤ C` for all `g`, `R(k)(∑ i, W i) = ∑ i, R(k)(W i)`. -/
theorem hasSum_infiniteConv {J : Type*} [Countable J] {W : J → adelicUnitaryGroup E s → ℂ}
    (hk : Integrable k μ) (hW : ∀ i, Measurable (W i)) (hs : ∀ g, Summable fun i ↦ ‖W i g‖)
    (hC : ∀ g, ∑' i, ‖W i g‖ ≤ C) (g : adelicUnitaryGroup E s) :
    HasSum (fun i ↦ infiniteConv μ k (W i) g) (infiniteConv μ k (fun x ↦ ∑' i, W i x) g) := by
  have hi i := integrable_mul_comp_mul_ofInfinite_of_measurable hk (hW i)
    (fun x ↦ ((hs x).le_tsum i fun _ _ ↦ norm_nonneg _).trans (hC x)) g
  simp only [infiniteConv_apply, ← tsum_mul_left]
  refine hasSum_integral_of_summable_integral_norm hi
    (summable_of_sum_le (c := ∫ z, ‖k z‖ * C ∂μ) (fun _ ↦ by positivity) fun t ↦ ?_)
  rw [← integral_finsetSum _ fun i _ ↦ (hi i).norm]
  refine integral_mono (integrable_finsetSum _ fun i _ ↦ (hi i).norm) (hk.norm.mul_const C)
    fun z ↦ ?_
  simp only [norm_mul, ← Finset.mul_sum]
  gcongr
  exact ((hs _).sum_le_tsum t fun _ _ ↦ norm_nonneg _).trans (hC _)

variable [BorelSpace (infiniteAdelicUnitaryGroup E s)] [μ.IsMulLeftInvariant]

/-- The oscillation of `R(k)F` under right translation by `u ∈ G_∞(s)` is at most the `L¹`
distance from `k` to its left translate by `u`, times the bound of `F`. -/
theorem norm_infiniteConv_mul_ofInfinite_sub_le (hk : Integrable k μ) (hF : Measurable F)
    (hC : ∀ g, ‖F g‖ ≤ C) (g : adelicUnitaryGroup E s) (u : infiniteAdelicUnitaryGroup E s) :
    ‖infiniteConv μ k F (g * ofInfinite E s u) - infiniteConv μ k F g‖ ≤
      (∫ x, ‖k (u⁻¹ * x) - k x‖ ∂μ) * C := by
  have hI {k' : infiniteAdelicUnitaryGroup E s → ℂ} (h : Integrable k' μ) :=
    integrable_mul_comp_mul_ofInfinite_of_measurable h hF hC g
  have hshift : infiniteConv μ k F (g * ofInfinite E s u) =
      ∫ x, k (u⁻¹ * x) * F (g * ofInfinite E s x) ∂μ := by
    rw [← integral_mul_left_eq_self _ u]
    simp [infiniteConv_apply, mul_assoc]
  rw [hshift, infiniteConv_apply, ← integral_sub (hI (hk.comp_mul_left u⁻¹)) (hI hk),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((hk.comp_mul_left u⁻¹).sub hk).norm.mul_const C)
    (.of_forall fun x ↦ ?_)
  rw [← sub_mul]
  exact norm_mul_le_of_le le_rfl (hC _)

/-- **Right convolution over the real points of a bounded measurable function of level `K` is
continuous**, for integrable `k` and an open subgroup `K` of `G_f`. -/
theorem continuous_infiniteConv_of_measurable [IsLocallyFiniteMeasure μ]
    (hk : Integrable k μ) (hF : Measurable F) (hC : ∀ g, ‖F g‖ ≤ C)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : ∀ a ∈ K, ∀ g, F (g * ofFinite E s a) = F g) : Continuous (infiniteConv μ k F) := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  rw [ContinuousAt, ← map_mul_left_nhds_one g, tendsto_map'_iff,
    tendsto_iff_norm_sub_tendsto_zero]
  -- Near `1`, `z = (1, a) (u, 1)` with `a ∈ K`, which drops out, and `u` close to `1`.
  have hu : Tendsto (fun z ↦ (∫ x, ‖k ((infinitePart E s z)⁻¹ * x) - k x‖ ∂μ) * C) (𝓝 1)
      (𝓝 (0 * C)) :=
    (hk.tendsto_integral_norm_comp_inv_mul_sub.comp
      (by simpa using (continuous_infinitePart (E := E) s).tendsto 1)).mul_const C
  rw [zero_mul] at hu
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hu
  filter_upwards [(continuous_finitePart (E := E) s).continuousAt.preimage_mem_nhds
    (by simpa using K.mem_nhds_one)] with z hz
  have hsplit : g * z = g * ofInfinite E s (infinitePart E s z) * ofFinite E s (finitePart E s z) :=
    by rw [mul_assoc, ofInfinite_mul_ofFinite, ofFinite_finitePart_mul_ofInfinite_infinitePart]
  rw [Function.comp_apply, hsplit, infiniteConv_mul_ofFinite_eq_of_forall hK _ hz]
  exact norm_infiniteConv_mul_ofInfinite_sub_le hk hF hC g _

/-- For an idempotent kernel `e` and bounded measurable `F`, `R(e)R(e)F = R(e)F`. -/
theorem infiniteConv_infiniteConv_of_measurable [SFinite μ]
    {e : infiniteAdelicUnitaryGroup E s → ℂ}
    (he : IsIdempotentKernel e μ) (hF : Measurable F) (hC : ∀ g, ‖F g‖ ≤ C)
    (g : adelicUnitaryGroup E s) :
    infiniteConv μ e (infiniteConv μ e F) g = infiniteConv μ e F g := by
  have h := integral_mul_integral_mul_apply_mul he.integrable he.integrable
    (f := fun z ↦ F (g * ofInfinite E s z))
    (hF.comp (continuous_const.mul (continuous_ofInfinite s)).measurable).aestronglyMeasurable
    (.of_forall fun _ ↦ hC _)
  simp only [map_mul, ← mul_assoc] at h
  simp_rw [infiniteConv_apply, h, he.integral_mul_inv_mul]

end adelicUnitaryGroup

namespace FramedHermitianSpace

open adelicUnitaryGroup

variable (V : FramedHermitianSpace E s) [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]

/-- **Right convolution over the real points of a bounded measurable function**: for integrable
`k` and `F` bounded, measurable, invariant under the rational points and right invariant under an
open subgroup `K` of `G_f`, `R(k)F(g) = ∫ k(z) F(g (z, 1)) dμ(z)` as a bounded automorphic
function. -/
def infiniteConvOfMeasurable (hk : Integrable k μ) (hF : Measurable F) (hC : ∀ g, ‖F g‖ ≤ C)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : ∀ a ∈ K, ∀ g, F (g * ofFinite E s a) = F g) : V.BoundedAutomorphicFunction :=
  .ofFunction V (infiniteConv μ k F) (continuous_infiniteConv_of_measurable hk hF hC K hK) _
    (norm_infiniteConv_le_of_bound hk hC)
    (fun γ hγ g ↦ by
      rw [← infiniteConv_comp_mul_left]
      exact congrArg (infiniteConv μ k · g) (funext (hΓ γ hγ)))
    K (infiniteConv_mul_ofFinite_eq_of_forall hK)

variable {V}

/-- `infiniteConvOfMeasurable` is `R(k)F`. -/
@[simp]
theorem coe_infiniteConvOfMeasurable (hk : Integrable k μ) (hF : Measurable F)
    (hC : ∀ g, ‖F g‖ ≤ C) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : ∀ a ∈ K, ∀ g, F (g * ofFinite E s a) = F g) :
    ⇑(V.infiniteConvOfMeasurable hk hF hC hΓ K hK) = infiniteConv μ k F := by
  rw [infiniteConvOfMeasurable, BoundedAutomorphicFunction.coe_ofFunction,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- `R(k)F` has level `K`. -/
theorem infiniteConvOfMeasurable_mem_boundedAutomorphicFunctionsOfLevel (hk : Integrable k μ)
    (hF : Measurable F) (hC : ∀ g, ‖F g‖ ≤ C) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : ∀ a ∈ K, ∀ g, F (g * ofFinite E s a) = F g) :
    V.infiniteConvOfMeasurable hk hF hC hΓ K hK ∈ V.boundedAutomorphicFunctionsOfLevel K := by
  rw [mem_boundedAutomorphicFunctionsOfLevel_iff, coe_infiniteConvOfMeasurable]
  exact infiniteConv_mul_ofFinite_eq_of_forall hK

/-- **For an idempotent kernel `e`, `R(e)F` is a form of type `e` and level `K`**, for `F`
bounded, measurable, invariant under the rational points and right invariant under an open
subgroup `K` of `G_f`. -/
theorem infiniteConvOfMeasurable_mem_formsOfTypeOfLevel
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsIdempotentKernel e μ) (hF : Measurable F)
    (hC : ∀ g, ‖F g‖ ≤ C) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : ∀ a ∈ K, ∀ g, F (g * ofFinite E s a) = F g) :
    V.infiniteConvOfMeasurable he.integrable hF hC hΓ K hK ∈ V.formsOfTypeOfLevel μ e K := by
  refine (mem_formsOfTypeOfLevel_iff _ _).2 ⟨(mem_formsOfType_iff _).2 fun _ g ↦ ?_,
    (V.mem_boundedAutomorphicFunctionsOfLevel_iff _ _).1
      (infiniteConvOfMeasurable_mem_boundedAutomorphicFunctionsOfLevel _ hF hC hΓ K hK)⟩
  rw [coe_infiniteConvOfMeasurable]
  exact infiniteConv_infiniteConv_of_measurable he hF hC g

section Series

variable {J : Type*} [Countable J] {W : J → adelicUnitaryGroup E s → ℂ}
  {e : infiniteAdelicUnitaryGroup E s → ℂ}

omit [IsLocallyFiniteMeasure μ] in
/-- **A bounded series convolved termwise with an idempotent kernel is a form.** Let `W i` be
countably many measurable functions on `G(s)` with `∑ i, ‖W i g‖ ≤ C` for all `g`, whose sum is left
invariant under the rational points and right invariant under an open subgroup `K` of `G_f`. For an
idempotent kernel `e`, `g ↦ ∑ i, R(e)(W i)(g)` is a form of type `e` and level `K`. -/
theorem exists_mem_formsOfTypeOfLevel_hasSum_infiniteConv (he : IsIdempotentKernel e μ)
    (hW : ∀ i, Measurable (W i)) (hs : ∀ g, Summable fun i ↦ ‖W i g‖)
    (hC : ∀ g, ∑' i, ‖W i g‖ ≤ C)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, ∑' i, W i (γ * g) = ∑' i, W i g)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : ∀ a ∈ K, ∀ g, ∑' i, W i (g * ofFinite E s a) = ∑' i, W i g) :
    ∃ F ∈ V.formsOfTypeOfLevel μ e K, ∀ g, HasSum (fun i ↦ infiniteConv μ e (W i) g) (F g) := by
  have := he.isLocallyFiniteMeasure
  have hm : Measurable fun g ↦ ∑' i, W i g := by fun_prop
  have hb g : ‖∑' i, W i g‖ ≤ C := (norm_tsum_le_tsum_norm (hs g)).trans (hC g)
  exact ⟨_, infiniteConvOfMeasurable_mem_formsOfTypeOfLevel he hm hb hΓ K hK, fun g ↦ by
    simpa using hasSum_infiniteConv he.integrable hW hs hC g⟩

omit [IsLocallyFiniteMeasure μ] in
/-- **Poincaré series projected to forms.** Let `c` be a function on `G(s)` that is right invariant
under an open subgroup `K` of `G_f`, and `W i` countably many measurable functions with
`∑ i, ‖W i g‖ ≤ C` and `∑ γ ∈ Γ_V, c(γ g) = ∑ i, W i g` for all `g`. For an idempotent kernel `e`,
`g ↦ ∑ i, R(e)(W i)(g)` is a form of type `e` and level `K`. -/
theorem exists_mem_formsOfTypeOfLevel_hasSum_infiniteConv_of_tsum_eq
    (he : IsIdempotentKernel e μ) (hW : ∀ i, Measurable (W i))
    (hs : ∀ g, Summable fun i ↦ ‖W i g‖) (hC : ∀ g, ∑' i, ‖W i g‖ ≤ C)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) {c : adelicUnitaryGroup E s → ℂ}
    (hc : ∀ a ∈ K, ∀ g, c (g * ofFinite E s a) = c g)
    (hcW : ∀ g, ∑' γ : V.rationalPoints, c (γ * g) = ∑' i, W i g) :
    ∃ F ∈ V.formsOfTypeOfLevel μ e K, ∀ g, HasSum (fun i ↦ infiniteConv μ e (W i) g) (F g) := by
  refine exists_mem_formsOfTypeOfLevel_hasSum_infiniteConv he hW hs hC (fun γ hγ g ↦ ?_) K
    fun a ha g ↦ ?_
  · simpa [← hcW, mul_assoc] using
      (Equiv.mulRight (⟨γ, hγ⟩ : V.rationalPoints)).tsum_eq fun δ ↦ c (δ * g)
  · simp only [← hcW, ← mul_assoc, hc a ha]

end Series

end FramedHermitianSpace

end TauCeti
