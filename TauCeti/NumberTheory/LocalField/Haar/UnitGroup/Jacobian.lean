/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Integral.LocalHomeomorph
import TauCeti.NumberTheory.LocalField.Haar.Jacobian
import TauCeti.NumberTheory.LocalField.Haar.UnitGroup.Basic

/-!
# Change of variables for the Haar measure of an open group of units

Let `B` be a finite-dimensional algebra over a nonarchimedean local field `K`, with norm
`N : B → K`, and let `H` be a topological group with a multiplicative open embedding `H → B`, for
instance `H = Bˣ`. A left Haar measure on `H` is `|N(b)|⁻¹ db` for an additive Haar measure `db` on
`B`, by
`Measure.exists_isAddHaarMeasure_eq_comap_withDensity_inv_normalizedAbsoluteValue_algebraNorm`,
so the change of variables for `db` becomes one for the Haar measure of `H`. Here the topologies of
`K` and `B` are given by norms, and that of `B` is ultrametric.

Let `Θ : U → H` be defined on an open subset of `H` and given in the coordinates of `B` by a
function `θ` with invertible strict derivatives. Then `Θ` is a local homeomorphism, by
`Topology.IsOpenEmbedding.isLocalHomeomorph_of_hasStrictFDerivAt`, with Jacobian
`δ(p) = |det θ'(p)| |N(p)| / |N(Θ(p))|` for the Haar measure, and the integral of `δ g` over `U` is
the integral over `H` of the sums of `g` over the fibres of `Θ`. The map `Θ` need not be injective.

## Main results

* `haar_image_eq_setLIntegral_of_normalizedAbsoluteValue_det_mul_algebraNorm_eq`:
  change of variables where `Θ` is injective.
* `setLIntegral_mul_eq_lintegral_tsum_fiber_of_normalizedAbsoluteValue_det_mul_algebraNorm_eq`:
  change of variables along the fibres of `Θ`.
-/

public section

open MeasureTheory Measure Set Topology TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory

variable {K B H : Type*} [NontriviallyNormedField K] [NormedRing B] [NormedAlgebra K B]
  [Group H] [TopologicalSpace H] {ι : H →* B} {U : Set H} {Θ : U → H} {θ : B → B}
  {θ' : H → B ≃L[K] B}

variable [ValuativeRel K] [IsNonarchimedeanLocalField K] [FiniteDimensional K B]
  [IsUltrametricDist B] [MeasurableSpace H] [BorelSpace H]

/-- **Change of variables along a map between open groups of units**, in an algebra `B` with an
ultrametric norm over a normed local field. Let `Θ` be a map from a
measurable subset `U` of `H` to `H`, given in the coordinates `ι : H → B` by a function `θ` with
invertible strict derivatives, and let `δ` be its Jacobian for the Haar measure, so that
`|det θ'(p)| |N(p)| = δ(p) |N(Θ(p))|`. If `Θ` is injective on `s`, then `μ (Θ '' s) = ∫_s δ dμ`. -/
theorem haar_image_eq_setLIntegral_of_normalizedAbsoluteValue_det_mul_algebraNorm_eq
    (hι : IsOpenEmbedding ι) (μ : Measure H) [μ.IsHaarMeasure] (hU : MeasurableSet U)
    (hΘ : ∀ p, ι (Θ p) = θ (ι p))
    (hθ : ∀ p ∈ U, HasStrictFDerivAt θ (θ' p : B →L[K] B) (ι p)) {δ : H → ℝ≥0}
    (hδ : Measurable δ)
    (hdet : ∀ p : U, (normalizedAbsoluteValue K (LinearMap.det (θ' p : B →ₗ[K] B)) : ℝ≥0) *
      (normalizedAbsoluteValue K (Algebra.norm K (ι p)) : ℝ≥0) =
        δ p * (normalizedAbsoluteValue K (Algebra.norm K (ι (Θ p))) : ℝ≥0))
    {s : Set U} (hs : MeasurableSet s) (hinj : InjOn Θ s) :
    μ (Θ '' s) = ∫⁻ p in Subtype.val '' s, δ p ∂μ := by
  let _ : MeasurableSpace B := borel B
  have : BorelSpace B := ⟨rfl⟩
  have := isModuleTopologyOfFiniteDimensional (𝕜 := K) (E := B)
  have hm := hι.measurableEmbedding
  have hδ' : Measurable fun p ↦ (δ p : ℝ≥0∞) := hδ.coe_nnreal_ennreal
  have hs' := (MeasurableEmbedding.subtypeVal hU).measurableSet_image.2 hs
  have hN (h : H) : ((normalizedAbsoluteValue K (Algebra.norm K (ι h)) : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (coe_normalizedAbsoluteValue_ne_zero
      (((Group.isUnit h).map ι).map (Algebra.norm K)).ne_zero)
  obtain ⟨lam, _, hlam⟩ :=
    Measure.exists_isAddHaarMeasure_eq_comap_withDensity_inv_normalizedAbsoluteValue_algebraNorm
      (K := K) hι μ
  have himage : ι '' (Θ '' s) = θ '' (ι '' (Subtype.val '' s)) := by
    simp only [image_image, hΘ]
  have hinv (p : H) : Function.invFun ι (ι p) = p := Function.leftInverse_invFun hι.injective p
  have hinv' (p : H) : Function.extend ι (fun p ↦ (δ p : ℝ≥0∞)) 0 (ι p) = δ p :=
    hι.injective.extend_apply _ _ p
  have key := hm.setLIntegral_comap_of_subset_range (μ := lam.withDensity fun b ↦
    ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹)
      (image_subset_range ι (Subtype.val '' s)) (Function.extend ι (fun p ↦ (δ p : ℝ≥0∞)) 0)
  simp only [hinv', ← hlam, preimage_image_eq _ hι.injective] at key
  have hd (b) (hb : b ∈ ι '' (Subtype.val '' s)) :
      HasStrictFDerivAt θ (θ' (Function.invFun ι b) : B →L[K] B) b := by
    obtain ⟨_, ⟨q, -, rfl⟩, rfl⟩ := hb
    exact (hinv q).symm ▸ hθ q q.property
  have hinj' : InjOn θ (ι '' (Subtype.val '' s)) := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ _ ⟨_, ⟨q', hq', rfl⟩, rfl⟩ h
    rw [← hΘ, ← hΘ] at h
    rw [hinj hq hq' (hι.injective h)]
  have : ProperSpace B := FiniteDimensional.proper K B
  have hB := hm.measurableSet_image.2 hs'
  have hθB : MeasurableSet (θ '' (ι '' (Subtype.val '' s))) :=
    hB.image_of_continuousOn_injOn (fun b hb ↦ (hd b hb).continuousAt.continuousWithinAt) hinj'
  rw [key, setLIntegral_withDensity_eq_setLIntegral_mul _
    measurable_inv_normalizedAbsoluteValue_algebraNorm (hm.measurable_extend hδ' measurable_zero)
      hB, hlam, hm.comap_apply, himage, withDensity_apply _ hθB,
    lintegral_image_eq_lintegral_normalizedAbsoluteValue_det_mul lam
      (f' := fun b ↦ θ' (Function.invFun ι b)) hB hd hinj']
  refine setLIntegral_congr_fun hB ?_
  rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
  have hd := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (hdet q)
  rw [ENNReal.coe_mul, ENNReal.coe_mul] at hd
  simp only [hinv, Pi.mul_apply, hinv', ← hΘ]
  rw [← ENNReal.div_eq_inv_mul, ← div_eq_mul_inv]
  exact (ENNReal.div_eq_div_iff (hN _) ENNReal.coe_ne_top (hN _) ENNReal.coe_ne_top).2
    ((mul_comm _ _).trans (hd.trans (mul_comm _ _)))

/-- **Change of variables along the fibres of a map between open groups of units.** In the situation
of `haar_image_eq_setLIntegral_of_normalizedAbsoluteValue_det_mul_algebraNorm_eq`, but with
`U` open and `Θ` not necessarily injective, the integral of `δ g` over `U`, for a measurable
function `g ≥ 0`, is the integral over `H` of the sums of `g` over the fibres of `Θ`. -/
theorem setLIntegral_mul_eq_lintegral_tsum_fiber_of_normalizedAbsoluteValue_det_mul_algebraNorm_eq
    (hι : IsOpenEmbedding ι) (μ : Measure H) [μ.IsHaarMeasure] (hU : IsOpen U)
    (hΘ : ∀ p, ι (Θ p) = θ (ι p))
    (hθ : ∀ p ∈ U, HasStrictFDerivAt θ (θ' p : B →L[K] B) (ι p)) {δ : H → ℝ≥0}
    (hδ : Measurable δ)
    (hdet : ∀ p : U, (normalizedAbsoluteValue K (LinearMap.det (θ' p : B →ₗ[K] B)) : ℝ≥0) *
      (normalizedAbsoluteValue K (Algebra.norm K (ι p)) : ℝ≥0) =
        δ p * (normalizedAbsoluteValue K (Algebra.norm K (ι (Θ p))) : ℝ≥0))
    {g : H → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in U, δ p * g p ∂μ = ∫⁻ q, ∑' p : Θ ⁻¹' {q}, g p ∂μ := by
  have : CompleteSpace B := FiniteDimensional.completeSpace K B
  have hloc := (hι.comp hU.isOpenEmbedding_subtypeVal).isLocalHomeomorph_of_hasStrictFDerivAt
    hι.isEmbedding hΘ fun p ↦ hθ p p.property
  have : ProperSpace B := FiniteDimensional.proper K B
  have : SecondCountableTopology H := hι.isEmbedding.secondCountableTopology
  have hδ' : Measurable fun p ↦ (δ p : ℝ≥0∞) := hδ.coe_nnreal_ennreal
  have hUm := hU.measurableSet
  have hme := MeasurableEmbedding.subtypeVal hUm
  refine (?_ : _ = ∫⁻ p : U, g p ∂(μ.withDensity fun p ↦ (δ p : ℝ≥0∞)).comap Subtype.val).trans
    (hloc.lintegral_eq_lintegral_tsum_fiber (fun p ↦ ?_) (hg.comp measurable_subtypeVal))
  · rw [lintegral_subtype_comap hUm, setLIntegral_withDensity_eq_setLIntegral_mul _ hδ' hg hUm]
    simp only [Pi.mul_apply]
  obtain ⟨V, hV, hpV, hinj⟩ := hloc.isLocallyInjective p
  refine ⟨V, hV.mem_nhds hpV, fun s hsV hs ↦ ?_⟩
  rw [hme.comap_apply, withDensity_apply _ (hme.measurableSet_image.2 hs),
    haar_image_eq_setLIntegral_of_normalizedAbsoluteValue_det_mul_algebraNorm_eq hι μ hUm hΘ
      hθ hδ hdet hs (hinj.mono hsV)]

end MeasureTheory
