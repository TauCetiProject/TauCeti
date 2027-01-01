/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.NumberTheory.LocalField.Haar.Module
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.MeasureTheory.Group.Units
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Integral.LocalHomeomorph
import TauCeti.NumberTheory.LocalField.Haar.Jacobian
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.Topology.Maps.IsOpenMap
import TauCeti.Topology.Algebra.Algebra.Norm.Basic
import TauCeti.Topology.Algebra.Algebra.Units

/-!
# Haar measure on the units of an algebra over a local field

Let `B` be a finite-dimensional algebra over a nonarchimedean local field `K`, with norm
`N : B → K`, `N(b) = det (x ↦ b x)`. If `db` is an additive Haar measure on `B`, then
`|N(b)|⁻¹ db` is a left Haar measure on `Bˣ`, and every left Haar measure on `Bˣ` arises in this way
from exactly one `db`. This file proves the existence, for any topological group `H` with an open
embedding `H → B` that is multiplicative. Besides `H = Bˣ` this covers the group of the units of a
larger algebra that lie in `B`.

With this description the change of variables for `db` becomes one for the Haar measure of `H`. Let
`Θ : U → H` be defined on an open subset of `H` and given in the coordinates of `B` by a function
`θ` with invertible strict derivatives. Then `Θ` is a local homeomorphism with Jacobian
`δ(p) = |det θ'(p)| |N(p)| / |N(Θ(p))|` for the Haar measure, and the integral of `δ g` over `U` is
the integral over `H` of the sums of `g` over the fibres of `Θ`. The map `Θ` need not be injective.

## Main results

* `MeasureTheory.Measure.exists_isAddHaarMeasure_eq_comap_withDensity`: a left Haar measure on `H`
  is `|N(b)|⁻¹ db`.
* `MeasureTheory.isLocalHomeomorph_of_hasStrictFDerivAt`: the map `Θ` is a local homeomorphism.
* `MeasureTheory.haar_image_eq_setLIntegral_of_hasStrictFDerivAt`,
  `MeasureTheory.setLIntegral_mul_eq_lintegral_tsum_fiber_of_hasStrictFDerivAt`: change of variables
  where `Θ` is injective, and along its fibres.
-/

public section

open MeasureTheory Measure Set Topology TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- A group that embeds in a monoid with open units has continuous inversion. -/
private theorem isTopologicalGroup_of_isEmbedding {H M : Type*} [Group H] [TopologicalSpace H]
    [Monoid M] [TopologicalSpace M] [ContinuousMul M] [IsOpenUnits M] {ι : H →* M}
    (hι : IsEmbedding ι) : IsTopologicalGroup H :=
  have h : IsInducing ι.toHomUnits :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := M)).isInducing.of_comp_iff.1 hι.isInducing
  h.isTopologicalGroup _

variable {K B H : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Ring B] [Algebra K B] [FiniteDimensional K B]
  [TopologicalSpace B] [IsModuleTopology K B] [MeasurableSpace B] [BorelSpace B]

omit [FiniteDimensional K B] in
/-- The density `|N(b)|⁻¹` is measurable. -/
theorem measurable_inv_normalizedAbsoluteValue_norm :
    Measurable fun b : B ↦
      ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  have h := ((continuous_normalizedAbsoluteValue_rpow (K := K) 1).comp
    (continuous_algebraNorm K B)).measurable
  simp only [Function.comp_def, ENNReal.rpow_one] at h
  exact h.inv

/-- The measure `|N(b)|⁻¹ db` is invariant under multiplication by units from the left. -/
theorem map_mul_left_withDensity_inv_normalizedAbsoluteValue_norm (lam : Measure B)
    [lam.IsAddHaarMeasure] {u : B} (hu : IsUnit u) :
    (lam.withDensity fun b ↦ ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) :
      ℝ≥0∞)⁻¹).map (u * ·) =
        lam.withDensity fun b ↦ ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) :
          ℝ≥0∞)⁻¹ := by
  have : ContinuousAdd B := IsModuleTopology.toContinuousAdd K B
  have hN : Algebra.norm K u ≠ 0 := (hu.map (Algebra.norm K)).ne_zero
  have hc0 := coe_normalizedAbsoluteValue_ne_zero hN
  have hmap := map_linearMap_addHaar_of_isNonarchimedeanLocalField (E := K) lam
    (f := LinearMap.mulLeft K u) hN
  have hm : Measurable (LinearMap.mulLeft K u) :=
    (IsModuleTopology.continuous_of_linearMap (LinearMap.mulLeft K u)).measurable
  have hw := measurable_inv_normalizedAbsoluteValue_norm (K := K) (B := B)
  have hdet : LinearMap.det (LinearMap.mulLeft K u) = Algebra.norm K u := (rfl)
  refine Measure.ext fun s hs ↦ ?_
  have hs' : MeasurableSet ((u * ·) ⁻¹' s) := hm hs
  rw [map_apply (f := (u * ·)) hm hs, withDensity_apply _ hs', withDensity_apply _ hs]
  calc ∫⁻ b in (u * ·) ⁻¹' s, ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹ ∂lam
      = ∫⁻ b in LinearMap.mulLeft K u ⁻¹' s,
          ((normalizedAbsoluteValue K (Algebra.norm K u) : ℝ≥0) : ℝ≥0∞) *
            ((normalizedAbsoluteValue K (Algebra.norm K (LinearMap.mulLeft K u b)) : ℝ≥0) :
              ℝ≥0∞)⁻¹ ∂lam := by
        refine lintegral_congr fun b ↦ ?_
        rw [LinearMap.mulLeft_apply, map_mul, map_mul, NNRat.cast_mul, ENNReal.coe_mul,
          ENNReal.mul_inv (.inl (ENNReal.coe_ne_zero.2 hc0)) (.inl ENNReal.coe_ne_top),
          ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hc0) ENNReal.coe_ne_top,
          one_mul]
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← setLIntegral_map hs hw hm, hmap, hdet,
          Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← mul_assoc,
          ENNReal.coe_inv hc0, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hc0)
            ENNReal.coe_ne_top, one_mul]

variable [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]

/-- **Haar measure on an open group of units is `|N(b)|⁻¹ db`.** Let `H` be a group with
a multiplicative open embedding `ι` into the finite-dimensional algebra `B`, for instance the group
`Bˣ`. Every left Haar measure on `H` is the pullback of `|N(b)|⁻¹ db` for some additive Haar measure
`db` on `B`. -/
theorem exists_isAddHaarMeasure_eq_comap_withDensity {ι : H →* B} (hι : IsOpenEmbedding ι)
    (μ : Measure H) [μ.IsHaarMeasure] :
    ∃ lam : Measure B, lam.IsAddHaarMeasure ∧ μ = (lam.withDensity fun b ↦
      ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹).comap ι := by
  have : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup K B
  have : LocallyCompactSpace B :=
    ModuleTopology.locallyCompactSpace (Module.finBasis K B)
  have : SecondCountableTopology B :=
    ModuleTopology.secondCountableTopology (Module.finBasis K B)
  have : ContinuousMul B := (IsModuleTopology.isTopologicalRing K B).toContinuousMul
  have := IsModuleTopology.isOpenUnits K B
  have := isTopologicalGroup_of_isEmbedding hι.isEmbedding
  have : LocallyCompactSpace H := hι.locallyCompactSpace
  have : SecondCountableTopology H := hι.isEmbedding.secondCountableTopology
  have : T2Space B := ModuleTopology.t2Space (Module.finBasis K B)
  have : T2Space H := hι.isEmbedding.t2Space
  have hm : MeasurableEmbedding ι := hι.measurableEmbedding
  let lam₀ : Measure B := addHaar
  let v : H → ℝ≥0 := fun h ↦ (normalizedAbsoluteValue K (Algebra.norm K (ι h)) : ℝ≥0)⁻¹
  have hN (h : H) : (normalizedAbsoluteValue K (Algebra.norm K (ι h)) : ℝ≥0) ≠ 0 :=
    coe_normalizedAbsoluteValue_ne_zero (((Group.isUnit h).map ι).map (Algebra.norm K)).ne_zero
  have hv : Continuous v := by
    have habs : Continuous fun a : K ↦ (normalizedAbsoluteValue K a : ℝ≥0) :=
      NNReal.isEmbedding_coe.continuous_iff.2 continuous_normalizedAbsoluteValue
    exact (habs.comp ((continuous_algebraNorm K B).comp hι.continuous)).inv₀ hN
  have : IsFiniteMeasureOnCompacts (lam₀.comap ι) := .comap' lam₀ hι.continuous hm
  have : (lam₀.comap ι).IsOpenPosMeasure := .comap lam₀ hι
  let w : B → ℝ≥0∞ := fun b ↦ ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹
  let μ₀ : Measure H := (lam₀.withDensity w).comap ι
  have hμ₀ {s : Set H} (hs : MeasurableSet s) : μ₀ s = ∫⁻ b in ι '' s, w b ∂lam₀ := by
    rw [hm.comap_apply, withDensity_apply _ (hm.measurableSet_image.2 hs)]
  have hμ₀v : μ₀ = (lam₀.comap ι).withDensity fun h ↦ v h := Measure.ext fun s hs ↦ by
    simp only [v, ENNReal.coe_inv (hN _)]
    rw [hμ₀ hs, withDensity_apply _ hs, ← hm.setLIntegral_comap_of_subset_range
      (image_subset_range ι s), preimage_image_eq _ hι.injective]
  have : μ₀.IsMulLeftInvariant := hm.isMulLeftInvariant_comap fun h ↦
    map_mul_left_withDensity_inv_normalizedAbsoluteValue_norm lam₀ ((Group.isUnit h).map ι)
  have : IsLocallyFiniteMeasure μ₀ := hμ₀v ▸ .withDensity_coe hv
  have : μ₀.IsOpenPosMeasure := hμ₀v ▸ (withDensity_absolutelyContinuous'
    hv.measurable.coe_nnreal_ennreal.aemeasurable
    (ae_of_all _ fun h ↦ ENNReal.coe_ne_zero.2 (inv_ne_zero (hN h)))).isOpenPosMeasure
  have : μ₀.IsHaarMeasure := { }
  have hc := haarScalarFactor_pos_of_isHaarMeasure μ μ₀
  refine ⟨haarScalarFactor μ μ₀ • lam₀, IsAddHaarMeasure.nnreal_smul _ hc.ne',
    Measure.ext fun s hs ↦ ?_⟩
  conv_lhs => rw [isMulLeftInvariant_eq_smul μ μ₀]
  rw [smul_apply, hμ₀ hs, hm.comap_apply, withDensity_apply _ (hm.measurableSet_image.2 hs),
    Measure.restrict_smul, lintegral_smul_measure]

end MeasureTheory.Measure

namespace MeasureTheory

variable {K B H : Type*} [NontriviallyNormedField K] [NormedRing B] [NormedAlgebra K B]
  [Group H] [TopologicalSpace H] {ι : H →* B} {U : Set H} {Θ : U → H} {θ : B → B}
  {θ' : H → B ≃L[K] B}

/-- A map `Θ` from an open subset of `H` to `H` that is given in the coordinates `ι : H → B` by a
function with invertible strict derivatives is a local homeomorphism. -/
theorem isLocalHomeomorph_of_hasStrictFDerivAt [CompleteSpace B] (hι : IsOpenEmbedding ι)
    (hU : IsOpen U) (hΘ : ∀ p, ι (Θ p) = θ (ι p))
    (hθ : ∀ p ∈ U, HasStrictFDerivAt θ (θ' p : B →L[K] B) (ι p)) : IsLocalHomeomorph Θ := by
  have hιU : IsOpenEmbedding fun p : U ↦ ι p := hι.comp hU.isOpenEmbedding_subtypeVal
  have hθU : IsLocalHomeomorphOn θ (range fun p : U ↦ ι p) := by
    refine IsLocalHomeomorphOn.mk _ _ ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨(hθ p p.property).toOpenPartialHomeomorph θ,
      (hθ p p.property).mem_toOpenPartialHomeomorph_source, fun _ _ ↦ ?_⟩
    rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  have hcomp : IsLocalHomeomorph (ι ∘ Θ) := by
    rw [show ι ∘ Θ = θ ∘ fun p : U ↦ ι p from funext hΘ,
      isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact hθU.comp hιU.isLocalHomeomorph.isLocalHomeomorphOn fun p _ ↦ mem_range_self p
  refine hcomp.of_comp hι.isLocalHomeomorph ?_
  exact hι.isEmbedding.continuous_iff.2 hcomp.continuous

variable [ValuativeRel K] [IsNonarchimedeanLocalField K] [FiniteDimensional K B]
  [IsUltrametricDist B] [MeasurableSpace H] [BorelSpace H]

/-- **Change of variables along a map between open groups of units.** Let `Θ` be a map from a
measurable subset `U` of `H` to `H`, given in the coordinates `ι : H → B` by a function `θ` with
invertible strict derivatives, and let `δ` be its Jacobian for the Haar measure, so that
`|det θ'(p)| |N(p)| = δ(p) |N(Θ(p))|`. If `Θ` is injective on `s`, then `μ (Θ '' s) = ∫_s δ dμ`. -/
theorem haar_image_eq_setLIntegral_of_hasStrictFDerivAt (hι : IsOpenEmbedding ι)
    (μ : Measure H) [μ.IsHaarMeasure] (hU : MeasurableSet U) (hΘ : ∀ p, ι (Θ p) = θ (ι p))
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
  obtain ⟨lam, _, hlam⟩ := Measure.exists_isAddHaarMeasure_eq_comap_withDensity (K := K) hι μ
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
    Measure.measurable_inv_normalizedAbsoluteValue_norm (hm.measurable_extend hδ' measurable_zero)
      hB, hlam, hm.comap_apply, himage, withDensity_apply _ hθB,
    lintegral_image_eq_lintegral_normalizedAbsoluteValue_det_mul lam
      (f' := fun b ↦ θ' (Function.invFun ι b)) hB hd hinj']
  refine setLIntegral_congr_fun hB ?_
  rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
  have hd := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (hdet q)
  rw [ENNReal.coe_mul, ENNReal.coe_mul] at hd
  simp only [hinv, Pi.mul_apply, hinv', ← hΘ]
  rw [← ENNReal.div_eq_inv_mul, ← div_eq_mul_inv, ENNReal.div_eq_div_iff (hN _)
    ENNReal.coe_ne_top (hN _) ENNReal.coe_ne_top, mul_comm, hd, mul_comm]

/-- **Change of variables along the fibres of a map between open groups of units.** In the situation
of `MeasureTheory.haar_image_eq_setLIntegral_of_hasStrictFDerivAt`, but with `Θ` not necessarily
injective, the integral of `δ g` over `U` is the integral over `H` of the sums of `g` over the
fibres of `Θ`. -/
theorem setLIntegral_mul_eq_lintegral_tsum_fiber_of_hasStrictFDerivAt (hι : IsOpenEmbedding ι)
    (μ : Measure H) [μ.IsHaarMeasure] (hU : IsOpen U) (hΘ : ∀ p, ι (Θ p) = θ (ι p))
    (hθ : ∀ p ∈ U, HasStrictFDerivAt θ (θ' p : B →L[K] B) (ι p)) {δ : H → ℝ≥0}
    (hδ : Measurable δ)
    (hdet : ∀ p : U, (normalizedAbsoluteValue K (LinearMap.det (θ' p : B →ₗ[K] B)) : ℝ≥0) *
      (normalizedAbsoluteValue K (Algebra.norm K (ι p)) : ℝ≥0) =
        δ p * (normalizedAbsoluteValue K (Algebra.norm K (ι (Θ p))) : ℝ≥0))
    {g : H → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in U, δ p * g p ∂μ = ∫⁻ q, ∑' p : Θ ⁻¹' {q}, g p ∂μ := by
  have : CompleteSpace B := FiniteDimensional.completeSpace K B
  have hloc := isLocalHomeomorph_of_hasStrictFDerivAt hι hU hΘ hθ
  have : ProperSpace B := FiniteDimensional.proper K B
  have : SecondCountableTopology H := hι.isEmbedding.secondCountableTopology
  have hδ' : Measurable fun p ↦ (δ p : ℝ≥0∞) := hδ.coe_nnreal_ennreal
  have hUm := hU.measurableSet
  have hme := MeasurableEmbedding.subtypeVal hUm
  refine (?_ : _ = ∫⁻ p : U, g p ∂(μ.withDensity fun p ↦ (δ p : ℝ≥0∞)).comap Subtype.val).trans
    (hloc.lintegral_eq_lintegral_tsum_fiber (fun p ↦ ?_) (hg.comp measurable_subtypeVal))
  · rw [lintegral_subtype_comap hUm, setLIntegral_withDensity_eq_setLIntegral_mul _ hδ' hg hUm]
    rfl
  obtain ⟨V, hV, hpV, hinj⟩ := hloc.isLocallyInjective p
  refine ⟨V, hV.mem_nhds hpV, fun s hsV hs ↦ ?_⟩
  rw [hme.comap_apply, withDensity_apply _ (hme.measurableSet_image.2 hs),
    haar_image_eq_setLIntegral_of_hasStrictFDerivAt hι μ hUm hΘ hθ hδ hdet hs (hinj.mono hsV)]

end MeasureTheory
