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
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Integral.LocalHomeomorph
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.NumberTheory.LocalField.Haar.Jacobian
import TauCeti.Topology.Algebra.Algebra.Norm.Basic
import TauCeti.Topology.Algebra.Algebra.Units
import TauCeti.Topology.Algebra.Group.Units.Embedding

/-!
# Haar measure on the units of an algebra over a local field

Let `B` be a finite-dimensional algebra over a nonarchimedean local field `K`, with norm
`N : B → K`, `N(b) = det (x ↦ b x)`. If `db` is an additive Haar measure on `B`, then
`|N(b)|⁻¹ db` is a left Haar measure on `Bˣ`, and every left Haar measure on `Bˣ` arises in this way
from exactly one `db`. This file proves the first statement and the existence in the second, for any
topological group `H` with an open embedding `H → B` that is multiplicative. Besides `H = Bˣ` this
covers the group of the units of a larger algebra that lie in `B`.

With this description the change of variables for `db` becomes one for the Haar measure of `H`. Here
the topologies of `K` and `B` are given by norms, and that of `B` is ultrametric. Let
`Θ : U → H` be defined on an open subset of `H` and given in the coordinates of `B` by a function
`θ` with invertible strict derivatives. Then `Θ` is a local homeomorphism, by
`Topology.IsOpenEmbedding.isLocalHomeomorph_of_hasStrictFDerivAt`, with Jacobian
`δ(p) = |det θ'(p)| |N(p)| / |N(Θ(p))|` for the Haar measure, and the integral of `δ g` over `U` is
the integral over `H` of the sums of `g` over the fibres of `Θ`. The map `Θ` need not be injective.

## Main results

* `MeasureTheory.Measure.isHaarMeasure_comap_withDensity_inv_normalizedAbsoluteValue_algebraNorm`:
  `|N(b)|⁻¹ db` is a left Haar measure on `H`.
* `MeasureTheory.Measure.exists_isAddHaarMeasure_eq_comap_withDensity`: every left Haar measure on
  `H` is `|N(b)|⁻¹ db` for some `db`.
* `MeasureTheory.haar_image_eq_setLIntegral_of_hasStrictFDerivAt`,
  `MeasureTheory.setLIntegral_mul_eq_lintegral_tsum_fiber_of_hasStrictFDerivAt`: change of variables
  where `Θ` is injective, and along its fibres.
-/

public section

open MeasureTheory Measure Set Topology TauCeti
open scoped ENNReal NNReal

namespace TauCeti

/-- The density `|N(b)|⁻¹` is measurable. -/
theorem measurable_inv_normalizedAbsoluteValue_algebraNorm {K B : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Ring B] [Algebra K B] [TopologicalSpace B]
    [IsModuleTopology K B] [MeasurableSpace B] [BorelSpace B] :
    Measurable fun b : B ↦
      ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  have h := ((continuous_normalizedAbsoluteValue_rpow (K := K) 1).comp
    (continuous_algebraNorm K B)).measurable
  simp only [Function.comp_def, ENNReal.rpow_one] at h
  exact h.inv

end TauCeti

namespace MeasureTheory.Measure

variable {K B H : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Ring B] [Algebra K B] [FiniteDimensional K B]
  [TopologicalSpace B] [IsModuleTopology K B] [MeasurableSpace B] [BorelSpace B]

/-- The measure `|N(b)|⁻¹ db` is invariant under multiplication by units from the left. -/
theorem map_smul_withDensity_inv_normalizedAbsoluteValue_algebraNorm (lam : Measure B)
    [lam.IsAddHaarMeasure] (u : Bˣ) :
    (lam.withDensity fun b ↦ ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) :
      ℝ≥0∞)⁻¹).map (u • ·) =
        lam.withDensity fun b ↦ ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) :
          ℝ≥0∞)⁻¹ := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing K B
  have : LocallyCompactSpace B := ModuleTopology.locallyCompactSpace (Module.finBasis K B)
  have : SecondCountableTopology B := ModuleTopology.secondCountableTopology (Module.finBasis K B)
  have hc : ((normalizedAbsoluteValue K (Algebra.norm K u.val) : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (coe_normalizedAbsoluteValue_ne_zero
      (u.isUnit.map (Algebra.norm K)).ne_zero)
  have hdet : LinearMap.det (DistribSMul.toLinearMap K B u) = Algebra.norm K u.val := by
    rw [Algebra.norm_apply]
    exact congrArg LinearMap.det (LinearMap.ext fun _ ↦ Units.smul_def _ _)
  refine map_smul_withDensity lam u fun b ↦ ?_
  have hmul : ((normalizedAbsoluteValue K (Algebra.norm K (u • b)) : ℝ≥0) : ℝ≥0∞) =
      (normalizedAbsoluteValue K (Algebra.norm K u.val) : ℝ≥0) *
        (normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) := by
    simp only [Units.smul_def, smul_eq_mul, map_mul, NNRat.cast_mul, ENNReal.coe_mul]
  rw [distribHaarChar_eq_normalizedAbsoluteValue_det_of_isModuleTopology K, hdet, hmul,
    ENNReal.mul_inv (.inl hc) (.inl ENNReal.coe_ne_top),
    ENNReal.mul_inv_cancel_left hc ENNReal.coe_ne_top]

/-- A group that is openly embedded in `B` is a second countable locally compact group. -/
private theorem topologicalProperties_of_isOpenEmbedding (K : Type*) {B H : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] [TopologicalSpace B] [IsModuleTopology K B] [Group H]
    [TopologicalSpace H] {ι : H →* B} (hι : IsOpenEmbedding ι) :
    IsTopologicalGroup H ∧ LocallyCompactSpace H ∧ SecondCountableTopology H := by
  have : LocallyCompactSpace B := ModuleTopology.locallyCompactSpace (Module.finBasis K B)
  have : SecondCountableTopology B := ModuleTopology.secondCountableTopology (Module.finBasis K B)
  have : ContinuousMul B := (IsModuleTopology.isTopologicalRing K B).toContinuousMul
  have := IsModuleTopology.isOpenUnits K B
  exact ⟨hι.isInducing.isTopologicalGroup_of_isOpenUnits, hι.locallyCompactSpace,
    hι.isEmbedding.secondCountableTopology⟩

variable [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]

/-- **`|N(b)|⁻¹ db` is a Haar measure on an open group of units.** Let `H` be a group with a
multiplicative open embedding `ι` into the finite-dimensional algebra `B`, for instance the group
`Bˣ`. The pullback to `H` of `|N(b)|⁻¹ db`, for an additive Haar measure `db` on `B`, is a left Haar
measure. -/
theorem isHaarMeasure_comap_withDensity_inv_normalizedAbsoluteValue_algebraNorm {ι : H →* B}
    (hι : IsOpenEmbedding ι) (lam : Measure B) [lam.IsAddHaarMeasure] :
    ((lam.withDensity fun b ↦ ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) :
      ℝ≥0∞)⁻¹).comap ι).IsHaarMeasure := by
  have : LocallyCompactSpace B := ModuleTopology.locallyCompactSpace (Module.finBasis K B)
  have : SecondCountableTopology B := ModuleTopology.secondCountableTopology (Module.finBasis K B)
  have : ContinuousMul B := (IsModuleTopology.isTopologicalRing K B).toContinuousMul
  obtain ⟨_, _, _⟩ := topologicalProperties_of_isOpenEmbedding K hι
  have hm : MeasurableEmbedding ι := hι.measurableEmbedding
  let w : B → ℝ≥0∞ := fun b ↦ ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹
  let v : H → ℝ≥0 := fun h ↦ (normalizedAbsoluteValue K (Algebra.norm K (ι h)) : ℝ≥0)⁻¹
  have hN (h : H) : (normalizedAbsoluteValue K (Algebra.norm K (ι h)) : ℝ≥0) ≠ 0 :=
    coe_normalizedAbsoluteValue_ne_zero (((Group.isUnit h).map ι).map (Algebra.norm K)).ne_zero
  have hv : Continuous v := by
    have habs : Continuous fun a : K ↦ (normalizedAbsoluteValue K a : ℝ≥0) :=
      NNReal.isEmbedding_coe.continuous_iff.2 continuous_normalizedAbsoluteValue
    exact (habs.comp ((continuous_algebraNorm K B).comp hι.continuous)).inv₀ hN
  -- In terms of the pullback of `db`, the measure has the continuous positive density `v`.
  have : IsFiniteMeasureOnCompacts (lam.comap ι) := .comap' lam hι.continuous hm
  have : (lam.comap ι).IsOpenPosMeasure := .comap lam hι
  have hdensity : (lam.withDensity w).comap ι = (lam.comap ι).withDensity fun h ↦ v h :=
    Measure.ext fun s hs ↦ by
      simp only [v, ENNReal.coe_inv (hN _)]
      rw [hm.comap_apply, withDensity_apply _ (hm.measurableSet_image.2 hs),
        withDensity_apply _ hs, ← hm.setLIntegral_comap_of_subset_range (image_subset_range ι s),
        preimage_image_eq _ hι.injective]
  have : IsLocallyFiniteMeasure ((lam.withDensity w).comap ι) := hdensity ▸ .withDensity_coe hv
  have : ((lam.withDensity w).comap ι).IsOpenPosMeasure :=
    hdensity ▸ (withDensity_absolutelyContinuous' hv.measurable.coe_nnreal_ennreal.aemeasurable
      (ae_of_all _ fun h ↦ ENNReal.coe_ne_zero.2 (inv_ne_zero (hN h)))).isOpenPosMeasure
  -- Left translation by `g` is multiplication by the unit `ι g` in the coordinates of `B`.
  have : ((lam.withDensity w).comap ι).IsMulLeftInvariant := ⟨fun g ↦ by
    have hg : (lam.withDensity w).map (ι g * ·) = lam.withDensity w := by
      simpa only [Units.smul_def, smul_eq_mul, MonoidHom.coe_toHomUnits] using
        map_smul_withDensity_inv_normalizedAbsoluteValue_algebraNorm lam (ι.toHomUnits g)
    have hgm : Measurable (ι g * ·) := measurable_const_mul _
    have hrange : (ι g * ·) ⁻¹' range ι = range ι := Set.ext fun b ↦
      ⟨fun ⟨v, hv⟩ ↦ ⟨g⁻¹ * v, by
        rw [map_mul, hv, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩,
        fun ⟨v, hv⟩ ↦ ⟨g * v, by rw [map_mul, hv]⟩⟩
    have hrestrict : ((lam.withDensity w).restrict (range ι)).map (ι g * ·) =
        (lam.withDensity w).restrict (range ι) := by
      conv_rhs => rw [← hg, restrict_map hgm hm.measurableSet_range, hrange]
    rw [← hm.comap_map (((lam.withDensity w).comap ι).map (g * ·)),
      map_map hm.measurable (measurable_const_mul g),
      show ι ∘ (g * ·) = (ι g * ·) ∘ ι from funext fun h ↦ map_mul ι g h,
      ← map_map hgm hm.measurable, hm.map_comap, hrestrict, ← hm.map_comap, hm.comap_map]⟩
  exact { }

/-- **Every Haar measure on an open group of units is `|N(b)|⁻¹ db`.** Let `H` be a group with
a multiplicative open embedding `ι` into the finite-dimensional algebra `B`, for instance the group
`Bˣ`. Every left Haar measure on `H` is the pullback of `|N(b)|⁻¹ db` for some additive Haar measure
`db` on `B`. -/
theorem exists_isAddHaarMeasure_eq_comap_withDensity {ι : H →* B} (hι : IsOpenEmbedding ι)
    (μ : Measure H) [μ.IsHaarMeasure] :
    ∃ lam : Measure B, lam.IsAddHaarMeasure ∧ μ = (lam.withDensity fun b ↦
      ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹).comap ι := by
  have : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup K B
  have : LocallyCompactSpace B := ModuleTopology.locallyCompactSpace (Module.finBasis K B)
  have : SecondCountableTopology B := ModuleTopology.secondCountableTopology (Module.finBasis K B)
  obtain ⟨_, _, _⟩ := topologicalProperties_of_isOpenEmbedding K hι
  let μ₀ : Measure H := ((addHaar : Measure B).withDensity fun b ↦
    ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹).comap ι
  have : μ₀.IsHaarMeasure :=
    isHaarMeasure_comap_withDensity_inv_normalizedAbsoluteValue_algebraNorm hι addHaar
  refine ⟨haarScalarFactor μ μ₀ • addHaar,
    IsAddHaarMeasure.nnreal_smul _ (haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne', ?_⟩
  conv_lhs => rw [isMulLeftInvariant_eq_smul μ μ₀]
  rw [ENNReal.smul_def, ENNReal.smul_def, withDensity_smul_measure, comap_smul]

end MeasureTheory.Measure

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
of `MeasureTheory.haar_image_eq_setLIntegral_of_hasStrictFDerivAt`, but with `U` open and `Θ` not
necessarily injective, the integral of `δ g` over `U`, for a measurable function `g ≥ 0`, is the
integral over `H` of the sums of `g` over the fibres of `Θ`. -/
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
  have hloc := (hι.comp hU.isOpenEmbedding_subtypeVal).isLocalHomeomorph_of_hasStrictFDerivAt
    hι hΘ fun p ↦ hθ p p.property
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
    haar_image_eq_setLIntegral_of_hasStrictFDerivAt hι μ hUm hΘ hθ hδ hdet hs (hinj.mono hsV)]

end MeasureTheory
