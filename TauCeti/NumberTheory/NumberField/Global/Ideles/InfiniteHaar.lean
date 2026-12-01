/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MultHaar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace

/-!
# The archimedean factor of the Haar measure on the ideles

For a number field `K` with infinite adeles `K_∞ = ∏_{w | ∞} K_w`, the archimedean factor `d^×x_∞`
of the normalized Haar measure on the ideles is the Haar measure on the infinite ideles `K_∞ˣ`
which is the product of `dx / |x|` at the real places and `2 dx dy / (x² + y²)` at the complex
places. Through the isomorphism of topological groups

`K_∞ˣ ≃ (ℝ^{r₁} × ℂ^{r₂})ˣ ≃ (ℝˣ)^{r₁} × (ℂˣ)^{r₂}`

(`TauCeti.GlobalNumberFields.infiniteIdeleContinuousMulEquiv`) it is the product of main's Haar
measures `realUnitsMultHaar` and `complexUnitsMultHaar`, so it is a Haar measure. Carried to `K_∞`
it is the measure `TauCeti.mixedMultHaar` of the mixed space, which is the additive measure `μ_∞`
(`dx`, `2 dx dy`) with density `∏_w |x_w|_w⁻¹` (`TauCeti.mixedMultHaar_eq_withDensity`): this is
the defining equation of `d^×x_∞`.

## Main definitions

* `TauCeti.GlobalNumberFields.infiniteIdeleContinuousMulEquiv`: `K_∞ˣ ≃ₜ* (ℝˣ)^{r₁} × (ℂˣ)^{r₂}`.
* `TauCeti.GlobalNumberFields.infiniteIdeleHaar`: the Haar measure `d^×x_∞` on `K_∞ˣ`.

## Main results

* `TauCeti.GlobalNumberFields.isHaarMeasure_infiniteIdeleHaar`: `d^×x_∞` is a Haar measure.
* `TauCeti.GlobalNumberFields.map_infiniteIdeleHaar`: its pushforward to the mixed space is
  `TauCeti.mixedMultHaar`.
* `TauCeti.GlobalNumberFields.infiniteIdeleHaar_preimage`: the `d^×x_∞` mass of the units in a
  measurable set of the mixed space is its `TauCeti.mixedMultHaar` mass.
* `TauCeti.GlobalNumberFields.infiniteIdeleHaar_box_one_exp_one`: the box with `[1, e]` at the
  real places and `1 ≤ |z| ≤ e` at the complex places has mass `(4π) ^ r₂`.
-/

public section

noncomputable section

open MeasureTheory Measure NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- The infinite adele ring and the mixed space, as isomorphic topological monoids. -/
def infiniteAdeleContinuousMulEquiv : InfiniteAdeleRing K ≃ₜ* mixedSpace K where
  __ := (InfiniteAdeleRing.ringEquiv_mixedSpace K).toMulEquiv
  continuous_toFun := by
    simpa using (InfiniteAdeleRing.homeomorphMixedSpace K).continuous
  continuous_invFun := by
    simpa using (InfiniteAdeleRing.homeomorphMixedSpace K).symm.continuous

/-- The units of `ℝ^{r₁} × ℂ^{r₂}` as the product `(ℝˣ)^{r₁} × (ℂˣ)^{r₂}`. -/
def mixedSpaceUnitsContinuousMulEquiv :
    (({w : InfinitePlace K // IsReal w} → ℝ)ˣ × ({w : InfinitePlace K // IsComplex w} → ℂ)ˣ) ≃ₜ*
      ({w : InfinitePlace K // IsReal w} → ℝˣ) × ({w : InfinitePlace K // IsComplex w} → ℂˣ) where
  __ := MulEquiv.prodCongr (ContinuousMulEquiv.piUnits (M := fun _ ↦ ℝ)).toMulEquiv
    (ContinuousMulEquiv.piUnits (M := fun _ ↦ ℂ)).toMulEquiv
  continuous_toFun := (map_continuous ContinuousMulEquiv.piUnits).prodMap
    (map_continuous ContinuousMulEquiv.piUnits)
  continuous_invFun := (map_continuous ContinuousMulEquiv.piUnits.symm).prodMap
    (map_continuous ContinuousMulEquiv.piUnits.symm)

/-- **The infinite ideles as a product of real and complex units**:
`K_∞ˣ ≃ₜ* (ℝˣ)^{r₁} × (ℂˣ)^{r₂}`, through the mixed space. -/
def infiniteIdeleContinuousMulEquiv :
    (InfiniteAdeleRing K)ˣ ≃ₜ*
      ({w : InfinitePlace K // IsReal w} → ℝˣ) × ({w : InfinitePlace K // IsComplex w} → ℂˣ) :=
  (Units.mapContinuousMulEquiv (infiniteAdeleContinuousMulEquiv K)).trans
    ((ContinuousMulEquiv.prodUnits _ _).trans (mixedSpaceUnitsContinuousMulEquiv K))

omit [NumberField K] in
/-- Read back in the mixed space, `infiniteIdeleContinuousMulEquiv` is the identity. -/
theorem infiniteIdeleContinuousMulEquiv_apply (x : (InfiniteAdeleRing K)ˣ) :
    Prod.map (fun f w ↦ ((f w : ℝˣ) : ℝ)) (fun g w ↦ ((g w : ℂˣ) : ℂ))
        (infiniteIdeleContinuousMulEquiv K x) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K x := by
  ext w <;> rfl

open scoped Classical in
/-- **The archimedean factor `d^×x_∞` of the Haar measure on the ideles**: the product of
`dx / |x|` at the real places and `2 dx dy / (x² + y²)` at the complex places, on the infinite
ideles `K_∞ˣ`. -/
def infiniteIdeleHaar : Measure (InfiniteAdeleRing K)ˣ :=
  ((Measure.pi fun _ : {w : InfinitePlace K // IsReal w} ↦ realUnitsMultHaar).prod
    (Measure.pi fun _ : {w : InfinitePlace K // IsComplex w} ↦ complexUnitsMultHaar)).map
    (infiniteIdeleContinuousMulEquiv K).symm

open scoped Classical in
/-- The defining formula of `d^×x_∞`, as the transport of a product of Haar measures on the real
and complex units. -/
theorem infiniteIdeleHaar_def : infiniteIdeleHaar K =
    ((Measure.pi fun _ : {w : InfinitePlace K // IsReal w} ↦ realUnitsMultHaar).prod
      (Measure.pi fun _ : {w : InfinitePlace K // IsComplex w} ↦ complexUnitsMultHaar)).map
      (infiniteIdeleContinuousMulEquiv K).symm :=
  (rfl)

open scoped Classical in
instance isHaarMeasure_infiniteIdeleHaar : (infiniteIdeleHaar K).IsHaarMeasure := by
  -- Instance search does not find the product instance through the units of the pi types.
  have := Measure.prod.instIsHaarMeasure
    (Measure.pi fun _ : {w : InfinitePlace K // IsReal w} ↦ realUnitsMultHaar)
    (Measure.pi fun _ : {w : InfinitePlace K // IsComplex w} ↦ complexUnitsMultHaar)
  rw [infiniteIdeleHaar_def]
  exact ContinuousMulEquiv.isHaarMeasure_map _ _

omit [NumberField K] in
/-- The map `K_∞ˣ → ℝ^{r₁} × ℂ^{r₂}`, `x ↦ x` read in the mixed space, is continuous. -/
theorem continuous_ringEquiv_mixedSpace_val :
    Continuous fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x := by
  exact (infiniteAdeleContinuousMulEquiv K).continuous.comp Units.continuous_val

open scoped Classical in
/-- **The defining equation of `d^×x_∞`.** Carried to the mixed space `ℝ^{r₁} × ℂ^{r₂}`, the Haar
measure `d^×x_∞` on `K_∞ˣ` is `TauCeti.mixedMultHaar`, that is the additive measure `μ_∞`
(`dx` at the real places, `2 dx dy` at the complex places) with density `∏_w |x_w|_w⁻¹`
(`TauCeti.mixedMultHaar_eq_withDensity`). -/
theorem map_infiniteIdeleHaar :
    (infiniteIdeleHaar K).map
        (fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) =
      mixedMultHaar K := by
  have hcomp : (fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ∘
      (infiniteIdeleContinuousMulEquiv K).symm =
      Prod.map (fun f w ↦ ((f w : ℝˣ) : ℝ)) (fun g w ↦ ((g w : ℂˣ) : ℂ)) := by
    ext y : 1
    rw [Function.comp_apply, ← infiniteIdeleContinuousMulEquiv_apply,
      ContinuousMulEquiv.apply_symm_apply]
  have hℝ : SigmaFinite (realUnitsMultHaar.map Units.val) := by
    rw [map_val_realUnitsMultHaar]
    infer_instance
  have hℂ : SigmaFinite (complexUnitsMultHaar.map Units.val) := by
    rw [map_val_complexUnitsMultHaar]
    infer_instance
  rw [infiniteIdeleHaar_def, map_map (continuous_ringEquiv_mixedSpace_val K).measurable
      (map_continuous _).measurable, hcomp,
    ← map_prod_map _ _ (by fun_prop) (by fun_prop),
    pi_map_pi fun _ ↦ Units.continuous_val.measurable.aemeasurable,
    pi_map_pi fun _ ↦ Units.continuous_val.measurable.aemeasurable]
  simp_rw [map_val_realUnitsMultHaar, map_val_complexUnitsMultHaar]
  rw [mixedMultHaar_def]

open scoped Classical in
/-- **`d^×x_∞` of a set of units.** For a measurable set `s` of the mixed space, the infinite ideles
whose image in the mixed space lies in `s` have `d^×x_∞` mass `TauCeti.mixedMultHaar K s`. -/
theorem infiniteIdeleHaar_preimage {s : Set (mixedSpace K)} (hs : MeasurableSet s) :
    infiniteIdeleHaar K
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹' s) =
      mixedMultHaar K s := by
  rw [← map_apply (continuous_ringEquiv_mixedSpace_val K).measurable hs, map_infiniteIdeleHaar]

open scoped Classical in
/-- **The unit box of the infinite ideles.** The infinite ideles with `x_w ∈ [1, e]` at every real
place and `1 ≤ |x_w| ≤ e` at every complex place have `d^×x_∞` mass `(4π) ^ r₂`; over `ℚ` this is
`[1, e]`, of mass `1`. -/
theorem infiniteIdeleHaar_box_one_exp_one :
    infiniteIdeleHaar K
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹'
          (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
            Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)})) =
      ENNReal.ofReal (4 * Real.pi) ^ nrComplexPlaces K := by
  rw [infiniteIdeleHaar_preimage, mixedMultHaar_box_one_exp_one]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.preimage continuous_norm.measurable)

end TauCeti.GlobalNumberFields
