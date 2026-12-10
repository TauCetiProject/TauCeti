/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MultHaar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic

/-!
# The archimedean factor of the Haar measure on the ideles

For a number field `K` with infinite adeles `K_∞ = ∏_{w | ∞} K_w`, the archimedean factor `d^×x_∞`
of the normalized Haar measure on the ideles is the Haar measure on the infinite ideles `K_∞ˣ`
which is the product of `dx / |x|` at the real places and `2 dx dy / (x² + y²)` at the complex
places. Through the isomorphism of topological groups

`K_∞ˣ ≃ (ℝ^{r₁} × ℂ^{r₂})ˣ ≃ (ℝˣ)^{r₁} × (ℂˣ)^{r₂}`

(`TauCeti.GlobalNumberFields.infiniteIdeleContinuousMulEquiv`) it is the product of the Haar
measures `TauCeti.realUnitsMultHaar` and `TauCeti.complexUnitsMultHaar`, so it is a Haar measure.
Carried to `K_∞` it is the measure `TauCeti.mixedMultHaar` of the mixed space, which is the
additive measure `μ_∞` (`dx`, `2 dx dy`) with density `∏_w |x_w|_w⁻¹`
(`TauCeti.mixedMultHaar_eq_withDensity`): this is the defining equation of `d^×x_∞`.

## Main definitions

* `TauCeti.GlobalNumberFields.infiniteIdeleHaar`: the Haar measure `d^×x_∞` on `K_∞ˣ`.

## Main results

* `TauCeti.GlobalNumberFields.isHaarMeasure_infiniteIdeleHaar`: `d^×x_∞` is a Haar measure.
* `TauCeti.GlobalNumberFields.isOpenEmbedding_ringEquiv_mixedSpace_units`: reading an infinite
  idele in the mixed space gives an open embedding when there are finitely many infinite places.
* `TauCeti.GlobalNumberFields.measurable_ringEquiv_mixedSpace_units`: this map is measurable.
* `TauCeti.GlobalNumberFields.mixedEmbedding_norm_ringEquiv_mixedSpace_units_pos`: the mixed-space
  norm is positive on the image of this map.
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
  Topology

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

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
/-- Reading an infinite idele in the mixed space `ℝ^{r₁} × ℂ^{r₂}` is continuous. -/
theorem continuous_ringEquiv_mixedSpace_units :
    Continuous fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x :=
  (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp Units.continuous_val

omit [NumberField K] in
/-- With finitely many infinite places, the infinite ideles form an open subspace of the mixed
space. -/
theorem isOpenEmbedding_ringEquiv_mixedSpace_units [Finite (InfinitePlace K)] :
    IsOpenEmbedding (fun x : (InfiniteAdeleRing K)ˣ ↦
      InfiniteAdeleRing.ringEquiv_mixedSpace K x) := by
  let : IsOpenUnits (InfiniteAdeleRing K) :=
    inferInstanceAs (IsOpenUnits ((v : InfinitePlace K) → v.Completion))
  simpa only [Function.comp_def, InfiniteAdeleRing.homeomorphMixedSpace_apply] using
    (InfiniteAdeleRing.homeomorphMixedSpace K).isOpenEmbedding.comp
      (IsOpenUnits.isOpenEmbedding_unitsVal (M := InfiniteAdeleRing K))

/-- Reading an infinite idele in the mixed space `ℝ^{r₁} × ℂ^{r₂}` is measurable. -/
theorem measurable_ringEquiv_mixedSpace_units :
    Measurable fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x :=
  (continuous_ringEquiv_mixedSpace_units K).measurable

/-- The absolute algebra norm of the mixed-space image of an infinite idele is positive. -/
theorem mixedEmbedding_norm_ringEquiv_mixedSpace_units_pos (x : (InfiniteAdeleRing K)ˣ) :
    0 < mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K x) :=
  (mixedEmbedding.norm_nonneg _).lt_of_ne' <|
    ((x.isUnit.map (InfiniteAdeleRing.ringEquiv_mixedSpace K)).map mixedEmbedding.norm).ne_zero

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
    rw [Function.comp_apply, coe_infiniteIdeleContinuousMulEquiv_symm_apply,
      RingEquiv.apply_symm_apply, Prod.map_apply]
  have hℝ : SigmaFinite (realUnitsMultHaar.map Units.val) := by
    rw [map_val_realUnitsMultHaar]
    infer_instance
  have hℂ : SigmaFinite (complexUnitsMultHaar.map Units.val) := by
    rw [map_val_complexUnitsMultHaar]
    infer_instance
  rw [infiniteIdeleHaar_def,
    map_map (measurable_ringEquiv_mixedSpace_units K) (map_continuous _).measurable, hcomp,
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
  rw [← map_apply (measurable_ringEquiv_mixedSpace_units K) hs, map_infiniteIdeleHaar]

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
