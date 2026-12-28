/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.Adeles.StandardFiniteAdeleHaar
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.FundamentalDomain.Op
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Determinant
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar.Prod
import TauCeti.NumberTheory.NumberField.Global.Adeles.SelfDualHaar

/-!
# A fundamental domain for the rational vectors

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame. Its rational
vectors `Λ_V = x⁻¹ E^ι` have a measurable fundamental domain in `𝔸^ι = E_∞^ι × 𝔸_f^ι` for
translation, for every measure: the adelic vectors whose frame coordinates `x u` lie in
`(F × Ô)^ι`, where `F × Ô` is the fundamental domain of `E` in its adeles
(`TauCeti.GlobalNumberFields.adeleFundamentalDomain`). Integrals over `𝔸^ι` against a Haar measure
then unfold into means over the compact quotient `𝔸^ι / Λ_V`, the covolume of `Λ_V` appearing as a
factor. For the measure `ν` that is Lebesgue measure, read in the mixed space, at the infinite
places and the standard Haar measure (`vol(Ô) = 2^{r₂}/√|d_E|`) at the finite places, in each
coordinate, this fundamental domain has measure one: `Λ_V` has covolume one in `𝔸^ι`. For the
standard frame this is `(F × Ô)^ι` itself; in general the frame `x` changes `ν` by the idele norm
of `det x`, which is one.

## Main results

* `FramedHermitianSpace.isAddFundamentalDomain_frameCoords_preimage_pi_adeleFundamentalDomain`:
  the adelic vectors whose frame coordinates lie in `(F × Ô)^ι` form a fundamental domain for
  `Λ_V`, for every measure on `𝔸^ι`.
* `TauCeti.FramedHermitianSpace.exists_isAddFundamentalDomain_range_rationalVectors`: `Λ_V` has a
  measurable fundamental domain for translation by right addition, for every measure on `𝔸^ι`.
* `TauCeti.FramedHermitianSpace.measure_frameCoords_preimage_pi_adeleFundamentalDomain_eq_one`:
  this fundamental domain has measure one.

## References

`measure_frameCoords_preimage_pi_adeleFundamentalDomain_eq_one` is the covolume-one
normalization of the measure in `New.SiegelWeil.siegel_weil_one_vector` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open MeasureTheory NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

section FundamentalDomain

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- **The frame-coordinate box is a fundamental domain**: for every measure on `𝔸^ι`, the adelic
vectors whose frame coordinates `x u` lie in `(F × Ô)^ι` form a fundamental domain for
translation by the rational vectors `Λ_V = x⁻¹ E^ι`, acting by right addition. -/
theorem isAddFundamentalDomain_frameCoords_preimage_pi_adeleFundamentalDomain
    (ν : Measure ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]))) :
    IsAddFundamentalDomain V.rationalVectors.range.op
      (V.frameCoords ⁻¹' Set.univ.pi fun _ ↦ adeleFundamentalDomain E) ν := by
  have h_meas : MeasurableSet
      (V.frameCoords ⁻¹' Set.univ.pi fun _ ↦ adeleFundamentalDomain E) :=
    V.frameCoords.continuous.measurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_adeleFundamentalDomain E)
  refine isAddFundamentalDomain_op_iff.2
    (.of_existsUnique_sub V.rationalVectors (fun _ ↦ AddMonoidHom.mem_range)
      h_meas.nullMeasurableSet fun u ↦ ?_)
  -- In frame coordinates, `u - x⁻¹ γ` is `x u - γ`.
  simpa only [Set.mem_preimage, map_sub, frameCoords_rationalVectors, Pi.sub_def,
    Function.comp_apply] using
    existsUnique_sub_algebraMap_mem_pi_adeleFundamentalDomain E (V.frameCoords u)

/-- **The rational vectors have a fundamental domain**: for every measure on `𝔸^ι` there is a
measurable fundamental domain in `𝔸^ι` for translation by the rational vectors `Λ_V = x⁻¹ E^ι`,
acting by right addition. -/
theorem exists_isAddFundamentalDomain_range_rationalVectors
    (ν : Measure ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]))) :
    ∃ 𝓕, MeasurableSet 𝓕 ∧ IsAddFundamentalDomain V.rationalVectors.range.op 𝓕 ν :=
  ⟨_, V.frameCoords.continuous.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_adeleFundamentalDomain E),
    V.isAddFundamentalDomain_frameCoords_preimage_pi_adeleFundamentalDomain ν⟩

end FundamentalDomain

section Covolume

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

open Classical in
/-- **`Λ_V` has covolume one in `𝔸^ι`**: the adelic vectors whose frame coordinates lie in
`(F × Ô)^ι` have measure one for Lebesgue measure, read in the mixed space, at the infinite places
and the standard Haar measure at the finite places, in each coordinate. -/
theorem measure_frameCoords_preimage_pi_adeleFundamentalDomain_eq_one :
    ((Measure.pi fun _ : ι ↦
        volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).prod
      (Measure.pi fun _ : ι ↦ standardFiniteAdeleHaar E))
      (V.frameCoords ⁻¹' Set.univ.pi fun _ ↦ adeleFundamentalDomain E) = 1 := by
  set ν := (Measure.pi fun _ : ι ↦
    volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).prod
      (Measure.pi fun _ : ι ↦ standardFiniteAdeleHaar E)
  set B := Set.univ.pi fun _ : ι ↦ adeleFundamentalDomain E
  have hB : MeasurableSet B :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_adeleFundamentalDomain E
  have : ν.IsAddHaarMeasure := by
    have : (volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).IsAddHaarMeasure :=
      InfiniteAdeleRing.isAddHaarMeasure_map_ringEquiv_mixedSpace_symm E
    have : (Measure.pi fun _ : ι ↦
        volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).IsAddHaarMeasure :=
      inferInstance
    have : (Measure.pi fun _ : ι ↦ standardFiniteAdeleHaar E).IsAddHaarMeasure := inferInstance
    exact Measure.prod.instIsAddHaarMeasure _ _
  -- For the standard frame the box is `(F × Ô)^ι`, a product of self-dual unit volumes.
  have h_std : ν ((standard E ι).frameCoords ⁻¹' B) = 1 := by
    have h_eq : (standard E ι).frameCoords ⁻¹' B =
        (MeasurableEquiv.arrowProdEquivProdArrow (InfiniteAdeleRing E) 𝔸ᶠ[E] ι).symm ⁻¹' B := by
      ext u
      simp only [B, Set.mem_preimage, Set.mem_univ_pi, frameCoords_apply, frame_standard,
        Prod.fst_one, Prod.snd_one, Units.val_one, Matrix.one_mulVec]
      -- the inverse of `arrowProdEquivProdArrow` pairs the components
      exact Iff.rfl
    rw [h_eq, ((measurePreserving_arrowProdEquivProdArrow _ _ ι _ _).symm _).measure_preimage_equiv,
      Measure.pi_pi]
    simp only [← adeleSelfDualHaar_eq_prod_volume, Finset.prod_const, Finset.card_univ]
    rw [adeleSelfDualHaar_adeleFundamentalDomain, one_pow]
  -- In general the frame coordinates are the standard ones after the adelic action of `x`, which
  -- preserves `ν` since the idele norm of `det x` is one.
  have h_pre : V.frameCoords ⁻¹' B = Prod.adelicMulVec ((V.frame.1 : Matrix ι ι _),
      (V.frame.2 : Matrix ι ι _)) ⁻¹' ((standard E ι).frameCoords ⁻¹' B) := by
    ext u
    have h : V.frameCoords u = (standard E ι).frameCoords
        ((V.frame.1 : Matrix ι ι _).mulVec u.1, (V.frame.2 : Matrix ι ι _).mulVec u.2) :=
      funext fun i ↦ by
        simp only [frameCoords_apply, frame_standard, Prod.fst_one, Prod.snd_one, Units.val_one,
          Matrix.one_mulVec]
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Prod.adelicMulVec_apply, h]
  set x : Matrix ι ι (InfiniteAdeleRing E) × Matrix ι ι 𝔸ᶠ[E] :=
    ((V.frame.1 : Matrix ι ι _), (V.frame.2 : Matrix ι ι _))
  rw [h_pre, ← Measure.map_apply (map_continuous (Prod.adelicMulVec x)).measurable
      ((map_continuous (standard E ι).frameCoords).measurable hB),
    Measure.map_adelicMulVec_addHaar ν V.frame, V.ideleNorm_det_frame]
  simpa using h_std

end Covolume

end FramedHermitianSpace

end TauCeti
