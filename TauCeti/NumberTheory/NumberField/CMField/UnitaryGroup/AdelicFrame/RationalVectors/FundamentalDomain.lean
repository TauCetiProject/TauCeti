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

/-!
# A fundamental domain for the rational vectors

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame. Its rational
vectors `Λ_V = x⁻¹ E^ι` have a measurable fundamental domain in `𝔸^ι = E_∞^ι × 𝔸_f^ι` for
translation, for every measure: the adelic vectors whose frame coordinates `x u` lie in
`(F × Ô)^ι`, where `F × Ô` is the fundamental domain of `E` in its adeles
(`TauCeti.GlobalNumberFields.adeleFundamentalDomain`). Integrals over `𝔸^ι` against a Haar measure
then unfold into means over the compact quotient `𝔸^ι / Λ_V`, the covolume of `Λ_V` appearing as a
factor. For the standard frame and the measure `ν` that is Lebesgue measure, read in the mixed
space, at the infinite places and the standard Haar measure (`vol(Ô) = 2^{r₂}/√|d_E|`) at the
finite places, in each coordinate, this fundamental domain has measure one: `E^ι` has covolume
one in `𝔸^ι`.

## Main results

* `TauCeti.FramedHermitianSpace.isAddFundamentalDomain_frameCoords_preimage`: the adelic vectors
  whose frame coordinates lie in `(F × Ô)^ι` form a fundamental domain for `Λ_V`, for every
  measure on `𝔸^ι`.
* `TauCeti.FramedHermitianSpace.exists_isAddFundamentalDomain_range_rationalVectors`: `Λ_V` has a
  measurable fundamental domain for translation by right addition, for every measure on `𝔸^ι`.
* `TauCeti.FramedHermitianSpace.measure_frameCoords_preimage_standard`: for the standard frame
  this fundamental domain has measure one.

## References

`measure_frameCoords_preimage_standard` is the covolume-one normalization of the measure in
`New.SiegelWeil.siegel_weil_one_vector` in `src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open MeasureTheory NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- **The frame-coordinate box is a fundamental domain**: for every measure on `𝔸^ι`, the adelic
vectors whose frame coordinates `x u` lie in `(F × Ô)^ι` form a fundamental domain for
translation by the rational vectors `Λ_V = x⁻¹ E^ι`, acting by right addition. -/
theorem isAddFundamentalDomain_frameCoords_preimage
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
    V.isAddFundamentalDomain_frameCoords_preimage ν⟩

open Classical in
/-- **`E^ι` has covolume one in `𝔸^ι`**: for the standard frame, the adelic vectors whose
coordinates lie in `(F × Ô)^ι` have measure one for Lebesgue measure, read in the mixed space, at
the infinite places and the standard Haar measure at the finite places, in each coordinate. -/
theorem measure_frameCoords_preimage_standard :
    ((Measure.pi fun _ : ι ↦
        volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).prod
      (Measure.pi fun _ : ι ↦ standardFiniteAdeleHaar E))
      ((standard E ι).frameCoords ⁻¹' Set.univ.pi fun _ ↦ adeleFundamentalDomain E) = 1 := by
  have h_eq : (standard E ι).frameCoords ⁻¹' (Set.univ.pi fun _ ↦ adeleFundamentalDomain E) =
      (MeasurableEquiv.arrowProdEquivProdArrow (InfiniteAdeleRing E) 𝔸ᶠ[E] ι).symm ⁻¹'
        Set.univ.pi fun _ ↦ adeleFundamentalDomain E := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ_pi, frameCoords_apply, frame_standard,
      Prod.fst_one, Prod.snd_one, Units.val_one, Matrix.one_mulVec]
    -- the inverse of `arrowProdEquivProdArrow` pairs the components
    exact Iff.rfl
  have hμ : standardFiniteAdeleHaar E (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E) =
      2 ^ InfinitePlace.nrComplexPlaces E / NNReal.sqrt ‖discr E‖₊ := by
    rw [standardFiniteAdeleHaar_integralAdeles, volIntegralAdeles_def,
      ENNReal.coe_div (by simp [discr_ne_zero]), ENNReal.coe_pow, ENNReal.coe_ofNat]
    norm_cast
  rw [h_eq, ((measurePreserving_arrowProdEquivProdArrow _ _ ι _ _).symm _).measure_preimage_equiv,
    Measure.pi_pi]
  simp [measure_adeleFundamentalDomain_eq_one E _ hμ]

end FramedHermitianSpace

end TauCeti
