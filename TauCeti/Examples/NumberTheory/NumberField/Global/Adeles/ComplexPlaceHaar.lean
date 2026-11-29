/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar

/-!
# The normalized Haar measure at the complex place of an imaginary quadratic field

Check of `TauCeti.GlobalNumberFields.infiniteAdeleHaar`, the normalized Haar measure on the
infinite adeles, which is twice Lebesgue measure at each complex place. Let `K` be an imaginary
quadratic field, that is a totally complex number field of degree `2`, so that `K_∞ = K_w ≅ ℂ`
for its unique complex place `w`. The unit square `{z : 0 ≤ Re z < 1, 0 ≤ Im z < 1}` at `w`
(`unitSquare`) has `infiniteAdeleHaar` mass `2` (`infiniteAdeleHaar_unitSquare`), whereas
Lebesgue measure `dx dy` gives the square in `ℂ` mass `1` (`volume_square`).
-/

public section

noncomputable section

open MeasureTheory Measure NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.GlobalNumberFields

namespace TauCeti.Examples.ComplexPlaceHaar

/-- The unit square `{z : 0 ≤ Re z < 1, 0 ≤ Im z < 1}` in `ℂ`. -/
def square : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Set.Ico 0 1 ×ˢ Set.Ico 0 1)

/-- **Lebesgue measure `dx dy` gives the unit square mass `1`.** -/
theorem volume_square : volume square = 1 := by
  rw [square, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    prod_prod, Real.volume_Ico]
  simp

variable {K : Type*} [Field K] [NumberField K]

/-- The infinite adeles of `K` whose coordinate at the complex place `w` lies in the unit square;
when `w` is the only infinite place, this is the unit square in `K_∞ = K_w ≅ ℂ`. -/
def unitSquare (w : {w : InfinitePlace K // w.IsComplex}) : Set (InfiniteAdeleRing K) :=
  InfiniteAdeleRing.continuousAddEquivMixedSpace K ⁻¹' {x | x.2 w ∈ square}

open scoped Classical in
/-- **The Check at the complex place of an imaginary quadratic field.** For a totally complex
number field `K` of degree `2`, the unit square at its complex place `w` has `infiniteAdeleHaar`
mass `2`: the normalized measure is `2 dx dy` there. -/
theorem infiniteAdeleHaar_unitSquare [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (w : {w : InfinitePlace K // w.IsComplex}) : infiniteAdeleHaar K (unitSquare w) = 2 := by
  have h1 : nrComplexPlaces K = 1 := by
    have := IsTotallyComplex.finrank (K := K)
    omega
  have : Subsingleton {w : InfinitePlace K // w.IsComplex} :=
    Fintype.card_le_one_iff_subsingleton.mp h1.le
  have : IsEmpty {w : InfinitePlace K // w.IsReal} :=
    ⟨fun v ↦ not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex v.val) v.property⟩
  have hS : {x : mixedSpace K | x.2 w ∈ square} = Set.univ ×ˢ Set.univ.pi fun _ ↦ square := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_pi, true_implies,
      true_and]
    exact ⟨fun h v ↦ Subsingleton.elim v w ▸ h, fun h ↦ h w⟩
  rw [infiniteAdeleHaar_apply, unitSquare,
    Set.image_preimage_eq _ (InfiniteAdeleRing.continuousAddEquivMixedSpace K).surjective, h1,
    hS, volume_eq_prod, prod_prod, volume_pi_pi, volume_pi, Measure.pi_of_empty]
  simp [volume_square]

end TauCeti.Examples.ComplexPlaceHaar
