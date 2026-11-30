/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar

/-!
# The normalized Haar measure at the complex place of an imaginary quadratic field

A sanity computation for `TauCeti.GlobalNumberFields.infiniteAdeleHaar`, the normalized Haar
measure on the infinite adeles, which is twice Lebesgue measure at each complex place. Let `K` be
an imaginary quadratic field, that is a number field of degree `2` with a complex place `w`, so
that `K_∞ = K_w ≅ ℂ`. The unit square
`Set.Ico 0 1 ×ℂ Set.Ico 0 1` at `w` (`unitSquare`) has `infiniteAdeleHaar` mass `2`
(`infiniteAdeleHaar_unitSquare`), whereas Lebesgue measure `dx dy` gives the unit square in `ℂ`
mass `1`.
-/

public section

noncomputable section

open MeasureTheory Measure NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.GlobalNumberFields

namespace TauCeti.Examples.ComplexPlaceHaar

/-- Lebesgue measure `dx dy` gives the unit square `Set.Ico 0 1 ×ℂ Set.Ico 0 1` in `ℂ` mass `1`. -/
private theorem volume_Ico_reProdIm_Ico : volume (Set.Ico (0 : ℝ) 1 ×ℂ Set.Ico 0 1) = 1 := by
  refine (Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet).trans ?_
  simp [Measure.volume_eq_prod, Real.volume_Ico]

variable {K : Type*} [Field K] [NumberField K]

/-- The infinite adeles of `K` whose coordinate at the complex place `w` lies in the unit square
`Set.Ico 0 1 ×ℂ Set.Ico 0 1`; when `w` is the only infinite place, this is the unit square in
`K_∞ = K_w ≅ ℂ`. -/
def unitSquare (w : {w : InfinitePlace K // w.IsComplex}) : Set (InfiniteAdeleRing K) :=
  InfiniteAdeleRing.continuousAddEquivMixedSpace K ⁻¹' {x | x.2 w ∈ Set.Ico 0 1 ×ℂ Set.Ico 0 1}

omit [NumberField K] in
/-- Membership in `unitSquare w` reads off the coordinate at `w` in the mixed space. -/
theorem mem_unitSquare_iff {w : {w : InfinitePlace K // w.IsComplex}} {x : InfiniteAdeleRing K} :
    x ∈ unitSquare w ↔
      (InfiniteAdeleRing.continuousAddEquivMixedSpace K x).2 w ∈ Set.Ico 0 1 ×ℂ Set.Ico 0 1 :=
  Iff.rfl

open scoped Classical in
/-- **`infiniteAdeleHaar` gives the unit square at a complex place mass `2`.** For a number
field `K` of degree `2` with a complex place `w` (an imaginary quadratic field), the unit square
at `w` has `infiniteAdeleHaar` mass `2`, twice its Lebesgue mass `1`. -/
theorem infiniteAdeleHaar_unitSquare (hK : Module.finrank ℚ K = 2)
    (w : {w : InfinitePlace K // w.IsComplex}) : infiniteAdeleHaar K (unitSquare w) = 2 := by
  have hpos : 0 < nrComplexPlaces K := Fintype.card_pos_iff.mpr ⟨w⟩
  have hrank := card_add_two_mul_card_eq_rank K
  have h1 : nrComplexPlaces K = 1 := by omega
  have : Subsingleton {w : InfinitePlace K // w.IsComplex} :=
    Fintype.card_le_one_iff_subsingleton.mp h1.le
  have : IsEmpty {w : InfinitePlace K // w.IsReal} :=
    Fintype.card_eq_zero_iff.mp (show nrRealPlaces K = 0 by omega)
  -- The image of `unitSquare w` in the mixed space is the square at `w`, times the empty
  -- product over the real places.
  have hImage : InfiniteAdeleRing.continuousAddEquivMixedSpace K '' unitSquare w =
      Set.univ ×ˢ Set.univ.pi fun _ ↦ Set.Ico 0 1 ×ℂ Set.Ico 0 1 := by
    rw [unitSquare,
      Set.image_preimage_eq _ (InfiniteAdeleRing.continuousAddEquivMixedSpace K).surjective]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_pi, true_implies,
      true_and]
    exact ⟨fun h v ↦ Subsingleton.elim v w ▸ h, fun h ↦ h w⟩
  -- That product has Lebesgue mass `1`.
  have hVol : volume (Set.univ ×ˢ Set.univ.pi fun _ ↦ Set.Ico 0 1 ×ℂ Set.Ico 0 1 :
      Set (mixedSpace K)) = 1 := by
    simp [volume_eq_prod, volume_pi, volume_Ico_reProdIm_Ico]
  rw [infiniteAdeleHaar_apply, hImage, hVol, h1]
  norm_num

end TauCeti.Examples.ComplexPlaceHaar
