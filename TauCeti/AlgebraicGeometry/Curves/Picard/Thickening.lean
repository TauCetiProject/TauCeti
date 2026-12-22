/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.AffineCover
public import TauCeti.AlgebraicGeometry.LineBundle.Thickening
import TauCeti.CategoryTheory.Comma.Over

/-!
# Lifting line bundles on a curve through nilpotent thickenings

For a proper integral curve with discrete valuation rings at its codimension-one points,
the two affine opens remain an affine cover with affine intersection after base change to
an affine scheme. Line bundles therefore lift through nilpotent thickenings of affine test
schemes. This includes smooth proper connected curves over any field.

## References

* [Stacks Project, Section 37.4](https://stacks.math.columbia.edu/tag/0C6Q).
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- For a nilpotent thickening `T ⟶ T'` with `T'` affine over `k`, every line-bundle class
on `C ×ₖ T` lifts to `C ×ₖ T'`. -/
theorem pullback_surjective_of_curve_baseChange {k : Type u} [Field k]
    (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    {T T' : Scheme.{u}} [IsAffine T'] (g : T' ⟶ Spec (.of k))
    (i : T ⟶ T') [IsClosedImmersion i] (hnil : IsNilpotent i.ker) :
    Function.Surjective (pullback (pullback.fst (pullback.snd (C ↘ Spec (.of k)) g) i)) := by
  obtain ⟨U, V, hU, hV, hcover⟩ := C.exists_two_affine_opens (k := k)
  let f : C ⟶ Spec (.of k) := C ↘ Spec (.of k)
  let p := Limits.pullback.fst f g
  have : IsAffineHom p :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g).flip
      inferInstance
  have : C.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  have hUV : IsAffineOpen (U ⊓ V) := hU.inf hV
  have hnil' := Scheme.IdealSheafData.isNilpotent_ker_of_isPullback i
    (IsPullback.of_hasPullback (Limits.pullback.snd f g) i) hnil
  apply pullback_surjective_of_two_affine_opens _ hnil' (hU.preimage p) (hV.preimage p) _
    (p.preimage_sup_eq_top hcover)
  rw [← Scheme.Hom.preimage_inf]
  exact hUV.preimage p

/-- For a nilpotent thickening of affine test schemes over `k`, pullback on line-bundle classes
along base change to `C` is surjective. This is the slice-category form of
`pullback_surjective_of_curve_baseChange`. -/
theorem pullback_surjective_over_of_curve {k : Type u} [Field k]
    (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    {T T' : Over (Spec (.of k))} [IsAffine T'.left]
    (i : T ⟶ T') [IsClosedImmersion i.left] (h : IsNilpotent i.left.ker) :
    Function.Surjective (pullback ((Over.pullback (C ↘ Spec (.of k))).map i).left) := by
  let f := C ↘ Spec (CommRingCat.of k)
  let e := pullbackSymmetry T'.hom f
  have he : IsPullback e.hom (Limits.pullback.fst T'.hom f) (Limits.pullback.snd f T'.hom)
      (𝟙 T'.left) :=
    IsPullback.of_horiz_isIso ⟨by simp [e]⟩
  have H : IsPullback (((Over.pullback f).map i).left ≫ e.hom) (Limits.pullback.fst T.hom f)
      (Limits.pullback.snd f T'.hom) i.left := by
    simpa only [Category.comp_id] using (Over.isPullback_pullback_map_left f i).paste_horiz he
  intro a
  have hLift : Function.Surjective (pullback
      (Limits.pullback.fst (Limits.pullback.snd f T'.hom) i.left)) :=
    pullback_surjective_of_curve_baseChange C T'.hom i.left h
  obtain ⟨A, hA⟩ := hLift (pullback H.isoPullback.inv a)
  refine ⟨pullback e.hom A, ?_⟩
  rw [pullback_comp, ← H.isoPullback_hom_fst, ← pullback_comp, hA]
  exact pullback_pullback_of_comp_eq_id H.isoPullback.hom_inv_id a

/-- For a smooth proper connected curve `C` over `k` and a nilpotent thickening `T ⟶ T'`
with `T'` affine over `k`, every line-bundle class on `C ×ₖ T` lifts to `C ×ₖ T'`. -/
theorem pullback_surjective_of_smooth_curve_baseChange {k : Type u} [Field k]
    (C : Scheme.{u}) [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [ConnectedSpace C] {T T' : Scheme.{u}} [IsAffine T'] (g : T' ⟶ Spec (.of k))
    (i : T ⟶ T') [IsClosedImmersion i] (hnil : IsNilpotent i.ker) :
    Function.Surjective (pullback (pullback.fst (pullback.snd (C ↘ Spec (.of k)) g) i)) := by
  have := Scheme.IsCurveOver.of_smooth_of_connected k C
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have := isDiscreteValuationRing_stalk_of_smooth k (X := C)
  exact pullback_surjective_of_curve_baseChange C g i hnil

end TauCeti.AlgebraicGeometry.LineBundleClass
