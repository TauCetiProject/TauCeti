/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.AffineCover
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Thickening.TwoCharts

/-!
# Lifting vector bundles on a family of curves through nilpotent thickenings

Let `C` be a proper integral curve over a field `k` whose codimension-one local rings are discrete
valuation rings, for example a smooth proper connected curve, and let `T ⟶ T'` be a nilpotent
closed immersion of `k`-schemes with `T'` affine. Then every vector bundle on `C ×ₖ T` lifts to
`C ×ₖ T'`, with the same rank if the rank is constant.

This is the infinitesimal lifting criterion for the stack of vector bundles on `C`, that is, its
formal smoothness over `k`, stated without the stack. No Noetherian or finite type hypothesis is
made on `T` or `T'`. The obstruction to a lift lies in a second cohomology group, which vanishes
because `C ×ₖ T'` is covered by two affine opens with affine intersection; here the lift is built
directly from such a cover.

The squares expressing the two fibre products are arbitrary pullback squares, so the statements
apply to any model of `C ×ₖ T` and `C ×ₖ T'`.

## Main results

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_lift_of_curve_baseChange`: every finite
  locally free sheaf on `C ×ₖ T` lifts to `C ×ₖ T'`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.exists_lift_of_curve_baseChange`: the
  same for bundles of constant rank `r`.
*
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.exists_lift_of_smooth_curve_baseChange`:
  the case of a smooth proper connected curve over any field.

## References

* J. Heinloth, *Uniformization of G-bundles*, Math. Ann. 347 (2010), proof of
  Proposition 1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {k : Type u} [Field k] {C T T' X X' : Scheme.{u}} [C.Over (Spec (.of k))] [IsAffine T']
  {p : X' ⟶ C} {q' : X' ⟶ T'} {g : T' ⟶ Spec (.of k)} {j : X ⟶ X'} {q : X ⟶ T} {i : T ⟶ T'}

/-- **Vector bundles on a family of curves lift through nilpotent thickenings of the base.** Let
`X' = C ×ₖ T'` with `T'` affine, let `i : T ⟶ T'` be a nilpotent closed immersion, and let
`j : X ⟶ X'` be its base change. Then every finite locally free sheaf on `X` is the restriction of
one on `X'`. -/
theorem exists_lift_of_curve_baseChange [C.IsCurveOver k]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    [IsClosedImmersion i] (hnil : IsNilpotent i.ker)
    (hX' : IsPullback p q' (C ↘ Spec (.of k)) g) (hX : IsPullback j q q' i)
    (E : FiniteLocallyFreeSheaf X) :
    ∃ F : FiniteLocallyFreeSheaf X', Nonempty ((Scheme.Modules.pullback j).obj F.obj ≅ E.obj) := by
  have : IsClosedImmersion j := MorphismProperty.of_isPullback hX.flip ‹_›
  obtain ⟨U, V, hU, hV, hUV, hcover⟩ := hX'.exists_two_affine_opens_inf_of_isCurveOver
  exact exists_lift_of_two_affine_opens j
    (Scheme.IdealSheafData.isNilpotent_ker_of_isPullback i hX hnil) hU hV hUV hcover E

/-- In the situation of `FiniteLocallyFreeSheaf.exists_lift_of_curve_baseChange`, every vector
bundle of constant rank `r` on `C ×ₖ T` is the restriction of a vector bundle of constant rank `r`
on `C ×ₖ T'`. -/
theorem FixedRank.exists_lift_of_curve_baseChange [C.IsCurveOver k]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    [IsClosedImmersion i] (hnil : IsNilpotent i.ker)
    (hX' : IsPullback p q' (C ↘ Spec (.of k)) g) (hX : IsPullback j q q' i)
    {r : ℕ} (E : FixedRank X r) :
    ∃ F : FixedRank X' r, Nonempty ((FixedRank.pullback j).obj F ≅ E) := by
  have : IsClosedImmersion j := MorphismProperty.of_isPullback hX.flip ‹_›
  obtain ⟨U, V, hU, hV, hUV, hcover⟩ := hX'.exists_two_affine_opens_inf_of_isCurveOver
  exact FixedRank.exists_lift_of_two_affine_opens j
    (Scheme.IdealSheafData.isNilpotent_ker_of_isPullback i hX hnil) hU hV hUV hcover E

/-- Let `C` be a smooth proper connected curve over any field `k`, and let `T ⟶ T'` be a nilpotent
closed immersion of `k`-schemes with `T'` affine. Then every vector bundle of constant rank `r` on
`C ×ₖ T` is the restriction of a vector bundle of constant rank `r` on `C ×ₖ T'`. -/
theorem FixedRank.exists_lift_of_smooth_curve_baseChange [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [ConnectedSpace C]
    [IsClosedImmersion i] (hnil : IsNilpotent i.ker)
    (hX' : IsPullback p q' (C ↘ Spec (.of k)) g) (hX : IsPullback j q q' i)
    {r : ℕ} (E : FixedRank X r) :
    ∃ F : FixedRank X' r, Nonempty ((FixedRank.pullback j).obj F ≅ E) := by
  have := Scheme.IsCurveOver.of_smooth_of_connected k C
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have := isDiscreteValuationRing_stalk_of_smooth k (X := C)
  exact exists_lift_of_curve_baseChange hnil hX' hX E

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
