/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic

/-!
# The point map of a change of Weierstrass variables

The point map of the degree-one isogeny associated to a change of variables agrees with
the coordinate formula. This allows isogeny functoriality, in particular that of the
Weil pairing, to be used with explicit isomorphisms of Weierstrass models.

The direction matters here. For `C • W = W'` the isogeny goes from `W` to `W'`, whereas
`WeierstrassCurve.Affine.Point.addEquivVariableChange W C` goes from `C • W` to `W`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1 and III.4.
-/

public section

open TauCeti.Isogeny WeierstrassCurve.Affine

namespace WeierstrassCurve.VariableChange

variable {F : Type*} [Field F] [DecidableEq F] {W W' : WeierstrassCurve F}

/-- A change of variables acts on points by the inverse coordinate substitution, with
the resulting point transported along the equality of target models. -/
@[simp]
theorem pointMap_ofIsogeny_variableChangeIsogeny [W.IsElliptic]
    (C : VariableChange F) (h : C • W = W') (P : W.toAffine.Point) :
    letI : W'.IsElliptic := h ▸ (inferInstance : (C • W).IsElliptic)
    (Hom.ofIsogeny (variableChangeIsogeny C h)).pointMap P =
      AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h
        ((Point.addEquivVariableChange W C).symm P) := by
  subst W'
  have hP : (W.pointEquivVariableChange F C).symm (Point.equivBaseChangeSelf W P) =
      Point.equivBaseChangeSelf (C • W) ((Point.addEquivVariableChange W C).symm P) := by
    rcases P with _ | ⟨x, y, hxy⟩
    · simp only [← Point.zero_def, map_zero]
    · simp [VariableChange.baseChange]
  -- Translate the two valuations to infinity, where an isogeny preserves the place.
  have he := translation_comp_fieldPullback_variableChangeIsogeny C
    (Point.equivBaseChangeSelf W P)
  rw [hP] at he
  refine Hom.pointMap_ofIsogeny_of_isEquiv _ (Valuation.isEquiv_iff_val_lt_one.mpr ?_)
  intro g
  have hg := AlgHom.congr_fun he g
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hg
  rw [AddEquiv.cast_apply, cast_eq]
  rw [Valuation.comap_apply, AlgHom.coe_toRingHom, ← Point.infinityPlace_translation, hg,
    ← Point.infinityPlace_translation]
  exact Valuation.isEquiv_iff_val_lt_one.mp
    (variableChangeIsogeny C (W₁ := W) rfl).isEquiv_comap_infinityPlace

end WeierstrassCurve.VariableChange
