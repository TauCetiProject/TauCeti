/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong

/-!
# The map on points for trivial base changes

Let `W` be a Weierstrass curve over a field `F` and `φ : F → K` a homomorphism of fields. Kernels of
isogenies and the subgroups in Vélu's construction consist of points of the trivial base change
`W⁄F` rather than of `W`. This file gives the map `W(F) → W(K)` in this form, as a homomorphism from
the points of `W⁄F` to those of `(W.map φ)⁄K`.

## Main definitions

* `WeierstrassCurve.Affine.Point.mapAlongBaseChangeSelfHom`: the map on points along `φ`, between
  the points of the trivial base changes.
-/

public section

variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K] (φ : F →+* K)

namespace WeierstrassCurve.Affine.Point

variable (W : WeierstrassCurve F)

/-- **The map on points `W(F) → W(K)` along `φ : F → K`**, for the trivial base changes of `W` and
`W.map φ`: the homomorphism `WeierstrassCurve.Affine.Point.mapAlongHom` under the identifications
`WeierstrassCurve.Affine.Point.equivBaseChangeSelf`. -/
noncomputable def mapAlongBaseChangeSelfHom :
    (W⁄F).toAffine.Point →+ ((W.map φ)⁄K).toAffine.Point :=
  (equivBaseChangeSelf (W.map φ).toAffine).toAddMonoidHom.comp <|
    (mapAlongHom φ φ.injective).comp (equivBaseChangeSelf W.toAffine).symm.toAddMonoidHom

/-- The map between the points of the trivial base changes sends the point given by `P` to the point
given by the image of `P`. -/
@[simp]
theorem mapAlongBaseChangeSelfHom_equivBaseChangeSelf (P : W.toAffine.Point) :
    mapAlongBaseChangeSelfHom φ W (equivBaseChangeSelf W.toAffine P) =
      equivBaseChangeSelf (W.map φ).toAffine (P.mapAlong φ φ.injective) := by
  simp [mapAlongBaseChangeSelfHom]

/-- The map between the points of the trivial base changes is injective. -/
theorem mapAlongBaseChangeSelfHom_injective :
    Function.Injective (mapAlongBaseChangeSelfHom φ W) := by
  simpa only [mapAlongBaseChangeSelfHom, AddMonoidHom.coe_comp, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass] using
    (equivBaseChangeSelf (W.map φ).toAffine).injective.comp
      ((mapAlongHom_injective φ φ.injective).comp (equivBaseChangeSelf W.toAffine).symm.injective)

/-- The points of the trivial base change of `W.map φ` which come from `F` are those given by the
points of `W.map φ` which do. -/
theorem range_mapAlongBaseChangeSelfHom :
    (mapAlongBaseChangeSelfHom φ W).range = (mapAlongHom (W := W) φ φ.injective).range.map
      (equivBaseChangeSelf (W.map φ).toAffine : _ →+ ((W.map φ)⁄K).toAffine.Point) := by
  ext P
  simp [(equivBaseChangeSelf W.toAffine).surjective.exists]

end WeierstrassCurve.Affine.Point

end
