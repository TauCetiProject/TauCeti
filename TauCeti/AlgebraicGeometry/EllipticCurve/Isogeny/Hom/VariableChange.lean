/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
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

Consequently an isomorphism of pointed Weierstrass curves is realised by an isogeny of degree one
carrying one marked point to the other
(`TauCeti.PointedWeierstrassCurve.exists_degree_eq_one_and_pointMap_eq_of_smul_eq`).
Conversely, a single change of variables realizes a degree-one isogeny on all points
(`TauCeti.PointedWeierstrassCurve.exists_smul_eq_of_degree_eq_one`).

Since this isogeny has degree one, a change of variables preserves the Weil pairing
(`WeierstrassCurve.VariableChange.weilPairing_eq_of_smul_eq`).

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1, III.4 and III.8.
-/

public section

open TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace WeierstrassCurve

/-- The identifications of points under a change of variables, on a curve and on its trivial base
change, are compatible. -/
@[simp]
theorem pointEquivVariableChange_symm_equivBaseChangeSelf {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (C : VariableChange F) (P : W.toAffine.Point) :
    (W.pointEquivVariableChange F C).symm (Point.equivBaseChangeSelf W P) =
      Point.equivBaseChangeSelf (C • W) ((Point.addEquivVariableChange W C).symm P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · simp only [← Point.zero_def, map_zero]
  · simp [VariableChange.baseChange]

end WeierstrassCurve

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
  -- Translate the two valuations to infinity, where an isogeny preserves the place.
  have he := translation_comp_fieldPullback_variableChangeIsogeny C
    (Point.equivBaseChangeSelf W P)
  rw [pointEquivVariableChange_symm_equivBaseChangeSelf] at he
  refine Hom.pointMap_ofIsogeny_of_isEquiv _ (Valuation.isEquiv_iff_val_lt_one.mpr ?_)
  intro g
  have hg := AlgHom.congr_fun he g
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hg
  rw [AddEquiv.cast_apply, cast_eq]
  rw [Valuation.comap_apply, AlgHom.coe_toRingHom, ← Point.infinityPlace_translation, hg,
    ← Point.infinityPlace_translation]
  exact Valuation.isEquiv_iff_val_lt_one.mp
    (variableChangeIsogeny C (W₁ := W) rfl).isEquiv_comap_infinityPlace

/-- **Changes of variables preserve the Weil pairing**: if `C • W = W'`, and `S'` and `T'` are the
`N`-torsion points of `W'` that the change of variables `C` carries to `S` and `T`, then
`e_N(S', T') = e_N(S, T)`. This is functoriality of the Weil pairing for the degree-one isogeny
`W → W'` (Silverman III.8.2). -/
theorem weilPairing_eq_of_smul_eq [IsSepClosed F] [W.IsElliptic] [W'.IsElliptic]
    (C : VariableChange F) (h : C • W = W') (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)
    {S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)}
    {S' T' : Submodule.torsionBy ℤ W'.toAffine.Point (N : ℤ)}
    (hS : AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h
      ((Point.addEquivVariableChange W C).symm S) = S')
    (hT : AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h
      ((Point.addEquivVariableChange W C).symm T) = T') :
    weilPairing W' N hN S' T' = weilPairing W N hN S T := by
  simpa only [degree_variableChangeIsogeny, one_smul] using
    (variableChangeIsogeny C h).weilPairing_eq_degree_nsmul_weilPairing N hN
      ((pointMap_ofIsogeny_variableChangeIsogeny C h _).trans hS)
      ((pointMap_ofIsogeny_variableChangeIsogeny C h _).trans hT)

end WeierstrassCurve.VariableChange

namespace TauCeti.PointedWeierstrassCurve

/-- If a change of variables carries the pointed elliptic curve `(V, Q)` to `(W, P)`, then there is
an isogeny `V → W` of degree one sending `Q` to `P`. -/
theorem exists_degree_eq_one_and_pointMap_eq_of_smul_eq {F : Type*} [Field F] [DecidableEq F]
    {V W : WeierstrassCurve F} [V.IsElliptic] [W.IsElliptic] {Q : V.toAffine.Point}
    {P : W.toAffine.Point} {C : VariableChange F}
    (h : C • (⟨V, Q⟩ : PointedWeierstrassCurve F) = ⟨W, P⟩) :
    ∃ α : Isogeny V.toAffine W.toAffine, α.degree = 1 ∧ (Hom.ofIsogeny α).pointMap Q = P := by
  rw [smul_mk] at h
  obtain ⟨rfl, h⟩ := mk.inj h
  refine ⟨variableChangeIsogeny C rfl, degree_variableChangeIsogeny C rfl, ?_⟩
  rw [VariableChange.pointMap_ofIsogeny_variableChangeIsogeny, ← eq_of_heq h,
    AddEquiv.cast_apply, cast_eq]
  exact congrFun (Point.coe_addEquivVariableChange_symm V C) Q

/-- An isogeny `V → W` of degree one is a change of variables that carries each point `Q` of `V`
to its image. -/
theorem exists_smul_eq_of_degree_eq_one {F : Type*} [Field F] [DecidableEq F]
    {V W : WeierstrassCurve F} [V.IsElliptic] [W.IsElliptic]
    {α : Isogeny V.toAffine W.toAffine} (hα : α.degree = 1) :
    ∃ C : VariableChange F, ∀ Q : V.toAffine.Point,
      C • (⟨V, Q⟩ : PointedWeierstrassCurve F) =
        ⟨W, (Hom.ofIsogeny α).pointMap Q⟩ := by
  obtain ⟨C, (h : C • V = W), rfl⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one α hα
  clear hα
  subst h
  refine ⟨C, fun Q ↦ ?_⟩
  rw [smul_mk, VariableChange.pointMap_ofIsogeny_variableChangeIsogeny, AddEquiv.cast_apply,
    cast_eq, Point.coe_addEquivVariableChange_symm]

end TauCeti.PointedWeierstrassCurve
