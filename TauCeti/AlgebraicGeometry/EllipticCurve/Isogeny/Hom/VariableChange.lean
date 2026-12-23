/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic

/-!
# Point maps and kernels under a change of Weierstrass variables

The point map of the degree-one isogeny associated to a change of variables agrees with
the coordinate formula. This allows isogeny functoriality, in particular that of the
Weil pairing, to be used with explicit isomorphisms of Weierstrass models.

The direction matters here. For `C • W = W'` the isogeny goes from `W` to `W'`, whereas
`WeierstrassCurve.Affine.Point.addEquivVariableChange W C` goes from `C • W` to `W`.

Consequently an isomorphism of pointed Weierstrass curves is realised by an isogeny of degree one
carrying one marked point to the other
(`TauCeti.PointedWeierstrassCurve.exists_degree_eq_one_and_pointMap_eq_of_smul_eq`).

Preceding an isogeny `ψ` by a change of variables transports its kernel along the isomorphism of
point groups (`TauCeti.Isogeny.ker_comp_variableChangeIsogeny`). So preceding `ψ` by any isogeny of
degree one does not change whether its kernel is cyclic
(`TauCeti.Isogeny.isAddCyclic_ker_comp_iff_of_degree_eq_one`).

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1 and III.4.
-/

public section

open TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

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

end TauCeti.PointedWeierstrassCurve

namespace TauCeti.Isogeny

variable {F : Type*} [Field F] [DecidableEq F]

/-- **The kernel after a change of variables**: preceding an isogeny `ψ` out of `C • W` by the
isomorphism `W → C • W` carries the kernel of `ψ` along the isomorphism from the points of `C • W`
to those of `W`. -/
theorem ker_comp_variableChangeIsogeny {W : WeierstrassCurve F} [W.IsElliptic]
    (C : VariableChange F) {V : Affine F} (ψ : Isogeny (C • W).toAffine V) :
    (ψ.comp (variableChangeIsogeny C rfl)).ker =
      ψ.ker.map (W.pointEquivVariableChange F C : _ →+ (W⁄F).toAffine.Point) := by
  rw [AddSubgroup.map_equiv_eq_comap_symm]
  ext P
  -- `τ_P^*` acts on functions pulled back from `C • W` as the translation by the matching point.
  have he (z) := AlgHom.congr_fun (translation_comp_fieldPullback_variableChangeIsogeny C P) z
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at he
  simp only [AddSubgroup.mem_comap, mem_ker_iff, AlgHom.mem_fieldRange, forall_exists_index,
    forall_apply_eq_imp_iff, comp_fieldPullback, AlgHom.comp_apply, he]
  exact forall_congr' fun z ↦ (variableChangeIsogeny C rfl).fieldPullback.injective.eq_iff

/-- Preceding an isogeny by an isogeny of degree one does not change whether its kernel is
cyclic. -/
theorem isAddCyclic_ker_comp_iff_of_degree_eq_one {W₁ W₂ W₃ : Affine F} [W₁.IsElliptic]
    [W₂.IsElliptic] (ψ : Isogeny W₂ W₃) {α : Isogeny W₁ W₂} (hα : α.degree = 1) :
    IsAddCyclic (ψ.comp α).ker ↔ IsAddCyclic ψ.ker := by
  obtain ⟨C, rfl, rfl⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one α hα
  rw [ker_comp_variableChangeIsogeny]
  exact (ψ.ker.equivMapOfInjective _
    (WeierstrassCurve.pointEquivVariableChange W₁ F C).injective).isAddCyclic.symm

end TauCeti.Isogeny
