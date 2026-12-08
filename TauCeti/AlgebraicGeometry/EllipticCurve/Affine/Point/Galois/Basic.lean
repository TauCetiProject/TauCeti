/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv

import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Galois actions on points of a Weierstrass curve

Let `W` be a Weierstrass curve over a field `F`, and `K` an extension of `F`. An `F`-automorphism
of `K` acts on the coordinates of the points of `W` over `K`, through the transport
`WeierstrassCurve.Affine.Point.mapEquiv`. This file packages that as the Galois action on points
and, restricting to the subgroup killed by `N : ℤ`, as the action on `N`-torsion. Both actions
are bundled as monoid homomorphisms into the additive automorphism group, viewed
multiplicatively so composition has the usual action order.

For `N ≠ 0` the torsion action is the input needed to state Galois equivariance of the Weil
pairing. When `F` is finite and `K` is an algebraic extension of `F`, the `#F`-power Frobenius
is an `F`-automorphism of `K`, so the same action also supplies the point-side representation
used in the Hasse-bound argument.

## Main definitions

* `WeierstrassCurve.pointGaloisAction`: the Galois action on points.
* `WeierstrassCurve.torsionGaloisAction`: its restriction to `N`-torsion.
* `WeierstrassCurve.Affine.Point.galoisRepresentation`: the Galois action on points read as a
  representation over `ℤ`, for an extension `L/K` and a curve over a base ring of `K`.

## Main results

* `WeierstrassCurve.exists_finset_pointGaloisAction_eq_self`: a point is fixed by every
  automorphism fixing finitely many elements of `K`.
* `WeierstrassCurve.Affine.Point.algEquiv_eq_one_of_adjoin_coords_eq_top`: an automorphism fixing
  every point of a set whose coordinates generate `K` over `F` is the identity.
* `WeierstrassCurve.Affine.Point.map_map_val_eq_map_val_map_restrictNormal`: an automorphism acts
  on points defined over a normal subextension through its restriction there.
* `WeierstrassCurve.Affine.Point.exists_finiteDimensional_normal_map_val_eq`: over a normal
  algebraic extension, every point is defined over a finite normal subextension.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8 and V.1.
-/

public section

open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
  (W : WeierstrassCurve F)

/-- **The Galois action on the points of a Weierstrass curve.** An `F`-automorphism of
`K` acts by applying it to both affine coordinates and fixes the point at infinity. -/
noncomputable def pointGaloisAction :
    (K ≃ₐ[F] K) →* Multiplicative (AddAut ((W⁄K).toAffine.Point)) where
  toFun e := Multiplicative.ofAdd (Affine.Point.mapEquiv W e)
  -- In Mathlib's automorphism groups, `1` is `refl` and `e * f` is `f.trans e` by definition.
  map_one' := congrArg Multiplicative.ofAdd (Affine.Point.mapEquiv_refl W)
  map_mul' e f := congrArg Multiplicative.ofAdd (Affine.Point.mapEquiv_trans W f e)

/-- The Galois action of `e` on points is Mathlib's point map along `e`. -/
@[simp]
theorem pointGaloisAction_apply (e : K ≃ₐ[F] K)
    (P : (W⁄K).toAffine.Point) :
    Multiplicative.toAdd (W.pointGaloisAction e) P = Affine.Point.map e.toAlgHom P := by
  simp [pointGaloisAction]

/-- **The Galois action on `N`-torsion.** This is the restriction of
`pointGaloisAction` to the subgroup killed by `N`. -/
noncomputable def torsionGaloisAction (N : ℤ) :
    (K ≃ₐ[F] K) →*
      Multiplicative (AddAut (AddSubgroup.torsionBy ((W⁄K).toAffine.Point) N)) where
  toFun e := Multiplicative.ofAdd ((Affine.Point.mapEquiv W e).torsionByCongr N)
  -- As for `pointGaloisAction`, `1` and `e * f` unfold to `refl` and `f.trans e`.
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext P
    rw [toAdd_ofAdd, AddEquiv.torsionByCongr_apply_coe, toAdd_one, AddAut.zero_apply]
    exact DFunLike.congr_fun (Affine.Point.mapEquiv_refl W) P.val
  map_mul' e f := by
    apply Multiplicative.toAdd.injective
    ext P
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, AddAut.add_apply,
      AddEquiv.torsionByCongr_apply_coe, AddEquiv.torsionByCongr_apply_coe,
      AddEquiv.torsionByCongr_apply_coe]
    exact DFunLike.congr_fun (Affine.Point.mapEquiv_trans W f e) P.val

/-- The Galois action on `N`-torsion agrees with the Galois action on points. -/
@[simp]
theorem torsionGaloisAction_apply_coe (N : ℤ) (e : K ≃ₐ[F] K)
    (P : AddSubgroup.torsionBy (W⁄K).toAffine.Point N) :
    ((Multiplicative.toAdd (W.torsionGaloisAction N e) P :
      AddSubgroup.torsionBy (W⁄K).toAffine.Point N) : (W⁄K).toAffine.Point) =
      Multiplicative.toAdd (W.pointGaloisAction e) P := by
  simp [torsionGaloisAction]

/-- **A point is fixed by every automorphism fixing finitely many elements of `K`**, namely its
coordinates. -/
theorem exists_finset_pointGaloisAction_eq_self (P : (W⁄K).toAffine.Point) :
    ∃ s : Finset K, ∀ e : K ≃ₐ[F] K, (∀ x ∈ s, e x = x) →
      Multiplicative.toAdd (W.pointGaloisAction e) P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨∅, fun e _ ↦ by rw [← Affine.Point.zero_def, map_zero]⟩
  · refine ⟨{x, y}, fun e he ↦ ?_⟩
    rw [pointGaloisAction_apply, Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨he x (by simp), he y (by simp)⟩

variable {W}

/-- **Points whose coordinates generate the field detect automorphisms.** If the coordinates of
the points in a set `S` of points of `W(K)` generate `K` over `F`, an `F`-automorphism of `K` that
fixes every point of `S` is the identity. -/
theorem Affine.Point.algEquiv_eq_one_of_adjoin_coords_eq_top {S : Set (W⁄K).toAffine.Point}
    (hS : IntermediateField.adjoin F (Affine.Point.xCoord '' S ∪ Affine.Point.yCoord '' S) = ⊤)
    {σ : K ≃ₐ[F] K} (hσ : ∀ Q ∈ S, Affine.Point.map σ.toAlgHom Q = Q) : σ = 1 := by
  refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top hS ?_
  rintro _ (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩)
  · simpa using congrArg Affine.Point.xCoord (hσ Q hQ)
  · simpa using congrArg Affine.Point.yCoord (hσ Q hQ)

/-- **Automorphisms act on points over a normal subextension through their restrictions.** Let
`M` be an intermediate field of `K/F` that is normal over `F`. An `F`-automorphism `σ` of `K` maps
the image of a point `R` of `W(M)` to the image of `R` moved by the restriction of `σ` to `M`. -/
theorem Affine.Point.map_map_val_eq_map_val_map_restrictNormal (σ : K ≃ₐ[F] K)
    (M : IntermediateField F K) [Normal F M] [DecidableEq M] (R : (W⁄M).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (Affine.Point.map M.val R) =
      Affine.Point.map M.val (Affine.Point.map (σ.restrictNormal M).toAlgHom R) := by
  rw [Affine.Point.map_map, Affine.Point.map_map]
  exact congrArg (Affine.Point.map · R)
    (AlgHom.ext fun x ↦ (AlgEquiv.restrictNormal_commutes σ M x).symm)

/-- **Points over a normal extension are defined over a finite normal subextension.** If `K` is a
normal extension of `F`, every point `P` of `W(K)` is the image of a point of `W(M)` for a finite
intermediate field `M` normal over `F`: the normal closure of the field generated by the
coordinates of `P`. Galois statements about `P` thus reduce to finite Galois-stable
subextensions. -/
theorem Affine.Point.exists_finiteDimensional_normal_map_val_eq [Normal F K]
    (P : (W⁄K).toAffine.Point) :
    ∃ M : IntermediateField F K, FiniteDimensional F M ∧ Normal F M ∧
      ∀ [DecidableEq M], ∃ Q : (W⁄M).toAffine.Point, Affine.Point.map M.val Q = P := by
  set E := IntermediateField.adjoin F {Affine.Point.xCoord P, Affine.Point.yCoord P}
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x
  set M := IntermediateField.normalClosure F E K
  have hEM : E ≤ M := IntermediateField.le_normalClosure E
  refine ⟨M, inferInstance, inferInstance, (Affine.Point.exists_map_eq_iff P M.val).mpr
    ⟨⟨⟨_, hEM (IntermediateField.subset_adjoin F _ (Set.mem_insert _ _))⟩, rfl⟩,
      ⟨⟨_, hEM (IntermediateField.subset_adjoin F _ (Set.mem_insert_of_mem _ rfl))⟩, rfl⟩⟩⟩

end WeierstrassCurve

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W : WeierstrassCurve R} (K L : Type*) [Field K] [Field L]
  [DecidableEq L] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]

/-- **The Galois representation on points** of `W` over `L/K`: an automorphism `σ ∈ Gal(L/K)`
acts on the group `W(L)`, viewed as a `ℤ`-module, by applying `σ` to the coordinates of the
points. Its scalar extension `Representation.baseChange ℚ` is the action on the rational space
`ℚ ⊗[ℤ] W(L)`. -/
noncomputable def galoisRepresentation :
    Representation ℤ Gal(L/K) (W⁄L).toAffine.Point where
  toFun σ := (map (W' := W) σ.toAlgHom).toIntLinearMap
  map_one' := LinearMap.ext (map_one_toAlgHom K L)
  map_mul' σ τ := LinearMap.ext (map_toAlgHom_mul K L σ τ)

/-- The Galois representation on points applies `σ` to the coordinates. -/
@[simp]
theorem galoisRepresentation_apply (σ : Gal(L/K)) (P : (W⁄L).toAffine.Point) :
    galoisRepresentation K L σ P = map σ.toAlgHom P :=
  (rfl)

end WeierstrassCurve.Affine.Point

end
