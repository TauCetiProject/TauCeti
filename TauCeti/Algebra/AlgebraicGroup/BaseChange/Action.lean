/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange

/-!
# Base change of an action on an affine group

An action of a group `W` on an affine group `G` over `k`, given by a homomorphism from `W` to the
automorphisms of the coordinate Hopf algebra, induces an action on the base change `G_K`. The
identification of the points of `G` and of `G_K` with values in a `K`-algebra is equivariant.

## Main definitions

* `TauCeti.CommHopfAlgCat.baseChangeAction`: the action of `W` on the base change of `G`.

## Main results

* `TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv_pointsAction` and
  `TauCeti.CommHopfAlgCat.pointsBaseChange_pointsAction`: base change of points is equivariant.
* `TauCeti.CommHopfAlgCat.orderOf_baseChangeAction`: if `G` is flat and `k` embeds into `K`,
  then an element of `W` acts on `G` and on `G_K` by automorphisms of the same order.
-/

public section

noncomputable section

open CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {W : Type*} [Group W]
  (σ : W →* Aut H) (K : Type w) [CommRing K] [Algebra k K]

/-- **Base change of an action** of `W` on an affine group over `k` to an action on its base change
to `K`. This is an abbreviation because the base change of the restriction of `σ` along `W' → W` has
to agree reducibly with the restriction of the base change. Otherwise a statement that compares
objects over the two actions, such as `TauCeti.Langlands.LHom.baseChange_comap`, is not type-correct
for `rw`. To compute with it, use `baseChangeAction_apply` and `baseChangeAction_hom`. -/
abbrev baseChangeAction : W →* Aut (baseChange (K := K) H) :=
  ((baseChangeFunctor (k := k) (K := K)).mapAut H).comp σ

/-- An element of `W` acts on the base change by the image of its action under the base change
functor. -/
theorem baseChangeAction_apply (w : W) :
    baseChangeAction σ K w = (baseChangeFunctor (k := k) (K := K)).mapAut H (σ w) :=
  (rfl)

/-- An element of `W` acts on the base change by the base change of the automorphism by which it
acts on `G`. -/
theorem baseChangeAction_hom (w : W) :
    (baseChangeAction σ K w).asIso.hom = baseChangeMap (K := K) (σ w).asIso.hom := by
  rw [baseChangeAction_apply, Functor.mapAut_apply_asIso, Functor.mapIso_hom, baseChangeFunctor_map]

/-- The inverse automorphism of the base change is the base change of the inverse automorphism. -/
theorem baseChangeAction_inv_hom (w : W) :
    ((baseChangeAction σ K w)⁻¹).asIso.hom = baseChangeMap (K := K) ((σ w)⁻¹).asIso.hom := by
  rw [← map_inv, ← map_inv, baseChangeAction_hom]

/-- The identification of the points of `G` and of `G_K` with values in a `K`-algebra is
equivariant. -/
theorem baseChangePointsMulEquiv_pointsAction {R : Type*} [CommRing R] [Algebra k R] [Algebra K R]
    [IsScalarTower k K R] (w : W) (g : WithConv (H →ₐ[k] R)) :
    AlgHom.baseChangePointsMulEquiv (K := K) (pointsAction σ R w g) =
      pointsAction (baseChangeAction σ K) R w (AlgHom.baseChangePointsMulEquiv (K := K) g) := by
  rw [pointsAction_apply, pointsAction_apply, baseChangeAction_inv_hom, hom_baseChangeMap,
    BialgHom.baseChangePointsMulEquiv_mapDomain]

/-- Base change of base-valued points is equivariant. -/
theorem pointsBaseChange_pointsAction (w : W) (g : WithConv (H →ₐ[k] k)) :
    AlgHom.pointsBaseChange K (pointsAction σ k w g) =
      pointsAction (baseChangeAction σ K) K w (AlgHom.pointsBaseChange K g) := by
  rw [pointsAction_apply, pointsAction_apply, baseChangeAction_inv_hom, hom_baseChangeMap,
    BialgHom.mapDomain_pointsBaseChange]

/-- If `G` is flat over `k` and `k` embeds into `K`, then an element of `W` acts on `G` and on its
base change by automorphisms of the same order. -/
theorem orderOf_baseChangeAction [Module.Flat k H] (hK : Function.Injective (algebraMap k K))
    (w : W) : orderOf (baseChangeAction σ K w) = orderOf (σ w) := by
  have hinj : Function.Injective ((baseChangeFunctor (k := k) (K := K)).mapAut H) := by
    intro g g' h
    have h' := congrArg (fun a ↦ a.asIso.hom) h
    rw [Functor.mapAut_apply_asIso, Functor.mapAut_apply_asIso, Functor.mapIso_hom,
      Functor.mapIso_hom, baseChangeFunctor_map, baseChangeFunctor_map] at h'
    exact Aut.ext <| Iso.ext <| baseChangeMap_injective_hom hK h'
  rw [baseChangeAction_apply, orderOf_injective _ hinj]

end TauCeti.CommHopfAlgCat
