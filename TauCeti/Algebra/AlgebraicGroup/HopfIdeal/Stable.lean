/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation

/-!
# Closed subgroups stable under a group action

Let a group `W` act through `σ : W →* Aut H` on an affine group `G = Spec H` over `k`, and let
`I` be the Hopf ideal of a closed subgroup `N` of `G`. The subgroup `N` is stable under `W` if every
`σ w` maps `I` into itself. Then `W` preserves the group of points `N(K)` for every commutative
`k`-algebra `K`.

If `N` is reduced and of finite type over a field, then it is stable exactly when its group of
points over one algebraically closed extension is.

## Main definitions

* `TauCeti.HopfIdeal.IsStable`: the closed subgroup cut out by a Hopf ideal is stable under the
  action.
* `TauCeti.HopfIdeal.IsStable.quotientAction`: the restricted action on a stable closed subgroup.

## Main results

* `TauCeti.HopfIdeal.IsStable.sup`: the intersection of two stable closed subgroups is stable.
* `TauCeti.HopfIdeal.isStable_iff_comapOfSurjective_eq`: a closed subgroup is stable exactly when
  it is its own inverse image under each automorphism.
* `TauCeti.HopfIdeal.IsStable.eq_quotientAction`: the restricted action is the only one for which
  the inclusion is equivariant.
* `TauCeti.HopfIdeal.isStable_iff_forall_pointsAction_mem`: stability is detected on the points over
  an algebraically closed field.
-/

public section

open CategoryTheory CommHopfAlgCat TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u v v' w

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v'} k} {W : Type v} [Group W]
  {σ : W →* Aut H} {I J : HopfIdeal k H}

/-- The closed subgroup cut out by the Hopf ideal `I` is **stable** under the action `σ` of `W` if
every `σ w` maps `I` into itself. -/
def IsStable (I : HopfIdeal k H) (σ : W →* Aut H) : Prop :=
  ∀ w, ∀ x ∈ I, (σ w).asIso.hom.hom x ∈ I

/-- Stability, unfolded. -/
theorem isStable_iff : I.IsStable σ ↔ ∀ w, ∀ x ∈ I, (σ w).asIso.hom.hom x ∈ I :=
  .rfl

/-- If `W` acts trivially, then every closed subgroup is stable. -/
@[simp]
theorem isStable_one (I : HopfIdeal k H) : I.IsStable (1 : W →* Aut H) :=
  fun _ x hx ↦ by simpa using hx

/-- The whole group is stable. -/
@[simp]
theorem isStable_bot : (⊥ : HopfIdeal k H).IsStable σ := fun w x hx ↦ by
  rw [mem_bot] at hx ⊢
  rw [hx, map_zero]

namespace IsStable

/-- The intersection of two stable closed subgroups is stable. -/
theorem sup (hI : I.IsStable σ) (hJ : J.IsStable σ) : (I ⊔ J).IsStable σ := fun w x hx ↦ by
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
  rw [map_add]
  exact mem_sup.mpr ⟨_, hI w y hy, _, hJ w z hz, rfl⟩

/-- The automorphisms by which `W` acts preserve membership in the Hopf ideal of a stable closed
subgroup in both directions. -/
@[simp]
theorem apply_mem_iff (hI : I.IsStable σ) (w : W) (x : H) :
    (σ w).asIso.hom.hom x ∈ I ↔ x ∈ I := by
  refine ⟨fun hx ↦ ?_, hI w x⟩
  simpa using hI w⁻¹ _ hx

/-- The action of `W` preserves the points of a stable closed subgroup. -/
theorem pointsAction_mem (hI : I.IsStable σ) (K : Type w) [CommRing K] [Algebra k K] (w : W)
    (x : WithConv (H →ₐ[k] K)) (hx : x ∈ quotientPointsSubgroup H I (CommAlgCat.of k K)) :
    pointsAction σ K w x ∈ quotientPointsSubgroup H I (CommAlgCat.of k K) := by
  rw [mem_quotientPointsSubgroup_iff] at hx ⊢
  intro h hh
  rw [pointsAction_apply_apply, ← map_inv]
  exact hx _ (hI _ _ hh)

end IsStable

/-- A closed subgroup is stable exactly when its inverse image under each of the automorphisms by
which `W` acts is the subgroup itself. -/
theorem isStable_iff_comapOfSurjective_eq : I.IsStable σ ↔
    ∀ w, I.comapOfSurjective (σ w).asIso.hom.hom
      (ConcreteCategory.bijective_of_isIso (σ w).asIso.hom).2 = I := by
  refine ⟨fun hI w ↦ HopfIdeal.ext fun x ↦ ?_, fun h w x hx ↦ ?_⟩
  · rw [mem_comapOfSurjective, hI.apply_mem_iff]
  · rwa [← h w, mem_comapOfSurjective] at hx

namespace IsStable

/-- **The action on a stable closed subgroup** `N`, by restriction of the action on `G`. -/
noncomputable def quotientAction (hI : I.IsStable σ) : W →* Aut (H.quotient I) where
  toFun w := .of (quotientIsoOfComapEq (σ w).asIso I (isStable_iff_comapOfSurjective_eq.mp hI w))
  map_one' := Aut.ext (Iso.ext (mkQuotient_hom_ext (by simp)))
  map_mul' v w := Aut.ext (Iso.ext (mkQuotient_hom_ext (by simp)))

/-- The inclusion of a stable closed subgroup is equivariant. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_quotientAction (hI : I.IsStable σ) (w : W) :
    H.mkQuotient I ≫ (hI.quotientAction w).asIso.hom = (σ w).asIso.hom ≫ H.mkQuotient I :=
  mkQuotient_comp_quotientIsoOfComapEq_hom _ _ _

/-- The inclusion of a stable closed subgroup is equivariant for the inverse automorphisms. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_quotientAction_inv (hI : I.IsStable σ) (w : W) :
    H.mkQuotient I ≫ (hI.quotientAction w).asIso.inv = (σ w).asIso.inv ≫ H.mkQuotient I :=
  mkQuotient_comp_quotientIsoOfComapEq_inv _ _ _

/-- The restricted action sends the class of `x` to the class of `σ w x`. -/
@[simp↓]
theorem quotientAction_hom_mk (hI : I.IsStable σ) (w : W) (x : H) :
    (hI.quotientAction w).asIso.hom.hom (Ideal.Quotient.mk I.toIdeal x) =
      Ideal.Quotient.mk I.toIdeal ((σ w).asIso.hom.hom x) :=
  quotientIsoOfComapEq_hom_mk _ _ _ x

/-- The inverse of the restricted action sends the class of `x` to the class of `(σ w)⁻¹ x`. -/
@[simp↓]
theorem quotientAction_inv_mk (hI : I.IsStable σ) (w : W) (x : H) :
    (hI.quotientAction w).asIso.inv.hom (Ideal.Quotient.mk I.toIdeal x) =
      Ideal.Quotient.mk I.toIdeal ((σ w).asIso.inv.hom x) :=
  quotientIsoOfComapEq_inv_mk _ _ _ x

/-- **Uniqueness of the restricted action**: it is the only action on a stable closed subgroup for
which the inclusion is equivariant. -/
theorem eq_quotientAction (hI : I.IsStable σ) {τ : W →* Aut (H.quotient I)}
    (h : ∀ w, (σ w).asIso.hom ≫ H.mkQuotient I = H.mkQuotient I ≫ (τ w).asIso.hom) :
    τ = hI.quotientAction :=
  MonoidHom.ext fun w ↦ Aut.ext <| Iso.ext <| mkQuotient_hom_ext <|
    (h w).symm.trans (hI.mkQuotient_comp_quotientAction w).symm

end IsStable

end CommRing

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v'} k} {W : Type v} [Group W]
  {σ : W →* Aut H} {I : HopfIdeal k H}

/-- **Stability is detected on points.** A reduced closed subgroup `N` of finite type is stable
exactly when the action of `W` preserves its group of points over an algebraically closed
extension of the base field. -/
theorem isStable_iff_forall_pointsAction_mem [Algebra.FiniteType k (H.quotient I)]
    [IsReduced (H.quotient I)] (K : Type w) [Field K] [Algebra k K] [IsAlgClosed K] :
    I.IsStable σ ↔ ∀ w, ∀ x ∈ quotientPointsSubgroup H I (CommAlgCat.of k K),
      pointsAction σ K w x ∈ quotientPointsSubgroup H I (CommAlgCat.of k K) := by
  refine ⟨fun hI ↦ hI.pointsAction_mem K, fun h w x hx ↦ ?_⟩
  have hle : I.map (σ w).asIso.hom.hom ≤ I := by
    refine le_of_quotientPointsSubgroup_le (K := K) fun p hp ↦ ?_
    rw [mem_quotientPointsSubgroup_map_iff (σ w).asIso.hom]
    convert h w⁻¹ p hp using 1
    ext a
    simp
  exact hle (mem_map_of_mem _ hx)

end Field

end TauCeti.HopfIdeal
