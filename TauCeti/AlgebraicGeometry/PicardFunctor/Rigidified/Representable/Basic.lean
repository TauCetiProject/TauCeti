/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Basic

/-!
# Universal bundles for representable functors of rigidified classes

A representable set-valued functor with a natural map to the rigidified Picard functor
has a universal rigidified line bundle. Its class is the image of the identity of the
representing object. If the map on classes at a test scheme is injective, every class in
its image has a unique parameter.
-/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Functor.RepresentableBy

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} {f : X ⟶ S} {x₀ : S ⟶ X} {hx₀ : x₀ ≫ f = 𝟙 S}
  {F : (Over S)ᵒᵖ ⥤ Type (u + 1)} {P : Over S} (hP : F.RepresentableBy P)
  (incl : F ⟶ rigidifiedPicardFunctor f x₀ hx₀ ⋙ forget CommGrpCat)

/-- A universal rigidified line bundle from a representable functor of rigidified classes. -/
def universalRigidifiedLineBundle : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ P) :=
  (RigidifiedLineBundleClass.mk_surjective ((incl.app (op P)) (hP.homEquiv (𝟙 P)))).choose

/-- The universal bundle has the class of the identity parameter. -/
@[simp]
theorem mk_universalRigidifiedLineBundle :
    RigidifiedLineBundleClass.mk (hP.universalRigidifiedLineBundle incl) =
      incl.app (op P) (hP.homEquiv (𝟙 P)) :=
  (RigidifiedLineBundleClass.mk_surjective ((incl.app (op P)) (hP.homEquiv (𝟙 P)))).choose_spec

/-- Pullback of the universal bundle gives the class associated to the parameter. -/
@[simp↓]
theorem mk_pullback_universalRigidifiedLineBundle {T : Over S} (g : T ⟶ P) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ g)
      (hP.universalRigidifiedLineBundle incl)) =
      incl.app (op T) (hP.homEquiv g) := by
  rw [← rigidifiedPicardFunctor_map_mk f x₀ hx₀ g.op, mk_universalRigidifiedLineBundle]
  rw [hP.homEquiv_eq g]
  exact (incl.naturality_apply g.op (hP.homEquiv (𝟙 P))).symm

/-- Pullback of the class of the universal bundle gives the class associated to the parameter. -/
@[simp↓]
theorem pullback_mk_universalRigidifiedLineBundle {T : Over S} (g : T ⟶ P) :
    RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ g)
      (RigidifiedLineBundleClass.mk (hP.universalRigidifiedLineBundle incl)) =
      incl.app (op T) (hP.homEquiv g) := by
  rw [RigidifiedLineBundleClass.pullback_mk, hP.mk_pullback_universalRigidifiedLineBundle]

/-- If the map on classes is injective, each class in its image has a unique parameter. -/
theorem existsUnique_mk_pullback_universalRigidifiedLineBundle_eq {T : Over S}
    (hι : Function.Injective (incl.app (op T)))
    {c : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T)}
    (hc : c ∈ Set.range (incl.app (op T))) :
    ∃! g : T ⟶ P, RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ g)
      (hP.universalRigidifiedLineBundle incl)) = c := by
  simp only [mk_pullback_universalRigidifiedLineBundle]
  exact hP.homEquiv.existsUnique_congr_right.mpr (hι.existsUnique_of_mem_range hc)

/-- If `a` classifies `L`, a parameter `d` recovers `L` as a rigidified line bundle exactly
when `d = a`, provided the map on classes at the test scheme is injective. -/
theorem eq_iff_nonempty_rigidifiedIso_pullback_universalRigidifiedLineBundle
    {T : Over S} (hι : Function.Injective (incl.app (op T)))
    {L : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T)} {a : T ⟶ P}
    (ha : Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ a) (hP.universalRigidifiedLineBundle incl)) L))
    (d : T ⟶ P) :
    d = a ↔ Nonempty (RigidifiedIso
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ d)
        (hP.universalRigidifiedLineBundle incl)) L) := by
  have ha' := RigidifiedLineBundleClass.mk_eq_mk_iff.mpr ha
  have hc : RigidifiedLineBundleClass.mk L ∈ Set.range (incl.app (op T)) :=
    ⟨hP.homEquiv a, (hP.mk_pullback_universalRigidifiedLineBundle incl a).symm.trans ha'⟩
  have hu := hP.existsUnique_mk_pullback_universalRigidifiedLineBundle_eq incl hι hc
  exact ⟨fun h ↦ h.symm ▸ ha, fun hd ↦ hu.unique
    (RigidifiedLineBundleClass.mk_eq_mk_iff.mpr hd) ha'⟩

end

end CategoryTheory.Functor.RepresentableBy
