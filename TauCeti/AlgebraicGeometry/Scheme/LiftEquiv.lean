/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

/-!
# Recognizing pullbacks from lifts of an affine family

Let `y : Spec A ⟶ Y` be a family and `f : X ⟶ Y` a morphism. Suppose a scheme `P` over
`Spec A` classifies the lifts of `y` through `f` on all test algebras, naturally in the
test algebra; such a classification is an `AffineLiftEquiv P f y`. Then
`AffineLiftEquiv.lift` sends parameters to their lifts, and
`AffineLiftEquiv.isPullback_lift` gives the universal property over arbitrary test schemes.

Adapted from Richard Eager's `Grassmannians.Refinement.Family`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}

/-- A classification of lifts of `y` through `f` by the affine points of `P` over `Spec A`.
Naturality is required only for the forward maps. -/
structure AffineLiftEquiv (P : Over (Spec (.of A))) (f : X ⟶ Y) (y : Spec (.of A) ⟶ Y) where
  /-- Parameters correspond to lifts over every test algebra, including nonreduced ones. -/
  equiv (B : Type u) [CommRing B] [Algebra A B] :
    (Over.mk (Spec.algebraMap A B) ⟶ P) ≃
      {a : Spec (.of B) ⟶ X // a ≫ f = Spec.algebraMap A B ≫ y}
  /-- The classification respects morphisms between test algebras. -/
  naturality (B C : Type u) [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
      (φ : B →ₐ[A] C) (b : Over.mk (Spec.algebraMap A B) ⟶ P)
      (c : Over.mk (Spec.algebraMap A C) ⟶ P)
      (hc : Spec.map (CommRingCat.ofHom (φ : B →+* C)) ≫ b.left = c.left) :
      (equiv C c).val = Spec.map (CommRingCat.ofHom (φ : B →+* C)) ≫ (equiv B b).val

namespace AffineLiftEquiv

variable {P : Over (Spec (.of A))} {f : X ⟶ Y} {y : Spec (.of A) ⟶ Y}
  (E : AffineLiftEquiv P f y)

/-- The morphism sending parameters to lifts of the given family. -/
noncomputable def lift : P.left ⟶ X :=
  Scheme.homOfAffinePointsOver P.hom
    (fun B _ _ b hb ↦ (E.equiv B (Over.homMk b hb)).val)
    (fun B C _ _ _ _ φ b hb hc ↦ E.naturality B C φ (Over.homMk b hb) (Over.homMk _ hc) rfl)

/-- Evaluating the universal lift at an affine parameter recovers its classified lift. -/
@[reassoc (attr := simp)]
theorem comp_lift {B : Type u} [CommRing B] [Algebra A B]
    (b : Over.mk (Spec.algebraMap A B) ⟶ P) :
    b.left ≫ E.lift = (E.equiv B b).val := by
  rw [lift, Scheme.comp_homOfAffinePointsOver _ _ _ _ (Over.w b), Over.homMk_eta]

/-- Evaluating the universal lift at a point `b : Spec B ⟶ P.left` over `Spec A` recovers the
lift classified by `b`. -/
@[reassoc]
theorem comp_lift_of_comp_hom_eq {B : Type u} [CommRing B] [Algebra A B]
    (b : Spec (.of B) ⟶ P.left) (hb : b ≫ P.hom = Spec.algebraMap A B) :
    b ≫ E.lift = (E.equiv B (Over.homMk b hb)).val :=
  E.comp_lift (Over.homMk b hb)

/-- The universal lift lies over the prescribed family. -/
@[reassoc (attr := simp)]
theorem lift_comp : E.lift ≫ f = P.hom ≫ y := by
  apply Scheme.hom_ext_of_forall_spec_over P.hom
  intro B _ _ b hb
  rw [← Category.assoc b P.hom, hb]
  exact (E.comp_lift_of_comp_hom_eq_assoc b hb f).trans (E.equiv B _).property

/-- The parameter scheme represents the relative lifting problem on all test schemes. -/
theorem isPullback_lift : IsPullback E.lift P.hom f y := by
  refine Scheme.isPullback_of_forall_spec E.lift_comp ?_
  intro B a b
  induction b using Scheme.affinePointOver_induction (𝟙 (Spec (.of A))) with
  | over B b hb =>
    rw [Category.comp_id] at hb
    subst b
    intro h
    obtain ⟨z, hz⟩ := (E.equiv B).surjective ⟨a, h⟩
    have ha : z.left ≫ E.lift = a := (E.comp_lift z).trans (congrArg Subtype.val hz)
    refine ⟨z.left, ⟨ha, Over.w z⟩, ?_⟩
    rintro w ⟨hw, hw'⟩
    let t : Over.mk (Spec.algebraMap A B) ⟶ P := Over.homMk w hw'
    have ht : E.equiv B t = ⟨a, h⟩ := Subtype.ext ((E.comp_lift t).symm.trans hw)
    exact congrArg Over.Hom.left ((E.equiv B).injective (ht.trans hz.symm))

end AffineLiftEquiv
end TauCeti.AlgebraicGeometry
