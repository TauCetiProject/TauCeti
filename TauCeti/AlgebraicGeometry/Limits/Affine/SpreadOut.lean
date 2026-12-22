/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Ind

/-!
# Spreading out affine morphism properties

A ring-homomorphism property that spreads out of filtered colimits gives a corresponding
scheme-morphism property that spreads out along cofiltered limits of affine schemes.
In particular, the ring-level spreading-out theorems for finite presentation and étaleness
yield finite-presentation and étale descent for morphisms of affine schemes. The latter supplies
the descent of objects needed for continuity of the affine étale site.
-/

public section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

universe u

/-- An affine scheme over a cofiltered limit of affine schemes descends to a stage with
the indicated morphism property, provided the corresponding ring property spreads out. -/
theorem _root_.CategoryTheory.Functor.exists_isPullback_of_hasRingHomProperty_of_isAffine
    {J : Type u} [SmallCategory J] [IsCofiltered J]
    (D : J ⥤ Scheme.{u}) [∀ j, IsAffine (D.obj j)] (c : Cone D) (hc : IsLimit c)
    (P : MorphismProperty Scheme.{u}) {Q : ∀ {A B : Type u} [CommRing A] [CommRing B],
      (A →+* B) → Prop}
    [HasRingHomProperty P Q] [(RingHom.toMorphismProperty Q).PreIndSpreads.{u}]
    {Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ c.pt) (hf : P f) :
    ∃ (j : J) (Yj : Scheme.{u}) (_ : IsAffine Yj)
      (fj : Yj ⟶ D.obj j) (_ : P fj) (g : Y ⟶ Yj),
      IsPullback g f fj (c.π.app j) := by
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  have (j : Jᵒᵖ) : IsAffine (D.op.obj j).unop := inferInstanceAs (IsAffine (D.obj j.unop))
  let C := Scheme.Γ.mapCocone c.op
  have hC : IsColimit C := isColimitOfPreserves Scheme.Γ hc.op
  have hQ : (RingHom.toMorphismProperty Q) f.appTop :=
    (HasRingHomProperty.iff_of_isAffine (P := P) (f := f)).1 hf
  obtain ⟨j, B, h, g, hg, hh⟩ :=
    MorphismProperty.PreIndSpreads.exists_isPushout (P := RingHom.toMorphismProperty Q)
      hC f.appTop hQ
  let e := (D.obj j.unop).isoSpec
  let fj := Spec.map h ≫ e.inv
  let p : c.pt ⟶ D.obj j.unop := c.π.app j.unop
  have hs : P (Spec.map h) := (HasRingHomProperty.Spec_iff (P := P)).2 hh
  have hRespects : P.RespectsIso := by
    rw [HasRingHomProperty.eq_affineLocally P]
    exact affineLocally_respectsIso _ (HasRingHomProperty.isLocal_ringHomProperty P).respectsIso
  have hp : P fj :=
    (@MorphismProperty.cancel_right_of_respectsIso _ _ P hRespects _ _ _ (Spec.map h) e.inv
      e.isIso_inv).2 hs
  have sq : IsPullback (Spec.map g) (Spec.map f.appTop)
      (Spec.map h) (Spec.map p.appTop) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ hg).flip
  refine ⟨j.unop, Spec B, inferInstance, fj, hp, Y.isoSpec.hom ≫ Spec.map g, ?_⟩
  exact sq.of_iso Y.isoSpec.symm (Iso.refl _) c.pt.isoSpec.symm e.symm
    (by simp) (Scheme.isoSpec_inv_naturality f)
    (by simp [fj]) (Scheme.isoSpec_inv_naturality p)

end AlgebraicGeometry
