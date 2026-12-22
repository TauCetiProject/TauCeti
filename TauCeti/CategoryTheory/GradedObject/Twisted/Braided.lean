/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.GradedObject.Braiding
public import TauCeti.CategoryTheory.GradedObject.Twisted.AbelianCocycle
public import TauCeti.CategoryTheory.GradedObject.Twisted.Equivalence

/-!
# Braidings of cocycle-twisted graded objects

Let `C` be an `R`-linear braided monoidal category and `I` a commutative additive monoid. Mathlib
braids `GradedObject I C` summand by summand (`CategoryTheory.GradedObject.Monoidal.braiding`).
Given scalars `u : I → I → Rˣ`, the braiding may be twisted by multiplying it by `u a b` on the
summand `X a ⊗ Y b`. For graded objects whose associator is twisted by a normalized `3`-cocycle
`ω`, the two hexagon axioms hold when `(ω, u)` satisfies the two hexagon equations of an abelian
`3`-cocycle, `TauCeti.GradedObject.AbelianCocycle`, which are the hexagon axioms read on a single
summand. An abelian `3`-cocycle `σ` therefore makes the cocycle-twisted graded objects
`TauCeti.TwistedGradedObject σ.toTwistingCocycle C` a braided category. For `C = ModuleCat R`
its braiding acts on `δ_a ⊗ δ_b` by the scalar `σ.c a b`.

A gauge between two abelian `3`-cocycles, a two-cochain `u` changing one associator cocycle into
the other whose values also intertwine the braiding scalars, `u a b * σ.c a b = τ.c a b * u b a`,
makes the change-of-cocycle functor braided. The reversed gauge then intertwines the braiding
scalars too, so both functors of the gauge equivalence are braided.

The braiding is a definition rather than an instance, since the twisting cocycle does not
determine the braiding scalars.

## Main definitions

* `CategoryTheory.GradedObject.Monoidal.twistedBraiding u X Y`: the isomorphism
  `X ⊗ Y ≅ Y ⊗ X` acting on the summand `X a ⊗ Y b` as `u a b` times the braiding of `C`.
* `TauCeti.TwistedGradedObject.braidedCategory σ C`: the braided structure on
  `TwistedGradedObject σ.toTwistingCocycle C` given by an abelian `3`-cocycle `σ`.
* `TauCeti.GradedObject.TwistingCocycle.Gauge.functorBraided`: the braided structure on the
  change-of-cocycle functor of a gauge intertwining the braiding scalars.
* `TauCeti.GradedObject.TwistingCocycle.Gauge.equivalenceFunctorBraided` and
  `TauCeti.GradedObject.TwistingCocycle.Gauge.equivalenceInverseBraided`: the braided structures
  on both functors of the gauge equivalence of such a gauge.

## Main statements

* `CategoryTheory.GradedObject.Monoidal.twistedBraiding_hexagon_forward` and
  `CategoryTheory.GradedObject.Monoidal.twistedBraiding_hexagon_reverse`: the hexagon axioms for
  the twisted associator and twisted braiding, given the scalar hexagon equations.
* `TauCeti.TwistedGradedObject.ιTensorObj_braiding_hom_braiding_hom`: the double braiding acts on
  the summand `X a ⊗ Y b` as the bicharacter `σ.bicharacter a b` times the double braiding of `C`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.4
* `Mathlib/CategoryTheory/GradedObject/Braiding.lean` (Joël Riou), whose braiding of graded
  objects and proofs of the hexagon axioms are followed here, with scalars pulled out through
  `MonoidalLinear`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Category

namespace CategoryTheory.GradedObject.Monoidal

variable {I : Type*} [AddCommMonoid I] {C : Type*} [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] {R : Type*} [Semiring R] [Linear R C]

section Braiding

variable (u : I → I → Rˣ) (X Y : GradedObject I C) [HasTensor X Y] [HasTensor Y X]

/-- The braiding of graded objects twisted by `u`: the automorphism of `X ⊗ Y` scaling the
summand `X a ⊗ Y b` by `u a b`, followed by Mathlib's braiding of graded objects. -/
def twistedBraiding : tensorObj X Y ≅ tensorObj Y X :=
  scaleTensorIso X Y u ≪≫ braiding X Y

/-- The twisted braiding acts on the summand `X a ⊗ Y b` as `u a b` times the braiding of `C`. -/
@[reassoc (attr := simp)]
lemma ι_twistedBraiding_hom (a b k : I) (h : a + b = k) :
    ιTensorObj X Y a b k h ≫ (twistedBraiding u X Y).hom k =
      (u a b : R) • ((β_ (X a) (Y b)).hom ≫ ιTensorObj Y X b a k (by rw [add_comm, h])) := by
  simp [twistedBraiding, braiding]

/-- The inverse twisted braiding acts on the summand `Y b ⊗ X a` as `(u a b)⁻¹` times the inverse
braiding of `C`. -/
@[reassoc (attr := simp)]
lemma ι_twistedBraiding_inv (a b k : I) (h : b + a = k) :
    ιTensorObj Y X b a k h ≫ (twistedBraiding u X Y).inv k =
      (((u a b)⁻¹ : Rˣ) : R) •
        ((β_ (X a) (Y b)).inv ≫ ιTensorObj X Y a b k (by rw [add_comm, h])) := by
  simp [twistedBraiding, braiding]

/-- Twisting by the constant scalars `1` recovers Mathlib's braiding of graded objects. -/
@[simp]
lemma twistedBraiding_one : twistedBraiding (fun _ _ ↦ (1 : Rˣ)) X Y = braiding X Y :=
  Iso.ext (by simp [twistedBraiding])

variable {X Y}

/-- The twisted braiding is natural in its second argument. -/
lemma twistedBraiding_naturality_right {Z : GradedObject I C} [HasTensor X Z] [HasTensor Z X]
    (f : Y ⟶ Z) :
    whiskerLeft X f ≫ (twistedBraiding u X Z).hom =
      (twistedBraiding u X Y).hom ≫ whiskerRight f X := by
  simp only [twistedBraiding, Iso.trans_hom, scaleTensorIso_hom, assoc]
  rw [tensorHom_scaleTensorObj_assoc, braiding_naturality_right]

omit [HasTensor X Y] [HasTensor Y X] in
/-- The twisted braiding is natural in its first argument. -/
lemma twistedBraiding_naturality_left {Z : GradedObject I C} [HasTensor X Z] [HasTensor Z X]
    [HasTensor Y Z] [HasTensor Z Y] (f : X ⟶ Y) :
    whiskerRight f Z ≫ (twistedBraiding u Y Z).hom =
      (twistedBraiding u X Z).hom ≫ whiskerLeft Z f := by
  simp only [twistedBraiding, Iso.trans_hom, scaleTensorIso_hom, assoc]
  rw [tensorHom_scaleTensorObj_assoc, braiding_naturality_left]

end Braiding

/-- Scaling the summands of `X ⊗ Y` by a two-cochain `t` intertwines the braidings twisted by `u`
and `v` when `t a b * u a b = v a b * t b a`: this is the condition for a gauge functor to be
braided. -/
@[reassoc]
lemma scaleTensorObj_twistedBraiding_hom (t u v : I → I → Rˣ) (X Y : GradedObject I C)
    [HasTensor X Y] [HasTensor Y X]
    (h : ∀ a b, t a b * u a b = v a b * t b a) :
    scaleTensorObj X Y (fun a b ↦ (t a b : R)) ≫ (twistedBraiding u X Y).hom =
      (twistedBraiding v X Y).hom ≫ scaleTensorObj Y X (fun a b ↦ (t a b : R)) := by
  ext n a b hn
  simp only [categoryOfGradedObjects_comp, ι_scaleTensorObj_assoc, ι_twistedBraiding_hom,
    ι_twistedBraiding_hom_assoc, ι_scaleTensorObj, Linear.smul_comp, Linear.comp_smul, smul_smul,
    Category.assoc]
  simp only [← Units.val_mul, h]

section Summands

variable (u : I → I → Rˣ) (X Y Z : GradedObject I C)

/-- On the summand `X a ⊗ (Y b ⊗ Z d)`, the twisted braiding of `X` past `Y ⊗ Z` is `u a (b + d)`
times the braiding of `C`. -/
@[reassoc]
lemma ιTensorObj₃_twistedBraiding_hom [HasTensor Y Z] [HasTensor X (tensorObj Y Z)]
    [HasTensor (tensorObj Y Z) X] (a b d k : I) (h : a + b + d = k) :
    ιTensorObj₃ X Y Z a b d k h ≫ (twistedBraiding u X (tensorObj Y Z)).hom k =
      (u a (b + d) : R) • ((β_ (X a) (Y b ⊗ Z d)).hom ≫
        ιTensorObj₃' Y Z X b d a k (by rw [← h]; ac_rfl)) := by
  rw [ιTensorObj₃_eq X Y Z a b d k h _ rfl, assoc, ι_twistedBraiding_hom, Linear.comp_smul,
    BraidedCategory.braiding_naturality_right_assoc, ιTensorObj₃'_eq Y Z X b d a k _ _ rfl]

/-- On the summand `(X a ⊗ Y b) ⊗ Z d`, the twisted braiding of `X ⊗ Y` past `Z` is
`u (a + b) d` times the braiding of `C`. -/
@[reassoc]
lemma ιTensorObj₃'_twistedBraiding_hom [HasTensor X Y] [HasTensor (tensorObj X Y) Z]
    [HasTensor Z (tensorObj X Y)] (a b d k : I) (h : a + b + d = k) :
    ιTensorObj₃' X Y Z a b d k h ≫ (twistedBraiding u (tensorObj X Y) Z).hom k =
      (u (a + b) d : R) • ((β_ (X a ⊗ Y b) (Z d)).hom ≫
        ιTensorObj₃ Z X Y d a b k (by rw [← h]; ac_rfl)) := by
  rw [ιTensorObj₃'_eq X Y Z a b d k h _ rfl, assoc, ι_twistedBraiding_hom, Linear.comp_smul,
    BraidedCategory.braiding_naturality_left_assoc, ιTensorObj₃_eq Z X Y d a b k _ _ rfl]

variable [MonoidalPreadditive C] [MonoidalLinear R C]

/-- On the summand `(X a ⊗ Y b) ⊗ Z d`, the twisted braiding of `X` and `Y` whiskered by `Z` is
`u a b` times the braiding of `C` whiskered by `Z d`. -/
@[reassoc]
lemma ιTensorObj₃'_whiskerRight_twistedBraiding_hom [HasTensor X Y] [HasTensor Y X]
    [HasTensor (tensorObj X Y) Z] [HasTensor (tensorObj Y X) Z] (a b d k : I)
    (h : a + b + d = k) :
    ιTensorObj₃' X Y Z a b d k h ≫ whiskerRight (twistedBraiding u X Y).hom Z k =
      (u a b : R) • ((β_ (X a) (Y b)).hom ▷ Z d ≫
        ιTensorObj₃' Y X Z b a d k (by rw [← h, add_comm b])) := by
  rw [ιTensorObj₃'_eq X Y Z a b d k h _ rfl, assoc, ι_tensorHom, categoryOfGradedObjects_id,
    tensorHom_id, ← comp_whiskerRight_assoc, ι_twistedBraiding_hom,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, comp_whiskerRight_assoc,
    ιTensorObj₃'_eq Y X Z b a d k _ _ (add_comm b a)]

/-- On the summand `X a ⊗ (Y b ⊗ Z d)`, `X` whiskered by the twisted braiding of `Y` and `Z` is
`u b d` times `X a` whiskered by the braiding of `C`. -/
@[reassoc]
lemma ιTensorObj₃_whiskerLeft_twistedBraiding_hom [HasTensor Y Z] [HasTensor Z Y]
    [HasTensor X (tensorObj Y Z)] [HasTensor X (tensorObj Z Y)] (a b d k : I)
    (h : a + b + d = k) :
    ιTensorObj₃ X Y Z a b d k h ≫ whiskerLeft X (twistedBraiding u Y Z).hom k =
      (u b d : R) • (X a ◁ (β_ (Y b) (Z d)).hom ≫
        ιTensorObj₃ X Z Y a d b k (by rw [← h, add_assoc, add_comm d, ← add_assoc])) := by
  rw [ιTensorObj₃_eq X Y Z a b d k h _ rfl, assoc, ι_tensorHom, categoryOfGradedObjects_id,
    id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc, ι_twistedBraiding_hom,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, MonoidalCategory.whiskerLeft_comp_assoc,
    ιTensorObj₃_eq X Z Y a d b k _ _ (add_comm d b)]

end Summands

section Hexagon

variable [MonoidalPreadditive C] [MonoidalLinear R C] (ω : I → I → I → Rˣ) (u : I → I → Rˣ)
  [∀ X₁ X₂ : GradedObject I C, HasTensor X₁ X₂]
  [∀ X₁ X₂ X₃ : GradedObject I C, HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject I C, HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  (X Y Z : GradedObject I C)

/-- The first hexagon axiom for the associator twisted by `ω` and the braiding twisted by `u`,
given the first scalar hexagon equation. -/
lemma twistedBraiding_hexagon_forward
    (hu : ∀ a b d, ω a b d * u a (b + d) * ω b d a = u a b * ω b a d * u a d) :
    (twistedAssociator ω X Y Z).hom ≫ (twistedBraiding u X (tensorObj Y Z)).hom ≫
        (twistedAssociator ω Y Z X).hom =
      whiskerRight (twistedBraiding u X Y).hom Z ≫ (twistedAssociator ω Y X Z).hom ≫
        whiskerLeft Y (twistedBraiding u X Z).hom := by
  ext k a b d h
  simp only [categoryOfGradedObjects_comp, ιTensorObj₃'_twistedAssociator_hom_assoc,
    ιTensorObj₃_twistedBraiding_hom_assoc, ιTensorObj₃'_twistedAssociator_hom,
    ιTensorObj₃'_whiskerRight_twistedBraiding_hom_assoc,
    ιTensorObj₃_whiskerLeft_twistedBraiding_hom, Linear.smul_comp, Linear.comp_smul, assoc,
    smul_smul]
  rw [BraidedCategory.hexagon_forward_assoc]
  congr 1
  simp only [← mul_assoc, ← Units.val_mul, hu]

/-- The second hexagon axiom for the associator twisted by `ω` and the braiding twisted by `u`,
given the second scalar hexagon equation. -/
lemma twistedBraiding_hexagon_reverse
    (hu : ∀ a b d, (ω a b d)⁻¹ * u (a + b) d * (ω d a b)⁻¹ = u b d * (ω a d b)⁻¹ * u a d) :
    (twistedAssociator ω X Y Z).inv ≫ (twistedBraiding u (tensorObj X Y) Z).hom ≫
        (twistedAssociator ω Z X Y).inv =
      whiskerLeft X (twistedBraiding u Y Z).hom ≫ (twistedAssociator ω X Z Y).inv ≫
        whiskerRight (twistedBraiding u X Z).hom Y := by
  ext k a b d h
  simp only [categoryOfGradedObjects_comp, ιTensorObj₃_twistedAssociator_inv_assoc,
    ιTensorObj₃'_twistedBraiding_hom_assoc, ιTensorObj₃_twistedAssociator_inv,
    ιTensorObj₃_whiskerLeft_twistedBraiding_hom_assoc,
    ιTensorObj₃'_whiskerRight_twistedBraiding_hom, Linear.smul_comp, Linear.comp_smul, assoc,
    smul_smul]
  rw [BraidedCategory.hexagon_reverse_assoc]
  congr 1
  simp only [← mul_assoc, ← Units.val_mul, hu]

end Hexagon

end CategoryTheory.GradedObject.Monoidal

namespace TauCeti.TwistedGradedObject

open CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal

variable {I : Type*} [AddCommMonoid I] {R : Type*} [CommSemiring R]
  (σ : GradedObject.AbelianCocycle I R) (C : Type*) [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [DecidableEq I] [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- The braided structure on graded objects with associator twisted by the abelian `3`-cocycle
`σ`: the braiding acts on the summand `X a ⊗ Y b` as `σ.c a b` times the braiding of `C`. -/
@[instance_reducible]
def braidedCategory : BraidedCategory (TwistedGradedObject σ.toTwistingCocycle C) where
  braiding (X Y : GradedObject I C) := twistedBraiding σ.c X Y
  braiding_naturality_right (X : GradedObject I C) {Y Z : GradedObject I C} f :=
    twistedBraiding_naturality_right (X := X) (Y := Y) (Z := Z) σ.c f
  braiding_naturality_left {X Y : GradedObject I C} f (Z : GradedObject I C) :=
    twistedBraiding_naturality_left (X := X) (Y := Y) (Z := Z) σ.c f
  hexagon_forward (X Y Z : GradedObject I C) :=
    twistedBraiding_hexagon_forward σ.ω σ.c X Y Z σ.hexagon_forward
  hexagon_reverse (X Y Z : GradedObject I C) :=
    twistedBraiding_hexagon_reverse σ.ω σ.c X Y Z σ.hexagon_reverse

variable {σ C}

/-- The braiding of `TwistedGradedObject.braidedCategory σ C` is the braiding of graded objects
twisted by `σ.c`. -/
lemma braiding_eq (X Y : GradedObject I C) :
    @BraidedCategory.braiding (TwistedGradedObject σ.toTwistingCocycle C) _ _
      (braidedCategory σ C) X Y = twistedBraiding σ.c X Y :=
  (rfl)

/-- The braiding given by an abelian `3`-cocycle `σ` acts on the summand `X a ⊗ Y b` as
`σ.c a b` times the braiding of `C`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_braiding_hom (X Y : GradedObject I C) (a b k : I) (h : a + b = k) :
    ιTensorObj X Y a b k h ≫ (@BraidedCategory.braiding (TwistedGradedObject σ.toTwistingCocycle C)
        _ _ (braidedCategory σ C) X Y).hom k =
      (σ.c a b : R) • ((β_ (X a) (Y b)).hom ≫ ιTensorObj Y X b a k (by rw [add_comm, h])) := by
  rw [braiding_eq, ι_twistedBraiding_hom]

/-- The inverse braiding given by an abelian `3`-cocycle `σ` acts on the summand `Y b ⊗ X a` as
`(σ.c a b)⁻¹` times the inverse braiding of `C`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_braiding_inv (X Y : GradedObject I C) (a b k : I) (h : b + a = k) :
    ιTensorObj Y X b a k h ≫ (@BraidedCategory.braiding (TwistedGradedObject σ.toTwistingCocycle C)
        _ _ (braidedCategory σ C) X Y).inv k =
      (((σ.c a b)⁻¹ : Rˣ) : R) •
        ((β_ (X a) (Y b)).inv ≫ ιTensorObj X Y a b k (by rw [add_comm, h])) := by
  rw [braiding_eq, ι_twistedBraiding_inv]

/-- The double braiding given by an abelian `3`-cocycle `σ` acts on the summand `X a ⊗ Y b` as
the bicharacter `σ.bicharacter a b` times the double braiding of `C`. -/
@[reassoc]
lemma ιTensorObj_braiding_hom_braiding_hom (X Y : GradedObject I C) (a b k : I)
    (h : a + b = k) :
    ιTensorObj X Y a b k h ≫ (@BraidedCategory.braiding (TwistedGradedObject σ.toTwistingCocycle C)
        _ _ (braidedCategory σ C) X Y).hom k ≫
        (@BraidedCategory.braiding (TwistedGradedObject σ.toTwistingCocycle C)
          _ _ (braidedCategory σ C) Y X).hom k =
      (σ.bicharacter a b : R) •
        ((β_ (X a) (Y b)).hom ≫ (β_ (Y b) (X a)).hom ≫ ιTensorObj X Y a b k h) := by
  simp [smul_smul]

end TauCeti.TwistedGradedObject

namespace TauCeti.GradedObject.TwistingCocycle.Gauge

open CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal

/-- If the two-cochain of a gauge from `σ` to `τ` intertwines their braiding scalars,
`u a b * σ.c a b = τ.c a b * u b a`, then so does the two-cochain of the reversed gauge from `τ`
to `σ`. -/
lemma symm_u_mul_c {I : Type*} [AddCommMonoid I] {R : Type*} [CommMonoid R]
    {σ τ : AbelianCocycle I R} {g : Gauge σ.toTwistingCocycle τ.toTwistingCocycle}
    (hg : ∀ a b, g.u a b * σ.c a b = τ.c a b * g.u b a) (a b : I) :
    g.symm.u a b * τ.c a b = σ.c a b * g.symm.u b a := by
  rw [symm_u, symm_u, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
  exact (hg a b).symm

variable {I : Type*} [AddCommMonoid I] {R : Type*} [CommSemiring R]
  {σ τ : AbelianCocycle I R} (g : Gauge σ.toTwistingCocycle τ.toTwistingCocycle)
  (C : Type*) [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C]
  [∀ (X₁ X₂ : GradedObject I C), HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [DecidableEq I] [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- A gauge between the associator cocycles of two abelian `3`-cocycles `σ` and `τ` whose
two-cochain intertwines their braiding scalars, `u a b * σ.c a b = τ.c a b * u b a`, makes the
change-of-cocycle functor braided for the braidings given by `σ` and `τ`. -/
@[instance_reducible]
def functorBraided (hg : ∀ a b, g.u a b * σ.c a b = τ.c a b * g.u b a) :
    letI := TwistedGradedObject.braidedCategory σ C
    letI := TwistedGradedObject.braidedCategory τ C
    (g.functor C).Braided :=
  letI := TwistedGradedObject.braidedCategory σ C
  letI := TwistedGradedObject.braidedCategory τ C
  { braided (X Y : GradedObject I C) := by
      rw [gaugeFunctor_μ, gaugeFunctor_μ]
      simp only [functor_map, TwistedGradedObject.braiding_eq]
      exact scaleTensorObj_twistedBraiding_hom g.u σ.c τ.c X Y hg }

/-- The forward functor of the gauge equivalence of a gauge intertwining the braiding scalars,
`u a b * σ.c a b = τ.c a b * u b a`, is braided for the braidings given by `σ` and `τ`. -/
@[instance_reducible]
def equivalenceFunctorBraided (hg : ∀ a b, g.u a b * σ.c a b = τ.c a b * g.u b a) :
    letI := TwistedGradedObject.braidedCategory σ C
    letI := TwistedGradedObject.braidedCategory τ C
    (g.equivalence C).functor.Braided :=
  g.functorBraided C hg

/-- The inverse functor of the gauge equivalence of a gauge intertwining the braiding scalars,
`u a b * σ.c a b = τ.c a b * u b a`, is braided for the braidings given by `τ` and `σ`. -/
@[instance_reducible]
def equivalenceInverseBraided (hg : ∀ a b, g.u a b * σ.c a b = τ.c a b * g.u b a) :
    letI := TwistedGradedObject.braidedCategory σ C
    letI := TwistedGradedObject.braidedCategory τ C
    (g.equivalence C).inverse.Braided :=
  g.symm.functorBraided C (symm_u_mul_c hg)

end TauCeti.GradedObject.TwistingCocycle.Gauge
