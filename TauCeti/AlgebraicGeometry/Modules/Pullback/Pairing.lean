/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Pairings from evaluation of sections

Let `f : X ⟶ Y` be a morphism of schemes. Given `t : E ⟶ f_* Q` and `μ : Q ⊗ A ⟶ L`, we form
a pairing `f^* E ⊗ A ⟶ L` by applying the adjunct of `t` to the first factor and then multiplying
by `μ`. When `t = 𝟙 (f_* Q)`, the counit `f^* f_* Q ⟶ Q` evaluates the first factor before
multiplication by `μ`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.evaluationPairing`: the pairing `f^* E ⊗ A ⟶ L` of `t` and `μ`.
* `AlgebraicGeometry.Scheme.Hom.evaluationPairing_comp`: precomposition of `t` with a morphism of
  `E`.
* `AlgebraicGeometry.Scheme.Hom.evaluationPairing_comp_map`,
  `AlgebraicGeometry.Scheme.Hom.evaluationPairing_naturality`: morphisms of `Q`, `A` and `L`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {E : Y.Modules} {Q A L : X.Modules}

/-- The pairing `f^* E ⊗ A ⟶ L` of a morphism `t : E ⟶ f_* Q` and a multiplication
`μ : Q ⊗ A ⟶ L`: the adjunct `f^* E ⟶ Q` of `t`, tensored with `A`, followed by `μ`. -/
def evaluationPairing (t : E ⟶ (pushforward f).obj Q) (μ : Q ⊗ A ⟶ L) :
    (pullback f).obj E ⊗ A ⟶ L :=
  ((pullbackPushforwardAdjunction f).homEquiv E Q).symm t ▷ A ≫ μ

/-- `evaluationPairing` in terms of the adjunct of `t`. -/
theorem evaluationPairing_def (t : E ⟶ (pushforward f).obj Q) (μ : Q ⊗ A ⟶ L) :
    f.evaluationPairing t μ = ((pullbackPushforwardAdjunction f).homEquiv E Q).symm t ▷ A ≫ μ :=
  (rfl)

/-- `evaluationPairing` is natural in the module `E` of `t : E ⟶ f_* Q`. -/
theorem evaluationPairing_comp {E' : Y.Modules} (e : E' ⟶ E) (t : E ⟶ (pushforward f).obj Q)
    (μ : Q ⊗ A ⟶ L) :
    f.evaluationPairing (e ≫ t) μ = (pullback f).map e ▷ A ≫ f.evaluationPairing t μ := by
  rw [evaluationPairing, evaluationPairing, Adjunction.homEquiv_naturality_left_symm,
    comp_whiskerRight, Category.assoc]

/-- A morphism `Q ⟶ Q'` can be moved between the two arguments of `evaluationPairing`. -/
theorem evaluationPairing_comp_map {Q' : X.Modules} (t : E ⟶ (pushforward f).obj Q) (g : Q ⟶ Q')
    (μ : Q' ⊗ A ⟶ L) :
    f.evaluationPairing (t ≫ (pushforward f).map g) μ = f.evaluationPairing t (g ▷ A ≫ μ) := by
  rw [evaluationPairing, evaluationPairing, Adjunction.homEquiv_naturality_right_symm,
    comp_whiskerRight, Category.assoc]

/-- `evaluationPairing` is natural in the sheaves `A` and `L` of `μ : Q ⊗ A ⟶ L`. -/
theorem evaluationPairing_naturality {A' L' : X.Modules} (t : E ⟶ (pushforward f).obj Q)
    (μ : Q ⊗ A ⟶ L) (g : A' ⟶ A) (h : L ⟶ L') :
    f.evaluationPairing t (Q ◁ g ≫ μ ≫ h) = _ ◁ g ≫ f.evaluationPairing t μ ≫ h := by
  simp only [evaluationPairing, Category.assoc, whisker_exchange_assoc]

end AlgebraicGeometry.Scheme.Hom
