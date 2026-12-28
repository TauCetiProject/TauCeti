/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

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
* `CategoryTheory.CommSq.evaluationPairing_pullback_map_comp_pushforwardBaseChange`: pullback along
  a commutative square of schemes.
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

section CommSq

open Functor.OplaxMonoidal

variable {X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- **Pullback of an evaluation pairing.** For a commutative square `g' ≫ f = f' ≫ g`, pull back
`t : E ⟶ f_* Q` to `g^* E ⟶ g^* f_* Q ⟶ f'_* g'^* Q` and `μ : Q ⊗ A ⟶ L` to
`g'^* Q ⊗ g'^* A ⟶ g'^* L`. Their evaluation pairing `f'^* g^* E ⊗ g'^* A ⟶ g'^* L` is the pullback
along `g'` of the evaluation pairing of `t` and `μ`, through the comparison
`f'^* g^* E ≅ g'^* f^* E`. -/
theorem _root_.CategoryTheory.CommSq.evaluationPairing_pullback_map_comp_pushforwardBaseChange
    (w : CommSq g' f' f g) (t : E ⟶ (pushforward f).obj Q) (μ : Q ⊗ A ⟶ L) :
    f'.evaluationPairing ((pullback g).map t ≫ (pushforwardBaseChange w).app Q)
        (inv (δ (pullback g') Q A) ≫ (pullback g').map μ) =
      (pullbackCompIsoOfCommSq w).inv.app E ▷ (pullback g').obj A ≫
        inv (δ (pullback g') ((pullback f).obj E) A) ≫
          (pullback g').map (f.evaluationPairing t μ) := by
  have ht : ((pullbackPushforwardAdjunction f').homEquiv _ _).symm
      ((pullback g).map t ≫ (pushforwardBaseChange w).app Q) =
        (pullbackCompIsoOfCommSq w).inv.app E ≫
          (pullback g').map (((pullbackPushforwardAdjunction f).homEquiv E Q).symm t) := by
    rw [Equiv.symm_apply_eq, pullbackCompIsoOfCommSq_inv_app_eq_flip,
      w.flip.homEquiv_pullbackCompIsoOfCommSq_hom_app_comp_pullback_map, Equiv.apply_symm_apply]
  rw [evaluationPairing_def, evaluationPairing_def, ht, comp_whiskerRight, Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, δ_natural_left_assoc, IsIso.hom_inv_id_assoc, Functor.map_comp]

end CommSq

end AlgebraicGeometry.Scheme.Hom
