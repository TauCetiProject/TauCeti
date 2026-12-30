/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod

/-!
# The Frobenius equations of a bimodule from coisometric actions

Let `P` and `Q` be monoid objects of a dagger monoidal category, and let `X` be a `P`-`Q`-bimodule
with actions `λ : P ⊗ X ⟶ X` and `ρ : X ⊗ Q ⟶ X`. If `P` and `Q` are dagger Frobenius objects and
the actions are coisometries, `λλ† = 1` and `ρρ† = 1`, then `X` is a dagger Frobenius bimodule. For
Q-systems `P` and `Q` the converse is
`TauCeti.DaggerFrobeniusBimod.dagger_actLeft_comp_actLeft` and
`TauCeti.DaggerFrobeniusBimod.dagger_actRight_comp_actRight`, so for bimodules between Q-systems the
Frobenius equations and the coisometry equations are equivalent.

This holds in every dagger monoidal category. No norm, positivity or linear structure is used,
unlike for the Frobenius equations of the multiplication of a monoid object in
`TauCeti.IsQSystem.of_dagger_mul_comp_mul`.

## Main declarations

* `TauCeti.DaggerFrobeniusBimod.of_dagger_act_comp_act`: coisometric actions of dagger Frobenius
  objects satisfy the Frobenius equations.
* `TauCeti.DaggerFrobeniusBimod.iff_dagger_act_comp_act`: a bimodule between Q-systems is a dagger
  Frobenius bimodule exactly when its actions are coisometries.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, Lemma 3.23, for modules of Q-systems in C*-tensor
  categories. The proof there uses positivity; the one here does not.
* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Facts 3.16, for bimodules between Q-systems in
  C*-2-categories.
-/

public section

universe v u

open CategoryTheory MonoidalCategory Bimod
open scoped MonObj

namespace TauCeti.DaggerFrobeniusBimod

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

/-- A coisometry `a` which satisfies `a t† = a` for an arrow `t = s a` has `t = a†a`: taking
adjoints in `a = a t† = a a†s† = s†` gives `s = a†`. -/
private theorem self_comp_dagger_eq_of_coisometry {X Y : C} {a : X ⟶ Y} {t : X ⟶ X}
    (ha : dagger a ≫ a = 𝟙 Y) {s : Y ⟶ X} (hs : a ≫ s = t) (ht : dagger t ≫ a = a) :
    a ≫ dagger a = t := by
  have h : dagger s = a := by simpa [← hs, ha] using ht
  rw [← hs, ← h, dagger_dagger]

variable [MonoidalCategory C] [DaggerMonoidalCategory C] {P Q : Mon C} (M : Bimod P Q)

/-- Coisometric actions of dagger Frobenius objects satisfy the Frobenius equations: if `P` and `Q`
are dagger Frobenius objects and the actions of a `P`-`Q`-bimodule satisfy `λλ† = 1` and `ρρ† = 1`,
then it is a dagger Frobenius bimodule. -/
theorem of_dagger_act_comp_act [DaggerFrobeniusObj P.X] [DaggerFrobeniusObj Q.X]
    (hl : dagger M.actLeft ≫ M.actLeft = 𝟙 M.X) (hr : dagger M.actRight ≫ M.actRight = 𝟙 M.X) :
    DaggerFrobeniusBimod M where
  -- In both cases `t` is the balanced projector for a regular bimodule, which factors through the
  -- action. The object and the actions of `regular P` are `P.X` and `μ` by definition.
  actLeft_comp_dagger_actLeft :=
    self_comp_dagger_eq_of_coisometry hl ((actLeft_comp_unit_comp_balancedProjector M).trans
        (balancedProjector_eq_dagger_actRight_whiskerRight (regular P) M))
      (by simp [← MonoidalCategory.whiskerLeft_comp_assoc, hl])
  actRight_comp_dagger_actRight :=
    self_comp_dagger_eq_of_coisometry hr ((actRight_comp_unit_comp_balancedProjector M).trans
        (balancedProjector_eq_whiskerLeft_dagger_actLeft M (regular Q)))
      (by simp [← comp_whiskerRight_assoc, hr])

/-- A bimodule between Q-systems is a dagger Frobenius bimodule exactly when its actions `λ` and `ρ`
are coisometries, `λλ† = 1` and `ρρ† = 1`. -/
theorem iff_dagger_act_comp_act [IsQSystem P.X] [IsQSystem Q.X] :
    DaggerFrobeniusBimod M ↔
      dagger M.actLeft ≫ M.actLeft = 𝟙 M.X ∧ dagger M.actRight ≫ M.actRight = 𝟙 M.X :=
  ⟨fun _ => ⟨dagger_actLeft_comp_actLeft M, dagger_actRight_comp_actRight M⟩,
    fun h => of_dagger_act_comp_act M h.1 h.2⟩

end TauCeti.DaggerFrobeniusBimod
