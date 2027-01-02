/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import TauCeti.CategoryTheory.Dagger.QSystem.Basic
public import TauCeti.CategoryTheory.Monoidal.Bimod
public import TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import TauCeti.CategoryTheory.Linear.FullSubcategory

/-!
# Bimodules between Q-systems

Let `P` and `Q` be monoid objects of a dagger monoidal category, with multiplications `m_P`, `m_Q`.
A `P`-`Q`-bimodule `X` in the sense of Mathlib's `Bimod P Q`, with actions `λ : P ⊗ X ⟶ X` and
`ρ : X ⊗ Q ⟶ X`, is a *dagger Frobenius bimodule* when the actions satisfy the Frobenius equations
`λ†λ = (1 ⊗ λ)(m_P† ⊗ 1) = (m_P ⊗ 1)(1 ⊗ λ†)` and `ρ†ρ = (ρ ⊗ 1)(1 ⊗ m_Q†) = (1 ⊗ m_Q)(ρ† ⊗ 1)`.
The dagger of a morphism of dagger Frobenius bimodules is again a morphism of bimodules, so they
form a dagger category whose Hom spaces are the spaces of bimodule intertwiners. When `P` and `Q`
are Q-systems, these are the bimodules between Q-systems, and their actions are coisometries,
`λλ† = 1 = ρρ†`.

For bimodules `X` over `P`-`Q` and `Y` over `Q`-`R`, with `Q` a Q-system, the *balanced projector*
`p = (ρ_X ⊗ λ_Y)(1 ⊗ m_Q†i_Q ⊗ 1)` on `X ⊗ Y` is an idempotent which identifies the two actions of
`Q`, and through which every morphism identifying them factors. Hence any splitting of `p` is a
split coequalizer of the two actions, and so the relative tensor product `X ⊗_Q Y`; its range is
identified with the coequalizer underlying Mathlib's `Bimod.tensorBimod` by the unique isomorphism
compatible with the two quotient maps. For dagger Frobenius bimodules `p` is self-adjoint, so in a
dagger category with unitary splittings it is the range projection of an isometry.

## Implementation notes

Composition in Mathlib is written in diagrammatic order, so `λ†λ` is `λ ≫ dagger λ`. The two
Frobenius equations on each side are the daggers of one another, so the class
`TauCeti.DaggerFrobeniusBimod` has one of them per side as a field. The coisometry equations
`λλ† = 1 = ρρ†` are consequences rather than axioms: by the Frobenius equation,
`λ† = (1 ⊗ λ)(m†i ⊗ 1)`, so `λλ† = λ(m m†i ⊗ 1) = 1` when `m m† = 1`.

## Main declarations

* `TauCeti.DaggerFrobeniusBimod`: the Frobenius equations for the actions of a bimodule, satisfied
  by the regular bimodule of a dagger Frobenius object.
* `Bimod.daggerFrobeniusBimod_of_jointlyMono`: the Frobenius equations follow from those of the
  targets of a family of morphisms of bimodules, if the family stays jointly monic after tensoring.
* `TauCeti.DaggerFrobeniusBimod.dagger_actLeft_comp_actLeft`,
  `TauCeti.DaggerFrobeniusBimod.dagger_actRight_comp_actRight`: the actions on a bimodule between
  Q-systems are coisometries.
* `TauCeti.DaggerFrobeniusBimod.instDaggerCategory`: dagger Frobenius bimodules and bimodule
  morphisms form a dagger category, with additive and conjugate-linear daggers.
* `Bimod.balancedProjector`: the balanced projector on `X ⊗ Y`.
* `Bimod.balancedProjector_comp_eq_self_iff`: a morphism out of `X ⊗ Y` absorbs the projector
  exactly when it identifies the two actions of `Q`.
* `Bimod.balancedProjector_comp_balancedProjector`, `Bimod.dagger_balancedProjector`: the projector
  is idempotent, and self-adjoint for dagger Frobenius bimodules.
* `Bimod.actRight_comp_dagger_actRight_eq_balancedProjector`,
  `Bimod.actLeft_comp_dagger_actLeft_eq_balancedProjector`: for a dagger Frobenius bimodule `X`
  (respectively `Y`) and the regular bimodule of `Q` on the other side, the projector is
  `ρ_X†ρ_X`, respectively `λ_Y†λ_Y`.
* `Bimod.unit_comp_balancedProjector_comp_actRight`,
  `Bimod.actRight_comp_unit_comp_balancedProjector` and their left analogues: for any bimodule `X`,
  the action `ρ_X` splits the projector on `X ⊗ Q`, with section `p(1 ⊗ i_Q)`.
* `Bimod.whiskerRight_hom_comp_balancedProjector`, `Bimod.whiskerLeft_hom_comp_balancedProjector`:
  the projector is natural in both bimodules.
* `Bimod.isSplitCoequalizerOfBalancedProjector`: a splitting of the projector is a split
  coequalizer of the two actions, and `Bimod.isoTensorBimodXOfBalancedProjector` compares it with
  Mathlib's relative tensor product.
* `Bimod.exists_isometry_dagger_comp_eq_balancedProjector`: in a dagger category with unitary
  splittings the projector is the range projection of an isometry.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Section 3, for bimodules between Q-systems and the balanced
  projector defining their relative tensor product.
-/

public section

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
variable {P Q R : Mon C}

/-- A bimodule `X` over monoid objects `P` and `Q` of a dagger monoidal category, with actions
`λ : P ⊗ X ⟶ X` and `ρ : X ⊗ Q ⟶ X`, is a *dagger Frobenius bimodule* when its actions satisfy the
Frobenius equations `λ†λ = (1 ⊗ λ)(m_P† ⊗ 1)` and `ρ†ρ = (ρ ⊗ 1)(1 ⊗ m_Q†)`. The other Frobenius
equations `λ†λ = (m_P ⊗ 1)(1 ⊗ λ†)` and `ρ†ρ = (1 ⊗ m_Q)(ρ† ⊗ 1)` are their daggers
(`TauCeti.DaggerFrobeniusBimod.actLeft_comp_dagger_actLeft'`). -/
class DaggerFrobeniusBimod (M : Bimod P Q) : Prop where
  /-- The Frobenius equation `λ†λ = (1 ⊗ λ)(m_P† ⊗ 1)` for the left action. -/
  actLeft_comp_dagger_actLeft (M) :
    M.actLeft ≫ dagger M.actLeft = dagger μ[P.X] ▷ M.X ≫ (α_ P.X P.X M.X).hom ≫ P.X ◁ M.actLeft
  /-- The Frobenius equation `ρ†ρ = (ρ ⊗ 1)(1 ⊗ m_Q†)` for the right action. -/
  actRight_comp_dagger_actRight (M) :
    M.actRight ≫ dagger M.actRight =
      M.X ◁ dagger μ[Q.X] ≫ (α_ M.X Q.X Q.X).inv ≫ M.actRight ▷ Q.X

attribute [reassoc] DaggerFrobeniusBimod.actLeft_comp_dagger_actLeft
  DaggerFrobeniusBimod.actRight_comp_dagger_actRight

/-- **The Frobenius equations along a jointly monic family.** Let `p j : B ⟶ M j` be morphisms from
a bimodule `B` to dagger Frobenius bimodules whose daggers underlie morphisms of bimodules
`q j : M j ⟶ B`. If the morphisms `P ⊗ p j` are jointly monic, and so are the `p j ⊗ R`, then `B` is
a dagger Frobenius bimodule. For one morphism, `p` is the inclusion of a splitting of a
self-adjoint idempotent, and for a finite family the `p j` are the projections of an orthogonal
sum. -/
theorem _root_.Bimod.daggerFrobeniusBimod_of_jointlyMono {ι : Sort*} {B : Bimod P Q}
    {M : ι → Bimod P Q} [∀ j, DaggerFrobeniusBimod (M j)] [(tensorLeft P.X).PreservesDagger]
    [(tensorRight Q.X).PreservesDagger] (p : ∀ j, B ⟶ M j) (q : ∀ j, M j ⟶ B)
    (hq : ∀ j, (q j).hom = dagger (p j).hom)
    (hl : ∀ {Z : C} {f g : Z ⟶ P.X ⊗ B.X},
      (∀ j, f ≫ P.X ◁ (p j).hom = g ≫ P.X ◁ (p j).hom) → f = g)
    (hr : ∀ {Z : C} {f g : Z ⟶ B.X ⊗ Q.X},
      (∀ j, f ≫ (p j).hom ▷ Q.X = g ≫ (p j).hom ▷ Q.X) → f = g) :
    DaggerFrobeniusBimod B where
  -- After `P ⊗ p j`, the map `λ†` becomes `λ_j†`, by the adjoint of the equivariance of `q j`.
  actLeft_comp_dagger_actLeft := hl fun j ↦ by
    have hp : dagger (P.X ◁ (q j).hom) = P.X ◁ (p j).hom := by
      rw [hq, ← dagger_dagger (P.X ◁ (p j).hom)]
      exact congrArg dagger ((tensorLeft P.X).map_dagger (p j).hom)
    have h₁ := (p j).left_act_hom
    have h₂ := congrArg dagger (q j).left_act_hom
    rw [dagger_comp, dagger_comp, hp, hq, dagger_dagger] at h₂
    simp only [Category.assoc]
    rw [← h₂, reassoc_of% h₁, DaggerFrobeniusBimod.actLeft_comp_dagger_actLeft,
      ← MonoidalCategory.whiskerLeft_comp, h₁, whisker_exchange_assoc,
      MonoidalCategory.whiskerLeft_comp, associator_naturality_right_assoc]
  actRight_comp_dagger_actRight := hr fun j ↦ by
    have hp : dagger ((q j).hom ▷ Q.X) = (p j).hom ▷ Q.X := by
      rw [hq, ← dagger_dagger ((p j).hom ▷ Q.X)]
      exact congrArg dagger ((tensorRight Q.X).map_dagger (p j).hom)
    have h₁ := (p j).right_act_hom
    have h₂ := congrArg dagger (q j).right_act_hom
    rw [dagger_comp, dagger_comp, hp, hq, dagger_dagger] at h₂
    simp only [Category.assoc]
    rw [← h₂, reassoc_of% h₁, DaggerFrobeniusBimod.actRight_comp_dagger_actRight,
      ← comp_whiskerRight, h₁, ← whisker_exchange_assoc, comp_whiskerRight,
      associator_inv_naturality_left_assoc]

/-! ### The coaction `(1 ⊗ λ)(m†i ⊗ 1)` -/

section Coaction

/-- The map `(1 ⊗ λ)(m†i ⊗ 1) : Y ⟶ Q ⊗ Y` built from the left action `λ` of `Q` on `Y`. For a
dagger Frobenius bimodule it is `λ†` (`TauCeti.DaggerFrobeniusBimod.dagger_actLeft`). -/
private def coactLeft (N : Bimod Q R) : N.X ⟶ Q.X ⊗ N.X :=
  (λ_ N.X).inv ≫ (η[Q.X] ≫ dagger μ[Q.X]) ▷ N.X ≫ (α_ Q.X Q.X N.X).hom ≫ Q.X ◁ N.actLeft

private theorem coactLeft_comp_actLeft [IsQSystem Q.X] (N : Bimod Q R) :
    coactLeft N ≫ N.actLeft = 𝟙 N.X := by
  simp only [coactLeft, Category.assoc, ← Bimod.left_assoc, ← comp_whiskerRight_assoc,
    IsQSystem.dagger_mul_comp_mul, Category.comp_id, Bimod.one_actLeft, Iso.inv_hom_id]

/-- Naturality of the coaction: precomposing it with `g : Z ⟶ Y` moves `g` past `m†i`, onto the
action. -/
private theorem comp_coactLeft (N : Bimod Q R) {Z : C} (g : Z ⟶ N.X) :
    g ≫ coactLeft N = (λ_ Z).inv ≫ (η[Q.X] ≫ dagger μ[Q.X]) ▷ Z ≫ (α_ Q.X Q.X Z).hom ≫
      Q.X ◁ (Q.X ◁ g ≫ N.actLeft) := by
  rw [coactLeft, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp]

/-- The coaction is a map of left modules:
`(1 ⊗ λ)(m†i ⊗ 1) λ = (m ⊗ 1)(1 ⊗ (1 ⊗ λ)(m†i ⊗ 1))`, both sides being `(1 ⊗ λ)(m† ⊗ 1)`. -/
private theorem actLeft_comp_coactLeft [DaggerMonoidalCategory C] [DaggerFrobeniusObj Q.X]
    (N : Bimod Q R) :
    N.actLeft ≫ coactLeft N = Q.X ◁ coactLeft N ≫ (α_ Q.X Q.X N.X).inv ≫ μ[Q.X] ▷ N.X := by
  have hl : Q.X ◁ N.actLeft ≫ N.actLeft = (α_ _ _ _).inv ≫ μ[Q.X] ▷ N.X ≫ N.actLeft := by
    simp [Bimod.left_assoc]
  calc
    _ = ((λ_ Q.X).inv ≫ (η[Q.X] ≫ dagger μ[Q.X]) ▷ Q.X ≫ (α_ Q.X Q.X Q.X).hom ≫
          Q.X ◁ μ[Q.X]) ▷ N.X ≫ (α_ Q.X Q.X N.X).hom ≫ Q.X ◁ N.actLeft := by
      rw [comp_coactLeft, hl]
      monoidal
    _ = ((ρ_ Q.X).inv ≫ Q.X ◁ (η[Q.X] ≫ dagger μ[Q.X]) ≫ (α_ Q.X Q.X Q.X).inv ≫
          μ[Q.X] ▷ Q.X) ▷ N.X ≫ (α_ Q.X Q.X N.X).hom ≫ Q.X ◁ N.actLeft := by
      rw [← DaggerFrobeniusObj.dagger_mul_eq_copairing_whiskerRight,
        ← DaggerFrobeniusObj.dagger_mul_eq_whiskerLeft_copairing]
    _ = _ := by
      simp only [coactLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange]
      monoidal

/-- The coaction is a map of right modules. -/
private theorem actRight_comp_coactLeft (N : Bimod Q R) :
    N.actRight ≫ coactLeft N = coactLeft N ▷ R.X ≫ (α_ Q.X N.X R.X).hom ≫ Q.X ◁ N.actRight := by
  have hm : Q.X ◁ N.actRight ≫ N.actLeft = (α_ _ _ _).inv ≫ N.actLeft ▷ R.X ≫ N.actRight := by
    simp [Bimod.middle_assoc]
  rw [comp_coactLeft, hm, coactLeft]
  monoidal

end Coaction

/-! ### Dagger Frobenius bimodules -/

namespace DaggerFrobeniusBimod

/-- The regular bimodule of a dagger Frobenius object is a dagger Frobenius bimodule. -/
instance [DaggerMonoidalCategory C] [DaggerFrobeniusObj P.X] :
    DaggerFrobeniusBimod (Bimod.regular P) where
  actLeft_comp_dagger_actLeft := DaggerFrobeniusObj.frobenius_left P.X
  actRight_comp_dagger_actRight := DaggerFrobeniusObj.frobenius_right P.X

section

variable (M : Bimod P Q) [DaggerFrobeniusBimod M]

/-- The dagger of the left action of a dagger Frobenius bimodule is `λ† = (1 ⊗ λ)(m†i ⊗ 1)`. -/
theorem dagger_actLeft : dagger M.actLeft =
    (λ_ M.X).inv ≫ (η[P.X] ≫ dagger μ[P.X]) ▷ M.X ≫ (α_ P.X P.X M.X).hom ≫ P.X ◁ M.actLeft := by
  rw [comp_whiskerRight, Category.assoc, ← actLeft_comp_dagger_actLeft, Bimod.one_actLeft_assoc,
    Iso.inv_hom_id_assoc]

/-- The dagger of the right action of a dagger Frobenius bimodule is `ρ† = (ρ ⊗ 1)(1 ⊗ m†i)`. -/
theorem dagger_actRight : dagger M.actRight =
    (ρ_ M.X).inv ≫ M.X ◁ (η[Q.X] ≫ dagger μ[Q.X]) ≫ (α_ M.X Q.X Q.X).inv ≫ M.actRight ▷ Q.X := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← actRight_comp_dagger_actRight,
    Bimod.actRight_one_assoc, Iso.inv_hom_id_assoc]

/-- The left action of a bimodule between Q-systems is a coisometry, `λλ† = 1`. -/
@[reassoc (attr := simp)]
theorem dagger_actLeft_comp_actLeft [IsQSystem P.X] : dagger M.actLeft ≫ M.actLeft = 𝟙 M.X := by
  rw [dagger_actLeft]
  exact coactLeft_comp_actLeft M

/-- The right action of a bimodule between Q-systems is a coisometry, `ρρ† = 1`. -/
@[reassoc (attr := simp)]
theorem dagger_actRight_comp_actRight [IsQSystem Q.X] :
    dagger M.actRight ≫ M.actRight = 𝟙 M.X := by
  simp only [dagger_actRight, Category.assoc, ← Bimod.right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, IsQSystem.dagger_mul_comp_mul, Category.comp_id,
    Bimod.actRight_one, Iso.inv_hom_id]

variable [DaggerMonoidalCategory C]

/-- The Frobenius equation `λ†λ = (m_P ⊗ 1)(1 ⊗ λ†)` for the left action. -/
@[reassoc]
theorem actLeft_comp_dagger_actLeft' :
    M.actLeft ≫ dagger M.actLeft =
      P.X ◁ dagger M.actLeft ≫ (α_ P.X P.X M.X).inv ≫ μ[P.X] ▷ M.X := by
  simpa using congrArg dagger (actLeft_comp_dagger_actLeft M)

/-- The Frobenius equation `ρ†ρ = (1 ⊗ m_Q)(ρ† ⊗ 1)` for the right action. -/
@[reassoc]
theorem actRight_comp_dagger_actRight' :
    M.actRight ≫ dagger M.actRight =
      dagger M.actRight ▷ Q.X ≫ (α_ M.X Q.X Q.X).hom ≫ M.X ◁ μ[Q.X] := by
  simpa using congrArg dagger (actRight_comp_dagger_actRight M)

end

/-! ### Adjoints of intertwiners -/

variable [DaggerMonoidalCategory C]

section

variable {M N : Bimod P Q} [DaggerFrobeniusBimod M] [DaggerFrobeniusBimod N]

/-- The dagger of a morphism of dagger Frobenius bimodules commutes with the left actions. -/
@[reassoc]
theorem actLeft_comp_dagger_hom (f : M ⟶ N) :
    N.actLeft ≫ dagger f.hom = P.X ◁ dagger f.hom ≫ M.actLeft := by
  have h : f.hom ≫ dagger N.actLeft = dagger M.actLeft ≫ P.X ◁ f.hom := by
    rw [dagger_actLeft, dagger_actLeft]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, Bimod.Hom.left_act_hom,
      MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  simpa using congrArg dagger h

/-- The dagger of a morphism of dagger Frobenius bimodules commutes with the right actions. -/
@[reassoc]
theorem actRight_comp_dagger_hom (f : M ⟶ N) :
    N.actRight ≫ dagger f.hom = dagger f.hom ▷ Q.X ≫ M.actRight := by
  have h : f.hom ≫ dagger N.actRight = dagger M.actRight ≫ f.hom ▷ Q.X := by
    rw [dagger_actRight, dagger_actRight]
    simp only [Category.assoc]
    rw [← comp_whiskerRight, Bimod.Hom.right_act_hom,
      comp_whiskerRight, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  simpa using congrArg dagger h

end

/-- Dagger Frobenius bimodules form a dagger category: the dagger of a morphism of bimodules is a
morphism of bimodules. -/
instance instDaggerCategory :
    DaggerCategory (ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := Q))) where
  dagger {M N} f :=
    haveI := M.property
    haveI := N.property
    ObjectProperty.homMk
      { hom := dagger f.hom.hom
        left_act_hom := actLeft_comp_dagger_hom f.hom
        right_act_hom := actRight_comp_dagger_hom f.hom }
  dagger_id _ := by ext; simp
  dagger_comp _ _ := by ext; simp
  dagger_dagger _ := by ext; simp

/-- The dagger of a morphism of dagger Frobenius bimodules is the dagger of the underlying
morphism. -/
@[simp]
theorem dagger_hom_hom
    {M N : ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := Q))} (f : M ⟶ N) :
    (dagger f).hom.hom = dagger f.hom.hom := (rfl)

/-- The dagger on dagger Frobenius bimodules is additive. -/
instance [Preadditive C] [MonoidalPreadditive C] [DaggerPreadditive C] :
    DaggerPreadditive
      (ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := Q))) where
  dagger_add f g := by
    ext
    simp

/-- The dagger on dagger Frobenius bimodules is conjugate-linear. -/
instance {S : Type*} [Semiring S] [Star S] [Preadditive C] [MonoidalPreadditive C] [Linear S C]
    [MonoidalLinear S C] [DaggerLinear S C] :
    DaggerLinear S (ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := Q))) where
  dagger_smul r f := by
    ext
    simp

end DaggerFrobeniusBimod

end TauCeti

/-! ### The balanced projector -/

namespace Bimod

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
variable {P Q R : Mon C}

/-- The *balanced projector* `p = (ρ_X ⊗ λ_Y)(1 ⊗ m_Q†i_Q ⊗ 1)` on `X ⊗ Y`, for a `P`-`Q`-bimodule
`X` and a `Q`-`R`-bimodule `Y`. When `Q` is a Q-system it is idempotent
(`Bimod.balancedProjector_comp_balancedProjector`) and its splittings are the relative tensor
products `X ⊗_Q Y` (`Bimod.isSplitCoequalizerOfBalancedProjector`). -/
def balancedProjector (M : Bimod P Q) (N : Bimod Q R) : M.X ⊗ N.X ⟶ M.X ⊗ N.X :=
  M.X ◁ ((λ_ N.X).inv ≫ (η[Q.X] ≫ dagger μ[Q.X]) ▷ N.X ≫ (α_ Q.X Q.X N.X).hom ≫ Q.X ◁ N.actLeft) ≫
    (α_ M.X Q.X N.X).inv ≫ M.actRight ▷ N.X

variable (M : Bimod P Q) (N : Bimod Q R)

/-- Unfolding `Bimod.balancedProjector`. -/
theorem balancedProjector_def : balancedProjector M N =
    M.X ◁ ((λ_ N.X).inv ≫ (η[Q.X] ≫ dagger μ[Q.X]) ▷ N.X ≫ (α_ Q.X Q.X N.X).hom ≫
      Q.X ◁ N.actLeft) ≫ (α_ M.X Q.X N.X).inv ≫ M.actRight ▷ N.X := (rfl)

/-- The balanced projector in terms of the coaction of `Q` on `Y`. -/
private theorem balancedProjector_eq_coactLeft : balancedProjector M N =
    M.X ◁ coactLeft N ≫ (α_ M.X Q.X N.X).inv ≫ M.actRight ▷ N.X := by
  rw [balancedProjector_def, coactLeft]

/-- Naturality of the balanced projector: precomposing it with `h ⊗ 1`, for `h : Z ⟶ X`, moves `h`
past the coaction, onto the right action. -/
private theorem whiskerRight_comp_balancedProjector {Z : C} (h : Z ⟶ M.X) :
    h ▷ N.X ≫ balancedProjector M N =
      Z ◁ coactLeft N ≫ (α_ Z Q.X N.X).inv ≫ (h ▷ Q.X ≫ M.actRight) ▷ N.X := by
  rw [balancedProjector_eq_coactLeft, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight]

/-- For a dagger Frobenius bimodule `Y` the balanced projector is `(ρ_X ⊗ 1)(1 ⊗ λ_Y†)`. -/
theorem balancedProjector_eq_whiskerLeft_dagger_actLeft [DaggerFrobeniusBimod N] :
    balancedProjector M N = M.X ◁ dagger N.actLeft ≫ (α_ M.X Q.X N.X).inv ≫ M.actRight ▷ N.X := by
  rw [balancedProjector_def, DaggerFrobeniusBimod.dagger_actLeft]

/-- For a dagger Frobenius bimodule `X` the balanced projector is `(1 ⊗ λ_Y)(ρ_X† ⊗ 1)`. -/
theorem balancedProjector_eq_dagger_actRight_whiskerRight [DaggerFrobeniusBimod M] :
    balancedProjector M N = dagger M.actRight ▷ N.X ≫ (α_ M.X Q.X N.X).hom ≫ M.X ◁ N.actLeft := by
  rw [balancedProjector_def, DaggerFrobeniusBimod.dagger_actRight]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange]
  monoidal

/-- For a dagger Frobenius `P`-`Q`-bimodule `X` and the regular bimodule of `Q` on the right, the
balanced projector on `X ⊗ Q` is `ρ_X†ρ_X`. When `Q` is a Q-system this is the range
projection of the isometry `ρ_X†`. -/
@[reassoc]
theorem actRight_comp_dagger_actRight_eq_balancedProjector [DaggerMonoidalCategory C]
    [DaggerFrobeniusBimod M] :
    M.actRight ≫ dagger M.actRight = balancedProjector M (regular Q) :=
  (DaggerFrobeniusBimod.actRight_comp_dagger_actRight' M).trans
    (balancedProjector_eq_dagger_actRight_whiskerRight M (regular Q)).symm

/-- For a dagger Frobenius `Q`-`R`-bimodule `Y` and the regular bimodule of `Q` on the left, the
balanced projector on `Q ⊗ Y` is `λ_Y†λ_Y`. When `Q` is a Q-system this is the range
projection of the isometry `λ_Y†`. -/
@[reassoc]
theorem actLeft_comp_dagger_actLeft_eq_balancedProjector [DaggerMonoidalCategory C]
    [DaggerFrobeniusBimod N] :
    N.actLeft ≫ dagger N.actLeft = balancedProjector (regular Q) N :=
  (DaggerFrobeniusBimod.actLeft_comp_dagger_actLeft' N).trans
    (balancedProjector_eq_whiskerLeft_dagger_actLeft (regular Q) N).symm

/-- The balanced projector of dagger Frobenius bimodules is self-adjoint. -/
@[simp]
theorem dagger_balancedProjector [DaggerMonoidalCategory C] [DaggerFrobeniusBimod M]
    [DaggerFrobeniusBimod N] : dagger (balancedProjector M N) = balancedProjector M N := by
  have h := balancedProjector_eq_whiskerLeft_dagger_actLeft M N
  rw [h]
  simpa using (balancedProjector_eq_dagger_actRight_whiskerRight M N).symm.trans h

/-- The balanced projector identifies the right action of `Q` on `X` with its left action on `Y`.
-/
@[reassoc]
theorem actRight_whiskerRight_comp_balancedProjector [DaggerMonoidalCategory C]
    [DaggerFrobeniusObj Q.X] :
    M.actRight ▷ N.X ≫ balancedProjector M N =
      (α_ M.X Q.X N.X).hom ≫ M.X ◁ N.actLeft ≫ balancedProjector M N := by
  have hρ : M.actRight ▷ Q.X ≫ M.actRight = (α_ _ _ _).hom ≫ M.X ◁ μ[Q.X] ≫ M.actRight := by
    simp [Bimod.right_assoc]
  calc
    _ = (M.X ⊗ Q.X) ◁ coactLeft N ≫ (α_ (M.X ⊗ Q.X) Q.X N.X).inv ≫
        ((α_ M.X Q.X Q.X).hom ≫ M.X ◁ μ[Q.X] ≫ M.actRight) ▷ N.X := by
      rw [whiskerRight_comp_balancedProjector, hρ]
    _ = (α_ M.X Q.X N.X).hom ≫ M.X ◁ (Q.X ◁ coactLeft N ≫ (α_ Q.X Q.X N.X).inv ≫
        μ[Q.X] ▷ N.X) ≫ (α_ M.X Q.X N.X).inv ≫ M.actRight ▷ N.X := by
      monoidal
    _ = _ := by
      rw [← actLeft_comp_coactLeft, balancedProjector_eq_coactLeft,
        MonoidalCategory.whiskerLeft_comp_assoc]

/-- A morphism out of `X ⊗ Y` which identifies the right action of the Q-system `Q` on `X` with its
left action on `Y` absorbs the balanced projector. -/
theorem balancedProjector_comp_of_balanced [IsQSystem Q.X] {W : C} {f : M.X ⊗ N.X ⟶ W}
    (hf : M.actRight ▷ N.X ≫ f = (α_ M.X Q.X N.X).hom ≫ M.X ◁ N.actLeft ≫ f) :
    balancedProjector M N ≫ f = f := by
  rw [balancedProjector_eq_coactLeft, Category.assoc, Category.assoc, hf,
    Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, coactLeft_comp_actLeft,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A morphism out of `X ⊗ Y` absorbs the balanced projector exactly when it identifies the right
action of the Q-system `Q` on `X` with its left action on `Y`. -/
theorem balancedProjector_comp_eq_self_iff [DaggerMonoidalCategory C] [IsQSystem Q.X] {W : C}
    {f : M.X ⊗ N.X ⟶ W} : balancedProjector M N ≫ f = f ↔
      M.actRight ▷ N.X ≫ f = (α_ M.X Q.X N.X).hom ≫ M.X ◁ N.actLeft ≫ f := by
  refine ⟨fun h => ?_, balancedProjector_comp_of_balanced M N⟩
  rw [← h, actRight_whiskerRight_comp_balancedProjector_assoc]

/-- The balanced projector over a Q-system is idempotent. -/
@[reassoc (attr := simp)]
theorem balancedProjector_comp_balancedProjector [DaggerMonoidalCategory C] [IsQSystem Q.X] :
    balancedProjector M N ≫ balancedProjector M N = balancedProjector M N :=
  balancedProjector_comp_of_balanced M N (actRight_whiskerRight_comp_balancedProjector M N)

section Regular

-- The underlying object of `regular Q` is `Q.X` only by unfolding `regular`. Without this attribute
-- `reassoc` cannot reassociate the composites below, which pass through `X ⊗ Q` or `Q ⊗ Y`.
attribute [local implicit_reducible] regular

/-- The right action of a Q-system `Q` on a `P`-`Q`-bimodule `X` absorbs the balanced projector on
`X ⊗ Q`. -/
@[reassoc (attr := simp)]
theorem balancedProjector_regular_comp_actRight [IsQSystem Q.X] :
    balancedProjector M (regular Q) ≫ M.actRight = M.actRight :=
  balancedProjector_comp_of_balanced M (regular Q)
    ((Iso.inv_comp_eq _).1 (Bimod.right_assoc M).symm)

/-- The left action of a Q-system `Q` on a `Q`-`R`-bimodule `Y` absorbs the balanced projector on
`Q ⊗ Y`. -/
@[reassoc (attr := simp)]
theorem balancedProjector_regular_comp_actLeft [IsQSystem Q.X] :
    balancedProjector (regular Q) N ≫ N.actLeft = N.actLeft :=
  balancedProjector_comp_of_balanced (regular Q) N (Bimod.left_assoc N)

/-- The morphism `p(1 ⊗ i_Q) : X ⟶ X ⊗ Q`, the balanced projector on the unit of a Q-system `Q`, is
a section of the right action of `Q` on `X`. -/
@[reassoc]
theorem unit_comp_balancedProjector_comp_actRight [IsQSystem Q.X] :
    ((ρ_ M.X).inv ≫ M.X ◁ η[Q.X] ≫ balancedProjector M (regular Q)) ≫ M.actRight = 𝟙 M.X := by
  have h := balancedProjector_regular_comp_actRight M
  dsimp only [regular] at h ⊢
  rw [Category.assoc, Category.assoc, h, Bimod.actRight_one, Iso.inv_hom_id]

/-- The morphism `p(i_Q ⊗ 1) : Y ⟶ Q ⊗ Y`, the balanced projector on the unit of a Q-system `Q`, is
a section of the left action of `Q` on `Y`. -/
@[reassoc]
theorem unit_comp_balancedProjector_comp_actLeft [IsQSystem Q.X] :
    ((λ_ N.X).inv ≫ η[Q.X] ▷ N.X ≫ balancedProjector (regular Q) N) ≫ N.actLeft = 𝟙 N.X := by
  have h := balancedProjector_regular_comp_actLeft N
  dsimp only [regular] at h ⊢
  rw [Category.assoc, Category.assoc, h, Bimod.one_actLeft, Iso.inv_hom_id]

/-- The balanced projector on `X ⊗ Q` is the right action `ρ_X` followed by `p(1 ⊗ i_Q)`, the
balanced projector on the unit of `Q`. -/
@[reassoc]
theorem actRight_comp_unit_comp_balancedProjector [DaggerMonoidalCategory C]
    [DaggerFrobeniusObj Q.X] :
    M.actRight ≫ (ρ_ M.X).inv ≫ M.X ◁ η[Q.X] ≫ balancedProjector M (regular Q) =
      balancedProjector M (regular Q) := by
  have h : M.X ◁ Q.X ◁ η[Q.X] ≫ M.X ◁ μ[Q.X] = M.X ◁ (ρ_ Q.X).hom := by
    rw [← MonoidalCategory.whiskerLeft_comp, MonObj.mul_one]
  have hb := actRight_whiskerRight_comp_balancedProjector M (regular Q)
  dsimp only [regular] at hb ⊢
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hb,
    associator_naturality_right_assoc, reassoc_of% h]
  monoidal

/-- The balanced projector on `Q ⊗ Y` is the left action `λ_Y` followed by `p(i_Q ⊗ 1)`, the
balanced projector on the unit of `Q`. -/
@[reassoc]
theorem actLeft_comp_unit_comp_balancedProjector [DaggerMonoidalCategory C]
    [DaggerFrobeniusObj Q.X] :
    N.actLeft ≫ (λ_ N.X).inv ≫ η[Q.X] ▷ N.X ≫ balancedProjector (regular Q) N =
      balancedProjector (regular Q) N := by
  have h : η[Q.X] ▷ Q.X ▷ N.X ≫ μ[Q.X] ▷ N.X = (λ_ Q.X).hom ▷ N.X := by
    rw [← comp_whiskerRight, MonObj.one_mul]
  have hb := (Iso.inv_comp_eq _).2 (actRight_whiskerRight_comp_balancedProjector (regular Q) N)
  dsimp only [regular] at hb ⊢
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← hb,
    associator_inv_naturality_left_assoc, reassoc_of% h]
  monoidal

end Regular

/-- For a dagger Frobenius bimodule `X` the section `p(1 ⊗ i_Q)` of the right action is `ρ_X†`. -/
theorem dagger_actRight_eq_unit_comp_balancedProjector [DaggerMonoidalCategory C]
    [DaggerFrobeniusBimod M] :
    dagger M.actRight =
      (ρ_ M.X).inv ≫ M.X ◁ η[Q.X] ≫ balancedProjector M (regular Q) := by
  refine Eq.trans ?_ (congrArg (fun f : M.X ⊗ Q.X ⟶ M.X ⊗ Q.X =>
    (ρ_ M.X).inv ≫ M.X ◁ η[Q.X] ≫ f) (actRight_comp_dagger_actRight_eq_balancedProjector M))
  rw [Bimod.actRight_one_assoc, Iso.inv_hom_id_assoc]

/-- For a dagger Frobenius bimodule `Y` the section `p(i_Q ⊗ 1)` of the left action is `λ_Y†`. -/
theorem dagger_actLeft_eq_unit_comp_balancedProjector [DaggerMonoidalCategory C]
    [DaggerFrobeniusBimod N] :
    dagger N.actLeft =
      (λ_ N.X).inv ≫ η[Q.X] ▷ N.X ≫ balancedProjector (regular Q) N := by
  refine Eq.trans ?_ (congrArg (fun f : Q.X ⊗ N.X ⟶ Q.X ⊗ N.X =>
    (λ_ N.X).inv ≫ η[Q.X] ▷ N.X ≫ f) (actLeft_comp_dagger_actLeft_eq_balancedProjector N))
  rw [Bimod.one_actLeft_assoc, Iso.inv_hom_id_assoc]

/-- The balanced projector commutes with the left action of `P` on `X ⊗ Y`. -/
@[reassoc]
theorem actLeft_whiskerRight_comp_balancedProjector :
    (α_ P.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ balancedProjector M N =
      P.X ◁ balancedProjector M N ≫ (α_ P.X M.X N.X).inv ≫ M.actLeft ▷ N.X := by
  have hm : M.actLeft ▷ Q.X ≫ M.actRight = (α_ _ _ _).hom ≫ P.X ◁ M.actRight ≫ M.actLeft :=
    Bimod.middle_assoc M
  calc
    _ = (α_ P.X M.X N.X).inv ≫ (P.X ⊗ M.X) ◁ coactLeft N ≫ (α_ (P.X ⊗ M.X) Q.X N.X).inv ≫
        ((α_ P.X M.X Q.X).hom ≫ P.X ◁ M.actRight ≫ M.actLeft) ▷ N.X := by
      rw [whiskerRight_comp_balancedProjector, hm]
    _ = _ := by
      rw [balancedProjector_eq_coactLeft]
      monoidal

/-- The balanced projector commutes with the right action of `R` on `X ⊗ Y`. -/
@[reassoc]
theorem whiskerLeft_actRight_comp_balancedProjector :
    (α_ M.X N.X R.X).hom ≫ M.X ◁ N.actRight ≫ balancedProjector M N =
      balancedProjector M N ▷ R.X ≫ (α_ M.X N.X R.X).hom ≫ M.X ◁ N.actRight := by
  calc
    _ = (α_ M.X N.X R.X).hom ≫ M.X ◁ (coactLeft N ▷ R.X ≫ (α_ Q.X N.X R.X).hom) ≫
        (α_ M.X Q.X (N.X ⊗ R.X)).inv ≫ M.actRight ▷ (N.X ⊗ R.X) ≫ M.X ◁ N.actRight := by
      rw [balancedProjector_eq_coactLeft, ← MonoidalCategory.whiskerLeft_comp_assoc,
        actRight_comp_coactLeft]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange]
    _ = _ := by
      rw [balancedProjector_eq_coactLeft]
      monoidal

/-- The balanced projector is natural in the `P`-`Q`-bimodule `X`: it commutes with `f ⊗ 1` for a
morphism of bimodules `f : X ⟶ X'`. -/
@[reassoc]
theorem whiskerRight_hom_comp_balancedProjector {M' : Bimod P Q} (f : M ⟶ M') :
    f.hom ▷ N.X ≫ balancedProjector M' N = balancedProjector M N ≫ f.hom ▷ N.X := by
  rw [whiskerRight_comp_balancedProjector, ← Hom.right_act_hom, comp_whiskerRight,
    balancedProjector_eq_coactLeft]
  simp only [Category.assoc]

/-- The balanced projector is natural in the `Q`-`R`-bimodule `Y`: it commutes with `1 ⊗ g` for a
morphism of bimodules `g : Y ⟶ Y'`. -/
@[reassoc]
theorem whiskerLeft_hom_comp_balancedProjector {N' : Bimod Q R} (g : N ⟶ N') :
    M.X ◁ g.hom ≫ balancedProjector M N' = balancedProjector M N ≫ M.X ◁ g.hom := by
  have h : g.hom ≫ coactLeft N' = coactLeft N ≫ Q.X ◁ g.hom := by
    rw [comp_coactLeft, ← Hom.left_act_hom, coactLeft]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [balancedProjector_eq_coactLeft, balancedProjector_eq_coactLeft,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]
  simp only [Category.assoc]

/-- A splitting `r ≫ s = p`, `s ≫ r = 1` of the balanced projector over a Q-system is a split
coequalizer of the right action of `Q` on `X` and its left action on `Y`: the range of the
projector is the relative tensor product `X ⊗_Q Y`. -/
def isSplitCoequalizerOfBalancedProjector [DaggerMonoidalCategory C] [IsQSystem Q.X] {W : C}
    (r : M.X ⊗ N.X ⟶ W) (s : W ⟶ M.X ⊗ N.X) (hsr : s ≫ r = 𝟙 W)
    (hrs : r ≫ s = balancedProjector M N) :
    IsSplitCoequalizer (M.actRight ▷ N.X) ((α_ M.X Q.X N.X).hom ≫ M.X ◁ N.actLeft) r where
  rightSection := s
  leftSection := M.X ◁ coactLeft N ≫ (α_ M.X Q.X N.X).inv
  condition := by
    rw [Category.assoc, ← (balancedProjector_comp_eq_self_iff M N).1 (by rw [← hrs,
      Category.assoc, hsr, Category.comp_id])]
  rightSection_π := hsr
  leftSection_bottom := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
      coactLeft_comp_actLeft, MonoidalCategory.whiskerLeft_id]
  leftSection_top := by
    rw [hrs, balancedProjector_eq_coactLeft, Category.assoc]

/-- The right section of `Bimod.isSplitCoequalizerOfBalancedProjector` is the given `s`. -/
@[simp]
theorem isSplitCoequalizerOfBalancedProjector_rightSection [DaggerMonoidalCategory C]
    [IsQSystem Q.X] {W : C} (r : M.X ⊗ N.X ⟶ W) (s : W ⟶ M.X ⊗ N.X) (hsr : s ≫ r = 𝟙 W)
    (hrs : r ≫ s = balancedProjector M N) :
    (isSplitCoequalizerOfBalancedProjector M N r s hsr hrs).rightSection = s := (rfl)

/-- The left section of `Bimod.isSplitCoequalizerOfBalancedProjector` is
`1 ⊗ (1 ⊗ λ_Y)(m_Q†i_Q ⊗ 1)`, the balanced projector before the right action of `Q` on `X`. -/
theorem isSplitCoequalizerOfBalancedProjector_leftSection [DaggerMonoidalCategory C]
    [IsQSystem Q.X] {W : C} (r : M.X ⊗ N.X ⟶ W) (s : W ⟶ M.X ⊗ N.X) (hsr : s ≫ r = 𝟙 W)
    (hrs : r ≫ s = balancedProjector M N) :
    (isSplitCoequalizerOfBalancedProjector M N r s hsr hrs).leftSection =
      M.X ◁ ((λ_ N.X).inv ≫ (η[Q.X] ≫ dagger μ[Q.X]) ▷ N.X ≫ (α_ Q.X Q.X N.X).hom ≫
        Q.X ◁ N.actLeft) ≫ (α_ M.X Q.X N.X).inv := (rfl)

/-- The range of a splitting `r ≫ s = p`, `s ≫ r = 1` of the balanced projector over a Q-system is
isomorphic to the coequalizer `X ⊗_Q Y` underlying Mathlib's `Bimod.tensorBimod`, by `s` followed by
the quotient map (`Bimod.isoTensorBimodXOfBalancedProjector_hom`). It is the only isomorphism
carrying `r` to the quotient map (`Bimod.comp_isoTensorBimodXOfBalancedProjector_hom`,
`Bimod.eq_isoTensorBimodXOfBalancedProjector`). -/
noncomputable def isoTensorBimodXOfBalancedProjector [DaggerMonoidalCategory C] [IsQSystem Q.X]
    [HasCoequalizers C] {W : C} (r : M.X ⊗ N.X ⟶ W) (s : W ⟶ M.X ⊗ N.X) (hsr : s ≫ r = 𝟙 W)
    (hrs : r ≫ s = balancedProjector M N) : W ≅ TensorBimod.X M N where
  hom := s ≫ tensorπ M N
  inv := tensorDesc r ((balancedProjector_comp_eq_self_iff M N).1
    (by rw [← hrs, Category.assoc, hsr, Category.comp_id]))
  hom_inv_id := by rw [Category.assoc, tensorπ_tensorDesc, hsr]
  inv_hom_id := by
    ext
    rw [tensorπ_tensorDesc_assoc, ← Category.assoc, hrs,
      (balancedProjector_comp_eq_self_iff M N).2 (tensorπ_condition M N), Category.comp_id]

/-- The isomorphism `Bimod.isoTensorBimodXOfBalancedProjector` is `s` followed by the quotient map
onto `X ⊗_Q Y`. -/
theorem isoTensorBimodXOfBalancedProjector_hom [DaggerMonoidalCategory C] [IsQSystem Q.X]
    [HasCoequalizers C] {W : C} (r : M.X ⊗ N.X ⟶ W) (s : W ⟶ M.X ⊗ N.X) (hsr : s ≫ r = 𝟙 W)
    (hrs : r ≫ s = balancedProjector M N) :
    (isoTensorBimodXOfBalancedProjector M N r s hsr hrs).hom = s ≫ tensorπ M N := (rfl)

/-- The inverse of `Bimod.isoTensorBimodXOfBalancedProjector` carries the quotient map onto
`X ⊗_Q Y` to `r`. -/
@[reassoc (attr := simp)]
theorem tensorπ_comp_isoTensorBimodXOfBalancedProjector_inv [DaggerMonoidalCategory C]
    [IsQSystem Q.X] [HasCoequalizers C] {W : C} (r : M.X ⊗ N.X ⟶ W) (s : W ⟶ M.X ⊗ N.X)
    (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = balancedProjector M N) :
    tensorπ M N ≫ (isoTensorBimodXOfBalancedProjector M N r s hsr hrs).inv = r :=
  tensorπ_tensorDesc r _

/-- The isomorphism `Bimod.isoTensorBimodXOfBalancedProjector` carries `r` to the quotient map onto
`X ⊗_Q Y`. -/
@[reassoc (attr := simp)]
theorem comp_isoTensorBimodXOfBalancedProjector_hom [DaggerMonoidalCategory C] [IsQSystem Q.X]
    [HasCoequalizers C] {W : C} (r : M.X ⊗ N.X ⟶ W) (s : W ⟶ M.X ⊗ N.X) (hsr : s ≫ r = 𝟙 W)
    (hrs : r ≫ s = balancedProjector M N) :
    r ≫ (isoTensorBimodXOfBalancedProjector M N r s hsr hrs).hom = tensorπ M N := by
  rw [isoTensorBimodXOfBalancedProjector_hom, ← Category.assoc, hrs,
    (balancedProjector_comp_eq_self_iff M N).2 (tensorπ_condition M N)]

/-- An isomorphism carrying `r` to the quotient map onto `X ⊗_Q Y` is
`Bimod.isoTensorBimodXOfBalancedProjector`. -/
theorem eq_isoTensorBimodXOfBalancedProjector [DaggerMonoidalCategory C] [IsQSystem Q.X]
    [HasCoequalizers C] {W : C} (r : M.X ⊗ N.X ⟶ W) (s : W ⟶ M.X ⊗ N.X) (hsr : s ≫ r = 𝟙 W)
    (hrs : r ≫ s = balancedProjector M N) (e : W ≅ TensorBimod.X M N)
    (he : r ≫ e.hom = tensorπ M N) : e = isoTensorBimodXOfBalancedProjector M N r s hsr hrs := by
  ext
  rw [← Category.id_comp e.hom, ← hsr, Category.assoc, he,
    ← comp_isoTensorBimodXOfBalancedProjector_hom M N r s hsr hrs, reassoc_of% hsr]

/-- In a dagger category with unitary splittings the balanced projector of dagger Frobenius
bimodules over a Q-system is the range projection `v v†` of an isometry `v`, `v†v = 1`; in
diagrammatic order these are `dagger v ≫ v` and `v ≫ dagger v = 𝟙 W`. By
`Bimod.isSplitCoequalizerOfBalancedProjector`, `v†` is then a split coequalizer of the two actions
of `Q`. -/
theorem exists_isometry_dagger_comp_eq_balancedProjector [DaggerMonoidalCategory C]
    [HasUnitarySplittings C] [IsQSystem Q.X] [DaggerFrobeniusBimod M] [DaggerFrobeniusBimod N] :
    ∃ (W : C) (v : W ⟶ M.X ⊗ N.X), v ≫ dagger v = 𝟙 W ∧ dagger v ≫ v = balancedProjector M N :=
  HasUnitarySplittings.exists_isometry _ _ (dagger_balancedProjector M N)
    (balancedProjector_comp_balancedProjector M N)

end Bimod
