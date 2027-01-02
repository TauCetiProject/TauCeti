/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.CategoryTheory.CommSq

/-!
# Restriction of actions

Restriction along a composite monoid homomorphism is successive restriction, as an equality
of functors, and restriction along the identity is the identity functor. These equality forms
complement Mathlib's natural isomorphisms `Action.resComp` and `Action.resId`.

For homomorphisms related by conjugation by `g`, `Action.ρAut A g` intertwines the
restricted actions, giving the compatibility condition used by `Action.mkIso`.

For actions in a linear category, restriction along a surjective monoid homomorphism preserves
the finrank of morphism spaces. This uses Mathlib's fullness result `Action.full_res` and
`Functor.homLinearEquiv`, and in particular applies to intertwining spaces of finite-dimensional
representations over a commutative ring.

## Main results

* `MonoidHom.actionRes_comp`: restriction along a composite is successive restriction.
* `MonoidHom.actionRes_id`: restriction along the identity is the identity functor.
* `Action.res_ρ_comm_ρAut_hom`: conjugation by `g` intertwines restrictions along
  `σ ∘ φ` and `σ'`, with the compatibility required by `Action.mkIso`.
* `CategoryTheory.Functor.mapActionResIso`: restriction of actions along `f` commutes with
  `F.mapAction`, up to a natural isomorphism, with the lemmas `mapActionResIso_hom_app_hom` and
  `mapActionResIso_inv_app_hom`.
* `Action.Hom.comm_inv_res`: equivariance of a morphism to a restricted action at an inverse.
* `Action.Hom.comp_conj_comp`: composition with morphisms to and from restricted actions is
  compatible with conjugation.
* `MonoidHom.finrank_hom_actionRes_of_surjective`: restriction along a surjective monoid
  homomorphism preserves the finrank of morphism spaces in a linear category.
-/

public section

open CategoryTheory

/-- Equivariance at an inverse for a morphism to a restricted action. -/
@[reassoc]
theorem Action.Hom.comm_inv_res {C : Type*} [Category* C] {G H : Type*} [DivisionMonoid G] [Group H]
    {q : H →* G} {S : Action C G} {S' : Action C H} (a : S' ⟶ (Action.res C q).obj S) (g : H) :
    (S'.ρ g⁻¹).asHom ≫ a.hom = a.hom ≫ (S.ρ (q g)⁻¹).asHom := by
  rw [← map_inv]
  -- Restriction keeps the object `S.V`, and `((Action.res C q).obj S).ρ g⁻¹` reduces to
  -- `S.ρ (q g⁻¹)`.
  exact a.comm g⁻¹

/-- Composition with morphisms to and from restricted actions takes conjugation by `q g` to
conjugation by `g`. -/
theorem Action.Hom.comp_conj_comp {C : Type*} [Category* C] {G H : Type*} [DivisionMonoid G]
    [Group H] {q : H →* G} {S T : Action C G} {S' T' : Action C H}
    (a : S' ⟶ (Action.res C q).obj S) (b : (Action.res C q).obj T ⟶ T') (g : H) (f : S.V ⟶ T.V) :
    a.hom ≫ ((S.ρ (q g)⁻¹).asHom ≫ f ≫ (T.ρ (q g)).asHom) ≫ b.hom =
      (S'.ρ g⁻¹).asHom ≫ (a.hom ≫ f ≫ b.hom) ≫ (T'.ρ g).asHom :=
  -- `b.comm g` is stated with `((Action.res C q).obj T).ρ g`, which reduces to `T.ρ (q g)`.
  CommSq.whisker_w ⟨a.comm_inv_res g⟩ ⟨b.comm g⟩ f

variable {V : Type*} [Category V] {H K L : Type*} [Monoid H] [Monoid K] [Monoid L]

/-- Restriction of actions along a composite is successive restriction. This is the equality
form of Mathlib's natural isomorphism `Action.resComp`. -/
theorem MonoidHom.actionRes_comp (φ : K →* L) (ψ : H →* K) :
    Action.res V (φ.comp ψ) = Action.res V φ ⋙ Action.res V ψ :=
  rfl

/-- Restriction of actions along the identity is the identity functor. This is the equality
form of Mathlib's natural isomorphism `Action.resId`. -/
@[simp]
theorem MonoidHom.actionRes_id :
    Action.res V (MonoidHom.id H) = 𝟭 (Action V H) :=
  rfl

/-- If `g * σ (φ y) = σ' y * g` for every `y`, then `(Action.ρAut A g).asIso.hom`
intertwines the restrictions of `A` along `σ ∘ φ` and `σ'`. This is the compatibility
condition for `Action.mkIso`, with the first restriction written as successive restrictions. -/
theorem Action.res_ρ_comm_ρAut_hom {L M N : Type*} [Group L] [Monoid M] [Monoid N]
    (A : Action V L) (g : L) (φ : M →* N) (σ : N →* L) (σ' : M →* L)
    (hg : ∀ y : M, g * σ (φ y) = σ' y * g) (y : M) :
    (((Action.res V φ).obj ((Action.res V σ).obj A)).ρ y).asHom ≫
        (Action.ρAut A g).asIso.hom =
      (Action.ρAut A g).asIso.hom ≫ (((Action.res V σ').obj A).ρ y).asHom := by
  -- Restriction keeps the underlying object and composes its action with the homomorphism.
  -- Rewriting res_obj_ρ in this dependent composition changes the endomorphism type;
  -- read both actions in the common underlying object instead.
  change (A.ρ (σ (φ y))).asHom ≫ (A.ρ g).asHom =
    (A.ρ g).asHom ≫ (A.ρ (σ' y)).asHom
  simp only [← End.mul_asHom, ← map_mul, hg]

/-- Restriction along a surjective monoid homomorphism preserves the finrank of morphism spaces
in a linear category. In particular it preserves the dimension of intertwining spaces of
representations. -/
theorem MonoidHom.finrank_hom_actionRes_of_surjective {k : Type*} [Semiring k]
    [Preadditive V] [Linear k V] (f : H →* K) (hf : Function.Surjective f) (X Y : Action V K) :
    Module.finrank k ((Action.res V f).obj X ⟶ (Action.res V f).obj Y) =
      Module.finrank k (X ⟶ Y) := by
  let : (Action.res V f).Full := Action.full_res V f hf
  exact ((Action.res V f).homLinearEquiv k X Y).finrank_eq.symm

/-- For a functor `F : V ⥤ W`, restriction of actions along `f : G →* H` commutes with
`F.mapAction`, up to a natural isomorphism. -/
def CategoryTheory.Functor.mapActionResIso {V W : Type*} [Category V] [Category W]
    {G H : Type*} [Monoid G] [Monoid H] (F : V ⥤ W) (f : G →* H) :
    F.mapAction H ⋙ Action.res W f ≅ Action.res V f ⋙ F.mapAction G :=
  NatIso.ofComponents
    (fun X => Action.mkIso (Iso.refl (F.obj X.V)) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)
    fun _ => Action.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The underlying morphism of the component of `mapActionResIso` at `X` is the identity. -/
@[simp]
theorem CategoryTheory.Functor.mapActionResIso_hom_app_hom {V W : Type*} [Category V] [Category W]
    {G H : Type*} [Monoid G] [Monoid H] (F : V ⥤ W) (f : G →* H) (X : Action V H) :
    ((F.mapActionResIso f).hom.app X).hom = 𝟙 (F.obj X.V) :=
  (rfl)

/-- The underlying morphism of the inverse component of `mapActionResIso` at `X` is the
identity. -/
@[simp]
theorem CategoryTheory.Functor.mapActionResIso_inv_app_hom {V W : Type*} [Category V] [Category W]
    {G H : Type*} [Monoid G] [Monoid H] (F : V ⥤ W) (f : G →* H) (X : Action V H) :
    ((F.mapActionResIso f).inv.app X).hom = 𝟙 (F.obj X.V) :=
  (rfl)
