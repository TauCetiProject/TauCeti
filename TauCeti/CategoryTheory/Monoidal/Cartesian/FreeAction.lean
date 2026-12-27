/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Free actions of group objects

Let `G` be a group object of a cartesian monoidal category acting on an object `X`. The action is
*free* (`TauCeti.ModObj.IsFree`) if for every object `T` the action of the group `T ⟶ G` on the set
`T ⟶ X` has trivial stabilizers: `g • x = x` implies `g = 1`. Equivalently the morphism
`(g, x) ↦ (g • x, x)` from `G ⊗ X` to `X ⊗ X` (Mathlib's `CategoryTheory.ModObj.leftSMul`) is a
monomorphism (`TauCeti.ModObj.isFree_iff_mono_leftSMul`).

## Main results

* `TauCeti.ModObj.isFree_iff_mono_leftSMul`: the characterization by a monomorphism.
* `TauCeti.ModObj.isFree_iff_of_isDense`: freeness can be tested on points with values in the
  objects `Y.obj U`, for a dense functor `Y`.
* `TauCeti.ModObj.isFree_of_isIso_leftSMul`: the action on a pseudo-torsor is free.
* `TauCeti.ModObj.isFree_regular`: the action of `G` on itself by left translation is free.
* `TauCeti.ModObj.IsFree.pullback`: freeness is stable under base change of the base object, for
  group objects of over categories.

## References

The definition and the characterization are stated there for group algebraic spaces.

* [Stacks Project, Definition 78.8.2](https://stacks.math.columbia.edu/tag/06P8), free actions.
* [Stacks Project, Lemma 78.8.3](https://stacks.math.columbia.edu/tag/06P9), free actions as
  monomorphisms.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.ModObj

universe v u

section

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- An action of a monoid object `G` on `X` is *free* if on points with values in any object `T`,
the equality `g • x = x` implies `g = 1` (compare Stacks, Definition 78.8.2 (06P8)). -/
def IsFree (G X : C) [MonObj G] [ModObj G X] : Prop :=
  ∀ ⦃T : C⦄ (g : T ⟶ G) (x : T ⟶ X), g • x = x → g = 1

/-- Unfolds `IsFree`. -/
theorem isFree_iff {G X : C} [MonObj G] [ModObj G X] :
    IsFree G X ↔ ∀ ⦃T : C⦄ (g : T ⟶ G) (x : T ⟶ X), g • x = x → g = 1 :=
  Iff.rfl

/-- Freeness can be tested on points with values in the objects `Y.obj U`, for a dense functor `Y`,
since morphisms out of any object are determined by their restrictions to these. -/
theorem isFree_iff_of_isDense {D : Type*} [Category* D] (Y : D ⥤ C) [Y.IsDense] {G X : C}
    [MonObj G] [ModObj G X] :
    IsFree G X ↔ ∀ ⦃U : D⦄ (g : Y.obj U ⟶ G) (x : Y.obj U ⟶ X), g • x = x → g = 1 := by
  refine ⟨fun h U g x ↦ h g x, fun h T g x hgx ↦ ?_⟩
  refine (Y.denseAt T).hom_ext fun a ↦ ?_
  have ha := h (a.hom ≫ g) (a.hom ≫ x) (by rw [← ModObj.comp_smul, hgx])
  simpa using ha

/-- **Free actions as monomorphisms.** An action of a group object `G` on `X` is free if and only if
the morphism `(g, x) ↦ (g • x, x)` is a monomorphism (compare Stacks, Lemma 78.8.3 (06P9)). -/
theorem isFree_iff_mono_leftSMul {G X : C} [GrpObj G] [ModObj G X] :
    IsFree G X ↔ Mono (ModObj.leftSMul G X) := by
  refine ⟨fun h ↦ ⟨fun {T} a b hab ↦ ?_⟩, fun _ T g x hgx ↦ ?_⟩
  · -- Two points `(g, x)` and `(g', x')` with the same image have `x = x'` and `g⁻¹ g' • x = x`.
    rw [← lift_comp_fst_snd a, ← lift_comp_fst_snd b, ModObj.lift_leftSMul,
      ModObj.lift_leftSMul] at hab
    have h₂ : a ≫ snd G X = b ≫ snd G X := by simpa using congrArg (· ≫ snd X X) hab
    have h₁ : (a ≫ fst G X) • (a ≫ snd G X) = (b ≫ fst G X) • (b ≫ snd G X) := by
      simpa using congrArg (· ≫ fst X X) hab
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ h₂
    refine (inv_mul_eq_one.mp (h ((a ≫ fst G X)⁻¹ * (b ≫ fst G X)) (a ≫ snd G X) ?_))
    rw [mul_smul, h₂, ← h₁, h₂, inv_smul_smul]
  · have h : lift g x ≫ ModObj.leftSMul G X = lift 1 x ≫ ModObj.leftSMul G X := by
      rw [ModObj.lift_leftSMul, ModObj.lift_leftSMul, hgx, one_smul]
    simpa using congrArg (· ≫ fst G X) ((cancel_mono _).mp h)

/-- The action of a group object on a pseudo-torsor, for which `(g, x) ↦ (g • x, x)` is an
isomorphism, is free. -/
theorem isFree_of_isIso_leftSMul {G X : C} [GrpObj G] [ModObj G X]
    [IsIso (ModObj.leftSMul G X)] : IsFree G X :=
  isFree_iff_mono_leftSMul.mpr inferInstance

attribute [local instance] ModObj.regular in
/-- The action of a group object on itself by left translation is free. -/
theorem isFree_regular (G : C) [GrpObj G] : IsFree G G := fun T g x h ↦ by
  rwa [regular_smul_eq_mul, mul_eq_right] at h

/-- An action is not free as soon as a point other than the identity fixes some point. -/
theorem not_isFree_of_smul_eq {G X : C} [MonObj G] [ModObj G X] {T : C} {g : T ⟶ G} (hg : g ≠ 1)
    {x : T ⟶ X} (h : g • x = x) : ¬ IsFree G X :=
  fun hfree ↦ hg (hfree g x h)

/-- Every action of the trivial group object is free. -/
theorem isFree_unit (X : C) [ModObj (𝟙_ C) X] : IsFree (𝟙_ C) X :=
  fun _ _ _ _ ↦ toUnit_unique _ _

end

section Pullback

variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]

attribute [local instance] Over.cartesianMonoidalCategory

open scoped Obj

/-- **Freeness is stable under base change.** If the action of `G` on `X` over `S` is free, then so
is the action of `G ×_S S'` on `X ×_S S'` over `S'`, for every `s : S' ⟶ S`. -/
theorem IsFree.pullback {S S' : C} (s : S' ⟶ S) {G X : Over S} [MonObj G] [ModObj G X]
    (h : IsFree G X) :
    letI := (Over.pullback s).modObjObj G X
    IsFree ((Over.pullback s).obj G) ((Over.pullback s).obj X) := by
  let := (Over.pullback s).modObjObj G X
  intro T g x hgx
  apply ((Over.mapPullbackAdj s).homEquiv T G).symm.injective
  rw [(Over.mapPullbackAdj s).homEquiv_symm_one]
  exact h _ (((Over.mapPullbackAdj s).homEquiv T X).symm x)
    (by rw [← Over.mapPullbackAdj_homEquiv_symm_smul, hgx])

end Pullback

end TauCeti.ModObj
