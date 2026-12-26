/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Stacks in groupoids over schemes

A stack in groupoids over schemes is a `Cat`-valued pseudofunctor on schemes
(a `SchPseudofunctor`) whose fibre categories are groupoids and which is a stack, in the sense of
Mathlib's `Pseudofunctor.IsStack`, for the fppf topology (Stacks, Definitions 026F and 02ZI).
Morphisms of stacks in groupoids are strong transformations of the underlying pseudofunctors.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids`: stacks in groupoids over schemes for the fppf
  topology.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom`: morphisms of stacks in groupoids, the strong
  transformations of the underlying pseudofunctors. Identities and composites are Mathlib's
  `Pseudofunctor.StrongTrans.id` and `Pseudofunctor.StrongTrans.vcomp`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.isGroupoid_obj`: every fibre is a groupoid, so by
  `Pseudofunctor.isGroupoid_hom` the morphisms between two stacks in groupoids, with
  modifications as morphisms, form a groupoid.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.isFiberedInGroupoids`: the Grothendieck construction
  of a stack in groupoids is a category fibred in groupoids over schemes.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv`: a morphism whose component
  on every scheme is an equivalence of fibre groupoids. It holds for identities, is closed under
  composition and inverses up to isomorphism, and satisfies two-out-of-three.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf`: the stack in setoids of an fppf sheaf of
  sets, whose fibre over `T` is the discrete groupoid on its sections over `T` (Stacks,
  Lemma 0432).

## References

* [Stacks Project, Definition 026F](https://stacks.math.columbia.edu/tag/026F)
* [Stacks Project, Definition 02ZI](https://stacks.math.columbia.edu/tag/02ZI)
* [Stacks Project, Lemma 0432](https://stacks.math.columbia.edu/tag/0432)
* [Stacks Project, Lemma 003V](https://stacks.math.columbia.edu/tag/003V)
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- A stack in groupoids over schemes: a `Cat`-valued pseudofunctor on schemes whose fibre
categories are groupoids and which is a stack for the fppf topology (Stacks, Definitions 026F
and 02ZI). -/
@[stacks 02ZI]
structure StackInGroupoids where
  /-- The underlying pseudofunctor on schemes. -/
  toSchPseudofunctor : SchPseudofunctor.{u}
  /-- Every fibre category is a groupoid. -/
  isGroupoid (T : Scheme.{u}) : IsGroupoid (toSchPseudofunctor.obj (.mk (op T)))
  /-- The underlying pseudofunctor is a stack for the fppf topology. -/
  isStack : toSchPseudofunctor.IsStack Scheme.fppfTopology

namespace StackInGroupoids

attribute [instance] StackInGroupoids.isGroupoid StackInGroupoids.isStack

/-- Morphisms of stacks in groupoids: strong transformations of the underlying pseudofunctors. -/
abbrev Hom (X Y : StackInGroupoids.{u}) : Type (u + 1) :=
  Pseudofunctor.StrongTrans X.toSchPseudofunctor Y.toSchPseudofunctor

/-- Every fibre of a stack in groupoids is a groupoid, also over a point of
`LocallyDiscrete Scheme.{u}ᵒᵖ` not written as `.mk (op T)`. With `Pseudofunctor.isGroupoid_hom`,
this makes the morphisms between two stacks in groupoids, with modifications as morphisms, a
groupoid. -/
instance isGroupoid_obj (X : StackInGroupoids.{u}) (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsGroupoid (X.toSchPseudofunctor.obj a) :=
  X.isGroupoid a.as.unop

/-- The Grothendieck construction `∫ᶜ X` of a stack in groupoids `X`, with its projection to
schemes, is a category fibred in groupoids (Stacks, Lemma 4.35.2 (003V)). This is not an instance:
`inferInstance` already finds it through
`CategoryTheory.Pseudofunctor.CoGrothendieck.isFiberedInGroupoids_forget` and `isGroupoid_obj`. -/
theorem isFiberedInGroupoids (X : StackInGroupoids.{u}) :
    (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).IsFiberedInGroupoids :=
  inferInstance

namespace Hom

/-- A morphism of stacks in groupoids is a fiberwise equivalence if its component on every
scheme is an equivalence of fibre groupoids. -/
def IsFiberwiseEquiv {X Y : StackInGroupoids.{u}} (f : Hom X Y) : Prop :=
  ∀ T : Scheme.{u}, (f.app (.mk (op T))).toFunctor.IsEquivalence

lemma isFiberwiseEquiv_iff {X Y : StackInGroupoids.{u}} (f : Hom X Y) :
    f.IsFiberwiseEquiv ↔ ∀ T : Scheme.{u}, (f.app (.mk (op T))).toFunctor.IsEquivalence :=
  Iff.rfl

@[simp]
lemma isFiberwiseEquiv_id (X : StackInGroupoids.{u}) :
    IsFiberwiseEquiv (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) := fun _ ↦
  inferInstanceAs (Functor.id _).IsEquivalence

variable {X Y Z : StackInGroupoids.{u}} {f : Hom X Y} {g : Hom Y Z}

lemma IsFiberwiseEquiv.comp (hf : f.IsFiberwiseEquiv) (hg : g.IsFiberwiseEquiv) :
    IsFiberwiseEquiv (Pseudofunctor.StrongTrans.vcomp f g) := fun T ↦
  have := hf T
  have := hg T
  Pseudofunctor.StrongTrans.isEquivalence_comp_app f g (.mk (op T))

/-- If `g` and the composite `Pseudofunctor.StrongTrans.vcomp f g` are fiberwise equivalences,
so is `f`. -/
lemma IsFiberwiseEquiv.of_comp_right (hg : g.IsFiberwiseEquiv)
    (hfg : IsFiberwiseEquiv (Pseudofunctor.StrongTrans.vcomp f g)) : f.IsFiberwiseEquiv := fun T ↦
  have := hg T
  have : ((f.app (.mk (op T))).toFunctor ⋙ (g.app (.mk (op T))).toFunctor).IsEquivalence :=
    hfg T
  Functor.isEquivalence_of_comp_right _ (g.app (.mk (op T))).toFunctor

/-- If `f` and the composite `Pseudofunctor.StrongTrans.vcomp f g` are fiberwise equivalences,
so is `g`. -/
lemma IsFiberwiseEquiv.of_comp_left (hf : f.IsFiberwiseEquiv)
    (hfg : IsFiberwiseEquiv (Pseudofunctor.StrongTrans.vcomp f g)) : g.IsFiberwiseEquiv := fun T ↦
  have := hf T
  have : ((f.app (.mk (op T))).toFunctor ⋙ (g.app (.mk (op T))).toFunctor).IsEquivalence :=
    hfg T
  Functor.isEquivalence_of_comp_left (f.app (.mk (op T))).toFunctor _

/-- A fiberwise equivalence `f : X ⟶ Y` has an inverse `e : Y ⟶ X`, up to isomorphism, which is
again a fiberwise equivalence. -/
lemma IsFiberwiseEquiv.exists_inv (hf : f.IsFiberwiseEquiv) :
    ∃ e : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor, IsFiberwiseEquiv e ∧
      Nonempty ((show X.toSchPseudofunctor ⟶ _ from f) ≫ e ≅ 𝟙 _) ∧ Nonempty (e ≫ f ≅ 𝟙 _) :=
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (f.app S).toFunctor.IsEquivalence := hf S.as.unop
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence f
  ⟨E.inv, fun T ↦ E.isEquivalence_inv_app (.mk (op T)), ⟨E.unit.symm⟩, ⟨E.counit⟩⟩

end Hom

/-- The stack in setoids of an fppf sheaf of sets `F` (Stacks, Lemma 0432): the discrete
pseudofunctor `Pseudofunctor.ofPresheaf` of `F`, whose fibre over `T` is the discrete groupoid on
`F(T)`. -/
@[expose, stacks 0432]
def ofSheaf (F : Sheaf Scheme.fppfTopology.{u} (Type u)) : StackInGroupoids.{u} where
  toSchPseudofunctor := Pseudofunctor.ofPresheaf.{u + 1} F.obj
  isGroupoid _ := inferInstance
  isStack := inferInstance

@[simp]
lemma ofSheaf_toSchPseudofunctor (F : Sheaf Scheme.fppfTopology.{u} (Type u)) :
    (ofSheaf F).toSchPseudofunctor = Pseudofunctor.ofPresheaf.{u + 1} F.obj :=
  (rfl)

/-- The fibres of the stack in setoids of an fppf sheaf are discrete categories. -/
instance isDiscrete_ofSheaf_obj (F : Sheaf Scheme.fppfTopology.{u} (Type u))
    (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : IsDiscrete ((ofSheaf F).toSchPseudofunctor.obj S) := by
  rw [ofSheaf_toSchPseudofunctor]
  infer_instance

end StackInGroupoids

end TauCeti.AlgebraicGeometry
