/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Substitution

/-!
# Renamings of tensor signatures

A map of tensor signatures sends objects to objects and coupons to coupons. As in the tensor
schemes of Joyal and Street (*The geometry of tensor calculus I*, §1), it preserves the ordered
inputs and outputs, here including their parenthesization. In contrast with a substitution,
it cannot replace a single port by a tensor product or by the empty word.

`Renaming.toSubstitution` acts on raw terms by the existing substitution operation, so it also
induces a strong monoidal functor on the free categories. `Renaming.toSubstitution_comp_eq_iff`
characterizes restriction of a substitution along a renaming.
`Renaming.subst_toSubstitution_subst_heq_of_comm` then reduces commutation of renaming and
substitution on arbitrary terms to the generators.
-/

public section

universe u v u' v' u'' v'' u''' v'''

open CategoryTheory FreeMonoidalCategory

namespace TauCeti.TensorSignature

/-- A generator-to-generator map of tensor signatures. Neither map need be injective. -/
@[ext]
structure Renaming (S : TensorSignature.{u, v}) (T : TensorSignature.{u', v'}) where
  /-- The image of each generating object. -/
  obj : S.Obj → T.Obj
  /-- The image of each coupon. -/
  coupon : S.Coupon → T.Coupon
  /-- Renaming acts letter by letter on the source word. -/
  src_eq : ∀ g, T.src (coupon g) = projectObj (of ∘ obj) (S.src g)
  /-- Renaming acts letter by letter on the target word. -/
  tgt_eq : ∀ g, T.tgt (coupon g) = projectObj (of ∘ obj) (S.tgt g)

namespace Renaming

attribute [simp] src_eq tgt_eq

variable {S : TensorSignature.{u, v}} {T : TensorSignature.{u', v'}}
  {U : TensorSignature.{u'', v''}} {V : TensorSignature.{u''', v'''}}

/-- The identity renaming retains all generators. -/
def id (S : TensorSignature.{u, v}) : Renaming S S where
  obj := _root_.id
  coupon := _root_.id
  src_eq g := (projectObj_of (S.src g)).symm
  tgt_eq g := (projectObj_of (S.tgt g)).symm

@[simp] theorem id_obj (a : S.Obj) : (id S).obj a = a := (rfl)

@[simp] theorem id_coupon (g : S.Coupon) : (id S).coupon g = g := (rfl)

/-- Composite renaming in diagrammatic order, first `r` and then `s`. -/
def comp (r : Renaming S T) (s : Renaming T U) : Renaming S U where
  obj := s.obj ∘ r.obj
  coupon := s.coupon ∘ r.coupon
  src_eq g := by
    rw [Function.comp_apply, s.src_eq, r.src_eq, projectObj_projectObj]
    simp only [Function.comp_def, projectObj]
  tgt_eq g := by
    rw [Function.comp_apply, s.tgt_eq, r.tgt_eq, projectObj_projectObj]
    simp only [Function.comp_def, projectObj]

@[simp] theorem comp_obj (r : Renaming S T) (s : Renaming T U) (a : S.Obj) :
    (r.comp s).obj a = s.obj (r.obj a) := (rfl)

@[simp] theorem comp_coupon (r : Renaming S T) (s : Renaming T U) (g : S.Coupon) :
    (r.comp s).coupon g = s.coupon (r.coupon g) := (rfl)

@[simp] theorem id_comp (r : Renaming S T) : (id S).comp r = r := by ext <;> simp

@[simp] theorem comp_id (r : Renaming S T) : r.comp (id T) = r := by ext <;> simp

/-- Renaming is associative on both sorts of generators. -/
theorem comp_assoc (r : Renaming S T) (s : Renaming T U) (t : Renaming U V) :
    (r.comp s).comp t = r.comp (s.comp t) := by ext <;> simp

variable (r : Renaming S T)

/-- A renaming as a substitution by single letters and single coupons. -/
def toSubstitution : Substitution S T where
  obj := FreeMonoidal.of ∘ r.obj
  coupon g := cast (congrArg₂ FreeMonoidal.Hom
    ((r.src_eq g).trans (FreeMonoidal.as_projectObj (FreeMonoidal.of ∘ r.obj) _).symm)
    ((r.tgt_eq g).trans (FreeMonoidal.as_projectObj (FreeMonoidal.of ∘ r.obj) _).symm))
    (FreeMonoidal.Hom.coupon (r.coupon g))

@[simp] theorem toSubstitution_obj (a : S.Obj) :
    r.toSubstitution.obj a = FreeMonoidal.of (r.obj a) := (rfl)

/-- The image of a whole word under the renaming substitution, before any normalization. -/
@[simp] theorem projectObj_toSubstitution_obj (X : FreeMonoidalCategory S.Obj) :
    projectObj r.toSubstitution.obj X = ⟨projectObj (of ∘ r.obj) X⟩ :=
  congrArg FreeMonoidal.mk (FreeMonoidal.as_projectObj (FreeMonoidal.of ∘ r.obj) X)

/-- Renaming a coupon gives the new coupon across the two boundary equalities. -/
theorem toSubstitution_coupon_heq (g : S.Coupon) :
    r.toSubstitution.coupon g ≍ FreeMonoidal.Hom.coupon (r.coupon g) :=
  cast_heq _ _

@[simp] theorem toSubstitution_id (S : TensorSignature.{u, v}) :
    (id S).toSubstitution = Substitution.id S :=
  Substitution.hext (Substitution.id_obj (S := S)).symm fun g ↦
    ((id S).toSubstitution_coupon_heq g).trans (Substitution.id_coupon_heq g).symm

/-- Restricting a substitution along a renaming looks up the renamed coupon. -/
theorem toSubstitution_comp_coupon_heq (τ : Substitution T U) (g : S.Coupon) :
    (r.toSubstitution.comp τ).coupon g ≍ τ.coupon (r.coupon g) := by
  refine (Substitution.comp_coupon_heq _ _ g).trans ?_
  refine (FreeMonoidal.Hom.subst_congr_heq τ ?_ ?_ (r.toSubstitution_coupon_heq g)).trans
    (FreeMonoidal.Hom.subst_coupon τ (r.coupon g)).heq <;> simp

/-- A substitution is the restriction of `τ` along `r` exactly when it agrees with `τ` on
all renamed generators, comparing raw expressions across their boundary equalities. -/
theorem toSubstitution_comp_eq_iff (τ : Substitution T U) (σ : Substitution S U) :
    r.toSubstitution.comp τ = σ ↔
      (∀ a, τ.obj (r.obj a) = σ.obj a) ∧ (∀ g, τ.coupon (r.coupon g) ≍ σ.coupon g) := by
  constructor
  · rintro rfl
    exact ⟨fun a ↦ (Substitution.comp_obj r.toSubstitution τ a).symm,
      fun g ↦ (r.toSubstitution_comp_coupon_heq τ g).symm⟩
  · rintro ⟨ho, hc⟩
    exact Substitution.hext (funext fun a ↦ (Substitution.comp_obj _ _ a).trans (ho a))
      fun g ↦ (r.toSubstitution_comp_coupon_heq τ g).trans (hc g)

/-- Composing renamings agrees with composing their raw substitutions. -/
@[simp] theorem toSubstitution_comp (s : Renaming T U) :
    (r.comp s).toSubstitution = r.toSubstitution.comp s.toSubstitution := by
  symm
  exact (r.toSubstitution_comp_eq_iff _ _).mpr ⟨fun _ ↦ by simp, fun g ↦
    (s.toSubstitution_coupon_heq (r.coupon g)).trans ((r.comp s).toSubstitution_coupon_heq g).symm⟩

/-- If `τ` sends each generator renamed by `r` to the result of applying `υ` to its replacement
under `σ`, then substituting `r` then `τ` agrees with substituting `σ` then `υ` on every raw
monoidal expression. -/
theorem subst_toSubstitution_subst_heq_of_comm (σ : Substitution S U) (τ : Substitution T V)
    (υ : Substitution U V)
    (ho : ∀ a, τ.obj (r.obj a) = projectObj υ.obj (σ.obj a).as)
    (hc : ∀ g, τ.coupon (r.coupon g) ≍ (σ.coupon g).subst υ)
    {X Y : FreeMonoidalCategory S.Obj} (f : FreeMonoidal.Hom X Y) :
    (f.subst r.toSubstitution).subst τ ≍ (f.subst σ).subst υ := by
  apply FreeMonoidal.Hom.subst_subst_heq_of_comm
  exact (r.toSubstitution_comp_eq_iff _ _).mpr
    ⟨fun a ↦ (ho a).trans (Substitution.comp_obj _ _ a).symm,
      fun g ↦ (hc g).trans (Substitution.comp_coupon_heq _ _ g).symm⟩

end Renaming

end TauCeti.TensorSignature
