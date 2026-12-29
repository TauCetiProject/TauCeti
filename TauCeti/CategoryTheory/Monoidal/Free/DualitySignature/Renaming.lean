/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.DualitySignature.Substitution

/-!
# Renamings of duality signatures

A renaming sends each generating object and each coupon to a single generator. It preserves
the entire formal boundary, including the handedness of every dual. On normalized words it
changes the labels without moving ports or changing their integer winding levels.

`Renaming.toSubstitution` lets renamings act on raw expressions and on the free rigid category.
`Renaming.subst_toSubstitution_subst_heq_of_comm` reduces commutation with arbitrary
substitutions to a check on generators.

The boundary convention follows Joyal and Street, *Planar diagrams and tensor algebra*, §2.
The construction and restriction proofs adapt `TauCeti.TensorSignature.Renaming` in
`TauCeti/CategoryTheory/Monoidal/Free/TensorSignature/Renaming.lean`
(revision 81c1e74b3d5f5c58aa31edcedae7071a3f2689e7) to formal rigid boundaries.
-/

public section

universe u v u' v' u'' v'' u''' v'''

namespace TauCeti.DualitySignature

/-- A generator-to-generator map of duality signatures. Neither map need be injective. -/
@[ext]
structure Renaming (S : DualitySignature.{u, v}) (T : DualitySignature.{u', v'}) where
  /-- The image of each generating object. -/
  obj : S.Obj → T.Obj
  /-- The image of each coupon. -/
  coupon : S.Coupon → T.Coupon
  /-- Renaming acts letter by letter on the source word. -/
  src_eq : ∀ g, T.src (coupon g) = RigidObject.subst (RigidObject.of ∘ obj) (S.src g)
  /-- Renaming acts letter by letter on the target word. -/
  tgt_eq : ∀ g, T.tgt (coupon g) = RigidObject.subst (RigidObject.of ∘ obj) (S.tgt g)

namespace Renaming

attribute [simp] src_eq tgt_eq

variable {S : DualitySignature.{u, v}} {T : DualitySignature.{u', v'}}
  {U : DualitySignature.{u'', v''}} {V : DualitySignature.{u''', v'''}}

/-- The identity renaming retains all generators. -/
def id (S : DualitySignature.{u, v}) : Renaming S S where
  obj := _root_.id
  coupon := _root_.id
  src_eq g := (RigidObject.subst_self (S.src g)).symm
  tgt_eq g := (RigidObject.subst_self (S.tgt g)).symm

@[simp] theorem id_obj (a : S.Obj) : (id S).obj a = a := (rfl)

@[simp] theorem id_coupon (g : S.Coupon) : (id S).coupon g = g := (rfl)

/-- Composite renaming in diagrammatic order, first `r` and then `s`. -/
def comp (r : Renaming S T) (s : Renaming T U) : Renaming S U where
  obj := s.obj ∘ r.obj
  coupon := s.coupon ∘ r.coupon
  src_eq g := by simp [Function.comp_def]
  tgt_eq g := by simp [Function.comp_def]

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
  obj := RigidObject.of ∘ r.obj
  coupon g := cast (congrArg₂ FreeRigid.Hom (r.src_eq g) (r.tgt_eq g))
    (FreeRigid.Hom.coupon (r.coupon g))

@[simp] theorem toSubstitution_obj :
    r.toSubstitution.obj = RigidObject.of ∘ r.obj := (rfl)

/-- Every normalized port keeps its position and signed winding number. -/
theorem normalize_subst_toSubstitution_obj (X : RigidObject S.Obj) :
    (X.subst r.toSubstitution.obj).normalize =
      X.normalize.map (Prod.map r.obj _root_.id) := by
  simp [WindingWord.subst_def, List.map_eq_flatMap, Prod.map]

/-- Renaming a coupon gives the new coupon across the two boundary equalities. -/
theorem toSubstitution_coupon_heq (g : S.Coupon) :
    r.toSubstitution.coupon g ≍ FreeRigid.Hom.coupon (r.coupon g) :=
  cast_heq _ _

@[simp] theorem toSubstitution_id (S : DualitySignature.{u, v}) :
    (id S).toSubstitution = Substitution.id S :=
  Substitution.hext (Substitution.id_obj (S := S)).symm fun g ↦
    ((id S).toSubstitution_coupon_heq g).trans (Substitution.id_coupon_heq g).symm

/-- Restricting a substitution along a renaming looks up the renamed coupon. -/
theorem toSubstitution_comp_coupon_heq (τ : Substitution T U) (g : S.Coupon) :
    (r.toSubstitution.comp τ).coupon g ≍ τ.coupon (r.coupon g) := by
  refine (Substitution.comp_coupon_heq _ _ g).trans ?_
  refine (FreeRigid.Hom.subst_congr_heq τ ?_ ?_ (r.toSubstitution_coupon_heq g)).trans
    (FreeRigid.Hom.subst_coupon τ (r.coupon g)).heq <;> simp

/-- A substitution is the restriction of `τ` along `r` exactly when it agrees with `τ` on
all renamed generators, comparing raw expressions across their boundary equalities. -/
theorem toSubstitution_comp_eq_iff (τ : Substitution T U) (σ : Substitution S U) :
    r.toSubstitution.comp τ = σ ↔
      (∀ a, τ.obj (r.obj a) = σ.obj a) ∧ (∀ g, τ.coupon (r.coupon g) ≍ σ.coupon g) := by
  constructor
  · rintro rfl
    exact ⟨fun a ↦ by simp,
      fun g ↦ (r.toSubstitution_comp_coupon_heq τ g).symm⟩
  · rintro ⟨ho, hc⟩
    exact Substitution.hext (funext fun a ↦ by simp [ho])
      fun g ↦ (r.toSubstitution_comp_coupon_heq τ g).trans (hc g)

/-- Composing renamings agrees with composing their raw substitutions. -/
@[simp] theorem toSubstitution_comp (s : Renaming T U) :
    (r.comp s).toSubstitution = r.toSubstitution.comp s.toSubstitution := by
  symm
  exact (r.toSubstitution_comp_eq_iff _ _).mpr ⟨fun _ ↦ by simp, fun g ↦
    (s.toSubstitution_coupon_heq (r.coupon g)).trans ((r.comp s).toSubstitution_coupon_heq g).symm⟩

/-- If `τ` sends each generator renamed by `r` to the result of applying `υ` to its replacement
under `σ`, then substituting `r` then `τ` agrees with substituting `σ` then `υ` on every raw
rigid expression. -/
theorem subst_toSubstitution_subst_heq_of_comm (σ : Substitution S U) (τ : Substitution T V)
    (υ : Substitution U V)
    (ho : ∀ a, τ.obj (r.obj a) = (σ.obj a).subst υ.obj)
    (hc : ∀ g, τ.coupon (r.coupon g) ≍ (σ.coupon g).subst υ)
    {X Y : RigidObject S.Obj} (f : FreeRigid.Hom X Y) :
    (f.subst r.toSubstitution).subst τ ≍ (f.subst σ).subst υ := by
  have h : r.toSubstitution.comp τ = σ.comp υ :=
    (r.toSubstitution_comp_eq_iff _ _).mpr
      ⟨fun a ↦ by simp [ho], fun g ↦ (hc g).trans (Substitution.comp_coupon_heq _ _ g).symm⟩
  have he : f.subst (r.toSubstitution.comp τ) ≍ f.subst (σ.comp υ) := by rw [h]
  exact (f.subst_subst_heq _ τ).trans (he.trans (f.subst_subst_heq σ υ).symm)

end Renaming

end TauCeti.DualitySignature
