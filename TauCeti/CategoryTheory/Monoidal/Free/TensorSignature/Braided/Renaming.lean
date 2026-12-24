/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Renaming
public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Braided.Substitution

/-!
# Renaming in free braided categories

The same map of tensor signatures acts on braided expressions: it renames the two words of a
crossing without changing its sign. `Renaming.toBraidedSubstitution` uses the substitution
operation of `FreeBraided`, hence also acts on the quotient by the braided axioms. The
restriction criterion and `Renaming.braidedSubst_heq_of_comm` allow the replacements for
coupons themselves to contain arbitrary crossings.
-/

public section

universe u v u' v' u'' v'' u''' v'''

open CategoryTheory FreeMonoidalCategory

namespace TauCeti.TensorSignature.Renaming

variable {S : TensorSignature.{u, v}} {T : TensorSignature.{u', v'}}
  {U : TensorSignature.{u'', v''}} {V : TensorSignature.{u''', v'''}}
  (r : Renaming S T)

/-- Interpreting a word by renamed letters in the free braided category just wraps the
letterwise renaming of the formal word. -/
@[simp] theorem projectObj_freeBraided_of_comp_obj (X : FreeMonoidalCategory S.Obj) :
    projectObj (FreeBraided.of ∘ r.obj) X = ⟨projectObj (of ∘ r.obj) X⟩ :=
  (projectObj_projectObj FreeBraided.of (of ∘ r.obj) X).symm.trans (FreeBraided.projectObj_of _)

/-- The braided substitution that sends generators to their images under `r`. -/
def toBraidedSubstitution : BraidedSubstitution S T where
  obj := FreeBraided.of ∘ r.obj
  coupon g := cast (congrArg₂ FreeBraided.Hom (by simp) (by simp))
    (FreeBraided.Hom.coupon (r.coupon g))

@[simp] theorem toBraidedSubstitution_obj :
    r.toBraidedSubstitution.obj = FreeBraided.of ∘ r.obj := (rfl)

/-- Renaming a coupon introduces no crossings or other structural morphisms. -/
theorem toBraidedSubstitution_coupon_heq (g : S.Coupon) :
    r.toBraidedSubstitution.coupon g ≍ FreeBraided.Hom.coupon (r.coupon g) :=
  cast_heq _ _

@[simp] theorem toBraidedSubstitution_id (S : TensorSignature.{u, v}) :
    (id S).toBraidedSubstitution = BraidedSubstitution.id S := by
  refine BraidedSubstitution.ext (funext fun a ↦ by simp) (Function.hfunext rfl fun g _ h ↦ ?_)
  cases eq_of_heq h
  refine ((id S).toBraidedSubstitution_coupon_heq g).trans ?_
  rw [id_coupon]
  exact (BraidedSubstitution.id_coupon_heq g).symm

/-- Restricting a braided substitution looks up the replacement of the renamed coupon. -/
theorem toBraidedSubstitution_comp_coupon_heq (τ : BraidedSubstitution T U) (g : S.Coupon) :
    (r.toBraidedSubstitution.comp τ).coupon g ≍ τ.coupon (r.coupon g) := by
  refine (BraidedSubstitution.comp_coupon_heq _ _ g).trans ?_
  refine (FreeBraided.Hom.subst_congr_heq τ ?_ ?_ (r.toBraidedSubstitution_coupon_heq g)).trans
    (FreeBraided.Hom.subst_coupon τ (r.coupon g)).heq <;> simp

/-- A braided substitution is the restriction of `τ` along `r` precisely when the two agree
on the indicated generating objects and coupons. -/
theorem toBraidedSubstitution_comp_eq_iff (τ : BraidedSubstitution T U)
    (σ : BraidedSubstitution S U) :
    r.toBraidedSubstitution.comp τ = σ ↔
      (∀ a, τ.obj (r.obj a) = σ.obj a) ∧ (∀ g, τ.coupon (r.coupon g) ≍ σ.coupon g) := by
  constructor
  · rintro rfl
    exact ⟨fun a ↦ by simp, fun g ↦ (r.toBraidedSubstitution_comp_coupon_heq τ g).symm⟩
  · rintro ⟨ho, hc⟩
    refine BraidedSubstitution.ext (funext fun a ↦ by simp [ho])
      (Function.hfunext rfl fun g _ h ↦ ?_)
    cases eq_of_heq h
    exact (r.toBraidedSubstitution_comp_coupon_heq τ g).trans (hc g)

/-- Composing renamings agrees with composing their braided substitutions. -/
@[simp] theorem toBraidedSubstitution_comp (s : Renaming T U) :
    (r.comp s).toBraidedSubstitution = r.toBraidedSubstitution.comp s.toBraidedSubstitution := by
  symm
  refine (r.toBraidedSubstitution_comp_eq_iff _ _).mpr ⟨fun _ ↦ by simp, fun g ↦ ?_⟩
  refine HEq.trans ?_ ((r.comp s).toBraidedSubstitution_coupon_heq g).symm
  rw [comp_coupon]
  exact s.toBraidedSubstitution_coupon_heq _

/-- A square of renamings and braided substitutions commuting on generators commutes on
all raw braided expressions, including both signs of crossing. -/
theorem braidedSubst_heq_of_comm (s : Renaming U V) (σ : BraidedSubstitution S U)
    (τ : BraidedSubstitution T V)
    (ho : ∀ a, τ.obj (r.obj a) = s.toBraidedSubstitution.toFunctor.obj (σ.obj a))
    (hc : ∀ g, τ.coupon (r.coupon g) ≍ (σ.coupon g).subst s.toBraidedSubstitution)
    {X Y : FreeMonoidalCategory S.Obj} (f : FreeBraided.Hom X Y) :
    (f.subst r.toBraidedSubstitution).subst τ ≍ (f.subst σ).subst s.toBraidedSubstitution := by
  have h : r.toBraidedSubstitution.comp τ = σ.comp s.toBraidedSubstitution :=
    (r.toBraidedSubstitution_comp_eq_iff _ _).mpr
      ⟨fun a ↦ (ho a).trans (BraidedSubstitution.comp_obj _ _ a).symm,
        fun g ↦ (hc g).trans (BraidedSubstitution.comp_coupon_heq _ _ g).symm⟩
  refine (BraidedSubstitution.comp_subst_heq _ _ f).symm.trans ?_
  rw [h]
  exact BraidedSubstitution.comp_subst_heq _ _ f

end TauCeti.TensorSignature.Renaming
