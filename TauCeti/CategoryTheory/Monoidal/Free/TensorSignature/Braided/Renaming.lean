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
restriction criterion and `Renaming.subst_toBraidedSubstitution_subst_heq_of_comm` allow the
replacements for coupons themselves to contain arbitrary crossings.
-/

public section

universe u v u' v' u'' v'' u''' v'''

open CategoryTheory FreeMonoidalCategory

namespace TauCeti.TensorSignature.Renaming

variable {S : TensorSignature.{u, v}} {T : TensorSignature.{u', v'}}
  {U : TensorSignature.{u'', v''}} {V : TensorSignature.{u''', v'''}}
  (r : Renaming S T)

/-- The braided substitution that sends generators to their images under `r`. -/
def toBraidedSubstitution : BraidedSubstitution S T where
  obj := FreeBraided.of ∘ r.obj
  coupon g := cast (congrArg₂ FreeBraided.Hom
    ((r.src_eq g).trans (FreeBraided.as_projectObj (FreeBraided.of ∘ r.obj) _).symm)
    ((r.tgt_eq g).trans (FreeBraided.as_projectObj (FreeBraided.of ∘ r.obj) _).symm))
    (FreeBraided.Hom.coupon (r.coupon g))

@[simp] theorem toBraidedSubstitution_obj (a : S.Obj) :
    r.toBraidedSubstitution.obj a = FreeBraided.of (r.obj a) := (rfl)

/-- The image of a whole word under the braided renaming substitution, before any
normalization. -/
@[simp] theorem projectObj_toBraidedSubstitution_obj (X : FreeMonoidalCategory S.Obj) :
    projectObj r.toBraidedSubstitution.obj X = ⟨projectObj (of ∘ r.obj) X⟩ :=
  congrArg FreeBraided.mk (FreeBraided.as_projectObj (FreeBraided.of ∘ r.obj) X)

/-- Renaming a coupon introduces no crossings or other structural morphisms. -/
theorem toBraidedSubstitution_coupon_heq (g : S.Coupon) :
    r.toBraidedSubstitution.coupon g ≍ FreeBraided.Hom.coupon (r.coupon g) :=
  cast_heq _ _

@[simp] theorem toBraidedSubstitution_id (S : TensorSignature.{u, v}) :
    (id S).toBraidedSubstitution = BraidedSubstitution.id S :=
  BraidedSubstitution.hext (funext fun a ↦ by simp) fun g ↦ by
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
    exact ⟨fun a ↦ (BraidedSubstitution.comp_obj r.toBraidedSubstitution τ a).symm,
      fun g ↦ (r.toBraidedSubstitution_comp_coupon_heq τ g).symm⟩
  · rintro ⟨ho, hc⟩
    exact BraidedSubstitution.hext
      (funext fun a ↦ (BraidedSubstitution.comp_obj _ _ a).trans (ho a))
      fun g ↦ (r.toBraidedSubstitution_comp_coupon_heq τ g).trans (hc g)

/-- Composing renamings agrees with composing their braided substitutions. -/
@[simp] theorem toBraidedSubstitution_comp (s : Renaming T U) :
    (r.comp s).toBraidedSubstitution = r.toBraidedSubstitution.comp s.toBraidedSubstitution := by
  symm
  refine (r.toBraidedSubstitution_comp_eq_iff _ _).mpr ⟨fun _ ↦ by simp, fun g ↦ ?_⟩
  refine HEq.trans ?_ ((r.comp s).toBraidedSubstitution_coupon_heq g).symm
  rw [comp_coupon]
  exact s.toBraidedSubstitution_coupon_heq _

/-- If `τ` sends each generator renamed by `r` to the result of applying `υ` to its replacement
under `σ`, then substituting `r` then `τ` agrees with substituting `σ` then `υ` on every raw
braided expression, including both signs of crossing. -/
theorem subst_toBraidedSubstitution_subst_heq_of_comm (σ : BraidedSubstitution S U)
    (τ : BraidedSubstitution T V) (υ : BraidedSubstitution U V)
    (ho : ∀ a, τ.obj (r.obj a) = υ.toFunctor.obj (σ.obj a))
    (hc : ∀ g, τ.coupon (r.coupon g) ≍ (σ.coupon g).subst υ)
    {X Y : FreeMonoidalCategory S.Obj} (f : FreeBraided.Hom X Y) :
    (f.subst r.toBraidedSubstitution).subst τ ≍ (f.subst σ).subst υ := by
  apply FreeBraided.Hom.subst_subst_heq_of_comm
  exact (r.toBraidedSubstitution_comp_eq_iff _ _).mpr
    ⟨fun a ↦ (ho a).trans (BraidedSubstitution.comp_obj _ _ a).symm,
      fun g ↦ (hc g).trans (BraidedSubstitution.comp_coupon_heq _ _ g).symm⟩

end TauCeti.TensorSignature.Renaming
