/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite

/-!
# Restrictions of ring anti-homomorphisms to subalgebras

A ring anti-homomorphism on a subalgebra restricts to any smaller subalgebra it preserves.
An inverse pair that preserves the smaller subalgebra restricts to an anti-equivalence.
-/

public section

namespace Subalgebra

open MulOpposite

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Restrict an anti-endomorphism of `T` to a subalgebra `S` that it preserves. -/
def restrictOpHom (S : Subalgebra R A) {T : Subalgebra R A}
    (h : S ≤ T) (f : T →+* Tᵐᵒᵖ)
    (hf : ∀ x : S, ((unop (f (inclusion h x)) : T) : A) ∈ S) : S →+* Sᵐᵒᵖ :=
  S.mopAlgEquivOp.symm.toRingEquiv.toRingHom.comp
    (((T.val.toRingHom.op).comp (f.comp (inclusion h).toRingHom)).codRestrict S.op hf)

@[simp]
theorem val_unop_restrictOpHom (S : Subalgebra R A) {T : Subalgebra R A}
    (h : S ≤ T) (f : T →+* Tᵐᵒᵖ)
    (hf : ∀ x : S, ((unop (f (inclusion h x)) : T) : A) ∈ S) (x : S) :
    ((unop (restrictOpHom S h f hf x) : S) : A) = ((unop (f (inclusion h x)) : T) : A) :=
  (rfl)

/-- Restricting two opposite-valued maps preserves their unopped left-inverse relation. -/
theorem restrictOpHom_leftInverse (S : Subalgebra R A) {T : Subalgebra R A}
    (h : S ≤ T) (f g : T →+* Tᵐᵒᵖ)
    (hf : ∀ x : S, ((unop (f (inclusion h x)) : T) : A) ∈ S)
    (hg : ∀ x : S, ((unop (g (inclusion h x)) : T) : A) ∈ S)
    (hgf : Function.LeftInverse (unop ∘ g) (unop ∘ f)) :
    Function.LeftInverse (unop ∘ restrictOpHom S h g hg) (unop ∘ restrictOpHom S h f hf) := by
  intro x
  have hx : inclusion h (unop (restrictOpHom S h f hf x)) = unop (f (inclusion h x)) :=
    Subtype.ext (val_unop_restrictOpHom S h f hf x)
  exact Subtype.ext <| by
    simpa only [Function.comp_apply, val_unop_restrictOpHom, hx, coe_inclusion] using
      congrArg Subtype.val (hgf (inclusion h x))

/-- Restrict an opposite-valued equivalence from two inverse anti-endomorphisms that preserve
the smaller subalgebra. -/
def restrictOpEquiv (S : Subalgebra R A) {T : Subalgebra R A}
    (h : S ≤ T) (f g : T →+* Tᵐᵒᵖ)
    (hf : ∀ x : S, ((unop (f (inclusion h x)) : T) : A) ∈ S)
    (hg : ∀ x : S, ((unop (g (inclusion h x)) : T) : A) ∈ S)
    (hgf : Function.LeftInverse (unop ∘ g) (unop ∘ f))
    (hfg : Function.LeftInverse (unop ∘ f) (unop ∘ g)) : S ≃+* Sᵐᵒᵖ where
  __ := restrictOpHom S h f hf
  invFun x := unop (restrictOpHom S h g hg (unop x))
  left_inv := restrictOpHom_leftInverse S h f g hf hg hgf
  right_inv x := by
    obtain ⟨y, rfl⟩ := op_surjective x
    exact unop_injective (restrictOpHom_leftInverse S h g f hg hf hfg y)

@[simp]
theorem restrictOpEquiv_apply (S : Subalgebra R A) {T : Subalgebra R A}
    (h : S ≤ T) (f g : T →+* Tᵐᵒᵖ)
    (hf : ∀ x : S, ((unop (f (inclusion h x)) : T) : A) ∈ S)
    (hg : ∀ x : S, ((unop (g (inclusion h x)) : T) : A) ∈ S)
    (hgf : Function.LeftInverse (unop ∘ g) (unop ∘ f))
    (hfg : Function.LeftInverse (unop ∘ f) (unop ∘ g)) (x : S) :
    restrictOpEquiv S h f g hf hg hgf hfg x = restrictOpHom S h f hf x :=
  (rfl)

/-- Preimage of an opposite subalgebra under a ring map that sends scalars into it. -/
def comapOp (T : Subalgebra R A) {B : Type*} [Semiring B] [Algebra R B]
    (f : B →+* Aᵐᵒᵖ) (h : ∀ r : R, unop (f (algebraMap R B r)) ∈ T) : Subalgebra R B where
  __ := T.op.toSubsemiring.comap f
  algebraMap_mem' := h

@[simp]
theorem mem_comapOp (T : Subalgebra R A) {B : Type*} [Semiring B] [Algebra R B]
    (f : B →+* Aᵐᵒᵖ) (h : ∀ r : R, unop (f (algebraMap R B r)) ∈ T) {x : B} :
    x ∈ T.comapOp f h ↔ unop (f x) ∈ T :=
  (Iff.rfl)

end Subalgebra

namespace RingHom

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]

/-- The subalgebra of elements on which two ring maps agree, provided they agree on scalars. -/
def eqLocusSubalgebra (f g : A →+* B)
    (h : ∀ r : R, f (algebraMap R A r) = g (algebraMap R A r)) : Subalgebra R A where
  __ := f.eqLocusS g
  algebraMap_mem' := h

@[simp]
theorem mem_eqLocusSubalgebra (f g : A →+* B)
    (h : ∀ r : R, f (algebraMap R A r) = g (algebraMap R A r)) {x : A} :
    x ∈ f.eqLocusSubalgebra g h ↔ f x = g x :=
  RingHom.mem_eqLocusS

end RingHom
