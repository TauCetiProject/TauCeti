/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.Cyclic.ZPowers

/-!
# Examples of coinvariant classes of twisted conjugacy

These examples test `AddEquiv.zpowersRepresentation`, `MonoidHom.toCoinvariants` and its
descent `MonoidHom.TwistedConjClasses.toCoinvariants` to twisted conjugacy classes:

* the positive generator acts by `τ`, its inverse by `τ⁻¹`, and the identity automorphism acts
  trivially at every power, with coinvariants `A` itself;
* the identity homomorphism of `Multiplicative A` is equivariant for the automorphism induced by
  `τ`, while for the sign automorphism of `ℤ` the identity map of `Multiplicative ℤ` with the
  identity endomorphism is not;
* every equivariant homomorphism sends `1` to the zero class, and `b` and `g * b * (σ g)⁻¹` to
  the same class; on twisted conjugacy classes, the class of `1` has invariant zero;
* with the identity automorphism, the twisted conjugacy class of `a` in `Multiplicative A`
  determines `a`: its invariant is `a`;
* for the sign automorphism of `ℤ` the coinvariants are `ZMod 2`: the class of `1` is nonzero
  while the class of `2` is zero, and accordingly `ofAdd 0` and `ofAdd 1` are not twisted
  conjugate in `Multiplicative ℤ`, while `ofAdd 2` and `ofAdd 0` are. The twisted conjugacy class
  of `ofAdd n` goes to the parity of `n`. The only integer fixed by the sign automorphism is `0`,
  so fixed points cannot replace coinvariants.
-/

open Representation

variable {A : Type*} [AddCommGroup A] (τ : A ≃+ A)

/-! ### The representation -/

-- The positive generator acts by `τ`.
example (a : A) : τ.zpowersRepresentation (Multiplicative.ofAdd 1) a = τ a := by simp

-- Its inverse acts by `τ⁻¹`.
example (a : A) : τ.zpowersRepresentation (Multiplicative.ofAdd (-1)) a = τ.symm a := by simp

-- The identity automorphism acts trivially at every power.
example (n : Multiplicative ℤ) (a : A) : (AddEquiv.refl A).zpowersRepresentation n a = a := by
  simp [isTrivial_apply]

-- For the identity automorphism, the class of `a` is `a`.
example (a : A) :
    coinvariantsEquivOfIsTrivial (AddEquiv.refl A).zpowersRepresentation
      (Coinvariants.mk _ a) = a := by
  simp

/-! ### Equivariant homomorphisms -/

-- The identity of `Multiplicative A` is equivariant for the endomorphism induced by `τ`.
example (g : Multiplicative A) :
    (MonoidHom.id (Multiplicative A) (τ.toMultiplicative g)).toAdd =
      τ (MonoidHom.id (Multiplicative A) g).toAdd :=
  (rfl)

-- With the sign automorphism of `ℤ`, the identity endomorphism of `Multiplicative ℤ` does not
-- make the identity homomorphism equivariant.
example : ¬∀ g : Multiplicative ℤ, (MonoidHom.id (Multiplicative ℤ) (MonoidHom.id _ g)).toAdd =
    AddEquiv.neg ℤ (MonoidHom.id (Multiplicative ℤ) g).toAdd := fun h ↦ by
  simpa using h (Multiplicative.ofAdd 1)

variable {G : Type*} [Group G] {σ : G →* G} {κ : G →* Multiplicative A}

-- The class represented by `1` is zero.
example : (κ.toCoinvariants τ.zpowersRepresentation 1).toAdd = 0 := by simp

-- The classes represented by `b` and `g * b * (σ g)⁻¹` agree.
example (hκ : ∀ g, (κ (σ g)).toAdd = τ (κ g).toAdd) (g b : G) :
    κ.toCoinvariants τ.zpowersRepresentation (g * b * (σ g)⁻¹) =
      κ.toCoinvariants τ.zpowersRepresentation b :=
  MonoidHom.toCoinvariants_mul_mul_inv_map hκ g b

-- On twisted conjugacy classes, the class of `1` has invariant zero.
example (hκ : ∀ g, (κ (σ g)).toAdd = τ (κ g).toAdd) :
    MonoidHom.TwistedConjClasses.toCoinvariants κ hκ (MonoidHom.TwistedConjClasses.mk σ 1) = 0 := by
  simp

-- A function on classes with the representative formula is the descended invariant.
example (hκ : ∀ g, (κ (σ g)).toAdd = τ (κ g).toAdd) :
    MonoidHom.TwistedConjClasses.lift (fun b ↦ (κ.toCoinvariants τ.zpowersRepresentation b).toAdd)
        (fun g b ↦ by rw [MonoidHom.toCoinvariants_mul_mul_inv_map hκ]) =
      MonoidHom.TwistedConjClasses.toCoinvariants κ hκ :=
  MonoidHom.TwistedConjClasses.eq_toCoinvariants hκ fun b ↦ by simp

/-! ### The identity automorphism -/

-- With the identity automorphism, the twisted conjugacy class of `a` determines `a`: the
-- descended invariant of the class of `a` is `a`.
example (a : Multiplicative A) :
    coinvariantsEquivOfIsTrivial (AddEquiv.refl A).zpowersRepresentation
      (AddEquiv.twistedConjClassesEquivCoinvariants (AddEquiv.refl A)
        (MonoidHom.TwistedConjClasses.mk _ a)) = a.toAdd := by
  simp

/-! ### The sign automorphism of `ℤ` -/

-- The class of `n` is its parity.
example (n : ℤ) :
    TauCeti.intZPowersRepresentationNegCoinvariantsEquiv
      (Coinvariants.mk (AddEquiv.neg ℤ).zpowersRepresentation n) = n := by
  simp

-- The parity `n` comes back to the class of `n`.
example (n : ℤ) :
    TauCeti.intZPowersRepresentationNegCoinvariantsEquiv.symm n =
      Coinvariants.mk (AddEquiv.neg ℤ).zpowersRepresentation n := by
  simp

-- The class of `1` is nonzero.
example : Coinvariants.mk (AddEquiv.neg ℤ).zpowersRepresentation 1 ≠ 0 := fun h ↦ by
  simpa using congrArg TauCeti.intZPowersRepresentationNegCoinvariantsEquiv h

-- The class of `2` is zero.
example : Coinvariants.mk (AddEquiv.neg ℤ).zpowersRepresentation 2 = 0 := by
  rw [← map_zero (Coinvariants.mk _), AddEquiv.zpowersRepresentation_mk_eq_mk_iff]
  exact ⟨-1, by simp⟩

-- Every integer fixed by the sign automorphism is zero.
example (n : ℤ) (h : AddEquiv.neg ℤ n = n) : n = 0 := by
  simp only [AddEquiv.neg_apply] at h
  omega

-- `ofAdd 0` and `ofAdd 1` are not twisted conjugate in `Multiplicative ℤ`.
example : ¬∃ c : Multiplicative ℤ, c * Multiplicative.ofAdd 0 *
    ((AddEquiv.neg ℤ).toMultiplicative c)⁻¹ = Multiplicative.ofAdd 1 := by
  rw [← MonoidHom.toCoinvariants_id_eq_iff]
  intro h
  simpa using congrArg
    (TauCeti.intZPowersRepresentationNegCoinvariantsEquiv ∘ Multiplicative.toAdd) h

-- `ofAdd 2` and `ofAdd 0` are twisted conjugate in `Multiplicative ℤ`.
example : ∃ c : Multiplicative ℤ, c * Multiplicative.ofAdd 2 *
    ((AddEquiv.neg ℤ).toMultiplicative c)⁻¹ = Multiplicative.ofAdd 0 :=
  ⟨Multiplicative.ofAdd (-1), by decide⟩

-- The twisted conjugacy class of `ofAdd n` goes to the parity of `n`.
example (n : ℤ) :
    TauCeti.intZPowersRepresentationNegCoinvariantsEquiv
      (AddEquiv.twistedConjClassesEquivCoinvariants (AddEquiv.neg ℤ)
        (MonoidHom.TwistedConjClasses.mk _ (Multiplicative.ofAdd n))) = n := by
  simp

-- The twisted conjugacy classes of `ofAdd 0` and `ofAdd 1` differ.
example : MonoidHom.TwistedConjClasses.mk ((AddEquiv.neg ℤ).toMultiplicative :
      Multiplicative ℤ →* Multiplicative ℤ) (Multiplicative.ofAdd 0) ≠
    MonoidHom.TwistedConjClasses.mk _ (Multiplicative.ofAdd 1) := fun h ↦ by
  simpa using congrArg (TauCeti.intZPowersRepresentationNegCoinvariantsEquiv ∘
    AddEquiv.twistedConjClassesEquivCoinvariants (AddEquiv.neg ℤ)) h

-- The twisted conjugacy classes of `ofAdd 2` and `ofAdd 0` agree.
example : MonoidHom.TwistedConjClasses.mk ((AddEquiv.neg ℤ).toMultiplicative :
      Multiplicative ℤ →* Multiplicative ℤ) (Multiplicative.ofAdd 2) =
    MonoidHom.TwistedConjClasses.mk _ (Multiplicative.ofAdd 0) := by
  apply (AddEquiv.twistedConjClassesEquivCoinvariants (AddEquiv.neg ℤ)).injective
  apply TauCeti.intZPowersRepresentationNegCoinvariantsEquiv.injective
  simp only [AddEquiv.twistedConjClassesEquivCoinvariants_mk, toAdd_ofAdd,
    TauCeti.intZPowersRepresentationNegCoinvariantsEquiv_mk]
  decide
