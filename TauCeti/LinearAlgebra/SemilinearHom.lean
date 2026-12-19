/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Semilinear conjugation on linear maps

Conjugation by two semilinear equivalences with the same scalar automorphism is semilinear
on the space of linear maps. Common scalar multipliers cancel in the composition law.
Taking the codomain to be the coefficient ring gives the corresponding action on the dual
when the operators satisfy genuine action laws.

## Main definitions

* `TauCeti.homConjugation`: semilinear conjugation of linear maps.
* `TauCeti.homConjugationAction`: the monoid action for common scalar multipliers.

## Main results

* `TauCeti.homConjugation_apply`, `TauCeti.homConjugation_apply_equiv`: evaluation formulas.
* `TauCeti.homConjugation_comp`, `TauCeti.homConjugation_id`: compatibility with composition.
* `TauCeti.homConjugation_eq_self_iff`: characterization of fixed maps.
* `TauCeti.homConjugationAction_smul`: evaluation of the action.

## References

* Deligne–Milne, §3.13, p. 35 (semilinear descent).
-/

@[expose] public section

namespace TauCeti

scoped[TauCeti] attribute [instance]
  RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

open scoped TauCeti

variable {R M N P : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] {σ : R ≃+* R}

/-- Conjugation on linear maps by equivalences with the same scalar automorphism. -/
def homConjugation (u : M ≃ₛₗ[(σ : R →+* R)] M) (v : N ≃ₛₗ[(σ : R →+* R)] N) :
    (M →ₗ[R] N) →ₛₗ[(σ : R →+* R)] (M →ₗ[R] N) where
  toFun f :=
    { toFun := fun x => v (f (u.symm x))
      map_add' := by intros; simp
      map_smul' := by intros; simp [map_smulₛₗ] }
  map_add' f g := by ext x; exact map_add v _ _
  map_smul' a f := by ext x; exact v.map_smulₛₗ a _

/-- Evaluation of conjugation on a linear map. -/
@[simp] theorem homConjugation_apply (u : M ≃ₛₗ[(σ : R →+* R)] M)
    (v : N ≃ₛₗ[(σ : R →+* R)] N) (f : M →ₗ[R] N) (x : M) :
    homConjugation u v f x = v (f (u.symm x)) := (rfl)

-- The general evaluation lemma already simplifies this left-hand side.
/-- Evaluation at the image of the source equivalence. -/
theorem homConjugation_apply_equiv (u : M ≃ₛₗ[(σ : R →+* R)] M)
    (v : N ≃ₛₗ[(σ : R →+* R)] N) (f : M →ₗ[R] N) (x : M) :
    homConjugation u v f (u x) = v (f x) := by simp

/-- Conjugation respects composition of linear maps. -/
theorem homConjugation_comp (u : M ≃ₛₗ[(σ : R →+* R)] M)
    (v : N ≃ₛₗ[(σ : R →+* R)] N) (w : P ≃ₛₗ[(σ : R →+* R)] P)
    (f : N →ₗ[R] P) (g : M →ₗ[R] N) :
    homConjugation u w (f.comp g) = (homConjugation v w f).comp (homConjugation u v g) := by
  ext x
  simp

/-- Conjugation preserves the identity map. -/
@[simp] theorem homConjugation_id (u : M ≃ₛₗ[(σ : R →+* R)] M) :
    homConjugation u u LinearMap.id = LinearMap.id := by ext x; simp

/-- Fixed linear maps are exactly the maps intertwining the two equivalences. -/
theorem homConjugation_eq_self_iff (u : M ≃ₛₗ[(σ : R →+* R)] M)
    (v : N ≃ₛₗ[(σ : R →+* R)] N) (f : M →ₗ[R] N) :
    homConjugation u v f = f ↔ ∀ x, v (f x) = f (u x) := by
  constructor
  · intro h x
    simpa using LinearMap.congr_fun h (u x)
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := u.surjective x
    simpa using h y

variable {G : Type*} [Monoid G] (s : G → R ≃+* R)
  (u : ∀ g, M ≃ₛₗ[(s g : R →+* R)] M) (v : ∀ g, N ≃ₛₗ[(s g : R →+* R)] N)
  (c : G → G → R)
  (hu₁ : ∀ x, u 1 x = x) (hv₁ : ∀ x, v 1 x = x)
  (hu : ∀ g h x, u g (u h x) = c g h • u (g * h) x)
  (hv : ∀ g h x, v g (v h x) = c g h • v (g * h) x)

/-- Operators with scalar multipliers in common induce a genuine monoid action on linear maps. -/
@[instance_reducible] def homConjugationAction : MulAction G (M →ₗ[R] N) where
  smul g f := homConjugation (u g) (v g) f
  one_smul f := by
    ext x
    change homConjugation (u 1) (v 1) f x = f x
    simpa only [hu₁, hv₁] using homConjugation_apply_equiv (u 1) (v 1) f x
  mul_smul g h f := by
    ext x
    obtain ⟨y, rfl⟩ := (u g).surjective x
    obtain ⟨z, rfl⟩ := (u h).surjective y
    change homConjugation (u (g * h)) (v (g * h)) f (u g (u h z)) =
      homConjugation (u g) (v g) (homConjugation (u h) (v h) f) (u g (u h z))
    conv_lhs => rw [hu, map_smul, homConjugation_apply_equiv]
    rw [homConjugation_apply_equiv, homConjugation_apply_equiv, hv]

/-- The action of an element is semilinear conjugation by its two operators. -/
@[simp] theorem homConjugationAction_smul (g : G) (f : M →ₗ[R] N) :
    (homConjugationAction s u v c hu₁ hv₁ hu hv).smul g f =
      homConjugation (u g) (v g) f := (rfl)

end TauCeti
