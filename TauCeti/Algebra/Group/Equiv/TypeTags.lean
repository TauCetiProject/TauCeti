/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Finset.NoncommProd

/-!
# Type tags of function types and of products

Mathlib's `MulEquiv.funMultiplicative ι M : Multiplicative (ι → M) ≃* (ι → Multiplicative M)`
regroups a multiplicatively written family of additive elements as a family of multiplicative
elements. It sends the additive one-point family `Pi.single i r` to the multiplicative one-point
family `Pi.mulSingle i (ofAdd r)`. Transporting `MonoidHom.pi_ext` along it, a monoid homomorphism
out of `Multiplicative (ι → M)`, into any monoid, is determined by its values on the one-point
families `ofAdd (Pi.single i r)`.

Mathlib's `AddEquiv.prodAdditive A B : Additive (A × B) ≃+ Additive A × Additive B` regroups an
additively written pair as a pair of additively written elements. Read through it, the
inclusions and projections of the product of monoids `A × B` become the inclusions and projections
of the product of additive monoids `Additive A × Additive B`.

## Main results

* `MulEquiv.funMultiplicative_ofAdd_single`: the image of an additive one-point family.
* `MonoidHom.ext_ofAdd_single`: homomorphisms out of `Multiplicative (ι → M)` agreeing on
  one-point families are equal.
* `AddEquiv.prodAdditive_comp_toAdditive_inl`, `AddEquiv.prodAdditive_comp_toAdditive_inr`,
  `AddEquiv.fst_comp_prodAdditive`, `AddEquiv.snd_comp_prodAdditive`: `AddEquiv.prodAdditive`
  identifies the inclusions and projections of `A × B` with those of `Additive A × Additive B`.
-/

public section

section Pi

open Multiplicative (ofAdd toAdd)

variable {ι M : Type*} [DecidableEq ι] [AddMonoid M]

/-- `MulEquiv.funMultiplicative` sends the additive one-point family `Pi.single i r` to the
multiplicative one-point family `Pi.mulSingle i (ofAdd r)`. -/
theorem MulEquiv.funMultiplicative_ofAdd_single (i : ι) (r : M) :
    MulEquiv.funMultiplicative ι M (ofAdd (Pi.single i r)) = Pi.mulSingle i (ofAdd r) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- Monoid homomorphisms out of `Multiplicative (ι → M)` agree when they agree on every one-point
family `ofAdd (Pi.single i r)`. The target need not be commutative. -/
theorem MonoidHom.ext_ofAdd_single [Finite ι] {N : Type*} [Monoid N]
    {f g : Multiplicative (ι → M) →* N}
    (h : ∀ i r, f (ofAdd (Pi.single i r)) = g (ofAdd (Pi.single i r))) : f = g := by
  refine (MonoidHom.cancel_right (f := (MulEquiv.funMultiplicative ι M).symm.toMonoidHom)
    (MulEquiv.funMultiplicative ι M).symm.surjective).mp <|
    MonoidHom.pi_ext fun i r ↦ ?_
  obtain ⟨r, rfl⟩ := ofAdd.surjective r
  simpa [← MulEquiv.funMultiplicative_ofAdd_single] using h i r

end Pi

namespace AddEquiv

variable (A B : Type*) [MulOneClass A] [MulOneClass B]

/-- Read through `AddEquiv.prodAdditive`, the first inclusion `A →* A × B` is the first inclusion
`Additive A →+ Additive A × Additive B`. -/
theorem prodAdditive_comp_toAdditive_inl :
    (prodAdditive A B).toAddMonoidHom.comp (MonoidHom.inl A B).toAdditive =
      AddMonoidHom.inl (Additive A) (Additive B) :=
  rfl

/-- Read through `AddEquiv.prodAdditive`, the second inclusion `B →* A × B` is the second
inclusion `Additive B →+ Additive A × Additive B`. -/
theorem prodAdditive_comp_toAdditive_inr :
    (prodAdditive A B).toAddMonoidHom.comp (MonoidHom.inr A B).toAdditive =
      AddMonoidHom.inr (Additive A) (Additive B) :=
  rfl

/-- Read through `AddEquiv.prodAdditive`, the first projection `A × B →* A` is the first
projection `Additive A × Additive B →+ Additive A`. -/
theorem fst_comp_prodAdditive :
    (AddMonoidHom.fst (Additive A) (Additive B)).comp (prodAdditive A B).toAddMonoidHom =
      (MonoidHom.fst A B).toAdditive :=
  rfl

/-- Read through `AddEquiv.prodAdditive`, the second projection `A × B →* B` is the second
projection `Additive A × Additive B →+ Additive B`. -/
theorem snd_comp_prodAdditive :
    (AddMonoidHom.snd (Additive A) (Additive B)).comp (prodAdditive A B).toAddMonoidHom =
      (MonoidHom.snd A B).toAdditive :=
  rfl

end AddEquiv
