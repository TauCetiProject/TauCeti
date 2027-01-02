/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Derivations on quotient algebras

A derivation of an associative algebra descends to a quotient by a two-sided ideal exactly when
it preserves that ideal. This file constructs that descent, out of the Lie subalgebra
`TauCeti.stableDerivations` of derivations preserving the ideal, as a homomorphism of Lie algebras

`Der(A, I) → Der(A ⧸ I)`.

For a left ideal `J` the quotient `A ⧸ J` is only an `A`-module. The derivations preserving `J`
still act on it, by endomorphisms `D` with `D (x • v) = D x • v + x • D v`, and the descent to the
quotient algebra is the two-sided case of this action.

The Lie-algebra packaging records that sums, scalar multiples, and commutators of derivations
preserving `I` still preserve `I`. It lets a Lie algebra acting on `A` by derivations descend its
action to `A ⧸ I` as soon as stability of `I` has been proved. In particular, derivations of a
universal enveloping algebra can act on the finite quotients used to extend Lie representations.

## Main definitions

* `TauCeti.derivationQuotientEndHom`: the action of the derivations preserving a left ideal `J` on
  the module `A ⧸ J`, determined by the Leibniz rule and by killing the class of `1`
  (`TauCeti.eq_derivationQuotientEndHom`).
* `TauCeti.derivationQuotientHom`: descent of stable derivations to the quotient algebra.
* `TauCeti.stableInnerDerivation`: the inner derivations, as a homomorphism of Lie algebras into
  the derivations preserving a two-sided ideal.

## Implementation notes

The stabilizer `TauCeti.stableDerivations` of a submodule only uses the module structure of `A`,
so it belongs to the core derivation API alongside `derivationLieAlgebra`; this file specialises
it to `J.restrictScalars R` for a left ideal `J`. The action on `A ⧸ J` is Mathlib's action of a Lie
algebra on the quotient of a Lie module by a stable Lie submodule,
`LieSubmodule.Quotient.actionAsEndoMap`. For a two-sided ideal `I`, descent to the quotient algebra
is this action with its codomain cut down to the derivations of `A ⧸ I`, in the same way that
`innerDerivation` cuts down `LieAlgebra.ad`.
-/

public section

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

section LeftIdeal

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A] (J : Ideal A)

/-- **Stable derivations act on the quotient by a left ideal.** A derivation `D` of `A` that
preserves the left ideal `J` acts on the `A`-module `A ⧸ J` by sending the class of `x` to the class
of `D x`; this is a homomorphism of Lie algebras. -/
-- Mathlib's action of `Der(A, J)` on the quotient of the Lie module `A` by the stable Lie
-- submodule `J`, transported from the quotient by `J` as an `R`-submodule.
def derivationQuotientEndHom :
    stableDerivations R (J.restrictScalars R) →ₗ⁅R⁆ Module.End R (A ⧸ J) :=
  (Submodule.Quotient.restrictScalarsEquiv R J).lieConj.toLieHom.comp
    (LieSubmodule.Quotient.actionAsEndoMap (stableDerivations.lieSubmodule R (J.restrictScalars R)))

/-- A stable derivation acts on a class by applying the derivation to a representative. -/
@[simp]
theorem derivationQuotientEndHom_apply_mk (D : stableDerivations R (J.restrictScalars R)) (x : A) :
    derivationQuotientEndHom R J D (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((D : Module.End R A) x) :=
  -- Mathlib has no evaluation lemma for `LieSubmodule.Quotient.actionAsEndoMap`, which is
  -- `Submodule.mapQ` along the action of `D` by definition.
  (rfl)

/-- **Stable derivations kill the class of `1`.** -/
theorem derivationQuotientEndHom_apply_mk_one (D : stableDerivations R (J.restrictScalars R)) :
    derivationQuotientEndHom R J D (Submodule.Quotient.mk 1) = 0 := by
  rw [derivationQuotientEndHom_apply_mk, derivationLieAlgebra.apply_one_eq_zero,
    Submodule.Quotient.mk_zero]

/-- **The Leibniz rule for the action of `A`** on `A ⧸ J`: `D (x • v) = D x • v + x • D v`. -/
theorem derivationQuotientEndHom_apply_smul (D : stableDerivations R (J.restrictScalars R)) (x : A)
    (v : A ⧸ J) :
    derivationQuotientEndHom R J D (x • v) =
      (D : Module.End R A) x • v + x • derivationQuotientEndHom R J D v := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J v
  simp only [← Submodule.Quotient.mk_smul, smul_eq_mul, derivationQuotientEndHom_apply_mk,
    derivationLieAlgebra.leibniz, Submodule.Quotient.mk_add]

variable {R J} in
/-- **Uniqueness of the action of a stable derivation.** A map of `A ⧸ J` which kills the class of
`1` and satisfies the Leibniz rule along `D` is the action of `D`. -/
theorem eq_derivationQuotientEndHom {D : stableDerivations R (J.restrictScalars R)}
    {f : A ⧸ J → A ⧸ J} (hf : ∀ (x : A) v, f (x • v) = (D : Module.End R A) x • v + x • f v)
    (hf₀ : f (Submodule.Quotient.mk 1) = 0) : f = derivationQuotientEndHom R J D := by
  funext v
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J v
  have h := hf x (Submodule.Quotient.mk 1)
  rwa [hf₀, smul_zero, add_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← derivationQuotientEndHom_apply_mk] at h

end LeftIdeal

section Quotient

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A] (I : Ideal A)
  [I.IsTwoSided]

/-- Every inner derivation preserves a two-sided ideal. -/
theorem innerDerivation_mem_stableDerivations (z : A) :
    innerDerivation R z ∈ stableDerivations R (I.restrictScalars R) := by
  rw [mem_stableDerivations]
  intro x hx
  simp only [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
  exact I.sub_mem (I.mul_mem_left z hx) (I.mul_mem_right z hx)

/-- **The inner derivations preserve a two-sided ideal**: `innerDerivation` with its codomain cut
down to the derivations preserving `I`, as a homomorphism of Lie algebras. -/
def stableInnerDerivation : A →ₗ⁅R⁆ stableDerivations R (I.restrictScalars R) :=
  { (innerDerivation R).toLinearMap.codRestrict
      (stableDerivations R (I.restrictScalars R)).toSubmodule
      (innerDerivation_mem_stableDerivations R I) with
    map_lie' := fun {z w} => Subtype.ext ((innerDerivation R).map_lie z w) }

/-- The stable inner derivation has the same underlying derivation as the ordinary inner
derivation. -/
@[simp]
theorem coe_stableInnerDerivation (z : A) :
    (stableInnerDerivation R I z : derivationLieAlgebra R A) = innerDerivation R z :=
  (rfl)

/-- The action of a stable derivation on the quotient is a derivation. -/
-- The Leibniz rule on `A ⧸ I` is checked on representatives.
private theorem derivationQuotientEndHom_mem_derivationLieAlgebra
    (D : stableDerivations R (I.restrictScalars R)) :
    derivationQuotientEndHom R I D ∈ derivationLieAlgebra R (A ⧸ I) := by
  refine mem_derivationLieAlgebra.mpr fun q₁ q₂ => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q₂
  have hmk (z : A) : derivationQuotientEndHom R I D (Ideal.Quotient.mk I z) =
      Ideal.Quotient.mk I ((D : Module.End R A) z) := derivationQuotientEndHom_apply_mk R I D z
  rw [← map_mul, hmk, hmk, hmk, derivationLieAlgebra.leibniz, map_add, map_mul, map_mul]

/-- **Stable derivations descend to the quotient.** The assignment sending a derivation of `A`
that preserves the two-sided ideal `I` to its induced derivation of `A ⧸ I`, as a homomorphism of
Lie algebras. -/
-- The action of `Der(A, I)` on the module `A ⧸ I`, with its codomain cut down to the derivations.
def derivationQuotientHom :
    stableDerivations R (I.restrictScalars R) →ₗ⁅R⁆ derivationLieAlgebra R (A ⧸ I) :=
  { (derivationQuotientEndHom R I).toLinearMap.codRestrict
      (derivationLieAlgebra R (A ⧸ I)).toSubmodule
      (derivationQuotientEndHom_mem_derivationLieAlgebra R I) with
    map_lie' := fun {D E} => Subtype.ext ((derivationQuotientEndHom R I).map_lie D E) }

/-- The endomorphism underlying the descended derivation is the action of the stable derivation on
the module `A ⧸ I`. -/
theorem coe_derivationQuotientHom (D : stableDerivations R (I.restrictScalars R)) :
    (derivationQuotientHom R I D : Module.End R (A ⧸ I)) = derivationQuotientEndHom R I D :=
  (rfl)

/-- Descent commutes with the quotient map: applying a stable derivation before or after passing
to `A ⧸ I` gives the same result. -/
theorem derivationQuotientHom_comp_mkQ (D : stableDerivations R (I.restrictScalars R)) :
    (derivationQuotientHom R I D : Module.End R (A ⧸ I)).comp
        (I.restrictScalars R).mkQ =
      (I.restrictScalars R).mkQ.comp (D : Module.End R A) :=
  LinearMap.ext fun x => derivationQuotientEndHom_apply_mk R I D x

/-- The descended derivation evaluates on a quotient class by applying the original derivation to
a representative. -/
@[simp]
theorem derivationQuotientHom_apply_mk (D : stableDerivations R (I.restrictScalars R)) (x : A) :
    (derivationQuotientHom R I D : Module.End R (A ⧸ I)) (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk I ((D : Module.End R A) x) :=
  LinearMap.congr_fun (derivationQuotientHom_comp_mkQ R I D) x

/-- Descending the inner derivation by `z` gives the inner derivation by the image of `z` in the
quotient. -/
@[simp]
theorem derivationQuotientHom_stableInnerDerivation (z : A) :
    derivationQuotientHom R I (stableInnerDerivation R I z) =
      innerDerivation R (Ideal.Quotient.mk I z) := by
  apply derivationLieAlgebra.ext
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [derivationQuotientHom_apply_mk]
  simp only [coe_stableInnerDerivation, coe_innerDerivation, LieAlgebra.ad_apply,
    Ring.lie_def]
  rw [map_sub, map_mul, map_mul]

end Quotient

end TauCeti
