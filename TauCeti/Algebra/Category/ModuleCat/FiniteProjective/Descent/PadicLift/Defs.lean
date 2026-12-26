/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Adic lifts of presheaves of rings

`IsPadicLift` specifies completeness, reduction and the uniform torsion alternative
used for both full and truncated Witt vectors.

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, directory `drafts/W2` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.
-/

public section

open CategoryTheory Opposite

universe u v w

namespace TauCeti.finiteProjectiveOver

variable {C : Type w} [Category.{v} C]

/-- A morphism `ρ : R ⟶ R'` of presheaves of commutative rings is a *`p`-adic lift* if every `R(Y)`
is `p`-adically complete with reduction `R'(Y) = R(Y) / p`, and if for each `k` either `p ^ k = 0`
in all `R(Y)`, or every element of `R(Y)` killed by `p ^ k` is a multiple of `p`. -/
structure IsPadicLift {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} (ρ : R ⟶ R') (p : ℕ) : Prop where
  surjective (Y : C) : Function.Surjective (ρ.app (op Y)).hom
  dvd (Y : C) (a : R.obj (op Y)) : (ρ.app (op Y)).hom a = 0 → (p : R.obj (op Y)) ∣ a
  natCast_eq_zero (Y : C) : (p : R'.obj (op Y)) = 0
  isAdicComplete (Y : C) : IsAdicComplete (Ideal.span {(p : R.obj (op Y))}) (R.obj (op Y))
  pow_eq_zero_or_dvd (k : ℕ) : (∀ Y : C, (p : R.obj (op Y)) ^ k = 0) ∨
    ∀ (Y : C) (a : R.obj (op Y)), (p : R.obj (op Y)) ^ k * a = 0 → (p : R.obj (op Y)) ∣ a

end TauCeti.finiteProjectiveOver
