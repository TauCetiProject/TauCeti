/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.EndQuotient

/-!
# The action of an algebra of module endomorphisms on `V ⧸ I • V`

Let `H` be an algebra over a commutative ring `R`, let `V` be an `H`-module, and let
`ρ : A →ₐ[R] Module.End H V` be an action of an `R`-algebra `A` on `V` by `H`-linear endomorphisms.
For a left ideal `I` of `H`, the reduction of endomorphisms `Ideal.endMapQ` gives an action of `A`
on `V ⧸ I • ⊤` by `H`-linear endomorphisms. The action on a stable submodule is
`AlgHom.restrictEnd`.

## Main definitions

* `AlgHom.quotientSMulTop`: the action of `A` on `V ⧸ I • ⊤`.

## Main results

* `AlgHom.quotientSMulTop_apply`: the operators are the reductions of the operators `ρ a`.
* `AlgHom.quotientSMulTop_apply_mk`: the values of the operators on classes.
* `AlgHom.smul_eq_quotientSMulTop_apply`: if an element of `H` acts on `V` as `ρ a`, then it acts on
  the quotient as the reduction of `ρ a`.
* `AlgHom.factor_quotientSMulTop_apply`: the projections between the quotients for two left ideals
  commute with the actions of `A`.
-/

public section

namespace AlgHom

variable {R H A V : Type*} [CommRing R] [Ring H] [Algebra R H] [Semiring A] [Algebra R A]
  [AddCommGroup V] [Module R V] [Module H V] [IsScalarTower R H V]
  (ρ : A →ₐ[R] Module.End H V) (I : Ideal H)

/-- The action of `A` on `V ⧸ I • ⊤` by `H`-linear endomorphisms, for a left ideal `I` of `H`: the
reduction modulo `I` of an action on `V`. -/
def quotientSMulTop : A →ₐ[R] Module.End H (V ⧸ I • (⊤ : Submodule H V)) where
  __ := (I.endMapQ V).comp (ρ : A →+* Module.End H V)
  commutes' r := by ext; simp

/-- The operators on the quotient are the reductions of the operators on `V`. -/
@[simp]
theorem quotientSMulTop_apply (a : A) : ρ.quotientSMulTop I a = I.endMapQ V (ρ a) :=
  (rfl)

/-- The operator of `a` on the quotient sends the class of `v` to the class of `ρ a v`. -/
theorem quotientSMulTop_apply_mk (a : A) (v : V) :
    ρ.quotientSMulTop I a (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ a v) := by
  rw [quotientSMulTop_apply, Ideal.endMapQ_mk]

variable {ρ}

/-- If the element `z` of `H` acts on `V` as the operator `ρ a`, then this also holds on the
quotient. -/
theorem smul_eq_quotientSMulTop_apply {a : A} {z : H} (hz : ∀ v : V, z • v = ρ a v)
    (x : V ⧸ I • (⊤ : Submodule H V)) : z • x = ρ.quotientSMulTop I a x := by
  induction x using Submodule.Quotient.induction_on with | _ v
  rw [quotientSMulTop_apply_mk, ← hz, Submodule.Quotient.mk_smul]

/-- Commuting operators induce commuting operators on the quotient. -/
theorem commute_quotientSMulTop {a b : A} (h : Commute (ρ a) (ρ b)) :
    Commute (ρ.quotientSMulTop I a) (ρ.quotientSMulTop I b) := by
  simpa only [quotientSMulTop_apply] using h.map (I.endMapQ V)

variable {I}

/-- The projections between the quotients for two left ideals commute with the actions of `A`. -/
theorem factor_quotientSMulTop_apply {I' : Ideal H} (h : I ≤ I') (a : A)
    (x : V ⧸ I • (⊤ : Submodule H V)) :
    Submodule.factor (Submodule.smul_mono_left h) (ρ.quotientSMulTop I a x) =
      ρ.quotientSMulTop I' a (Submodule.factor (Submodule.smul_mono_left h) x) := by
  induction x using Submodule.Quotient.induction_on with | _ v
  simp [Submodule.factor]

end AlgHom
