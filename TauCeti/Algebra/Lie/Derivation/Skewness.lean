/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Derivation skewness for degree-two algebras with the separation property

A **degree-two algebra** over `R` is an `R`-algebra `A` with a trace `T : A →ₗ[R] R` and a
conjugation `σ : A → A` satisfying:

* `x * x = T x • x − N x • 1` (the degree-two equation),
* `σ x = T x • 1 − x` (conjugation is reflection in the trace),
* `x * σ y + y * σ x = T (x * σ y) • 1` (the norm polar identity).

If additionally the algebra has the **separation property** — a linear functional `f` with
`f y • y ∈ R • 1` for all `y` must be zero — and the **faithfulness** `r • 1 = 0 → r = 0`,
then every derivation `D` of `A` has imaginary values (`T (D x) = 0`), commutes with
conjugation, and is skew-adjoint for the trace form: `T (D x * σ y) = −T (x * σ (D y))`.

This file proves the full chain generically, in terms of a `DegreeTwoAlgebraData` structure.
Both `TauCeti.Algebra.CayleyDickson.Derivation` and `TauCeti.Algebra.Octonion.Derivation`
instantiate this structure to obtain their skewness theorems.

## Main results

* `DegreeTwoAlgebraData.derivation_apply_conj_eq_neg`: `D (σ x) = −D x`.
* `DegreeTwoAlgebraData.trace_derivation_apply_eq_zero`: `T (D x) = 0`.
* `DegreeTwoAlgebraData.derivation_apply_conj`: `D (σ x) = σ (D x)`.
* `DegreeTwoAlgebraData.trace_mul_conj_derivation_apply_self_eq_zero`:
  `T (x * σ (D x)) = 0`.
* `DegreeTwoAlgebraData.trace_derivation_apply_mul_conj_eq_neg`:
  `T (D x * σ y) = −T (x * σ (D y))`.

## References

* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Ch. III, §8, pp. 79–80
  (Lemma 3.4: derivations of a composition algebra are skew for the norm form).
  The generic `DegreeTwoAlgebraData` here assumes the degree-two equation, the polar
  identity, separation and faithfulness explicitly — multiplicativity and nondegeneracy
  of the norm are unnecessary. The separation and faithfulness axioms are
  model-specific: each concrete algebra supplies its own proof.
* The generic proof chain was extracted from the split-octonion derivation skewness
  argument originally in `TauCeti.Algebra.Octonion.Derivation`.
-/

public section

namespace TauCeti

/-- The algebraic data needed to prove derivation skewness: a degree-two algebra over `R` with
a trace, conjugation, and norm satisfying the degree-two equation and the norm polar identity,
together with the separation property and faithfulness.

The typeclasses are `[CommRing R]`, `[NonAssocRing A]`, `[Module R A]`, `[SMulCommClass R A A]`,
and `[IsScalarTower R A A]`. -/
structure DegreeTwoAlgebraData (R : Type*) (A : Type*)
    [CommRing R] [NonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] where
  /-- The trace linear map `T : A →ₗ[R] R`. -/
  trace : A →ₗ[R] R
  /-- The conjugation map `σ : A → A` (the involution `x ↦ T x • 1 − x`). -/
  conj : A → A
  /-- The norm map `N : A → R`. -/
  normSq : A → R
  /-- The degree-two equation: `x² = T(x) · x − N(x) · 1`. -/
  mul_self : ∀ x : A, x * x = trace x • x - normSq x • (1 : A)
  /-- Conjugation is reflection in the trace: `σ(x) = T(x) · 1 − x`. -/
  conj_eq : ∀ x : A, conj x = trace x • (1 : A) - x
  /-- The norm polar identity: `x · σ(y) + y · σ(x) = T(x · σ(y)) · 1`. -/
  polar : ∀ x y : A, x * conj y + y * conj x = trace (x * conj y) • (1 : A)
  /-- The separation property: a linear functional `f` satisfying
  `f(y) · y = c(y) · 1` for all `y` must be zero. -/
  sep : ∀ (f : A →ₗ[R] R) (c : A → R), (∀ y, f y • y = c y • (1 : A)) → f = 0
  /-- Faithfulness: `r · 1 = 0` implies `r = 0`. -/
  faithful : ∀ r : R, r • (1 : A) = 0 → r = 0

variable {R : Type*} {A : Type*}
  [CommRing R] [NonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
variable (data : DegreeTwoAlgebraData R A)

attribute [local instance 100] LieRing.ofAssociativeRing

variable (D : derivationLieAlgebra R A)

/-! ### The derivation skewness chain -/

/-- A derivation negates conjugated inputs: `D (σ x) = −D x`.
Conjugation is `σ x = T x • 1 − x`, and `D` is `R`-linear and kills `1`. -/
theorem DegreeTwoAlgebraData.derivation_apply_conj_eq_neg (x : A) :
    (D : Module.End R A) (data.conj x) = -(D : Module.End R A) x := by
  rw [data.conj_eq, map_sub, _root_.map_smul,
    derivationLieAlgebra.apply_one_eq_zero, smul_zero, zero_sub]

/-- The key identity: `T(D x) · x = T(x · σ(D x)) · 1`.
Obtained by applying `D` to the degree-two equation and combining with the norm polar identity. -/
private theorem DegreeTwoAlgebraData.key_identity (x : A) :
    data.trace ((D : Module.End R A) x) • x =
      data.trace (x * data.conj ((D : Module.End R A) x)) • (1 : A) := by
  set d := (D : Module.End R A) x with hd
  have h₁ : d * x + x * d = data.trace x • d := by
    have h := derivationLieAlgebra.leibniz D x x
    simp only [data.mul_self, map_sub, _root_.map_smul,
      derivationLieAlgebra.apply_one_eq_zero, smul_zero, sub_zero, ← hd] at h
    exact h.symm
  have h₂ := data.polar x d
  conv at h₂ => lhs; rw [data.conj_eq d, data.conj_eq x]
  simp only [mul_sub, mul_smul_comm, mul_one] at h₂
  linear_combination (norm := module) h₂ + h₁

/-- `T(D x) = 0`: a derivation has trace-zero values.
The key identity says `f(y) · y = c(y) · 1` for `f = T ∘ D`, and the separation
property forces `f = 0`. -/
@[simp]
theorem DegreeTwoAlgebraData.trace_derivation_apply_eq_zero (x : A) :
    data.trace ((D : Module.End R A) x) = 0 := by
  have h := data.sep (data.trace ∘ₗ (D : Module.End R A))
    (fun y => data.trace (y * data.conj ((D : Module.End R A) y)))
    (data.key_identity D)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun h x

/-- `D (σ x) = σ (D x)`: a derivation commutes with conjugation.
Since `T(D x) = 0`, we have `σ(D x) = 0 · 1 − D x = −D x`, which matches
`derivation_apply_conj_eq_neg`. -/
@[simp]
theorem DegreeTwoAlgebraData.derivation_apply_conj (x : A) :
    (D : Module.End R A) (data.conj x) = data.conj ((D : Module.End R A) x) := by
  rw [data.derivation_apply_conj_eq_neg, data.conj_eq,
    data.trace_derivation_apply_eq_zero, zero_smul, zero_sub]

/-- `T(x · σ(D x)) = 0`: the quadratic skewness.
With `T(D x) = 0` the left side of the key identity vanishes; `T(x · σ(Dx)) · 1 = 0`
and faithfulness gives the scalar. -/
@[simp]
theorem DegreeTwoAlgebraData.trace_mul_conj_derivation_apply_self_eq_zero (x : A) :
    data.trace (x * data.conj ((D : Module.End R A) x)) = 0 := by
  have h := data.key_identity D x
  rw [data.trace_derivation_apply_eq_zero, zero_smul] at h
  exact data.faithful _ h.symm

/-- `T(Dx · σ y) = −T(x · σ(Dy))`: the polarized (bilinear) skewness.
Expand `T ∘ D = 0` applied to `x · σ y` via Leibniz and `derivation_apply_conj`. -/
theorem DegreeTwoAlgebraData.trace_derivation_apply_mul_conj_eq_neg (x y : A) :
    data.trace ((D : Module.End R A) x * data.conj y) =
      -data.trace (x * data.conj ((D : Module.End R A) y)) := by
  have h := data.trace_derivation_apply_eq_zero D (x * data.conj y)
  rw [derivationLieAlgebra.leibniz D x (data.conj y),
    data.derivation_apply_conj D y, map_add] at h
  exact eq_neg_of_add_eq_zero_left h

end TauCeti

end
