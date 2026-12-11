/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.CayleyDickson.Imaginary
import Mathlib.Tactic.LinearCombination

/-!
# Derivations of the Cayley–Dickson double of the quaternions are skew for the norm

Over any commutative ring `R`, a derivation `D` of `CayleyDickson ℍ[R]` has imaginary values
(`trace (D x) = 0`), commutes with conjugation, and is skew-adjoint for the norm bilinear form:
`trace (D x * star y) = -trace (x * star (D y))`.

The argument and proofs are adapted from `TauCeti.Algebra.Octonion.Derivation`, which proves the
same chain for the split octonions (see `TauCeti.Octonion.trace_derivation_apply_eq_zero` and
`TauCeti.Octonion.eq_zero_of_forall_smul_self_eq_smul_one`).  Only the final coordinate
extraction changes: the compact double uses the second Cayley–Dickson component of `⟨0, 1⟩`,
where the split model uses the diagonal idempotent `⟨1, 0, 0, 0⟩`.

### Strategy

Every element of `CayleyDickson ℍ[R]` satisfies the rank-two equation
`x * x = trace x • x - normSq x • 1`.  Applying the Leibniz rule to `x * x` and combining
with the norm polarization `mul_star_add_mul_star` produces the **key identity**

  `trace (D x) • x = trace (x * star (D x)) • 1`.      (*)

This says that the linear functional `f = trace ∘ D` satisfies `f y • y ∈ R • 1` for every `y`.
Such a functional must be zero: evaluating at `⟨0, 1⟩` — the "imaginary unit of the doubling",
whose second Cayley–Dickson component is `1` while that of `1` is `0` — forces `f ⟨0, 1⟩ = 0`,
and polarizing forces `f = 0`.  (In the split model, the same role is played by the diagonal
idempotent `⟨1, 0, 0, 0⟩`; the compact double has no nontrivial idempotent over `ℝ`.)

With `trace (D x) = 0`, the left side of (*) vanishes and the right side collapses to the
**quadratic skewness** `trace (x * star (D x)) = 0`.  Since `trace (x * star y)` is the polar
form of the norm (`normSq_add_eq_add_trace_mul_star`), this says `D` preserves the norm
infinitesimally.  Polarizing once more gives the **bilinear skewness**
`trace (D x * star y) = -trace (x * star (D y))`, i.e. `D ∈ 𝔰𝔬(N)`.

## Main results

* `TauCeti.CayleyDickson.trace_derivation_apply_eq_zero`: `trace (D x) = 0`.
* `TauCeti.CayleyDickson.derivation_apply_mem_imaginary`: `D x ∈ imaginary R`.
* `TauCeti.CayleyDickson.derivation_apply_star`: `D (star x) = star (D x)`.
* `TauCeti.CayleyDickson.trace_mul_star_derivation_apply_self_eq_zero`:
  `trace (x * star (D x)) = 0`.
* `TauCeti.CayleyDickson.trace_derivation_apply_mul_star_eq_neg`:
  `trace (D x * star y) = −trace (x * star (D y))`.

## Relation to the imaginary form

The norm polar form `trace (x * star y)` equals `N(x + y) − N(x) − N(y)` by
`trace_mul_star_eq_normSq_polar` from `TauCeti.Algebra.CayleyDickson.Quaternion`.  On imaginary
octonions, `star v = −v`, so `trace (v * star w) = 2 · imaginaryForm v w` where `imaginaryForm`
is the bilinear form `g(x, y) = −Re(x * y)` defined in
`TauCeti.Algebra.CayleyDickson.Imaginary`.

The polarized skewness `trace (D x * star y) = −trace (x * star (D y))` therefore says that
derivations are skew-adjoint for `imaginaryForm` when restricted to `Im A`.  This embeds
`Der(A) ⊂ 𝔰𝔬(imaginaryForm)`, and the resulting Lie algebra is the compact real form of `G₂`.

## References

* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Ch. III, §8, pp. 79–80
  (derivations of a composition algebra are skew for its norm form).
* T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  §1.8 (norm form and trace), §2 (derivation algebra of a composition algebra).
* `TauCeti.Algebra.Octonion.Derivation` for the split-octonion counterpart.
-/

public section

namespace TauCeti

namespace CayleyDickson

open scoped Quaternion

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-! ### The key identity

Applying `D` to the rank-two equation `x * x = trace x • x - normSq x • 1` gives

  `D x * x + x * D x = trace x • D x`

because `D` is `R`-linear and kills `1`.  Combining with the norm polarization
`x * star y + y * star x = trace (x * star y) • 1` at `y = D x`, with both conjugates expanded
as `star z = trace z • 1 - z`, produces

  `trace (D x) • x = trace (x * star (D x)) • 1`.

This identity drives everything: once the linear functional `trace ∘ D` is shown to vanish, the
right side gives the quadratic skewness, and polarizing gives the bilinear skewness.
-/

variable (D : derivationLieAlgebra R (CayleyDickson ℍ[R]))

/-- **A derivation negates conjugated inputs**: `D (star x) = −D x`.

Conjugation is the reflection `star x = trace x • 1 − x`, and `D` is `R`-linear and kills `1`,
so `D (star x) = trace x • D 1 − D x = −D x`.  Once trace-zero values are proved, this upgrades
to `derivation_apply_star`: `D (star x) = star (D x)`. -/
theorem derivation_apply_star_eq_neg (x : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) (star x) =
      -(D : Module.End R (CayleyDickson ℍ[R])) x := by
  simp [star_eq_trace_smul_one_sub, derivationLieAlgebra.apply_one_eq_zero]

/-- **The key identity**: `trace (D x) • x = trace (x * star (D x)) • 1`.

Obtained by applying `D` to the rank-two equation (giving `D x * x + x * D x = trace x • D x`)
and combining with the norm polarization `mul_star_add_mul_star` at `y = D x` (with conjugates
expanded via `star_eq_trace_smul_one_sub`).  The two occurrences of `trace x • D x` cancel. -/
private theorem trace_derivation_apply_smul_eq_smul_one (x : CayleyDickson ℍ[R]) :
    trace ((D : Module.End R (CayleyDickson ℍ[R])) x) • x =
      trace (x * star ((D : Module.End R (CayleyDickson ℍ[R])) x)) •
        (1 : CayleyDickson ℍ[R]) := by
  set d := (D : Module.End R (CayleyDickson ℍ[R])) x with hd
  -- From D(x²) = D(trace x • x − normSq x • 1) = trace x • Dx.
  have h₁ : d * x + x * d = trace x • d := by
    have h := derivationLieAlgebra.leibniz D x x
    simp only [mul_self, map_sub, _root_.map_smul,
      derivationLieAlgebra.apply_one_eq_zero, smul_zero, sub_zero, ← hd] at h
    exact h.symm
  -- From mul_star_add_mul_star at (x, d), expanding star via trace.
  have h₂ := mul_star_add_mul_star x d
  conv at h₂ => lhs; rw [star_eq_trace_smul_one_sub d, star_eq_trace_smul_one_sub x]
  simp only [mul_sub, mul_smul_comm, mul_one] at h₂
  -- The trace x • d terms cancel between h₁ and h₂.
  linear_combination (norm := module) h₂ + h₁

/-! ### Derivations are imaginary-valued and skew -/

/-- **Trace-zero values**: `trace (D x) = 0`.

The key identity says `f y • y = c y • 1` for `f = trace ∘ D`.  By
`eq_zero_of_forall_smul_self_eq_smul_one`, such a functional vanishes: evaluating at the
element `⟨0, 1⟩` forces `f = 0`. -/
theorem trace_derivation_apply_eq_zero (x : CayleyDickson ℍ[R]) :
    trace ((D : Module.End R (CayleyDickson ℍ[R])) x) = 0 := by
  have h := eq_zero_of_forall_smul_self_eq_smul_one
    (f := trace ∘ₗ (D : Module.End R (CayleyDickson ℍ[R])))
    (c := fun y => trace (y * star ((D : Module.End R (CayleyDickson ℍ[R])) y)))
    (trace_derivation_apply_smul_eq_smul_one D)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun h x

/-- **Imaginary values**: `D x ∈ imaginary R`, i.e. the image of `D` lies in the kernel
of the trace. -/
theorem derivation_apply_mem_imaginary (x : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) x ∈ imaginary R :=
  mem_imaginary.mpr (trace_derivation_apply_eq_zero D x)

/-- **Commutation with conjugation**: `D (star x) = star (D x)`.

Since `D x` is imaginary, `star (D x) = −D x`, matching `derivation_apply_star_eq_neg`. -/
@[simp]
theorem derivation_apply_star (x : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) (star x) =
      star ((D : Module.End R (CayleyDickson ℍ[R])) x) := by
  rw [derivation_apply_star_eq_neg,
    mem_imaginary_iff_star_eq_neg.mp (derivation_apply_mem_imaginary D x)]

/-- **Quadratic skewness**: `trace (x * star (D x)) = 0`.

With `trace (D x) = 0`, the left side of the key identity (*) vanishes; the right side then
says `trace (x * star (D x)) • 1 = 0`, and faithfulness of the `R`-module gives the scalar.

Since `trace (x * star y)` is the polar form of the norm (`normSq_add_eq_add_trace_mul_star`),
this is the infinitesimal norm-preservation `d/dt|₀ N(x + t • D x) = 0`. -/
theorem trace_mul_star_derivation_apply_self_eq_zero (x : CayleyDickson ℍ[R]) :
    trace (x * star ((D : Module.End R (CayleyDickson ℍ[R])) x)) = 0 := by
  have h := trace_derivation_apply_smul_eq_smul_one D x
  rw [trace_derivation_apply_eq_zero, zero_smul] at h
  exact eq_zero_of_smul_one_eq_zero h.symm

/-- **Polarized skewness**: `trace (D x * star y) = −trace (x * star (D y))`.

Applying `trace_derivation_apply_eq_zero` to `x * star y` and expanding via Leibniz and
`derivation_apply_star` gives `trace (D x * star y) + trace (x * star (D y)) = 0`.

Since `trace (x * star y) = N(x + y) − N(x) − N(y)` is the polar form of the norm, this
says `D ∈ 𝔰𝔬(N)`: the derivation algebra embeds in the orthogonal Lie algebra of the norm. -/
theorem trace_derivation_apply_mul_star_eq_neg (x y : CayleyDickson ℍ[R]) :
    trace ((D : Module.End R (CayleyDickson ℍ[R])) x * star y) =
      -trace (x * star ((D : Module.End R (CayleyDickson ℍ[R])) y)) := by
  have h₁ := trace_derivation_apply_eq_zero D (x * star y)
  rw [derivationLieAlgebra.leibniz, derivation_apply_star, map_add] at h₁
  linear_combination h₁

end CayleyDickson

end TauCeti
