/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Skewness
public import TauCeti.Algebra.CayleyDickson.Imaginary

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

Both files instantiate the generic skewness chain from
`TauCeti.Algebra.Lie.Derivation.Skewness`, which proves the full chain over any rank-two
algebra with the separation property.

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
* `TauCeti.Algebra.Lie.Derivation.Skewness` for the generic proof chain.
-/

public section

namespace TauCeti

namespace CayleyDickson

open scoped Quaternion

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-- The Cayley–Dickson double of the quaternions as a rank-two algebra with the
separation property: `mul_self`, `star_eq_trace_smul_one_sub`, `mul_star_add_mul_star`,
`eq_zero_of_forall_smul_self_eq_smul_one`, and `eq_zero_of_smul_one_eq_zero` from
`TauCeti.Algebra.CayleyDickson.Quaternion`. -/
def rankTwoSeparation : RankTwoSeparation R (CayleyDickson ℍ[R]) where
  trace := trace
  conj := star
  normSq := normSq
  mul_self := mul_self
  conj_eq := star_eq_trace_smul_one_sub
  polar := mul_star_add_mul_star
  sep := fun _ _ h => eq_zero_of_forall_smul_self_eq_smul_one h
  faithful := fun _ h => eq_zero_of_smul_one_eq_zero h

/-! ### Derivations are imaginary-valued and skew -/

variable (D : derivationLieAlgebra R (CayleyDickson ℍ[R]))

/-- **Trace-zero values**: `trace (D x) = 0`.

Proved by instantiating `RankTwoSeparation.trace_derivation_eq_zero`. -/
theorem trace_derivation_apply_eq_zero (x : CayleyDickson ℍ[R]) :
    trace ((D : Module.End R (CayleyDickson ℍ[R])) x) = 0 :=
  rankTwoSeparation.trace_derivation_eq_zero D x

/-- **Imaginary values**: `D x ∈ imaginary R`, i.e. the image of `D` lies in the kernel
of the trace. -/
theorem derivation_apply_mem_imaginary (x : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) x ∈ imaginary R :=
  mem_imaginary.mpr (trace_derivation_apply_eq_zero D x)

/-- **Commutation with conjugation**: `D (star x) = star (D x)`.

Proved by instantiating `RankTwoSeparation.derivation_conj`. -/
@[simp]
theorem derivation_apply_star (x : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) (star x) =
      star ((D : Module.End R (CayleyDickson ℍ[R])) x) :=
  rankTwoSeparation.derivation_conj D x

/-- **Quadratic skewness**: `trace (x * star (D x)) = 0`.

Since `trace (x * star y)` is the polar form of the norm (`normSq_add_eq_add_trace_mul_star`),
this is the infinitesimal norm-preservation `d/dt|₀ N(x + t • D x) = 0`. -/
theorem trace_mul_star_derivation_apply_self_eq_zero (x : CayleyDickson ℍ[R]) :
    trace (x * star ((D : Module.End R (CayleyDickson ℍ[R])) x)) = 0 :=
  rankTwoSeparation.trace_conj_derivation_self_eq_zero D x

/-- **Polarized skewness**: `trace (D x * star y) = −trace (x * star (D y))`.

Since `trace (x * star y) = N(x + y) − N(x) − N(y)` is the polar form of the norm, this
says `D ∈ 𝔰𝔬(N)`: the derivation algebra embeds in the orthogonal Lie algebra of the norm. -/
theorem trace_derivation_apply_mul_star_eq_neg (x y : CayleyDickson ℍ[R]) :
    trace ((D : Module.End R (CayleyDickson ℍ[R])) x * star y) =
      -trace (x * star ((D : Module.End R (CayleyDickson ℍ[R])) y)) :=
  rankTwoSeparation.trace_derivation_conj_eq_neg D x y

end CayleyDickson

end TauCeti
