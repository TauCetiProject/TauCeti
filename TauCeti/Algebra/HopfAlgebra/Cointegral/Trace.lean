/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.Trace
import TauCeti.Algebra.HopfAlgebra.Cointegral.DualBasis

/-!
# Integrals, cointegrals and the trace form of a commutative Hopf algebra

For a commutative Hopf algebra `H`, finite and free over a commutative ring `R`, a left integral
`t ∈ H` and a right cointegral `φ : H → R` determine the trace form of `H` over `R`:

`φ(t) Tr_{H/R}(a) = ε(t) φ(a)` for every `a ∈ H`.

So when `φ(t)` is a unit, the trace form `(a, b) ↦ Tr(a b)` is `ε(t) / φ(t)` times the Frobenius
form `(a, b) ↦ φ(a b)`. At `a = 1` the identity reads `ε(t) φ(1) = φ(t) · rank H`; when
`φ(t) = 1` this is the formula of Larson and Radford for the trace of `S²`, which is the identity as
`H` is commutative. No normalisation is needed: the endomorphism `x ↦ ∑ φ(x t₁) S(t₂)` of `H` is
multiplication by `φ(t)`, and composing it with multiplication by `a` computes the trace of the
latter in two ways.

## Main results

* `TauCeti.IsRightCointegral.apply_mul_trace`: `φ(t) Tr(a) = ε(t) φ(a)`.
* `TauCeti.IsRightCointegral.counit_mul_apply_one`: `ε(t) φ(1) = φ(t) · rank H`.

## References

* R. G. Larson and M. E. Sweedler, *An associative orthogonal bilinear form for Hopf algebras*,
  Amer. J. Math. 91 (1969), 75–94.
* R. G. Larson and D. E. Radford, *Semisimple cosemisimple Hopf algebras*, Amer. J. Math. 110
  (1988), 187–195.
-/

public section

open Coalgebra
open scoped Coalgebra

namespace TauCeti

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- **The trace form of a commutative Hopf algebra.** For a left integral `t` and a right
cointegral `φ` of a commutative Hopf algebra `H`, finite and free over `R`, the trace of `H` over
`R` satisfies `φ(t) Tr(a) = ε(t) φ(a)` for every `a ∈ H`. -/
theorem IsRightCointegral.apply_mul_trace [Module.Free R H] [Module.Finite R H]
    {φ : Module.Dual R H} (hφ : IsRightCointegral φ) {t : H} (ht : t ∈ leftIntegral R H) (a : H) :
    φ t * Algebra.trace R H a = counit (R := R) t * φ a := by
  classical
  let r := ℛ R t
  -- Multiplication by `a`, scaled by `φ(t)`, has rank-one decomposition `x ↦ ∑ φ(x t₁) a S(t₂)`.
  have hend : ∑ i ∈ r.index, (φ ∘ₗ LinearMap.mulRight R (r.left i)).smulRight
      (a * HopfAlgebra.antipode R (r.right i)) = φ t • LinearMap.mulLeft R a := by
    ext x
    simpa [Finset.mul_sum, mul_smul_comm] using
      congrArg (a * ·) (hφ.sum_apply_mul_smul_antipode ht r x)
  have htr := congrArg (LinearMap.trace R H) hend
  simp only [map_sum, LinearMap.trace_smulRight, map_smul, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.mulRight_apply] at htr
  have hl : Algebra.lmul R H a = LinearMap.mulLeft R a := by ext; simp
  rw [Algebra.trace_apply, hl, ← htr]
  simp only [mul_assoc, ← map_sum, ← Finset.mul_sum, mul_comm (HopfAlgebra.antipode R _),
    HopfAlgebra.sum_mul_antipode_eq_smul, map_smul, smul_eq_mul, mul_smul_comm, mul_one]

/-- **The rank formula for integrals.** For a left integral `t` and a right cointegral `φ` of a
commutative Hopf algebra `H`, finite and free over `R`, `ε(t) φ(1) = φ(t) · rank H`. -/
theorem IsRightCointegral.counit_mul_apply_one [Module.Free R H] [Module.Finite R H]
    {φ : Module.Dual R H} (hφ : IsRightCointegral φ) {t : H} (ht : t ∈ leftIntegral R H) :
    counit (R := R) t * φ 1 = φ t * Module.finrank R H := by
  rw [← hφ.apply_mul_trace ht, Algebra.trace_apply, map_one, LinearMap.trace_one, mul_comm]

end TauCeti
