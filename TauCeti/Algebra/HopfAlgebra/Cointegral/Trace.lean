/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace

/-!
# Integrals, cointegrals and the rank of a commutative Hopf algebra

For a commutative Hopf algebra `H`, finite and free over a commutative ring `R`, a left integral
`t ∈ H` and a right cointegral `φ : H → R` satisfy

`ε(t) φ(1) = φ(t) · rank H`.

When `φ(t) = 1` this is the formula of Larson and Radford for the trace of `S²`, which is the
identity as `H` is commutative. No normalisation is needed: the endomorphism
`x ↦ ∑ φ(x t₁) S(t₂)` of `H` is multiplication by `φ(t)`, and the formula computes its trace in two
ways.

## Main results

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

/-- **The rank formula for integrals.** For a left integral `t` and a right cointegral `φ` of a
commutative Hopf algebra `H`, finite and free over `R`, `ε(t) φ(1) = φ(t) · rank H`. -/
theorem IsRightCointegral.counit_mul_apply_one [Module.Free R H] [Module.Finite R H]
    {φ : Module.Dual R H} (hφ : IsRightCointegral φ) {t : H} (ht : t ∈ leftIntegral R H) :
    counit (R := R) t * φ 1 = φ t * Module.finrank R H := by
  classical
  let r := ℛ R t
  have hrec (x : H) :
      ∑ i ∈ r.index, φ (x * r.left i) • HopfAlgebra.antipode R (r.right i) = φ t • x := by
    rw [← (LinearMap.isRightInvariantIntegral_iff_isRightCointegral.mpr hφ).strong_invariance
      (ℛ R x) r]
    have h (y : H) : φ (y * t) = counit (R := R) y * φ t := by
      simp [(mem_leftIntegral_iff.mp ht) y]
    simp only [h, mul_comm _ (φ t), mul_smul, ← Finset.smul_sum]
    rw [Coalgebra.sum_counit_smul (ℛ R x)]
  have hend : ∑ i ∈ r.index, (φ ∘ₗ LinearMap.mulRight R (r.left i)).smulRight
      (HopfAlgebra.antipode R (r.right i)) = φ t • LinearMap.id := by
    ext x
    simpa using hrec x
  have htr := congrArg (LinearMap.trace R H) hend
  simp only [map_sum, LinearMap.trace_smulRight, map_smul, LinearMap.trace_id, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.mulRight_apply] at htr
  simp only [← htr, ← map_sum, mul_comm (HopfAlgebra.antipode R _),
    HopfAlgebra.sum_mul_antipode_eq_smul, map_smul, smul_eq_mul]

end TauCeti
