/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

/-!
# The Chebyshev `T` polynomials as a Hilbert basis of `L²(measureT)`

The normalized Chebyshev `T` modes `Tₙ/√‖Tₙ‖²` are a Hilbert basis of `L²([-1,1]; measureT)`, where
`measureT` is Mathlib's Chebyshev orthogonality measure (weight `(1-x²)^{-1/2}`).

Orthonormality follows from `TauCeti.orthonormal_normalizedChebyshevTLp`. For completeness we apply
`TauCeti.orthogonal_span_range_polynomialEval_eq_bot` to the normalized polynomials. The polynomial
of index `n` has degree `n`, and the compact support of `measureT` gives the exponential moment
at rate `1`.

## Main statements

* `TauCeti.chebyshevTHilbertBasis` — the Chebyshev `T` Hilbert basis of `L²(measureT)`.
* `TauCeti.coe_chebyshevTHilbertBasis` — the anti-vacuity pin: the `n`-th basis vector is the
  normalized mode `Tₙ/√‖Tₙ‖²`.
-/

public section

namespace TauCeti

open MeasureTheory Polynomial Polynomial.Chebyshev

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The orthogonal complement of the span of the normalized Chebyshev modes is trivial. -/
theorem orthogonal_span_normalizedChebyshevTLp_eq_bot :
    (Submodule.span 𝕜 (Set.range (normalizedChebyshevTLp 𝕜)))ᗮ = ⊥ := by
  refine orthogonal_span_range_polynomialEval_eq_bot
    (p := fun n ↦ C (Real.sqrt (chebyshevTNormSq n))⁻¹ * T ℝ n) ?_ ?_ ?_
  · refine ⟨1, one_pos, ?_⟩
    simpa using integrable_exp_mul_abs_smul_measureT (𝕜 := ℝ) (g := fun _ : ℝ => (1 : ℝ)) 1
      (integrable_const 1)
  · intro n
    rw [degree_C_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (chebyshevTNormSq_pos n))),
      degree_T, Int.natAbs_natCast]
  · intro n
    filter_upwards [coeFn_normalizedChebyshevTLp (𝕜 := 𝕜) n] with x hx
    rw [hx, normalizedChebyshevT_def, eval_mul, eval_C, div_eq_inv_mul]

/-- **The Chebyshev `T` polynomials are a Hilbert basis of `L²(measureT)`.** Orthonormality is
`orthonormal_normalizedChebyshevTLp`; completeness is
`orthogonal_span_normalizedChebyshevTLp_eq_bot`. -/
noncomputable def chebyshevTHilbertBasis : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 measureT) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_normalizedChebyshevTLp
    (orthogonal_span_normalizedChebyshevTLp_eq_bot 𝕜)

/-- **The basis vectors are the normalized Chebyshev modes.** Without this the construction would
only exhibit *some* Hilbert basis of `L²(measureT)`; here each vector is pinned to `Tₙ/√‖Tₙ‖²`. -/
@[simp]
theorem coe_chebyshevTHilbertBasis :
    ⇑(chebyshevTHilbertBasis 𝕜) = normalizedChebyshevTLp 𝕜 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end TauCeti
