/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Moments.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.RingTheory.Polynomial.Chebyshev.Basis

/-!
# Polynomial span of the Chebyshev modes

This file connects the algebraic Chebyshev basis of `ℝ[X]` with the normalized Chebyshev
functions in `L²(Polynomial.Chebyshev.measureT)`.  Evaluation followed by the canonical map into
`L²` is bundled as a linear map.  Since every Chebyshev polynomial is a nonzero scalar multiple
of its normalized mode, every polynomial evaluation belongs to the linear span of those modes.

## Main declarations

* `TauCeti.polynomialEvalChebyshevLp`: polynomial evaluation, cast into any `[RCLike 𝕜]` scalar
  field, as a linear map into `L²(Polynomial.Chebyshev.measureT)`.
* `TauCeti.polynomialEvalChebyshevLp_mem_span`: every polynomial evaluation lies in the span of
  the normalized Chebyshev modes.

The measure- and scalar-generic bundling of polynomial evaluation lives in
`TauCeti.MeasureTheory.Function.PolynomialMemLp` as `polynomialEvalLp`; `polynomialEvalChebyshevLp`
is its Chebyshev specialization.
-/

public section

namespace TauCeti

open MeasureTheory Polynomial.Chebyshev

/-- Under the polynomial-evaluation map, the `n`th Chebyshev polynomial is the square root of its
squared norm times the normalized `n`th Chebyshev mode. -/
lemma polynomialEvalChebyshevLp_T (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    polynomialEvalChebyshevLp 𝕜 (T ℝ n) =
      Real.sqrt (chebyshevTNormSq n) • normalizedChebyshevTLp 𝕜 n := by
  apply Lp.ext
  filter_upwards [coeFn_polynomialEvalChebyshevLp 𝕜 (T ℝ n),
    coeFn_normalizedChebyshevTLp (𝕜 := 𝕜) n,
    Lp.coeFn_smul (Real.sqrt (chebyshevTNormSq n)) (normalizedChebyshevTLp 𝕜 n)] with
      x hT hnorm hsmul
  rw [hT, hsmul]
  simp only [Pi.smul_apply]
  rw [hnorm, normalizedChebyshevT_def, Algebra.smul_def, ← map_mul]
  congr 1
  field_simp [Real.sqrt_ne_zero'.mpr (chebyshevTNormSq_pos n)]

/-- Every real polynomial evaluation in `L²(measureT)` belongs to the linear span of the
normalized Chebyshev modes. -/
theorem polynomialEvalChebyshevLp_mem_span (𝕜 : Type*) [RCLike 𝕜] (q : Polynomial ℝ) :
    polynomialEvalChebyshevLp 𝕜 q ∈
      Submodule.span 𝕜 (Set.range (normalizedChebyshevTLp 𝕜)) := by
  let S := Submodule.span 𝕜 (Set.range (normalizedChebyshevTLp 𝕜))
  have hq : q ∈ Submodule.span ℝ (Set.range (chebyshevTBasis (R := ℝ))) := by
    rw [Module.Basis.span_eq]
    exact Submodule.mem_top
  refine Submodule.span_induction ?_
    ((polynomialEvalChebyshevLp 𝕜).map_zero ▸ S.zero_mem)
    (fun _ _ _ _ hx hy => by simpa using S.add_mem hx hy)
    (fun a _ _ hx => by
      rw [map_smul, algebra_compatible_smul 𝕜 a]
      exact S.smul_mem _ hx) hq
  rintro p ⟨n, rfl⟩
  rw [chebyshevTBasis_apply, polynomialEvalChebyshevLp_T, algebra_compatible_smul 𝕜]
  exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self n))

end TauCeti
