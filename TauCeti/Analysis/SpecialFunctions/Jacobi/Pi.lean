/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.SpecialFunctions.Jacobi.HilbertBasis

/-!
# Multi-index Jacobi bases

For a finite index type `ι` and parameters `α i > -1`, `β i > -1`, products of normalized
Jacobi polynomials form a Hilbert basis for the product of the Jacobi measures. Multiplying
each factor by the square root of its weight gives a Hilbert basis for the product of
Lebesgue measures on `(-1, 1)`. Both statements identify every basis vector almost everywhere
and hold over any `RCLike` scalar field, with parameters allowed to vary by coordinate.

The construction follows the multi-index Laguerre bases in
`TauCeti.Analysis.SpecialFunctions.Laguerre.Pi`: apply `TauCeti.piHilbertBasis` to the
one-variable bases and transfer their function formulas using
`TauCeti.coeFn_piHilbertBasis_of_ae_eq`. The unweighted product measure is Lebesgue measure
restricted to the open cube, by `MeasureTheory.Measure.restrict_pi_pi` and
`MeasureTheory.volume_pi`.

The coordinate norms are `Polynomial.jacobiNormSq`, whose degree-zero value is the total
mass of the weight. Thus the construction includes coordinates with `α i + β i = -1`.

## Main statements

* `Polynomial.exists_hilbertBasis_pi_jacobiMeasure`: the product Jacobi polynomial basis.
* `Polynomial.exists_hilbertBasis_pi_jacobiFunction`: the product Jacobi function basis.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov>,
  Table 18.3.1 (the Jacobi weight and squared norms).
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, Ch. IV.
-/

public section

open MeasureTheory Set Real TauCeti

namespace Polynomial

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {α β : ι → ℝ}

/-- Products of normalized Jacobi polynomials form a Hilbert basis for the product of
Jacobi measures, with coordinatewise parameters greater than `-1`. The vectors are indexed
by multi-indices `k : ι → ℕ`. -/
theorem exists_hilbertBasis_pi_jacobiMeasure (hα : ∀ i, -1 < α i) (hβ : ∀ i, -1 < β i) :
    ∃ b : HilbertBasis (ι → ℕ) 𝕜 (Lp 𝕜 2 (Measure.pi fun i => jacobiMeasure (α i) (β i))),
      ∀ k : ι → ℕ, ⇑(b k) =ᵐ[Measure.pi fun i => jacobiMeasure (α i) (β i)] fun x =>
        ∏ i, algebraMap ℝ 𝕜 ((jacobi (α i) (β i) (k i)).eval (x i) /
          sqrt (jacobiNormSq (α i) (β i) (k i))) := by
  choose b hb using fun i => exists_hilbertBasis_jacobiMeasure (𝕜 := 𝕜) (hα i) (hβ i)
  exact ⟨piHilbertBasis b, fun k => coeFn_piHilbertBasis_of_ae_eq b fun i => hb i (k i)⟩

/-- Products of normalized Jacobi functions form a Hilbert basis for the product of
Lebesgue measures on `(-1, 1)`, with coordinatewise parameters greater than `-1`. Each factor
is a normalized Jacobi polynomial multiplied by the square root of its weight. -/
theorem exists_hilbertBasis_pi_jacobiFunction (hα : ∀ i, -1 < α i) (hβ : ∀ i, -1 < β i) :
    ∃ b : HilbertBasis (ι → ℕ) 𝕜
        (Lp 𝕜 2 (Measure.pi fun _ : ι => volume.restrict (Ioo (-1 : ℝ) 1))),
      ∀ k : ι → ℕ, ⇑(b k) =ᵐ[Measure.pi fun _ : ι => volume.restrict (Ioo (-1 : ℝ) 1)] fun x =>
        ∏ i, algebraMap ℝ 𝕜
          ((jacobi (α i) (β i) (k i)).eval (x i) *
            sqrt ((1 - x i) ^ α i * (1 + x i) ^ β i) /
            sqrt (jacobiNormSq (α i) (β i) (k i))) := by
  choose b hb using fun i => exists_hilbertBasis_jacobiFunction (𝕜 := 𝕜) (hα i) (hβ i)
  exact ⟨piHilbertBasis b, fun k => coeFn_piHilbertBasis_of_ae_eq b fun i => hb i (k i)⟩

end Polynomial
