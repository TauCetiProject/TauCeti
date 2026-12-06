/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.SpecialFunctions.Laguerre.HilbertBasis

/-!
# Multi-index Laguerre bases

For a finite index type `ι` and parameters `αᵢ > -1`, the products of normalized Laguerre
polynomials `x ↦ ∏ i, Lₖᵢ^{(αᵢ)}(xᵢ) / √(Γ(kᵢ + αᵢ + 1) / kᵢ!)`, indexed by `k : ι → ℕ`, form a
Hilbert basis of `L²` for the product `Measure.pi fun i => laguerreMeasure (α i)`, that is, for the
measure `∏ i, xᵢ ^ αᵢ e^{-xᵢ} dxᵢ` on the open orthant. The parameter may vary with the
coordinate; a single parameter `α` is the case of the constant family `fun _ => α`. Multiplying
each factor by the square root of the Laguerre weight gives the multi-index Laguerre functions, a
Hilbert basis of `L²` for the product of Lebesgue measures on `(0, ∞)`.

Both bases are `TauCeti.piHilbertBasis` applied to the one-variable bases of
`Polynomial.exists_hilbertBasis_laguerreMeasure` and
`Polynomial.exists_hilbertBasis_laguerreFunction`. The coordinatewise a.e. identifications
transfer to the product measure by `MeasureTheory.Measure.ae_eq_pi`.

## Main statements

* `Polynomial.exists_hilbertBasis_pi_laguerreMeasure`: the multi-index Laguerre basis of
  `L²(Measure.pi fun i => laguerreMeasure (α i))`, with its pin.
* `Polynomial.exists_hilbertBasis_pi_laguerreFunction`: the multi-index Laguerre-function basis of
  `L²(Measure.pi fun _ => volume.restrict (Ioi 0))`, with its pin.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov>,
  Table 18.3.1 (the Laguerre weight and squared norms).
* S. Thangavelu, *Lectures on Hermite and Laguerre Expansions*, Princeton Mathematical Notes 42.
-/

public section

open MeasureTheory Set Real TauCeti

namespace Polynomial

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {α : ι → ℝ}

/-- For a finite index type `ι` and parameters `-1 < α i`, the products over `i : ι` of the
normalized Laguerre polynomials `Lₖᵢ^{(αᵢ)}(xᵢ) / √(Γ(kᵢ + αᵢ + 1) / kᵢ!)` form a Hilbert basis of
`L²` for the product of the Laguerre measures `laguerreMeasure (α i)`, indexed by the
multi-indices `k : ι → ℕ`. -/
theorem exists_hilbertBasis_pi_laguerreMeasure (hα : ∀ i, -1 < α i) :
    ∃ b : HilbertBasis (ι → ℕ) 𝕜 (Lp 𝕜 2 (Measure.pi fun i => laguerreMeasure (α i))),
      ∀ k : ι → ℕ, ⇑(b k) =ᵐ[Measure.pi fun i => laguerreMeasure (α i)] fun x =>
        ∏ i, algebraMap ℝ 𝕜 ((laguerre (α i) (k i)).eval (x i) /
          sqrt (Gamma (k i + α i + 1) / (k i).factorial)) := by
  choose b hb using fun i => exists_hilbertBasis_laguerreMeasure (𝕜 := 𝕜) (hα i)
  refine ⟨piHilbertBasis b, fun k => ?_⟩
  filter_upwards [coeFn_piHilbertBasis b k,
    Measure.ae_eq_pi (μ := fun i => laguerreMeasure (α i)) fun i => hb i (k i)] with x hx hk
  rw [hx]
  exact Finset.prod_congr rfl fun i _ => congrFun hk i

/-- For a finite index type `ι` and parameters `-1 < α i`, the products over `i : ι` of the
normalized Laguerre functions `Lₖᵢ^{(αᵢ)}(xᵢ) √(xᵢ ^ αᵢ e^{-xᵢ}) / √(Γ(kᵢ + αᵢ + 1) / kᵢ!)` form a
Hilbert basis of `L²` for the product of Lebesgue measures on `(0, ∞)`, indexed by the
multi-indices `k : ι → ℕ`. -/
theorem exists_hilbertBasis_pi_laguerreFunction (hα : ∀ i, -1 < α i) :
    ∃ b : HilbertBasis (ι → ℕ) 𝕜
        (Lp 𝕜 2 (Measure.pi fun _ : ι => volume.restrict (Ioi (0 : ℝ)))),
      ∀ k : ι → ℕ, ⇑(b k) =ᵐ[Measure.pi fun _ : ι => volume.restrict (Ioi (0 : ℝ))] fun x =>
        ∏ i, algebraMap ℝ 𝕜
          ((laguerre (α i) (k i)).eval (x i) * sqrt (x i ^ α i * exp (-x i)) /
            sqrt (Gamma (k i + α i + 1) / (k i).factorial)) := by
  choose b hb using fun i => exists_hilbertBasis_laguerreFunction (𝕜 := 𝕜) (hα i)
  -- on `(0, ∞)` the envelope `x ^ (α / 2) * exp (-x / 2)` is the square root of the weight
  have hb' (i : ι) (n : ℕ) : ⇑(b i n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x =>
      algebraMap ℝ 𝕜 ((laguerre (α i) n).eval x * sqrt (x ^ α i * exp (-x)) /
        sqrt (Gamma (n + α i + 1) / n.factorial)) := by
    filter_upwards [hb i n, ae_restrict_mem measurableSet_Ioi] with x hx (hx₀ : 0 < x)
    rw [hx, sqrt_laguerreWeight hx₀.le, mul_assoc]
  refine ⟨piHilbertBasis b, fun k => ?_⟩
  filter_upwards [coeFn_piHilbertBasis b k,
    Measure.ae_eq_pi (μ := fun _ : ι => volume.restrict (Ioi (0 : ℝ))) fun i => hb' i (k i)]
    with x hx hk
  rw [hx]
  exact Finset.prod_congr rfl fun i _ => congrFun hk i

end Polynomial
