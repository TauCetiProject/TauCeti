/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Local.LogLogExample

/-!
# The exponents of the `L²`-based Gagliardo–Nirenberg inequality

The `L²`-based Gagliardo–Nirenberg inequality on a space `E` of dimension `d` reads

`‖u‖_q ≤ C ‖u‖₂ ^ (1 - θ) ‖∇u‖₂ ^ θ`,  `θ = d (1/2 - 1/q)`,

for `2 ≤ q ≤ 2d / (d - 2)` when `d ≥ 3` and `2 ≤ q < ∞` when `d = 2`. Two facts fix its
exponents; the first is proved in `TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic`, and this
file proves the second.

* **Scaling forces `θ`.** Replacing `u` by its dilate `u (r⁻¹ •)` multiplies `‖u‖_q` by
  `r ^ (d / q)`, `‖u‖₂` by `r ^ (d / 2)` and `‖∇u‖₂` by `r ^ (d / 2 - 1)`
  (`MeasureTheory.Measure.eLpNorm_comp_inv_smul`,
  `MeasureTheory.Measure.eLpNorm_fderiv_comp_inv_smul`). If the inequality held, for some `θ`
  and some constant, for all compactly supported smooth functions, then applying it to the
  dilates of one bump function would bound `r ^ (d / q - d / 2 + θ)` uniformly in `r > 0`, so
  that exponent vanishes and `θ = d / 2 - d / q`
  (`TauCeti.eq_of_forall_eLpNorm_le_mul_rpow_mul_rpow`, in
  `TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic`). This holds for every exponent `q ≠ 0`,
  `q = ∞` included, on every nontrivial finite-dimensional real normed space with an additive
  Haar measure.
* **In dimension two the endpoint `q = ∞` is excluded.** In a two-dimensional real inner product
  space, the function `log log (4 / ‖x‖)`, multiplied by a smooth cutoff equal to `1` near the
  origin, lies in `W^{1,2}` of the whole space but is not essentially bounded
  (`TauCeti.exists_w1p_value_eq_log_log_not_memLp_top`). Hence no inequality
  `‖u‖_∞ ≤ C ‖u‖₂ ^ (1 - θ) ‖∇u‖₂ ^ θ` with `0 ≤ θ ≤ 1` holds on `W^{1,2}`
  (`not_exists_eLpNorm_w1p_value_top_le_of_finrank_eq_two`), although scaling alone allows
  `θ = 1` there.

## References

* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, 2nd ed., Gordon
  and Breach, 1969, Chapter 1, §1.
* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, Theorem A.26.
* L. C. Evans, *Partial Differential Equations*, §5.6.3 (the example `log log (1 / |x|)` of an
  unbounded `W^{1,n}` function).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.Examples.GagliardoNirenberg

section Endpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The endpoint `q = ∞` of the Gagliardo–Nirenberg inequality fails in dimension two.** In a
two-dimensional real inner product space `E` there is no constant `C` and no `θ ∈ [0, 1]` with

`‖u‖_∞ ≤ C ‖u‖₂ ^ (1 - θ) ‖∇u‖₂ ^ θ`

for every `u ∈ W^{1,2}(E)`: the right side is always finite, while
`TauCeti.exists_w1p_value_eq_log_log_not_memLp_top` supplies an element of `W^{1,2}(E)` that is
not essentially bounded. By `TauCeti.eq_of_forall_eLpNorm_le_mul_rpow_mul_rpow`, `θ = 1`
is the only exponent that scaling allows at `q = ∞` in dimension two. -/
theorem not_exists_eLpNorm_w1p_value_top_le_of_finrank_eq_two (hE : finrank ℝ E = 2) :
    ¬ ∃ (C : ℝ≥0) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ u : W1p (volume : Measure E) ⊤ 2,
      eLpNorm (W1p.value u) ∞ volume ≤
        C * (eLpNorm (W1p.value u) 2 volume ^ (1 - θ) *
          eLpNorm (W1p.gradient u) 2 volume ^ θ) := by
  rintro ⟨C, θ, hθ0, hθ1, h⟩
  obtain ⟨u, -, hu⟩ := exists_w1p_value_eq_log_log_not_memLp_top (μ := volume) (p := 2) hE.ge
    (by simp [hE])
  have hμ : (volume : Measure E) ≤ volume.restrict ((⊤ : Opens E) : Set E) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hv := (Lp.memLp (W1p.value u)).mono_measure hμ
  have hg := (Lp.memLp (W1p.gradient u)).mono_measure hμ
  refine hu ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 ((h u).trans_lt ?_))
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) hv.eLpNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg hθ0 hg.eLpNorm_ne_top))

end Endpoint

end TauCeti.Examples.GagliardoNirenberg
