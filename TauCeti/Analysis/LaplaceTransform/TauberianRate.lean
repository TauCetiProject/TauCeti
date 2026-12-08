/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Complex.HalfPlane
import TauCeti.Analysis.LaplaceTransform.QuantitativeTauberian
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# A quantitative Laplace Tauberian theorem

A Lipschitz function on the positive half-line decays faster than every inverse power if
its Laplace transform is a holomorphic divided difference with polynomial bounds on
regions extending to the left of the convergence line by an inverse logarithmic power.
This is the case `a = 1` of `TauCeti.eventually_norm_le_inv_pow_of_hasLaplace_dslope`
(`TauCeti/Analysis/LaplaceTransform/QuantitativeTauberian.lean`), whose proof uses the Post–Widder
Gamma approximation (D. V. Widder, *The Laplace Transform*, Chapter VII) and the rapid decay of the
same normalized Taylor coefficient, obtained from Cauchy's estimate.

The quantitative Taylor-coefficient method follows `New.eventually_abs_le_inv_pow_of_transform`
in `Lib/Analytic/PrimeNumberTheorem/Tauberian.lean` of lsernau/grh-lean (commit `72fead1`).
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped Nat NNReal Topology

/-- A Lipschitz function on the positive ray decays faster than every inverse power if its
Laplace transform at rate `s - 1` agrees with `(F(s) - F(1)) / (s - 1)` for `Re s > 2`, and
`F` is holomorphic with `‖F‖ ≤ l^A` on `Re s ≥ 1 - l⁻ᴬ`, `‖s‖ ≤ exp l` for all large `l`.
The Lipschitz hypothesis also ensures that the Laplace integrals converge absolutely. -/
theorem LipschitzOnWith.eventually_norm_le_inv_pow_of_laplace_dslope
    {f : ℝ → ℂ} {F : ℂ → ℂ} {K : ℝ≥0} {A : ℕ} (hf : LipschitzOnWith K f (Ioi 0))
    (hL : ∀ s : ℂ, 2 < s.re → (F s - F 1) / (s - 1) =
      ∫ v in Ioi (0 : ℝ), Complex.exp (-(s - 1) * v) • f v)
    (hF : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ A) (B : ℕ) :
    ∀ᶠ u : ℝ in atTop, ‖f u‖ ≤ (u ^ B)⁻¹ := by
  refine eventually_norm_le_inv_pow_of_hasLaplace_dslope (a := 1) hf (fun z hz ↦ ?_) hF B
  have hz' : 2 < (1 + z).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hne : 1 + z ≠ 1 := fun h ↦ by simp [h] at hz'
  refine HasLaplace.intro (hf.integrableOn_cexp_smul (zero_lt_one.trans hz)) ?_
  rw [dslope_of_ne F hne, slope_def_field]
  simpa only [add_sub_cancel_left] using (hL (1 + z) hz').symm
