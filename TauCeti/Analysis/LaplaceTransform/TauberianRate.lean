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
import TauCeti.Analysis.Complex.Taylor.RapidDecay
import TauCeti.Analysis.LaplaceTransform.PostWidder
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# A quantitative Laplace Tauberian theorem

A Lipschitz function on the positive half-line decays faster than every inverse power if
its Laplace transform is a holomorphic divided difference with polynomial bounds on
regions extending to the left of the convergence line by an inverse logarithmic power.
The proof uses the Post–Widder Gamma approximation (D. V. Widder, *The Laplace Transform*,
Chapter VII) and the rapid decay of the same normalized Taylor coefficient, obtained from
Cauchy's estimate.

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
  have hshift (z : ℂ) (hz : 1 < z.re) : HasLaplace f z (dslope F 1 (1 + z)) := by
    have hz' : 2 < (1 + z).re := by rw [Complex.add_re, Complex.one_re]; linarith
    have hne : 1 + z ≠ 1 := fun h ↦ by simp [h] at hz'
    refine HasLaplace.intro (hf.integrableOn_cexp_smul (zero_lt_one.trans hz)) ?_
    rw [dslope_of_ne F hne, slope_def_field]
    simpa only [add_sub_cancel_left] using (hL (1 + z) hz').symm
  -- A Gamma shape of order `u^(2(B+2))` gives a width of order `u^(-B-1)`.
  let P := 2 * B + 3
  filter_upwards [eventually_norm_normalized_iteratedDeriv_dslope_le_inv_pow hF P (B + 1),
    eventually_gt_atTop (1 : ℝ), eventually_ge_atTop ((K : ℝ) + 1)] with u hcoeff hu hK
  let k := ⌊u ^ (P + 1)⌋₊
  let H : ℝ := ((k + 1 : ℕ) : ℝ) / u
  have hu₀ : 0 < u := zero_lt_one.trans hu
  have hP : P + 1 = 2 * (B + 2) := by dsimp [P]; omega
  have hk : u ^ (P + 1) < ((k + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_succ] using Nat.lt_floor_add_one (u ^ (P + 1))
  have hH : 1 < H := (lt_div_iff₀ hu₀).2
    (by simpa only [one_mul] using (le_self_pow₀ hu.le (Nat.succ_ne_zero P)).trans_lt hk)
  have hnear : ∀ᶠ z in 𝓝 (H : ℂ), HasLaplace f z (dslope F 1 (1 + z)) :=
    Filter.Eventually.mono ((Complex.isOpen_re_gt 1).mem_nhds
      (by simpa only [mem_ofPred_eq, Complex.ofReal_re] using hH)) hshift
  have hcenter : ((k + 1 : ℕ) : ℝ) / H = u := div_div_cancel₀ (by positivity)
  have hscalar : (H : ℂ) ^ (k + 1) * (-1) ^ k = (-(H : ℂ)) ^ k * H := by
    rw [← neg_one_mul (H : ℂ), mul_pow, pow_succ (H : ℂ) k]
    ring
  have happrox := norm_smul_iteratedDeriv_sub_le_of_hasLaplace (zero_lt_one.trans hH) hnear hf k
  simp only [iteratedDeriv_comp_const_add, hcenter, hscalar, mul_div_assoc (K : ℝ)] at happrox
  have hwidth : Real.sqrt (k + 1 : ℕ) / H ≤ (u ^ (B + 1))⁻¹ := calc
    _ = u / Real.sqrt (k + 1 : ℕ) := by
      dsimp only [H]
      field_simp
      exact Real.sq_sqrt (by positivity)
    _ ≤ u / u ^ (B + 2) := by
      apply div_le_div_of_nonneg_left hu₀.le (by positivity) (Real.le_sqrt_of_sq_le ?_)
      rw [← pow_mul, mul_comm (B + 2), ← hP]
      exact hk.le
    _ = _ := by rw [pow_succ u (B + 1)]; field_simp
  let c := ((-(H : ℂ)) ^ k * H / k !) • iteratedDeriv k (dslope F 1) (1 + (H : ℂ))
  calc
    ‖f u‖ ≤ ‖c‖ + ‖c - f u‖ := norm_le_norm_add_norm_sub ..
    _ ≤ (u ^ (B + 1))⁻¹ + (K : ℝ) * (u ^ (B + 1))⁻¹ :=
      add_le_add (by simpa only [c, H, k, Nat.cast_succ] using hcoeff)
        (happrox.trans (mul_le_mul_of_nonneg_left hwidth K.coe_nonneg))
    _ = ((K : ℝ) + 1) / u ^ (B + 1) := by ring
    _ ≤ (u ^ B)⁻¹ := by
      rw [pow_succ, ← div_div, ← one_div, div_right_comm]
      exact div_le_div_of_nonneg_right ((div_le_one hu₀).2 hK) (by positivity)
