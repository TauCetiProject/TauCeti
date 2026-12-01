/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The interpolation inequality for the gradient

The `Lᵖ` norm of the gradient of a function is controlled by the `Lᵖ` norms of the function and
of its Hessian: for every `ε > 0`,

`‖∇u‖_p ≤ ε ‖D²u‖_p + (n² / ε) ‖u‖_p`, `1 ≤ p ≤ ∞`, `n = dim E`.

The smooth and zero-boundary estimates include `p = ∞`. The statements for arbitrary
whole-space Sobolev functions and between balls retain `p < ∞` for the density and cutoff steps.

This is how a first-order term is absorbed into the left-hand side of a second-order estimate. In
the `W^{2,p}` theory of non-divergence-form operators with continuous coefficients, the
Calderón–Zygmund estimate is applied to `ζ u` for cutoffs `ζ` supported on small balls, and the
derivatives falling on `ζ` produce the terms `‖∇u‖_p` that this inequality absorbs.

* `ContDiff.eLpNorm_inv_smul_comp_add_smul_sub_half_le`: halving the step of a difference
  quotient `δ_s u = s⁻¹ (u(· + s h) - u)` costs at most `(|s| / 4) ‖h‖² ‖D²u‖_p`.
* `ContDiff.eLpNorm_fderiv_apply_le_eLpNorm_inv_smul_comp_add_smul_sub_add`: for `s ≠ 0`,
  `‖Du · h‖_p ≤ ‖δ_s u‖_p + (|s| / 2) ‖h‖² ‖D²u‖_p`.
* `ContDiff.eLpNorm_fderiv_apply_le`: for a `C²` function `u` and a direction `h`,
  `‖Du · h‖_p ≤ ε ‖h‖² ‖D²u‖_p + ε⁻¹ ‖u‖_p`.
* `ContDiff.eLpNorm_fderiv_le`: the same for the full derivative on a finite-dimensional inner
  product space, with constants `ε` and `n² / ε`.
* `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_mem_wkp0Submodule`: the inequality for
  `u ∈ W^{2,p}_0(Ω)`, on any open `Ω`, with the weak gradient and the weak Hessian.
* `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le`: the inequality on all of `W^{2,p}(E)`.
* `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt`: the inequality on a half-space
  `H = {x | c < ⟪x, ν⟫}` for `u ∈ W^{2,p}(H)` vanishing on the boundary hyperplane, with
  `4 n² / ε` in place of `n² / ε`.
* `TauCeti.Wkp.exists_lpNorm_gradient_ball_le`: the local form between concentric balls
  `B_s ⊆ B_t ⊆ Ω` for `u ∈ W^{2,p}(Ω)`, with the extra terms `(t - s)⁻¹ ‖∇u‖` and
  `(t - s)⁻² ‖u‖` on `B_t` produced by a cutoff.
* `TauCeti.Wkp.lpNorm_gradient_le_of_cutoff`: the interpolation on an open set `S` for an
  arbitrary smooth cutoff `η` that is one on `S` and supported in a general open `Ω`, with the
  cutoff's gradient and Hessian bounds `c₁, c₂` as parameters; the Hessian of the product is
  estimated by `TauCeti.Wkp.norm_iteratedGradient_one_le_of_value_ae_eq_mul`.

## The argument

Write `δ_t u = t⁻¹ (u(· + t h) - u)` for the difference quotient. Halving the step changes it by a
second difference, `δ_{t/2} u - δ_t u = -t⁻¹ (u(· + t h) - 2 u(· + t h / 2) + u)`, whose `Lᵖ` norm
is at most `(t / 4) ‖h‖² ‖D²u‖_p` by the second-order translation estimate
`ContDiff.eLpNorm_comp_add_add_sub_sub_le_mul_eLpNorm_fderiv_fderiv`. Starting from
`‖δ_{2ε} u‖_p ≤ ε⁻¹ ‖u‖_p` (`MeasureTheory.eLpNorm_comp_add_sub_le_two_mul`) and summing over
the dyadic steps `2ε / 2ᵏ` gives `‖δ_{2ε/2ᵏ} u‖_p ≤ ε ‖h‖² ‖D²u‖_p + ε⁻¹ ‖u‖_p` for every `k`.
The difference quotients converge pointwise to `Du · h`, so Fatou's lemma bounds `‖Du · h‖_p` in
the same way. Summing over an orthonormal basis, `‖Du‖ ≤ ∑ᵢ |Du · eᵢ|` gives the gradient bound.
For `W^{2,p}_0(Ω)` both sides are continuous in the Sobolev norm, and the test functions are
dense. Between concentric balls, the `W^{2,p}_0` inequality is applied to the product of `u` with a
cutoff that is one on `B_s` and supported in `B_t`. On a half-space, the whole-space inequality is
applied to the odd reflection of `u` across the boundary hyperplane, whose value and Hessian have
at most twice the norms of those of `u` on `H`, and whose gradient agrees with that of `u` on `H`
(`TauCeti.Wkp.exists_restrictL_eq_and_norm_value_le_and_norm_iteratedGradient_le`).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 7.28.
* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 5.2.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TopologicalSpace Module
open scoped ENNReal

section Smooth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E}
  [SFinite mu] [mu.IsAddRightInvariant] {u : E → F} {p : ℝ≥0∞}

/-- **Halving the step of a difference quotient.** For a `C²` function `u`, a direction `h` and a
step `s`, the difference quotients `δ_s u = s⁻¹ (u(· + s h) - u)` satisfy

`‖δ_{s/2} u‖_p ≤ ‖δ_s u‖_p + (|s| / 4) ‖h‖² ‖D²u‖_p`, `1 ≤ p ≤ ∞`. -/
theorem ContDiff.eLpNorm_inv_smul_comp_add_smul_sub_half_le (hu : ContDiff ℝ 2 u) (hp : 1 ≤ p)
    (h : E) (s : ℝ) :
    eLpNorm (fun x => (s / 2)⁻¹ • (u (x + (s / 2) • h) - u x)) p mu ≤
      eLpNorm (fun x => s⁻¹ • (u (x + s • h) - u x)) p mu +
        ENNReal.ofReal (|s| / 4) * ‖h‖ₑ ^ 2 * eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu := by
  set r := (s / 2) • h
  -- Halving the step changes the quotient by `s⁻¹` times a second difference with increments `r`.
  set D : E → F := fun x => u (x + r + r) - u (x + r) - (u (x + r) - u x)
  have hrr : s • h = r + r := by rw [← add_smul, add_halves]
  have hQ : (fun x => (s / 2)⁻¹ • (u (x + r) - u x)) =
      (fun x => s⁻¹ • (u (x + s • h) - u x)) - s⁻¹ • D := by
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, D, hrr, ← add_assoc, inv_div]
    module
  have hcoef : ‖s⁻¹‖ₑ * (‖r‖ₑ * ‖r‖ₑ) = ENNReal.ofReal (|s| / 4) * ‖h‖ₑ ^ 2 := by
    have hreal : ‖s⁻¹‖ * (‖r‖ * ‖r‖) = |s| / 4 * ‖h‖ ^ 2 := by
      rcases eq_or_ne s 0 with rfl | hs
      · simp
      · simp only [r, norm_smul, norm_inv, Real.norm_eq_abs, abs_div, abs_two]
        field_simp
        ring
    rw [← ofReal_norm h, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← hreal, ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_mul (norm_nonneg _)]
    simp only [ofReal_norm]
  calc eLpNorm (fun x => (s / 2)⁻¹ • (u (x + r) - u x)) p mu
      ≤ eLpNorm (fun x => s⁻¹ • (u (x + s • h) - u x)) p mu + eLpNorm (s⁻¹ • D) p mu := by
        rw [hQ]
        exact eLpNorm_sub_le hp
    _ ≤ eLpNorm (fun x => s⁻¹ • (u (x + s • h) - u x)) p mu +
          ‖s⁻¹‖ₑ * (‖r‖ₑ * ‖r‖ₑ * eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu) := by
        rw [eLpNorm_const_smul]
        gcongr
        exact hu.eLpNorm_comp_add_add_sub_sub_le_mul_eLpNorm_fderiv_fderiv hp r r
    _ = _ := by rw [← mul_assoc, hcoef]

/-- **A directional derivative is controlled by a single difference quotient.** For a `C²`
function `u`, a direction `h` and a step `s ≠ 0`,

`‖Du · h‖_p ≤ ‖δ_s u‖_p + (|s| / 2) ‖h‖² ‖D²u‖_p`, `1 ≤ p ≤ ∞`,

where `δ_s u = s⁻¹ (u(· + s h) - u)`. -/
theorem ContDiff.eLpNorm_fderiv_apply_le_eLpNorm_inv_smul_comp_add_smul_sub_add
    (hu : ContDiff ℝ 2 u) (hp : 1 ≤ p) (h : E) {s : ℝ} (hs : s ≠ 0) :
    eLpNorm (fun x => fderiv ℝ u x h) p mu ≤
      eLpNorm (fun x => s⁻¹ • (u (x + s • h) - u x)) p mu +
        ENNReal.ofReal (|s| / 2) * ‖h‖ₑ ^ 2 * eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu := by
  set C := ‖h‖ₑ ^ 2 * eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu
  -- `t k = s / 2ᵏ` is the `k`-th dyadic step and `Q k` the difference quotient with that step.
  set t : ℕ → ℝ := fun k => s / 2 ^ k with ht_def
  set Q : ℕ → E → F := fun k x => (t k)⁻¹ • (u (x + t k • h) - u x) with hQ_def
  have ht (k : ℕ) : t (k + 1) = t k / 2 := by simp only [ht_def, pow_succ, div_div]
  -- Summing the halving estimates over the dyadic steps bounds every `Q k`.
  have hQ (k : ℕ) : eLpNorm (Q k) p mu + ENNReal.ofReal (|t k| / 2) * C ≤
      eLpNorm (Q 0) p mu + ENNReal.ofReal (|s| / 2) * C := by
    induction k with
    | zero => simp [ht_def]
    | succ k ih =>
        calc eLpNorm (Q (k + 1)) p mu + ENNReal.ofReal (|t (k + 1)| / 2) * C
            ≤ eLpNorm (Q k) p mu + ENNReal.ofReal (|t k| / 4) * C +
                ENNReal.ofReal (|t k| / 4) * C := by
              have hdiv : |t (k + 1)| / 2 = |t k| / 4 := by
                rw [ht, abs_div, abs_two]
                ring
              rw [hdiv]
              gcongr
              simpa only [hQ_def, ht, mul_assoc] using
                hu.eLpNorm_inv_smul_comp_add_smul_sub_half_le hp h (t k)
          _ = eLpNorm (Q k) p mu + ENNReal.ofReal (|t k| / 2) * C := by
              rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              ring_nf
          _ ≤ eLpNorm (Q 0) p mu + ENNReal.ofReal (|s| / 2) * C := ih
  -- The difference quotients converge pointwise to `Du · h`; conclude by Fatou's lemma.
  have hlim (x : E) : Tendsto (fun k => Q k x) atTop (𝓝 (fderiv ℝ u x h)) := by
    have hc : Tendsto (fun k => ‖(t k)⁻¹‖) atTop atTop := by
      simp only [ht_def, inv_div, norm_div, norm_pow, Real.norm_ofNat]
      exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_div_const (norm_pos_iff.2 hs)
    simpa only [hQ_def, inv_inv] using
      ((hu.differentiable (by norm_num)) x).hasFDerivAt.lim h hc
  have hQcont (k : ℕ) : Continuous (Q k) := by
    simp only [hQ_def]
    have := hu.continuous
    fun_prop
  calc eLpNorm (fun x => fderiv ℝ u x h) p mu
      ≤ atTop.liminf fun k => eLpNorm (Q k) p mu :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => (hQcont k).aestronglyMeasurable) _
          ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
          (ae_of_all _ hlim)
    _ ≤ eLpNorm (Q 0) p mu + ENNReal.ofReal (|s| / 2) * C :=
        liminf_le_of_frequently_le' (Frequently.of_forall fun k => le_self_add.trans (hQ k))
    _ = _ := by simp [hQ_def, ht_def, C, mul_assoc]

/-- **The interpolation inequality for a directional derivative.** For a `C²` function `u`, a
direction `h` and `ε > 0`,

`‖Du · h‖_p ≤ ε ‖h‖² ‖D²u‖_p + ε⁻¹ ‖u‖_p`, `1 ≤ p ≤ ∞`.

No support, integrability or boundedness hypothesis is needed. -/
theorem ContDiff.eLpNorm_fderiv_apply_le (hu : ContDiff ℝ 2 u) (hp : 1 ≤ p)
    (h : E) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (fun x => fderiv ℝ u x h) p mu ≤
      ENNReal.ofReal ε * ‖h‖ₑ ^ 2 * eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu +
        ENNReal.ofReal ε⁻¹ * eLpNorm u p mu := by
  -- Compare with the difference quotient of step `2ε`, which is at most `ε⁻¹ ‖u‖_p`.
  have hQ : ‖(2 * ε)⁻¹‖ₑ * (2 * eLpNorm u p mu) = ENNReal.ofReal ε⁻¹ * eLpNorm u p mu := by
    have hreal : ε⁻¹ = ‖(2 * ε)⁻¹‖ * 2 := by
      rw [norm_inv, Real.norm_of_nonneg (by positivity)]
      field_simp
    rw [← mul_assoc, hreal, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_ofNat]
  calc eLpNorm (fun x => fderiv ℝ u x h) p mu
      ≤ eLpNorm (fun x => (2 * ε)⁻¹ • (u (x + (2 * ε) • h) - u x)) p mu +
          ENNReal.ofReal (|2 * ε| / 2) * ‖h‖ₑ ^ 2 * eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu :=
        hu.eLpNorm_fderiv_apply_le_eLpNorm_inv_smul_comp_add_smul_sub_add hp h (by positivity)
    _ ≤ ENNReal.ofReal ε⁻¹ * eLpNorm u p mu +
          ENNReal.ofReal ε * ‖h‖ₑ ^ 2 * eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu := by
        rw [abs_of_pos (by positivity), mul_div_cancel_left₀ _ two_ne_zero, ← hQ]
        gcongr
        exact (eLpNorm_const_smul _ (fun x => u (x + (2 * ε) • h) - u x) _ _).trans_le
          (by grw [eLpNorm_comp_add_sub_le_two_mul hu.continuous.aestronglyMeasurable hp])
    _ = _ := add_comm _ _

end Smooth

section InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E}
  [SFinite mu] [mu.IsAddRightInvariant] {u : E → F} {p : ℝ≥0∞}

/-- **The interpolation inequality for the derivative.** For a `C²` function `u` on a real inner
product space `E` of dimension `n` and `ε > 0`,

`‖Du‖_p ≤ ε ‖D²u‖_p + (n² / ε) ‖u‖_p`, `1 ≤ p ≤ ∞`.

No support, integrability or boundedness hypothesis is needed. -/
theorem ContDiff.eLpNorm_fderiv_le (hu : ContDiff ℝ 2 u) (hp : 1 ≤ p) {ε : ℝ}
    (hε : 0 < ε) :
    eLpNorm (fderiv ℝ u) p mu ≤
      ENNReal.ofReal ε * eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu +
        ENNReal.ofReal ((finrank ℝ E) ^ 2 / ε) * eLpNorm u p mu := by
  set n := finrank ℝ E
  set b := stdOrthonormalBasis ℝ E
  set A := eLpNorm (fderiv ℝ (fderiv ℝ u)) p mu
  set U := eLpNorm u p mu
  have hmeas (i : Fin n) : AEStronglyMeasurable (fun x => fderiv ℝ u x (b i)) mu :=
    ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
  -- Each partial derivative obeys the directional inequality with `ε / n` in place of `ε`.
  have hpartial (i : Fin n) : eLpNorm (fun x => fderiv ℝ u x (b i)) p mu ≤
      ENNReal.ofReal (ε / n) * A + ENNReal.ofReal (n / ε) * U := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i)
    have h := hu.eLpNorm_fderiv_apply_le (mu := mu) hp (b i) (div_pos hε hn)
    rwa [← ofReal_norm, b.orthonormal.1 i, ENNReal.ofReal_one, one_pow, mul_one,
      inv_div] at h
  calc eLpNorm (fderiv ℝ u) p mu
      ≤ eLpNorm (∑ i, fun x => ‖fderiv ℝ u x (b i)‖) p mu :=
        eLpNorm_mono_real (hu.continuous_fderiv (by norm_num)).aestronglyMeasurable fun x => by
          rw [Finset.sum_apply]
          exact (fderiv ℝ u x).opNorm_le_sum_norm_apply_orthonormalBasis b
    _ ≤ ∑ i, eLpNorm (fun x => ‖fderiv ℝ u x (b i)‖) p mu := eLpNorm_sum_le hp
    _ = ∑ i, eLpNorm (fun x => fderiv ℝ u x (b i)) p mu :=
        Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hmeas i)
    _ ≤ ∑ _i : Fin n, (ENNReal.ofReal (ε / n) * A + ENNReal.ofReal (n / ε) * U) :=
        Finset.sum_le_sum fun i _ => hpartial i
    _ = ENNReal.ofReal (n * (ε / n)) * A + ENNReal.ofReal (n * (n / ε)) * U := by
        simp [ENNReal.ofReal_mul, mul_assoc]
    _ ≤ ENNReal.ofReal ε * A + ENNReal.ofReal (n ^ 2 / ε) * U := by
        gcongr
        · rcases eq_or_ne (n : ℝ) 0 with hn | hn
          · rw [hn, zero_mul]
            exact hε.le
          · rw [mul_div_cancel₀ _ hn]
        · rw [mul_div_assoc', sq]

end InnerProductSpace

namespace TauCeti

section Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The interpolation inequality in `W^{2,p}_0(Ω)`.** Let `Ω ⊆ E` be open, `1 ≤ p ≤ ∞` and
`ε > 0`. Every `u ∈ W^{2,p}_0(Ω)` satisfies

`‖∇u‖_p ≤ ε ‖D²u‖_p + (n² / ε) ‖u‖_p`, `n = dim E`,

where `∇u` is the weak gradient `TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)` and
`D²u` is the weak Hessian `TauCeti.Wkp.iteratedGradient 1 u`. No boundedness or boundary
regularity of `Ω` is needed. -/
theorem Wkp.norm_iteratedGradient_lowerOrder_le_of_mem_wkp0Submodule
    {u : Wkp mu Omega p 2} (hu : u ∈ wkp0Submodule mu Omega p 2) {ε : ℝ} (hε : 0 < ε) :
    ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
      ε * ‖Wkp.iteratedGradient 1 u‖ + (finrank ℝ E) ^ 2 / ε * ‖Wkp.value 2 u‖ := by
  -- Both sides are continuous on `W^{2,p}(Ω)`, so it suffices to treat test functions.
  refine wkp0Submodule_subset_of_isClosed 2
    (s := {v | ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ ≤
      ε * ‖Wkp.iteratedGradient 1 v‖ + (finrank ℝ E) ^ 2 / ε * ‖Wkp.value 2 v‖})
    (isClosed_le ?_ ?_) (fun φ => ?_) hu
  · simp only [← Wkp.iteratedGradientL_apply, ← Wkp.lowerOrderL_apply]
    exact ((Wkp.iteratedGradientL 0).continuous.comp (Wkp.lowerOrderL 1).continuous).norm
  · simp only [← Wkp.iteratedGradientL_apply, ← Wkp.valueL_apply]
    exact (continuous_const.mul (Wkp.iteratedGradientL 1).continuous.norm).add
      (continuous_const.mul (Wkp.valueL 2).continuous.norm)
  -- For a test function `φ`, the three norms are the `Lᵖ` norms of `Dφ`, `D²φ` and `φ` on all of
  -- `E`.
  have hφ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have hE1 : eLpNorm (iteratedFDeriv ℝ 1 (φ : E → ℝ)) p mu = eLpNorm (fderiv ℝ (φ : E → ℝ)) p mu :=
    eLpNorm_congr_norm_ae (hφ.continuous_iteratedFDeriv (by norm_num)).aestronglyMeasurable
      (hφ.continuous_fderiv (by norm_num)).aestronglyMeasurable
      (ae_of_all _ fun _ => norm_iteratedFDeriv_one _)
  have hE2 : eLpNorm (iteratedFDeriv ℝ 2 (φ : E → ℝ)) p mu =
      eLpNorm (fderiv ℝ (fderiv ℝ (φ : E → ℝ))) p mu :=
    eLpNorm_congr_norm_ae (hφ.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
      ((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
        (by norm_num)).aestronglyMeasurable
      (ae_of_all _ fun _ => (norm_iteratedFDeriv_fderiv (n := 1)).symm.trans
        (norm_iteratedFDeriv_one _))
  have hD : ‖Wkp.iteratedGradient 0 (Wkp.ofTestFunctionₗ (mu := mu) (p := p) 1 φ)‖ₑ =
      eLpNorm (fderiv ℝ (φ : E → ℝ)) p mu :=
    (Wkp.enorm_iteratedGradient_ofTestFunctionₗ 0 φ).trans hE1
  have hD2 := (Wkp.enorm_iteratedGradient_ofTestFunctionₗ (mu := mu) (p := p) 1 φ).trans hE2
  have hV := Wkp.enorm_value_ofTestFunctionₗ (mu := mu) (p := p) 2 φ
  have hA : eLpNorm (fderiv ℝ (fderiv ℝ (φ : E → ℝ))) p mu ≠ ∞ := hD2 ▸ eNorm_ne_top
  have hU : eLpNorm (φ : E → ℝ) p mu ≠ ∞ := hV ▸ eNorm_ne_top
  -- The smooth inequality, read in `ℝ`: all three seminorms are finite.
  rw [Set.mem_ofPred_eq, Wkp.lowerOrder_ofTestFunctionₗ, ← toReal_eNorm, ← toReal_eNorm,
    ← toReal_eNorm, hD, hD2, hV]
  calc (eLpNorm (fderiv ℝ (φ : E → ℝ)) p mu).toReal
      ≤ (ENNReal.ofReal ε * eLpNorm (fderiv ℝ (fderiv ℝ (φ : E → ℝ))) p mu +
          ENNReal.ofReal ((finrank ℝ E) ^ 2 / ε) * eLpNorm (φ : E → ℝ) p mu).toReal :=
        ENNReal.toReal_mono (by finiteness) (hφ.eLpNorm_fderiv_le Fact.out hε)
    _ = ε * (eLpNorm (fderiv ℝ (fderiv ℝ (φ : E → ℝ))) p mu).toReal +
          (finrank ℝ E) ^ 2 / ε * (eLpNorm (φ : E → ℝ) p mu).toReal := by
        rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal (by positivity)]

/-- **The interpolation inequality in `W^{2,p}(E)`.** Let `1 ≤ p < ∞` and `ε > 0`. Every
`u ∈ W^{2,p}(E)` satisfies

`‖∇u‖_p ≤ ε ‖D²u‖_p + (n² / ε) ‖u‖_p`, `n = dim E`,

where `∇u` is the weak gradient `TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)` and
`D²u` is the weak Hessian `TauCeti.Wkp.iteratedGradient 1 u`. -/
theorem Wkp.norm_iteratedGradient_lowerOrder_le (hp : p ≠ ∞) (u : Wkp mu ⊤ p 2) {ε : ℝ}
    (hε : 0 < ε) :
    ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
      ε * ‖Wkp.iteratedGradient 1 u‖ + (finrank ℝ E) ^ 2 / ε * ‖Wkp.value 2 u‖ :=
  Wkp.norm_iteratedGradient_lowerOrder_le_of_mem_wkp0Submodule
    (by rw [wkp0Submodule_top_eq_top hp]; trivial) hε

open scoped ContDiff in
/-- **Interpolation on an open set, in terms of a cutoff.** Let `S` be open and `η` a smooth
compactly supported function with `tsupport η ⊆ Ω`, `|η| ≤ 1`, equal to `1` on `S`, `‖∇η‖ ≤ c₁`
and `‖D²η‖ ≤ c₂`. Then for `1 ≤ p < ∞`, `u ∈ W^{2,p}(Ω)` and `ε > 0`,

`‖∇u‖_{Lᵖ(S)} ≤ ε (‖D²u‖_{Lᵖ(Ω)} + 2 c₁ ‖∇u‖_{Lᵖ(Ω)} + c₂ ‖u‖_{Lᵖ(Ω)})
  + (n² / ε) ‖u‖_{Lᵖ(Ω)}`, `n = dim E`. -/
theorem Wkp.lpNorm_gradient_le_of_cutoff (hp_top : p ≠ ⊤) {u : Wkp mu Omega p 2}
    {η : E → ℝ} {c₁ c₂ ε : ℝ} {S : Set E} (hS : IsOpen S) (hη : ContDiff ℝ ∞ η)
    (hcpt : HasCompactSupport η)
    (hts : tsupport η ⊆ Omega) (habs : ∀ x, |η x| ≤ 1) (hη1 : Set.EqOn η 1 S)
    (hg : ∀ x, ‖gradient η x‖ ≤ c₁) (hh : ∀ x, ‖fderiv ℝ (gradient η) x‖ ≤ c₂)
    (hε : 0 < ε) :
    lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (mu.restrict S) ≤
      ε * (‖Wkp.iteratedGradient 1 u‖ +
        (2 * c₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + c₂ * ‖Wkp.value 2 u‖)) +
      finrank ℝ E ^ 2 / ε * ‖Wkp.value 2 u‖ := by
  have hsU : S ⊆ Omega := fun y hy =>
    hts (subset_tsupport η (by simp [hη1 hy]))
  obtain ⟨w, hw0, hwv⟩ := Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul hp_top hη hcpt hts 2 u
  have hint := Wkp.norm_iteratedGradient_lowerOrder_le_of_mem_wkp0Submodule hw0 hε
  -- On `S` the cutoff is one, so `∇w = ∇u` there.
  have hwg := Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul (u := Wkp.lowerOrder 1 u)
    (w := Wkp.lowerOrder 1 w) hη (by simpa only [Wkp.value_succ] using hwv)
  have hgs : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) : E → E) =ᵐ[mu.restrict S]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsU hwg,
      ae_restrict_mem hS.measurableSet] with x h2 hx
    have hev : η =ᶠ[nhds x] fun _ => 1 :=
      Filter.eventually_of_mem (hS.mem_nhds hx) fun y hy => hη1 hy
    rw [h2, hη1 hx, hev.gradient_eq, gradient_fun_const]
    simp
  have hstep1 := lpNorm_le_norm_of_ae_eq_of_le (Measure.restrict_mono hsU le_rfl) hgs
  have hstep2 := Wkp.norm_iteratedGradient_one_le_of_value_ae_eq_mul hη habs hg hh hwv
  have hstep3 : ‖Wkp.value 2 w‖ ≤ ‖Wkp.value 2 u‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hwv] with x hx
    rw [hx, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (habs x)
  calc _ ≤ _ := hstep1
    _ ≤ _ := hint
    _ ≤ _ := by gcongr

open Metric in
/-- **Interpolation between concentric balls.** There is a universal constant `c` such that, for
`1 ≤ p < ∞`, every `u ∈ W^{2,p}(Ω)`, every pair of radii `0 < s < t` with `B(x₀, t) ⊆ Ω`, and every
`ε > 0`,

`‖∇u‖_{Lᵖ(B_s)} ≤ ε (‖D²u‖_{Lᵖ(B_t)} + c (t - s)⁻¹ ‖∇u‖_{Lᵖ(B_t)} + c (t - s)⁻² ‖u‖_{Lᵖ(B_t)})
  + (n² / ε) ‖u‖_{Lᵖ(B_t)}`, `n = dim E`.

Here `B_t` carries the `Lᵖ(B_t)` norms and the terms with `c` come from the derivatives of a cutoff
between the two balls; see `TauCeti.Wkp.lpNorm_gradient_le_of_cutoff`. -/
theorem Wkp.exists_lpNorm_gradient_ball_le (hp_top : p ≠ ⊤) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {Omega : Opens E} (u : Wkp mu Omega p 2) {x₀ : E} {s t : ℝ}, 0 < s →
      s < t → ball x₀ t ⊆ Omega → ∀ {ε : ℝ}, 0 < ε →
        lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (mu.restrict (ball x₀ s)) ≤
          ε * (lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict (ball x₀ t)) +
            c / (t - s) *
              lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (mu.restrict (ball x₀ t)) +
            c / (t - s) ^ 2 * lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ t))) +
          finrank ℝ E ^ 2 / ε * lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ t)) := by
  obtain ⟨c, hc0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  refine ⟨4 * c, by positivity, fun {Omega} u x₀ s t hs hst ht ε hε => ?_⟩
  set m := (s + t) / 2 with hm
  obtain ⟨η, hη, hηr, hη1, hηts, hηg, hηh⟩ := hcut x₀ hs.le (show s < m by linarith)
  set U : Opens E := ⟨ball x₀ t, isOpen_ball⟩
  have hU : U ≤ Omega := fun x hx => ht hx
  have hsU : ball x₀ s ⊆ U := ball_subset_ball hst.le
  set v := Wkp.restrictL hU 2 u with hv
  have hcpt : HasCompactSupport η :=
    (isCompact_closedBall x₀ m).of_isClosed_subset (isClosed_tsupport η) hηts
  have hηU : tsupport η ⊆ U := hηts.trans (closedBall_subset_ball (by linarith))
  have hηabs : ∀ x, |η x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hηr ⟨x, rfl⟩).1], (hηr ⟨x, rfl⟩).2⟩
  -- The restriction `v` of `u` to `B_t` has the same value and weak derivatives there.
  have hvg : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) : E → E) =ᵐ[mu.restrict U]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
    rw [hv, Wkp.lowerOrder_restrictL]
    exact Wkp.iteratedGradient_restrictL_ae hU 0 (Wkp.lowerOrder 1 u)
  have hms : m - s = (t - s) / 2 := by rw [hm]; ring
  have hts : t - s ≠ 0 := sub_ne_zero.2 hst.ne'
  have hm1 : 2 * (c / (m - s)) = 4 * c / (t - s) := by
    rw [hms]
    field_simp
    ring
  have hm2 : c / (m - s) ^ 2 = 4 * c / (t - s) ^ 2 := by
    rw [hms]
    field_simp
    ring
  have key := Wkp.lpNorm_gradient_le_of_cutoff hp_top (u := v) isOpen_ball hη hcpt hηU hηabs
    (hη1.mono ball_subset_closedBall) hηg hηh hε
  rw [hm1, hm2, Lp.norm_eq_lpNorm_of_ae_eq (Wkp.value_restrictL_ae hU 2 u),
    Lp.norm_eq_lpNorm_of_ae_eq hvg,
    Lp.norm_eq_lpNorm_of_ae_eq (Wkp.iteratedGradient_restrictL_ae hU 1 u)] at key
  rw [← lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hsU hvg)]
  rw [add_assoc]
  exact key

end Sobolev

/-! ### Half-spaces -/

section HalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

open scoped InnerProductSpace

/-- **The interpolation inequality on a half-space.** Let `H = {x | c < ⟪x, ν⟫}` with `ν ≠ 0`, let
`1 ≤ p < ∞` and `ε > 0`. Every `u ∈ W^{2,p}(H)` vanishing on the boundary hyperplane, in the sense
that its first-order part lies in `W^{1,p}_0(H)`, satisfies

`‖∇u‖_p ≤ ε ‖D²u‖_p + (4 n² / ε) ‖u‖_p`, `n = dim E`,

where `∇u` is the weak gradient `TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)`,
`D²u` is the weak Hessian `TauCeti.Wkp.iteratedGradient 1 u`, and all norms are taken on `H`. -/
theorem Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt (hp : p ≠ ∞) {ν : E} (hν : ν ≠ 0)
    {c : ℝ} {H : Opens E} (hH : ∀ x, x ∈ H ↔ c < ⟪x, ν⟫_ℝ) {u : Wkp (volume : Measure E) H p 2}
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p) {ε : ℝ} (hε : 0 < ε) :
    ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
      ε * ‖Wkp.iteratedGradient 1 u‖ + 4 * (finrank ℝ E) ^ 2 / ε * ‖Wkp.value 2 u‖ := by
  -- The odd reflection `w` of `u` lies in `W^{2,p}(E)` and restricts to `u` on `H`, so their weak
  -- gradients agree there.
  obtain ⟨w, hres, h₂, h₃⟩ :=
    Wkp.exists_restrictL_eq_and_norm_value_le_and_norm_iteratedGradient_le hν hH u hu
  have hg : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) : E → E) =ᵐ[volume.restrict (H : Set E)]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) := by
    rw [← hres, Wkp.lowerOrder_restrictL]
    exact Wkp.iteratedGradient_restrictL_ae _ 0 (Wkp.lowerOrder 1 w)
  have h₁ : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_restrict_coe_opens_top, eLpNorm_congr_ae hg]
    refine ENNReal.toReal_mono ?_ (eLpNorm_mono_measure _ Measure.restrict_le_self)
    rw [← eLpNorm_restrict_coe_opens_top]
    exact Lp.eLpNorm_ne_top _
  -- The whole-space inequality for `w`, with the step `ε / 2`.
  have hw := Wkp.norm_iteratedGradient_lowerOrder_le hp w (half_pos hε)
  calc ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖
      ≤ ε / 2 * ‖Wkp.iteratedGradient 1 w‖ + (finrank ℝ E) ^ 2 / (ε / 2) * ‖Wkp.value 2 w‖ :=
        h₁.trans hw
    _ ≤ ε / 2 * (2 * ‖Wkp.iteratedGradient 1 u‖) +
          (finrank ℝ E) ^ 2 / (ε / 2) * (2 * ‖Wkp.value 2 u‖) := by gcongr
    _ = _ := by field_simp; ring

end HalfSpace

end TauCeti
