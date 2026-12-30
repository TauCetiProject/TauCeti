/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm

/-!
# Lipschitz coefficients of a stochastic differential equation with jumps

A stochastic differential equation with jumps on a Euclidean space, driven by Brownian motions and
by a compensated Poisson random measure of intensity `ds ⊗ ν` with marks `z`, has a drift `b(x)`,
a diffusion matrix `σ(x)` and a jump coefficient `F(x, z)`. The jumps enter through their
`L²(ν)` size, so the natural Lipschitz condition with constant `K` on a set `U` of marks is

`|b(x) - b(y)|² + ‖σ(x) - σ(y)‖² + ∫_U |F(x, z) - F(y, z)|² ν(dz) ≤ K |x - y|²`,

with the Hilbert–Schmidt norm on matrices. Both sides are read in `[0, ∞]`, so the condition
includes that the integral is finite, and a negative `K` acts as `K = 0`.

## Main definitions

* `TauCeti.Probability.IsJumpLipschitz ν U b σ F K`: the Lipschitz condition above.

## Main results

* `TauCeti.Probability.IsJumpLipschitz.lipschitzWith_drift`,
  `TauCeti.Probability.IsJumpLipschitz.lipschitzWith_diffusion`: the drift and the entries of the
  diffusion matrix are Lipschitz with constant `√K`.
* `TauCeti.Probability.IsJumpLipschitz.lintegral_eNorm_sq_le`: if `F(0, ·)` is a.e. measurable for
  `ν` restricted to `U`, then `∫_U |F(x, z)|² ν(dz) ≤ 2 K⁺ |x|² + 2 ∫_U |F(0, z)|² ν(dz)` in
  `[0, ∞]`, where `K⁺ = max K 0`. This is a finite quadratic growth bound if the integral at `0` is
  finite.
* `TauCeti.Probability.IsJumpLipschitz.memLp`: if `F(0, ·)` is in `L²` for `ν` restricted to `U`,
  so is every `F(x, ·)` that is a.e. strongly measurable for this measure.

## References

* J. Poisat, *Lecture notes on jump processes*, Université Paris-Dauphine, 2023, §6.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace E]

/-- The **Lipschitz condition** with constant `K` on the coefficients of a stochastic differential
equation with jumps, with marks in `U`:
`|b(x) - b(y)|² + ‖σ(x) - σ(y)‖² + ∫_U |F(x, z) - F(y, z)|² ν(dz) ≤ K |x - y|²` for all `x`, `y`,
with the Hilbert–Schmidt norm on matrices. Both sides are read in `[0, ∞]`. -/
def IsJumpLipschitz (ν : Measure E) (U : Set E) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : EuclideanSpace ℝ ι → Matrix ι κ ℝ) (F : EuclideanSpace ℝ ι → E → EuclideanSpace ℝ ι)
    (K : ℝ) : Prop :=
  ∀ x y, ENNReal.ofReal (‖b x - b y‖ ^ 2 + ∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) +
    ∫⁻ z in U, ‖F x z - F y z‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal (K * ‖x - y‖ ^ 2)

variable {ν : Measure E} {U : Set E} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {σ : EuclideanSpace ℝ ι → Matrix ι κ ℝ} {F : EuclideanSpace ℝ ι → E → EuclideanSpace ℝ ι}
  {K : ℝ}

/-- Unfolding `IsJumpLipschitz`. -/
theorem isJumpLipschitz_iff : IsJumpLipschitz ν U b σ F K ↔
    ∀ x y, ENNReal.ofReal (‖b x - b y‖ ^ 2 + ∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) +
      ∫⁻ z in U, ‖F x z - F y z‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal (K * ‖x - y‖ ^ 2) :=
  Iff.rfl

namespace IsJumpLipschitz

/-- The Lipschitz condition persists for a larger constant. -/
theorem mono {K' : ℝ} (h : IsJumpLipschitz ν U b σ F K) (hK : K ≤ K') :
    IsJumpLipschitz ν U b σ F K' :=
  fun x y ↦ (h x y).trans (ENNReal.ofReal_le_ofReal (by gcongr))

/-- The local coefficients satisfy
`|b(x) - b(y)|² + ‖σ(x) - σ(y)‖² ≤ max K 0 |x - y|²`. -/
theorem norm_sub_sq_add_sum_sq_le (h : IsJumpLipschitz ν U b σ F K)
    (x y : EuclideanSpace ℝ ι) :
    ‖b x - b y‖ ^ 2 + ∑ i, ∑ j, (σ x i j - σ y i j) ^ 2 ≤ max K 0 * ‖x - y‖ ^ 2 :=
  (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 <|
    (le_self_add.trans (h x y)).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))

/-- The differences of the jump coefficient over the marks in `U` satisfy
`∫_U |F(x, z) - F(y, z)|² ν(dz) ≤ K |x - y|²`, with both sides read in `[0, ∞]`. The functions
`F(x, ·)` themselves need be neither measurable nor square integrable; see `IsJumpLipschitz.memLp`
for conditions under which they are in `L²`. -/
theorem lintegral_eNorm_sub_sq_le (h : IsJumpLipschitz ν U b σ F K)
    (x y : EuclideanSpace ℝ ι) :
    ∫⁻ z in U, ‖F x z - F y z‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal (K * ‖x - y‖ ^ 2) :=
  le_add_self.trans (h x y)

/-- The drift is Lipschitz with constant `√K`. -/
theorem lipschitzWith_drift (h : IsJumpLipschitz ν U b σ F K) :
    LipschitzWith (NNReal.sqrt K.toNNReal) b := by
  refine .of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_sqrt, Real.coe_toNNReal']
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (le_max_right _ _)]
  exact (le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (h.norm_sub_sq_add_sum_sq_le x y)

/-- The entries of the diffusion matrix are Lipschitz with constant `√K`. -/
theorem lipschitzWith_diffusion (h : IsJumpLipschitz ν U b σ F K) (i : ι) (j : κ) :
    LipschitzWith (NNReal.sqrt K.toNNReal) fun x ↦ σ x i j := by
  refine .of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_sqrt, Real.coe_toNNReal']
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (le_max_right _ _), Real.norm_eq_abs, sq_abs]
  have hij := Matrix.norm_apply_sq_le_frobenius_norm_sq (σ x - σ y) i j
  simp only [Matrix.frobenius_norm_sq_eq_sum_norm_sq, Matrix.sub_apply, Real.norm_eq_abs,
    sq_abs] at hij
  exact hij.trans <|
    (le_add_of_nonneg_left (sq_nonneg _)).trans (h.norm_sub_sq_add_sum_sq_le x y)

/-- The diffusion matrix is continuous. -/
theorem continuous_diffusion (h : IsJumpLipschitz ν U b σ F K) : Continuous σ :=
  continuous_matrix fun i j ↦ (h.lipschitzWith_diffusion i j).continuous

/-- **Growth of the jumps.** If `F(0, ·)` is a.e. measurable for `ν` restricted to `U`, then
`∫_U |F(x, z)|² ν(dz) ≤ 2 K⁺ |x|² + 2 ∫_U |F(0, z)|² ν(dz)` in `[0, ∞]`, where `K⁺ = max K 0`.
If moreover `∫_U |F(0, z)|² ν(dz) < ∞`, the left-hand side is finite and grows at most
quadratically in `x`. -/
theorem lintegral_eNorm_sq_le (h : IsJumpLipschitz ν U b σ F K)
    (hF : AEMeasurable (F 0) (ν.restrict U)) (x : EuclideanSpace ℝ ι) :
    ∫⁻ z in U, ‖F x z‖ₑ ^ 2 ∂ν ≤
      2 * (ENNReal.ofReal (K * ‖x‖ ^ 2) + ∫⁻ z in U, ‖F 0 z‖ₑ ^ 2 ∂ν) := by
  have h1 := lintegral_enorm_sub_sq_le_two_mul (μ := ν.restrict U) (f := 0) (g := F x) (h := F 0)
    (by simpa using hF.eNorm.pow_const 2)
  simp only [Pi.zero_apply, zero_sub, eNorm_neg] at h1
  rw [add_comm]
  refine h1.trans ?_
  gcongr
  simpa using h.lintegral_eNorm_sub_sq_le x 0

/-- If `F(0, ·)` is in `L²` for `ν` restricted to `U`, then so is every `F(x, ·)` that is a.e.
strongly measurable for this measure. -/
theorem memLp (h : IsJumpLipschitz ν U b σ F K) (hF : MemLp (F 0) 2 (ν.restrict U))
    {x : EuclideanSpace ℝ ι} (hx : AEStronglyMeasurable (F x) (ν.restrict U)) :
    MemLp (F x) 2 (ν.restrict U) := by
  rw [hx.memLp_two_iff_lintegral_enorm_sq_lt_top]
  exact (h.lintegral_eNorm_sq_le hF.aestronglyMeasurable.aemeasurable x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
      hF.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 hF⟩))

end IsJumpLipschitz

end TauCeti.Probability
