/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.FDeriv.Integrable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.Convolution.LocallyIntegrable
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.NormRpow
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The radial fundamental solution of the divergence

Let `E` be a finite-dimensional real inner product space of dimension `d` with an additive Haar
measure `μ`. The *divergence kernel* is the radial field

`G x = x / (d μ(B(0, 1)) ‖x‖ᵈ)`

(`TauCeti.divergenceKernel`), the gradient of the fundamental solution of the Laplacian. It is
locally integrable, of size `‖x‖ ^ (1 - d)`, and for `d ≥ 1` it satisfies, in the sense of
distributions,

* `div G = δ₀` (`TauCeti.integral_inner_divergenceKernel_gradient`), and
* `∂_b ⟪G, a⟫ = ∂_a ⟪G, b⟫`, so that `G` is curl free
  (`TauCeti.integral_fderiv_mul_inner_divergenceKernel_comm`).

The definition is uniform in the dimension, although the fundamental solution itself is
logarithmic in the plane and a power of the norm otherwise.

## Main results

* `TauCeti.fderiv_divergenceKernel_apply`: away from the origin, the derivative of the kernel is
  `DG(x) v = (d μ(B(0, 1)))⁻¹ (‖x‖ ^ (-d) v - d ‖x‖ ^ (-d - 2) ⟪x, v⟫ x)`. It is of size
  `‖x‖ ^ (-d)` (`TauCeti.norm_fderiv_divergenceKernel_le`, and
  `TauCeti.mul_norm_le_norm_fderiv_divergenceKernel_apply` from below for `d ≥ 2`) and varies by
  `O(‖a - b‖ ‖b‖ ^ (-d - 1))` between `a` and `b` when `2 ‖a - b‖ ≤ ‖b‖`
  (`TauCeti.norm_fderiv_divergenceKernel_sub_le`).
* `TauCeti.inner_fderiv_convolution_divergenceKernel_comm`,
  `TauCeti.trace_fderiv_convolution_divergenceKernel`: for a compactly supported `C¹` function
  `φ`, the potential `φ ⋆ G` has a symmetric derivative with trace `φ`.
* `TauCeti.exists_norm_convolution_divergenceKernel_le`: `φ ⋆ G = O(‖y‖ ^ (1 - d))` at infinity.
* `TauCeti.hasFDerivAt_convolution_divergenceKernel_of_notMem_tsupport`: off the support of a
  continuous compactly supported `φ`, `D(φ ⋆ G)(x) = ∫ φ(y) DG(x - y) dy`. Hence, if `φ` vanishes
  outside the ball of radius `R` and `‖x‖ > 2 R`, then `D(φ ⋆ G)(x) = O(‖x‖ ^ (-d))`
  (`TauCeti.norm_fderiv_convolution_divergenceKernel_le`), with leading term `(∫ φ) DG(x)` up to
  `O(‖x‖ ^ (-d - 1))` (`TauCeti.norm_fderiv_convolution_divergenceKernel_sub_le`); for `C¹` data
  the derivative is square integrable (`TauCeti.memLp_two_fderiv_convolution_divergenceKernel`).
* `MeasureTheory.Integrable.integral_smul_convolution_divergenceKernel`: for an integrable `f`,
  the convolution `f ⋆ G` for a continuous bilinear map `L` is paired with a test function by
  `∫ φ • (f ⋆ G) = -∫ L (f y) ((φ ⋆ G) y) dy`.
* `MeasureTheory.Integrable.hasWeakDivergenceOn_convolution_divergenceKernel`,
  `MeasureTheory.Integrable.integral_fderiv_mul_inner_convolution_divergenceKernel_comm`: for an
  integrable scalar `h`, the field `h ⋆ G` has weak divergence `h` and is curl free.

The kernel is curl free because the fields `‖x‖ ^ s • x` with `s > -d`, which have a weak
derivative, are curl free, and their pairings with a test function converge as `s` decreases to
`-d`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 4.1 (the gradient of the Newtonian potential).
-/

public section

open MeasureTheory Metric Set Module Filter Topology
open scoped ENNReal NNReal InnerProductSpace Gradient Convolution ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E}

/-- The **divergence kernel** `G x = x / (d μ(B(0, 1)) ‖x‖ᵈ)`, where `d` is the dimension; its
value at `0` is `0`. For `d ≥ 1` it is the radial solution of `div G = δ₀`, the gradient of the
fundamental solution of the Laplacian. -/
noncomputable def divergenceKernel (μ : Measure E) (x : E) : E :=
  ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ • ‖x‖ ^ (-(finrank ℝ E : ℝ)) • x

theorem divergenceKernel_apply (μ : Measure E) (x : E) :
    divergenceKernel μ x =
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ • ‖x‖ ^ (-(finrank ℝ E : ℝ)) • x :=
  (rfl)

@[simp]
theorem divergenceKernel_zero (μ : Measure E) : divergenceKernel μ 0 = 0 := by
  simp [divergenceKernel_apply]

/-- The divergence kernel is odd. -/
@[simp]
theorem divergenceKernel_neg (μ : Measure E) (x : E) :
    divergenceKernel μ (-x) = -divergenceKernel μ x := by
  simp [divergenceKernel_apply]

@[fun_prop]
theorem measurable_divergenceKernel [BorelSpace E] (μ : Measure E) :
    Measurable (divergenceKernel μ) := by
  rw [funext (divergenceKernel_apply μ)]
  exact ((measurable_norm.pow_const _).smul measurable_id).const_smul _

/-- Away from the origin the divergence kernel has norm `(d μ(B(0, 1)))⁻¹ ‖x‖ ^ (1 - d)`. -/
theorem norm_divergenceKernel (μ : Measure E) {x : E} (hx : x ≠ 0) :
    ‖divergenceKernel μ x‖ =
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * ‖x‖ ^ (1 - (finrank ℝ E : ℝ)) := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [divergenceKernel_apply, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← Real.rpow_add_one hx', neg_add_eq_sub]

/-- The divergence kernel has norm at most `(d μ(B(0, 1)))⁻¹ ‖x‖ ^ (1 - d)`. -/
theorem norm_divergenceKernel_le (μ : Measure E) (x : E) :
    ‖divergenceKernel μ x‖ ≤
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * ‖x‖ ^ (1 - (finrank ℝ E : ℝ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [divergenceKernel_zero, norm_zero]
    positivity
  · exact (norm_divergenceKernel μ hx).le

/-- Off the unit ball the divergence kernel is bounded. -/
theorem norm_divergenceKernel_le_of_one_le (μ : Measure E) [FiniteDimensional ℝ E] {x : E}
    (hx : 1 ≤ ‖x‖) :
    ‖divergenceKernel μ x‖ ≤ ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ := by
  have : Nontrivial E := ⟨x, 0, norm_pos_iff.1 (one_pos.trans_le hx)⟩
  have hd : (1 : ℝ) ≤ finrank ℝ E := Nat.one_le_cast.2 finrank_pos
  exact (norm_divergenceKernel_le μ x).trans <| mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))

/-! ### The derivative of the kernel -/

variable (μ) in
/-- Away from the origin the divergence kernel is differentiable. Its derivative is
`(d μ(B(0, 1)))⁻¹` times that of the radial field `x ↦ ‖x‖ ^ (-d) • x`
(`TauCeti.hasFDerivAt_norm_rpow_smul_self_of_ne`). -/
theorem hasFDerivAt_divergenceKernel {x : E} (hx : x ≠ 0) :
    HasFDerivAt (divergenceKernel μ)
      (((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ •
        (‖x‖ ^ (-(finrank ℝ E : ℝ)) • ContinuousLinearMap.id ℝ E +
          ((-(finrank ℝ E : ℝ) * ‖x‖ ^ (-(finrank ℝ E : ℝ) - 2)) • innerSL ℝ x).smulRight x))
      x :=
  ((hasFDerivAt_norm_rpow_smul_self_of_ne _ hx).const_smul _).congr_of_eventuallyEq
    (Eventually.of_forall (divergenceKernel_apply μ))

/-- **The derivative of the divergence kernel.** Away from the origin,
`DG(x) v = (d μ(B(0, 1)))⁻¹ (‖x‖ ^ (-d) v - d ‖x‖ ^ (-d - 2) ⟪x, v⟫ x)`. -/
theorem fderiv_divergenceKernel_apply {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (divergenceKernel μ) x v =
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ •
        (‖x‖ ^ (-(finrank ℝ E : ℝ)) • v -
          ((finrank ℝ E : ℝ) * ‖x‖ ^ (-(finrank ℝ E : ℝ) - 2) * ⟪x, v⟫_ℝ) • x) := by
  rw [(hasFDerivAt_divergenceKernel μ hx).fderiv]
  simp [sub_eq_add_neg, neg_smul, mul_assoc]

/-- Away from the origin the derivative of the divergence kernel is `O(‖x‖ ^ (-d))`:
`‖DG(x)‖ ≤ (d μ(B(0, 1)))⁻¹ (1 + d) ‖x‖ ^ (-d)`. -/
theorem norm_fderiv_divergenceKernel_le {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (divergenceKernel μ) x‖ ≤
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * (1 + finrank ℝ E) *
        ‖x‖ ^ (-(finrank ℝ E : ℝ)) := by
  rw [(hasFDerivAt_divergenceKernel μ hx).fderiv, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_assoc]
  gcongr
  simpa only [abs_neg, Nat.abs_cast] using
    norm_rpow_smul_id_add_smulRight_le (-(finrank ℝ E : ℝ)) x

/-- In dimension at least two the derivative of the divergence kernel is bounded below away from
the origin: `(d μ(B(0, 1)))⁻¹ ‖x‖ ^ (-d) ‖v‖ ≤ ‖DG(x) v‖`. In dimension one `DG(x)` vanishes off
the origin. -/
theorem mul_norm_le_norm_fderiv_divergenceKernel_apply (hd : 2 ≤ finrank ℝ E) {x : E}
    (hx : x ≠ 0) (v : E) :
    ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * ‖x‖ ^ (-(finrank ℝ E : ℝ)) * ‖v‖ ≤
      ‖fderiv ℝ (divergenceKernel μ) x v‖ := by
  set d : ℝ := (finrank ℝ E : ℝ)
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hd' : (2 : ℝ) ≤ d := by simp only [d]; exact_mod_cast hd
  set t : ℝ := d * ⟪x, v⟫_ℝ / ‖x‖ ^ 2
  -- `DG(x) v` is a multiple of `v - t x`, and `‖v - t x‖² = ‖v‖² + d (d - 2) ⟪x, v⟫² / ‖x‖²`.
  have hfac : ‖x‖ ^ (-d) • v - (d * ‖x‖ ^ (-d - 2) * ⟪x, v⟫_ℝ) • x =
      ‖x‖ ^ (-d) • (v - t • x) := by
    rw [Real.rpow_sub hx', Real.rpow_two, smul_sub, smul_smul]
    congr 2
    simp only [t]
    ring
  have ht : t * (t * ‖x‖ ^ 2 - 2 * ⟪v, x⟫_ℝ) = d * (d - 2) * ⟪x, v⟫_ℝ ^ 2 / ‖x‖ ^ 2 := by
    simp only [t]
    rw [real_inner_comm]
    field_simp
  have hsq : ‖v‖ ^ 2 ≤ ‖v - t • x‖ ^ 2 := by
    have h0 : 0 ≤ d * (d - 2) * ⟪x, v⟫_ℝ ^ 2 / ‖x‖ ^ 2 := by
      have : 0 ≤ d - 2 := by linarith
      positivity
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hle : ‖v‖ ≤ ‖v - t • x‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  rw [fderiv_divergenceKernel_apply hx, hfac, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc]
  gcongr

/-- Writing `w = ‖z‖ ^ (-d / 2 - 1) • z`, the derivative of the divergence kernel is
`DG(z) v = (d μ(B(0, 1)))⁻¹ (‖w‖² v - d ⟪w, v⟫ w)`. -/
private theorem fderiv_divergenceKernel_apply_eq_norm_sq_smul_sub {z : E} (hz : z ≠ 0) (v : E) :
    fderiv ℝ (divergenceKernel μ) z v =
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ •
        (‖‖z‖ ^ (-(finrank ℝ E : ℝ) / 2 - 1) • z‖ ^ 2 • v -
          (finrank ℝ E : ℝ) • (⟪‖z‖ ^ (-(finrank ℝ E : ℝ) / 2 - 1) • z, v⟫_ℝ •
            ‖z‖ ^ (-(finrank ℝ E : ℝ) / 2 - 1) • z)) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  set q : ℝ := -(finrank ℝ E : ℝ) / 2 - 1
  have h1 : ‖‖z‖ ^ q • z‖ ^ 2 = ‖z‖ ^ (-(finrank ℝ E : ℝ)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Real.rpow_add_one hz'.ne',
      ← Real.rpow_natCast, ← Real.rpow_mul hz'.le]
    congr 1
    simp only [q]
    push_cast
    ring
  have h2 : ‖z‖ ^ q * ‖z‖ ^ q = ‖z‖ ^ (-(finrank ℝ E : ℝ) - 2) := by
    rw [← Real.rpow_add hz']
    congr 1
    simp only [q]
    ring
  rw [fderiv_divergenceKernel_apply hz, h1, real_inner_smul_left, smul_smul, smul_smul]
  congr 3
  rw [← h2]
  ring

omit [MeasurableSpace E] in
/-- `‖(‖a‖² v - r ⟪a, v⟫ a) - (‖b‖² v - r ⟪b, v⟫ b)‖ ≤ (1 + r) ‖a - b‖ (‖a‖ + ‖b‖) ‖v‖` for
`r ≥ 0`. -/
private theorem norm_sq_smul_sub_smul_inner_smul_sub_le {r : ℝ} (hr : 0 ≤ r) (a b v : E) :
    ‖(‖a‖ ^ 2 • v - r • (⟪a, v⟫_ℝ • a)) - (‖b‖ ^ 2 • v - r • (⟪b, v⟫_ℝ • b))‖ ≤
      (1 + r) * (‖a - b‖ * (‖a‖ + ‖b‖)) * ‖v‖ := by
  have h1 : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖), mul_comm]
    gcongr
    exact abs_norm_sub_norm_le a b
  have h2 : ‖⟪a, v⟫_ℝ • a - ⟪b, v⟫_ℝ • b‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) * ‖v‖ := by
    have : ⟪a, v⟫_ℝ • a - ⟪b, v⟫_ℝ • b = ⟪a - b, v⟫_ℝ • a + ⟪b, v⟫_ℝ • (a - b) := by
      rw [inner_sub_left, sub_smul, smul_sub]
      abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h₁ := abs_real_inner_le_norm (a - b) v
    have h₂ := abs_real_inner_le_norm b v
    calc |⟪a - b, v⟫_ℝ| * ‖a‖ + |⟪b, v⟫_ℝ| * ‖a - b‖
        ≤ ‖a - b‖ * ‖v‖ * ‖a‖ + ‖b‖ * ‖v‖ * ‖a - b‖ := by gcongr
      _ = ‖a - b‖ * (‖a‖ + ‖b‖) * ‖v‖ := by ring
  calc _ = ‖(‖a‖ ^ 2 - ‖b‖ ^ 2) • v - r • (⟪a, v⟫_ℝ • a - ⟪b, v⟫_ℝ • b)‖ := by
        rw [sub_smul, smul_sub]
        congr 1
        abel
    _ ≤ |‖a‖ ^ 2 - ‖b‖ ^ 2| * ‖v‖ + r * (‖a - b‖ * (‖a‖ + ‖b‖) * ‖v‖) := by
        refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs]) ?_)
        rw [norm_smul, Real.norm_of_nonneg hr]
        gcongr
    _ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) * ‖v‖ + r * (‖a - b‖ * (‖a‖ + ‖b‖) * ‖v‖) := by
        gcongr
    _ = (1 + r) * (‖a - b‖ * (‖a‖ + ‖b‖)) * ‖v‖ := by ring

omit [MeasurableSpace E] in
/-- For `w(z) = ‖z‖ ^ (-s / 2 - 1) • z` with `s ≥ 0` and `2 ‖a - b‖ ≤ ‖b‖`,
`‖w(a) - w(b)‖ (‖w(a)‖ + ‖w(b)‖) ≤ (4 + s) 2 ^ (s + 1) ‖a - b‖ ‖b‖ ^ (-s - 1)`. -/
private theorem norm_rpow_smul_sub_mul_add_le {s : ℝ} (hs : 0 ≤ s) {a b : E}
    (hab : 2 * ‖a - b‖ ≤ ‖b‖) (hb : b ≠ 0) :
    ‖‖a‖ ^ (-s / 2 - 1) • a - ‖b‖ ^ (-s / 2 - 1) • b‖ *
        (‖‖a‖ ^ (-s / 2 - 1) • a‖ + ‖‖b‖ ^ (-s / 2 - 1) • b‖) ≤
      (4 + s) * 2 ^ (s + 1) * ‖a - b‖ * ‖b‖ ^ (-s - 1) := by
  have hbN : 0 < ‖b‖ := norm_pos_iff.2 hb
  have haN : ‖b‖ / 2 ≤ ‖a‖ := by linarith [norm_sub_norm_le b a, norm_sub_rev a b]
  have ha : a ≠ 0 := norm_pos_iff.1 ((half_pos hbN).trans_le haN)
  set q : ℝ := -s / 2 - 1
  have hq0 : q ≤ 0 := by simp only [q]; linarith
  have hw (z : E) (hz : z ≠ 0) : ‖‖z‖ ^ q • z‖ = ‖z‖ ^ (-s / 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_add_one (norm_ne_zero_iff.2 hz)]
    congr 1
    simp only [q]
    ring
  set P : ℝ := 2 ^ (s / 2)
  have hP : 1 ≤ P := Real.one_le_rpow one_le_two (by positivity)
  have hwa : ‖‖a‖ ^ q • a‖ ≤ P * ‖b‖ ^ (-s / 2) := by
    rw [hw a ha]
    calc ‖a‖ ^ (-s / 2) ≤ (‖b‖ / 2) ^ (-s / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) haN (by linarith)
      _ = P * ‖b‖ ^ (-s / 2) := by
          rw [Real.div_rpow hbN.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
            neg_div, neg_neg, mul_comm]
  have hwab : ‖‖a‖ ^ q • a - ‖b‖ ^ q • b‖ ≤ (2 + s / 2) * (2 * P) * ‖a - b‖ * ‖b‖ ^ q := by
    have h := norm_norm_rpow_smul_sub_le hq0 hab
    have hq : 1 + |q| = 2 + s / 2 := by
      rw [abs_of_nonpos hq0]
      simp only [q]
      ring
    have h2q : (2 : ℝ) ^ (-q) = 2 * P := by
      rw [show -q = 1 + s / 2 by simp only [q]; ring, Real.rpow_add two_pos, Real.rpow_one]
    rwa [hq, h2q] at h
  have hsum : ‖‖a‖ ^ q • a‖ + ‖‖b‖ ^ q • b‖ ≤ 2 * P * ‖b‖ ^ (-s / 2) := by
    have hB : 0 ≤ ‖b‖ ^ (-s / 2) := by positivity
    rw [hw b hb]
    nlinarith
  have hpow : ‖b‖ ^ q * ‖b‖ ^ (-s / 2) = ‖b‖ ^ (-s - 1) := by
    rw [← Real.rpow_add hbN]
    congr 1
    simp only [q]
    ring
  have hP2 : (2 : ℝ) ^ (s + 1) = 2 * P ^ 2 := by
    rw [Real.rpow_add two_pos, ← Real.rpow_natCast P 2, ← Real.rpow_mul zero_le_two]
    norm_num
    ring_nf
  calc _ ≤ (2 + s / 2) * (2 * P) * ‖a - b‖ * ‖b‖ ^ q * (2 * P * ‖b‖ ^ (-s / 2)) := by gcongr
    _ = (4 + s) * (2 * P ^ 2) * ‖a - b‖ * (‖b‖ ^ q * ‖b‖ ^ (-s / 2)) := by ring
    _ = _ := by rw [hpow, hP2]

/-- **Smoothness of the derivative of the divergence kernel.** If `2 ‖a - b‖ ≤ ‖b‖`, then

`‖DG(a) - DG(b)‖ ≤ (d μ(B(0, 1)))⁻¹ (d + 2)² 2 ^ (d + 2) ‖a - b‖ ‖b‖ ^ (-d - 1)`.

This is the smoothness estimate of `DG`, which is homogeneous of degree `-d`. -/
theorem norm_fderiv_divergenceKernel_sub_le {a b : E} (hab : 2 * ‖a - b‖ ≤ ‖b‖) :
    ‖fderiv ℝ (divergenceKernel μ) a - fderiv ℝ (divergenceKernel μ) b‖ ≤
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ *
        (((finrank ℝ E : ℝ) + 2) ^ 2 * 2 ^ ((finrank ℝ E : ℝ) + 2)) * ‖a - b‖ *
          ‖b‖ ^ (-(finrank ℝ E : ℝ) - 1) := by
  rcases eq_or_ne b 0 with rfl | hb
  · obtain rfl : a = 0 := by
      rw [sub_zero, norm_zero] at hab
      exact norm_eq_zero.mp (by linarith [norm_nonneg a])
    simp
  have hbN : 0 < ‖b‖ := norm_pos_iff.2 hb
  have ha : a ≠ 0 := norm_pos_iff.1 <| (half_pos hbN).trans_le <| by
    linarith [norm_sub_norm_le b a, norm_sub_rev a b]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply, fderiv_divergenceKernel_apply_eq_norm_sq_smul_sub ha,
    fderiv_divergenceKernel_apply_eq_norm_sq_smul_sub hb, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ^ (d + 2) = 2 * 2 ^ (d + 1) := by
    rw [show d + 2 = 1 + (d + 1) by ring, Real.rpow_add two_pos, Real.rpow_one]
  have hconst : (1 + d) * ((4 + d) * 2 ^ (d + 1)) ≤ (d + 2) ^ 2 * 2 ^ (d + 2) := by
    have h₀ : (0 : ℝ) ≤ 2 ^ (d + 1) := by positivity
    have h₁ : (d + 2) ^ 2 * (2 * 2 ^ (d + 1)) - (1 + d) * ((4 + d) * 2 ^ (d + 1)) =
        2 ^ (d + 1) * (d ^ 2 + 3 * d + 4) := by ring
    rw [h2]
    nlinarith [h₁, mul_nonneg h₀ (by positivity : (0 : ℝ) ≤ d ^ 2 + 3 * d + 4)]
  calc _ ≤ (d * μ.real (ball (0 : E) 1))⁻¹ * ((1 + d) * (‖‖a‖ ^ (-d / 2 - 1) • a -
        ‖b‖ ^ (-d / 2 - 1) • b‖ * (‖‖a‖ ^ (-d / 2 - 1) • a‖ + ‖‖b‖ ^ (-d / 2 - 1) • b‖)) *
          ‖v‖) := by
        gcongr
        exact norm_sq_smul_sub_smul_inner_smul_sub_le hd _ _ v
    _ ≤ (d * μ.real (ball (0 : E) 1))⁻¹ * ((1 + d) * ((4 + d) * 2 ^ (d + 1) * ‖a - b‖ *
        ‖b‖ ^ (-d - 1)) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (norm_rpow_smul_sub_mul_add_le hd hab hb) (by positivity)) (norm_nonneg _))
          (by positivity)
    _ ≤ _ := by
        rw [show ∀ x y : ℝ, (1 + d) * ((4 + d) * 2 ^ (d + 1) * x * y) =
          (1 + d) * ((4 + d) * 2 ^ (d + 1)) * x * y from fun x y ↦ by ring]
        calc _ ≤ (d * μ.real (ball (0 : E) 1))⁻¹ * ((d + 2) ^ 2 * 2 ^ (d + 2) * ‖a - b‖ *
              ‖b‖ ^ (-d - 1) * ‖v‖) := by gcongr
          _ = _ := by ring

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

variable (μ) in
/-- The divergence kernel is locally integrable. -/
theorem locallyIntegrable_divergenceKernel : LocallyIntegrable (divergenceKernel μ) μ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim (divergenceKernel μ) 0]
    exact locallyIntegrable_zero
  · refine locallyIntegrable_of_norm_le_rpow (μ := μ) finrank_pos
      (C := ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹)
      (α := (finrank ℝ E : ℝ) - 1) (by linarith) (ae_of_all _ fun x ↦ ?_)
      (measurable_divergenceKernel μ).aestronglyMeasurable
    rw [neg_sub]
    exact norm_divergenceKernel_le μ x

/-- **The divergence of the kernel is the Dirac mass at `0`**: `∫ ⟪G, ∇φ⟫ = -φ(0)` for every
compactly supported `C¹` function `φ`. -/
theorem integral_inner_divergenceKernel_gradient [Nontrivial E] {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ⟪divergenceKernel μ x, ∇ φ x⟫_ℝ ∂μ = -φ 0 := by
  have hvol : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  simp only [divergenceKernel_apply, inner_gradient_right, conj_trivial, map_smul, smul_eq_mul]
  rw [integral_const_mul, integral_norm_rpow_neg_finrank_mul_fderiv_apply_self hφ hφc]
  field_simp

/-- For `-d < s` the field `‖x‖ ^ s • x` has symmetric distributional derivatives. -/
private theorem integral_fderiv_mul_norm_rpow_mul_inner_comm {s : ℝ}
    (hs : -(finrank ℝ E : ℝ) < s) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (a b : E) :
    ∫ x, fderiv ℝ φ x b * (‖x‖ ^ s * ⟪x, a⟫_ℝ) ∂μ =
      ∫ x, fderiv ℝ φ x a * (‖x‖ ^ s * ⟪x, b⟫_ℝ) ∂μ := by
  have h (v w : E) := ((hasWeakFDerivOn_norm_rpow_mul_inner (μ := μ) hs v ⊤).hasWeakLineDerivOn
    w).integral_fderiv_smul_eq_neg_integral_smul hφ hφc (by simp)
  simp only [smul_eq_mul] at h
  rw [h a b, h b a]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm b a]
  ring

/-- The pairings of the fields `‖x‖ ^ s • x` with the derivative of a test function converge as
`s` decreases to the critical exponent `-d`. -/
private theorem tendsto_integral_fderiv_mul_norm_rpow_mul_inner {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v w : E) :
    Tendsto (fun s ↦ ∫ x, fderiv ℝ φ x w * (‖x‖ ^ s * ⟪x, v⟫_ℝ) ∂μ)
      (𝓝[>] (-(finrank ℝ E : ℝ)))
      (𝓝 (∫ x, fderiv ℝ φ x w * (‖x‖ ^ (-(finrank ℝ E : ℝ)) * ⟪x, v⟫_ℝ) ∂μ)) := by
  set d : ℝ := (finrank ℝ E : ℝ)
  have hw : Continuous fun x ↦ fderiv ℝ φ x w :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hloc : LocallyIntegrable (fun x : E ↦ ‖x‖ ^ (1 - d)) μ := by
    simpa using locallyIntegrable_norm_sub_rpow (mu := μ) (s := 1 - d) (by simp [d]) (0 : E)
  have hbound : Integrable
      (fun x ↦ ‖x‖ ^ (1 - d) * (|fderiv ℝ φ x w| * (‖v‖ * (1 + ‖x‖)))) μ :=
    hloc.integrable_smul_right_of_hasCompactSupport
      (hw.abs.mul (continuous_const.mul (continuous_const.add continuous_norm)))
      ((hφc.fderiv_apply (𝕜 := ℝ) w).abs.mul_right)
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun s ↦
    hw.aestronglyMeasurable.mul
      ((measurable_norm.pow_const _).mul (by fun_prop)).aestronglyMeasurable) ?_ hbound
    (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [Ioo_mem_nhdsGT (show -d < 1 - d by linarith)] with s hs
    refine ae_of_all _ fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [inner_zero_left, mul_zero, norm_zero]
      positivity
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hpow : ‖x‖ ^ (s + 1) ≤ ‖x‖ ^ (1 - d) * (1 + ‖x‖) := by
      rw [mul_one_add, ← Real.rpow_add_one hx'.ne']
      rcases le_total ‖x‖ 1 with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_ge hx' h1 (by linarith [hs.1])).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hs.2])).trans
          (le_add_of_nonneg_left (by positivity))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_left_comm (‖x‖ ^ (1 - d)),
      mul_left_comm (‖x‖ ^ (1 - d))]
    gcongr
    exact (abs_norm_rpow_mul_inner_le s v x).trans (by gcongr)
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    exact ((((Real.continuous_const_rpow (norm_ne_zero_iff.2 hx)).tendsto (-d)).mono_left
      nhdsWithin_le_nhds).mul_const _).const_mul _

/-- **The divergence kernel is curl free**: `∂_b ⟪G, a⟫ = ∂_a ⟪G, b⟫` in the sense of
distributions, for all directions `a` and `b`. -/
theorem integral_fderiv_mul_inner_divergenceKernel_comm {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (a b : E) :
    ∫ x, fderiv ℝ φ x b * ⟪divergenceKernel μ x, a⟫_ℝ ∂μ =
      ∫ x, fderiv ℝ φ x a * ⟪divergenceKernel μ x, b⟫_ℝ ∂μ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim a b]
  -- The fields `‖x‖ ^ s • x` have symmetric derivatives for `s > -d`; let `s` decrease to `-d`.
  have heq := tendsto_nhds_unique
    (tendsto_integral_fderiv_mul_norm_rpow_mul_inner (μ := μ) hφ hφc a b)
    ((tendsto_integral_fderiv_mul_norm_rpow_mul_inner hφ hφc b a).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact integral_fderiv_mul_norm_rpow_mul_inner_comm hs hφ hφc b a)
  simp only [divergenceKernel_apply, real_inner_smul_left, mul_left_comm (fderiv ℝ φ _ _)]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  simpa only [mul_left_comm (fderiv ℝ φ _ _)] using heq

/-! ### Potentials of test functions -/

section Potential

variable {φ : E → ℝ}

/-- The derivative of the potential `φ ⋆ G` in the direction `w` is the potential of `∂_w φ`. -/
theorem fderiv_convolution_divergenceKernel_apply (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (y w : E) :
    fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y w =
      ((fun x ↦ fderiv ℝ φ x w) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y := by
  have hG := locallyIntegrable_divergenceKernel μ
  have hex : Integrable (fun t ↦ (ContinuousLinearMap.lsmul ℝ ℝ).precompL E (fderiv ℝ φ t)
      (divergenceKernel μ (y - t))) μ :=
    (hφc.fderiv ℝ).convolutionExists_left _ (hφ.continuous_fderiv one_ne_zero) hG y
  rw [(hφc.hasFDerivAt_convolution_left _ hφ hG y).fderiv, convolution_def,
    ContinuousLinearMap.integral_apply hex, convolution_def]
  simp

/-- The derivative of the potential `φ ⋆ G`, paired with a vector, as a pairing of the kernel with
the derivative of the reflected translate `z ↦ φ (y - z)`. -/
private theorem inner_fderiv_convolution_divergenceKernel (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (y v w : E) :
    ⟪fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y w, v⟫_ℝ =
      -∫ z, fderiv ℝ (fun z ↦ φ (y - z)) z w * ⟪divergenceKernel μ z, v⟫_ℝ ∂μ := by
  have hex : Integrable (fun t ↦ fderiv ℝ φ t w • divergenceKernel μ (y - t)) μ :=
    (hφc.fderiv_apply (𝕜 := ℝ) w).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (locallyIntegrable_divergenceKernel μ) y
  rw [fderiv_convolution_divergenceKernel_apply hφ hφc, convolution_lsmul, real_inner_comm,
    ← integral_inner hex, ← integral_neg, ← integral_sub_left_eq_self _ μ y]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp [fderiv_comp_const_sub, real_inner_smul_right, real_inner_comm v]

/-- **The derivative of the potential `φ ⋆ G` is symmetric.** -/
theorem inner_fderiv_convolution_divergenceKernel_comm (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (y v w : E) :
    ⟪fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y w, v⟫_ℝ =
      ⟪fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y v, w⟫_ℝ := by
  have hψ : ContDiff ℝ 1 fun z ↦ φ (y - z) := hφ.comp (contDiff_const.sub contDiff_id)
  rw [inner_fderiv_convolution_divergenceKernel hφ hφc,
    inner_fderiv_convolution_divergenceKernel hφ hφc,
    integral_fderiv_mul_inner_divergenceKernel_comm hψ
      (hφc.comp_homeomorph (Homeomorph.subLeft y))]

/-- **The divergence of the potential `φ ⋆ G` is `φ`.** -/
theorem trace_fderiv_convolution_divergenceKernel [Nontrivial E] (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (y : E) :
    LinearMap.trace ℝ E
      (fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y) = φ y := by
  set b := stdOrthonormalBasis ℝ E
  set ψ : E → ℝ := fun z ↦ φ (y - z)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.subLeft y)
  have hint (i) : Integrable (fun z ↦ fderiv ℝ ψ z (b i) * ⟪divergenceKernel μ z, b i⟫_ℝ) μ :=
    ((locallyIntegrable_divergenceKernel μ).inner_const (𝕜 := ℝ) (b i)).integrable_fderiv_smul
      hψ hψc (b i)
  have hsum (z : E) : ∑ i, fderiv ℝ ψ z (b i) * ⟪divergenceKernel μ z, b i⟫_ℝ =
      ⟪divergenceKernel μ z, ∇ ψ z⟫_ℝ := by
    simpa only [real_inner_comm] using b.sum_fderiv_mul_inner ψ z (divergenceKernel μ z)
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, real_inner_comm _ (b _),
    inner_fderiv_convolution_divergenceKernel hφ hφc]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint i]
  simp only [hsum, integral_inner_divergenceKernel_gradient hψ hψc, neg_neg, ψ, sub_zero]

/-- **Decay of the potential `φ ⋆ G`**: it is `O(‖y‖ ^ (1 - d))` at infinity. -/
theorem exists_norm_convolution_divergenceKernel_le (μ : Measure E) [μ.IsAddHaarMeasure]
    [Nontrivial E] (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ y, R ≤ ‖y‖ →
      ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y‖ ≤
        C * ‖y‖ ^ (1 - (finrank ℝ E : ℝ)) := by
  set d : ℝ := (finrank ℝ E : ℝ)
  set c : ℝ := (d * μ.real (ball (0 : E) 1))⁻¹
  have hd : 1 ≤ d := Nat.one_le_cast.2 finrank_pos
  obtain ⟨R, hR0, hR⟩ := hφc.isBounded.exists_pos_norm_le
  refine ⟨c * 2 ^ (d - 1) * ∫ t, ‖φ t‖ ∂μ, 2 * R, by positivity, by positivity, fun y hy ↦ ?_⟩
  have hy0 : 0 < ‖y‖ := by linarith
  have hle (t : E) : ‖φ t • divergenceKernel μ (y - t)‖ ≤
      c * 2 ^ (d - 1) * ‖y‖ ^ (1 - d) * ‖φ t‖ := by
    by_cases ht : t ∈ tsupport φ
    · have hyt : ‖y‖ / 2 ≤ ‖y - t‖ := by linarith [norm_sub_norm_le y t, hR t ht]
      rw [norm_smul, mul_comm]
      gcongr
      calc ‖divergenceKernel μ (y - t)‖ ≤ c * ‖y - t‖ ^ (1 - d) := norm_divergenceKernel_le μ _
        _ ≤ c * (‖y‖ / 2) ^ (1 - d) := by
            gcongr c * ?_
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hyt (by linarith)
        _ = c * 2 ^ (d - 1) * ‖y‖ ^ (1 - d) := by
            rw [Real.div_rpow hy0.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
              neg_sub]
            ring
    · simp [image_eq_zero_of_notMem_tsupport ht]
  calc ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y‖
      ≤ ∫ t, c * 2 ^ (d - 1) * ‖y‖ ^ (1 - d) * ‖φ t‖ ∂μ := by
        rw [convolution_lsmul]
        exact norm_integral_le_of_norm_le
          ((hφ.integrable_of_hasCompactSupport hφc).norm.const_mul _) (ae_of_all _ hle)
    _ = c * 2 ^ (d - 1) * (∫ t, ‖φ t‖ ∂μ) * ‖y‖ ^ (1 - d) := by
        rw [integral_const_mul]
        ring

/-- The potential `φ ⋆ G` is bounded. -/
theorem exists_forall_norm_convolution_divergenceKernel_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ C, ∀ y, ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y‖ ≤ C := by
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hφc
  obtain ⟨C, hC⟩ :=
    (locallyIntegrable_divergenceKernel μ).exists_forall_integral_norm_mul_norm_sub_le
      (fun _ ↦ norm_divergenceKernel_le_of_one_le μ) (hφ.integrable_of_hasCompactSupport hφc) hM
  refine ⟨C, fun y ↦ ?_⟩
  rw [convolution_lsmul]
  refine (norm_integral_le_of_norm_le (hC y).1 (ae_of_all _ fun t ↦ ?_)).trans (hC y).2
  rw [norm_smul, ← neg_sub t y, divergenceKernel_neg, norm_neg]

/-- **The derivative of the potential `φ ⋆ G` off the support of `φ`.** If `φ` is continuous with
compact support and `x` lies outside its support, then `φ ⋆ G` is differentiable at `x`, and the
derivative falls on the kernel, which is smooth there: `D(φ ⋆ G)(x) = ∫ φ(y) DG(x - y) dy`. -/
theorem hasFDerivAt_convolution_divergenceKernel_of_notMem_tsupport (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {x : E} (hx : x ∉ tsupport φ) :
    HasFDerivAt (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ)
      (∫ y, φ y • fderiv ℝ (divergenceKernel μ) (x - y) ∂μ) x := by
  obtain ⟨ε, hε, hεx⟩ := Metric.mem_nhds_iff.1 ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx)
  -- The points of `B(x, ε / 2)` are at distance at least `ε / 2` from the support of `φ`.
  have hfar {x' y : E} (hx' : x' ∈ ball x (ε / 2)) (hy : y ∈ tsupport φ) :
      ε / 2 ≤ ‖x' - y‖ := by
    have h₁ : ε ≤ dist y x := not_lt.1 fun h ↦ hεx (mem_ball.2 h) hy
    rw [mem_ball, dist_eq_norm] at hx'
    rw [dist_eq_norm] at h₁
    linarith [norm_sub_le_norm_sub_add_norm_sub y x' x, norm_sub_rev x' y]
  set K : ℝ := ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * (1 + finrank ℝ E) *
    (ε / 2) ^ (-(finrank ℝ E : ℝ)) with hK
  have hbound (y x' : E) (hx' : x' ∈ ball x (ε / 2)) :
      ‖φ y • fderiv ℝ (divergenceKernel μ) (x' - y)‖ ≤ ‖φ y‖ * K := by
    by_cases hy : y ∈ tsupport φ
    · have h := hfar hx' hy
      rw [norm_smul]
      gcongr
      refine (norm_fderiv_divergenceKernel_le
        (norm_pos_iff.1 ((half_pos hε).trans_le h))).trans ?_
      rw [hK]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos hε) h (neg_nonpos.2 (Nat.cast_nonneg _)))
        (by positivity)
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hdiff (y x' : E) (hx' : x' ∈ ball x (ε / 2)) :
      HasFDerivAt (fun z ↦ φ y • divergenceKernel μ (z - y))
        (φ y • fderiv ℝ (divergenceKernel μ) (x' - y)) x' := by
    by_cases hy : y ∈ tsupport φ
    · have hne : x' - y ≠ 0 := norm_pos_iff.1 ((half_pos hε).trans_le (hfar hx' hy))
      have h := ((hasFDerivAt_divergenceKernel μ hne).differentiableAt.hasFDerivAt).comp x'
        ((hasFDerivAt_id x').sub_const y)
      rw [ContinuousLinearMap.comp_id] at h
      exact h.const_smul (φ y)
    · simpa only [image_eq_zero_of_notMem_tsupport hy, zero_smul] using hasFDerivAt_const 0 x'
  have hmeas (z : E) : AEStronglyMeasurable (fun y ↦ φ y • divergenceKernel μ (z - y)) μ :=
    hφ.aestronglyMeasurable.smul ((measurable_divergenceKernel μ).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x (half_pos hε))
    (Eventually.of_forall hmeas)
    (hφc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ
      (locallyIntegrable_divergenceKernel μ) x)
    (hφ.aestronglyMeasurable.smul ((measurable_fderiv ℝ (divergenceKernel μ)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (ae_of_all _ fun y x' hx' ↦ hbound y x' hx')
    ((hφ.integrable_of_hasCompactSupport hφc).norm.mul_const K)
    (ae_of_all _ fun y x' hx' ↦ hdiff y x' hx')).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ convolution_lsmul)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Off twice a ball containing the support of `φ`, the integrand `φ(y) DG(x - y)` of the
derivative of `φ ⋆ G` is at most `|φ(y)| (d μ(B(0, 1)))⁻¹ (1 + d) 2 ^ d ‖x‖ ^ (-d)`. -/
private theorem norm_smul_fderiv_divergenceKernel_sub_le {R : ℝ}
    (hR : tsupport φ ⊆ closedBall 0 R) {x : E} (hx : 2 * R < ‖x‖) (y : E) :
    ‖φ y • fderiv ℝ (divergenceKernel μ) (x - y)‖ ≤
      ‖φ y‖ * (((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * (1 + finrank ℝ E) *
        2 ^ (finrank ℝ E : ℝ) * ‖x‖ ^ (-(finrank ℝ E : ℝ))) := by
  by_cases hy : y ∈ tsupport φ
  · have hyR := mem_closedBall_zero_iff.1 (hR hy)
    have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
    have hx0 : 0 < ‖x‖ := by linarith [norm_nonneg y]
    rw [norm_smul]
    gcongr
    refine (norm_fderiv_divergenceKernel_le
      (norm_pos_iff.1 ((half_pos hx0).trans_le hxy))).trans ?_
    rw [mul_assoc _ (2 ^ _ : ℝ)]
    gcongr
    calc ‖x - y‖ ^ (-(finrank ℝ E : ℝ)) ≤ (‖x‖ / 2) ^ (-(finrank ℝ E : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hx0) hxy (by simp)
      _ = 2 ^ (finrank ℝ E : ℝ) * ‖x‖ ^ (-(finrank ℝ E : ℝ)) := by
          rw [Real.div_rpow hx0.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
            neg_neg, mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- **Decay of the derivative of the potential `φ ⋆ G`.** If `φ` is continuous and vanishes
outside the closed ball of radius `R` about the origin, then for `‖x‖ > 2 R`

`‖D(φ ⋆ G)(x)‖ ≤ (d μ(B(0, 1)))⁻¹ (1 + d) 2 ^ d (∫ |φ|) ‖x‖ ^ (-d)`. -/
theorem norm_fderiv_convolution_divergenceKernel_le (hφ : Continuous φ) {R : ℝ}
    (hR : tsupport φ ⊆ closedBall 0 R) {x : E} (hx : 2 * R < ‖x‖) :
    ‖fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x‖ ≤
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * (1 + finrank ℝ E) *
        2 ^ (finrank ℝ E : ℝ) * (∫ y, ‖φ y‖ ∂μ) * ‖x‖ ^ (-(finrank ℝ E : ℝ)) := by
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_tsupport φ) hR
  have hxs : x ∉ tsupport φ := fun h ↦ by
    linarith [mem_closedBall_zero_iff.1 (hR h), norm_nonneg x]
  rw [(hasFDerivAt_convolution_divergenceKernel_of_notMem_tsupport hφ hφc hxs).fderiv]
  refine (norm_integral_le_of_norm_le
    ((hφ.integrable_of_hasCompactSupport hφc).norm.mul_const _)
    (ae_of_all _ (norm_smul_fderiv_divergenceKernel_sub_le hR hx))).trans_eq ?_
  rw [integral_mul_const]
  ring

/-- **The far field of the derivative of the potential `φ ⋆ G`.** If `φ` is continuous and
vanishes outside the closed ball of radius `R` about the origin, then for `‖x‖ > 2 R` the
derivative of `φ ⋆ G` is `(∫ φ) DG(x)` up to an error `O(‖x‖ ^ (-d - 1))`:

`‖D(φ ⋆ G)(x) - (∫ φ) DG(x)‖ ≤ (d μ(B(0, 1)))⁻¹ (d + 2)² 2 ^ (d + 2) R (∫ |φ|) ‖x‖ ^ (-d - 1)`. -/
theorem norm_fderiv_convolution_divergenceKernel_sub_le (hφ : Continuous φ) {R : ℝ}
    (hR : tsupport φ ⊆ closedBall 0 R) {x : E} (hx : 2 * R < ‖x‖) :
    ‖fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x -
        (∫ y, φ y ∂μ) • fderiv ℝ (divergenceKernel μ) x‖ ≤
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ *
        (((finrank ℝ E : ℝ) + 2) ^ 2 * 2 ^ ((finrank ℝ E : ℝ) + 2)) * R *
          (∫ y, ‖φ y‖ ∂μ) * ‖x‖ ^ (-(finrank ℝ E : ℝ) - 1) := by
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_tsupport φ) hR
  have hxs : x ∉ tsupport φ := fun h ↦ by
    linarith [mem_closedBall_zero_iff.1 (hR h), norm_nonneg x]
  have hφi := hφ.integrable_of_hasCompactSupport (μ := μ) hφc
  have hF : Integrable (fun y ↦ φ y • fderiv ℝ (divergenceKernel μ) (x - y)) μ :=
    (hφi.norm.mul_const _).mono' (hφ.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ (divergenceKernel μ)).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_smul_fderiv_divergenceKernel_sub_le hR hx))
  set K : ℝ := ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ *
    (((finrank ℝ E : ℝ) + 2) ^ 2 * 2 ^ ((finrank ℝ E : ℝ) + 2))
  rw [(hasFDerivAt_convolution_divergenceKernel_of_notMem_tsupport hφ hφc hxs).fderiv,
    ← integral_smul_const, ← integral_sub hF (hφi.smul_const _)]
  refine (norm_integral_le_of_norm_le
    (hφi.norm.mul_const (K * R * ‖x‖ ^ (-(finrank ℝ E : ℝ) - 1)))
    (ae_of_all _ fun y ↦ ?_)).trans_eq (by rw [integral_mul_const]; ring)
  rw [← smul_sub, norm_smul]
  by_cases hy : y ∈ tsupport φ
  · have hyR := mem_closedBall_zero_iff.1 (hR hy)
    gcongr
    refine (norm_fderiv_divergenceKernel_sub_le (a := x - y) (b := x) ?_).trans ?_
    · rw [sub_sub_cancel_left, norm_neg]
      linarith
    · rw [sub_sub_cancel_left, norm_neg]
      gcongr
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- **The derivative of the potential `φ ⋆ G` is square integrable** when `φ` is a compactly
supported `C¹` function: it is continuous and `O(‖x‖ ^ (-d))` at infinity. -/
theorem memLp_two_fderiv_convolution_divergenceKernel (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    MemLp (fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ)) 2 μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim (fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ))
      0]
    exact MemLp.zero
  have hcont : Continuous
      (fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ)) :=
    (hφc.contDiff_convolution_left _ hφ (locallyIntegrable_divergenceKernel μ)).continuous_fderiv
      one_ne_zero
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : E)
  set R₁ := max R 1
  have hR₁ : tsupport φ ⊆ closedBall 0 R₁ :=
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hR₁1 : 1 ≤ R₁ := le_max_right _ _
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : E) (2 * R₁)).exists_bound_of_continuousOn hcont.continuousOn
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd : 1 ≤ d := by simp only [d]; exact_mod_cast finrank_pos
  set M : ℝ := ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * (1 + finrank ℝ E) *
    2 ^ (finrank ℝ E : ℝ) * (∫ y, ‖φ y‖ ∂μ)
  -- The derivative is bounded by a multiple of `(1 + ‖x‖ ^ 2) ^ (-d / 2)`.
  refine memLp_of_norm_le_mul_rpow_neg_one_add_norm_sq (s := d)
    (by rw [ENNReal.toReal_ofNat]; linarith) hcont.aestronglyMeasurable
    (C := max (B * (1 + (2 * R₁) ^ 2) ^ (d / 2)) (M * 2 ^ (d / 2))) fun x ↦ ?_
  by_cases hx : ‖x‖ ≤ 2 * R₁
  · have h₁ := Real.one_le_one_add_sq_rpow_abs_mul_one_add_sq_rpow ‖x‖ (R := 2 * R₁)
      (by rwa [abs_norm]) (-d)
    rw [abs_neg, abs_of_nonneg (by positivity)] at h₁
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self (by positivity)))
    calc ‖fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x‖ ≤ B * 1 :=
          (hB x (mem_closedBall_zero_iff.2 hx)).trans_eq (mul_one B).symm
      _ ≤ B * ((1 + (2 * R₁) ^ 2) ^ (d / 2) * (1 + ‖x‖ ^ 2) ^ (-d / 2)) := by gcongr
      _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          exact le_max_left _ _
  · rw [not_le] at hx
    have h₁ := Real.abs_rpow_le_two_rpow_mul_one_add_sq_rpow (t := ‖x‖)
      (by rw [abs_norm]; linarith) (-d)
    rw [abs_norm, abs_neg, abs_of_nonneg (by positivity)] at h₁
    calc _ ≤ M * ‖x‖ ^ (-d) :=
          norm_fderiv_convolution_divergenceKernel_le hφ.continuous hR₁ (by linarith)
      _ ≤ M * (2 ^ (d / 2) * (1 + ‖x‖ ^ 2) ^ (-d / 2)) := by gcongr
      _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          exact le_max_right _ _

end Potential

/-! ### Potentials of integrable functions -/

section Integrable

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {f : E → F}

/-- The convolution of an integrable function with the divergence kernel is locally integrable. -/
theorem _root_.MeasureTheory.Integrable.locallyIntegrable_convolution_divergenceKernel
    (hf : Integrable f μ) (L : F →L[ℝ] E →L[ℝ] H) :
    LocallyIntegrable (f ⋆[L, μ] divergenceKernel μ) μ :=
  hf.locallyIntegrable_convolution_of_norm_le L (locallyIntegrable_divergenceKernel μ)
    fun _ ↦ norm_divergenceKernel_le_of_one_le μ

/-- **The pairing of `f ⋆ G` with a test function** is minus the pairing of `f` with the potential
of the test function: `∫ φ • (f ⋆ G) = -∫ L (f y) ((φ ⋆ G) y) dy`. The sign appears because the
kernel `G` is odd. -/
theorem _root_.MeasureTheory.Integrable.integral_smul_convolution_divergenceKernel
    (hf : Integrable f μ) (L : F →L[ℝ] E →L[ℝ] H) {φ : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, φ x • (f ⋆[L, μ] divergenceKernel μ) x ∂μ =
      -∫ y, L (f y) ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y) ∂μ := by
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hφc
  rw [hf.integral_smul_convolution_eq L (locallyIntegrable_divergenceKernel μ)
    (fun _ ↦ norm_divergenceKernel_le_of_one_le μ) (hφ.integrable_of_hasCompactSupport hφc) hM,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [convolution_lsmul, ← map_neg, ← integral_neg, ← smul_neg,
    ← divergenceKernel_neg, neg_sub]

/-- The integrand on the right-hand side of
`MeasureTheory.Integrable.integral_smul_convolution_divergenceKernel` is integrable. -/
theorem _root_.MeasureTheory.Integrable.integrable_clm_apply_convolution_divergenceKernel
    (hf : Integrable f μ) (L : F →L[ℝ] E →L[ℝ] H) {φ : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun y ↦
      L (f y) ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y)) μ := by
  obtain ⟨C, hC⟩ := exists_forall_norm_convolution_divergenceKernel_le μ hφ hφc
  refine (hf.norm.const_mul (‖L‖ * C)).mono' (L.aestronglyMeasurable_comp₂
    hf.aestronglyMeasurable (hφc.continuous_convolution_left _ hφ
      (locallyIntegrable_divergenceKernel μ)).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  calc ‖L (f y) ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y)‖
      ≤ ‖L‖ * ‖f y‖ * C := (L.le_opNorm₂ _ _).trans (by gcongr; exact hC y)
    _ = ‖L‖ * C * ‖f y‖ := by ring

variable {h φ : E → ℝ}

/-- The pairing of `h ⋆ G` with a partial derivative of a test function. -/
private theorem integral_fderiv_mul_inner_convolution_divergenceKernel (hh : Integrable h μ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v w : E) :
    ∫ x, fderiv ℝ φ x w *
        ⟪(h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x, v⟫_ℝ ∂μ =
      -∫ y, h y *
        ⟪fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y w, v⟫_ℝ ∂μ := by
  have hw : Continuous fun x ↦ fderiv ℝ φ x w :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hwc : HasCompactSupport fun x ↦ fderiv ℝ φ x w := hφc.fderiv_apply (𝕜 := ℝ) w
  have key := hh.integral_smul_convolution_divergenceKernel (ContinuousLinearMap.lsmul ℝ ℝ) hw hwc
  have h₁ : Integrable (fun x ↦ fderiv ℝ φ x w •
      (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x) μ :=
    (hh.locallyIntegrable_convolution_divergenceKernel
      (ContinuousLinearMap.lsmul ℝ ℝ)).integrable_fderiv_smul hφ hφc w
  have h₂ := hh.integrable_clm_apply_convolution_divergenceKernel
    (ContinuousLinearMap.lsmul ℝ ℝ) hw hwc
  simp only [ContinuousLinearMap.lsmul_apply] at key h₂
  simpa only [← integral_inner h₁, ← integral_inner h₂, inner_neg_right, real_inner_smul_right,
    real_inner_comm, fderiv_convolution_divergenceKernel_apply hφ hφc] using
    congrArg (fun z ↦ ⟪v, z⟫_ℝ) key

/-- **The convolution of an integrable function with the divergence kernel is curl free**: its
distributional derivatives are symmetric. -/
theorem _root_.MeasureTheory.Integrable.integral_fderiv_mul_inner_convolution_divergenceKernel_comm
    (hh : Integrable h μ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (a b : E) :
    ∫ x, fderiv ℝ φ x b *
        ⟪(h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x, a⟫_ℝ ∂μ =
      ∫ x, fderiv ℝ φ x a *
        ⟪(h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x, b⟫_ℝ ∂μ := by
  simp only [integral_fderiv_mul_inner_convolution_divergenceKernel hh hφ hφc,
    inner_fderiv_convolution_divergenceKernel_comm hφ hφc _ a b]

/-- **The convolution `h ⋆ G` of an integrable function `h` with the divergence kernel has weak
divergence `h`.** -/
theorem _root_.MeasureTheory.Integrable.hasWeakDivergenceOn_convolution_divergenceKernel
    [Nontrivial E] (hh : Integrable h μ) :
    HasWeakDivergenceOn μ ⊤ (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) h := by
  set g := h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ
  have hg : LocallyIntegrable g μ := hh.locallyIntegrable_convolution_divergenceKernel _
  refine hasWeakDivergenceOn_iff.2 ⟨hg.locallyIntegrableOn _,
    hh.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
  have hφ : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have hφc : HasCompactSupport (φ : E → ℝ) := φ.hasCompactSupport
  set b := stdOrthonormalBasis ℝ E
  have hw (i) : Continuous fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hwc (i) : HasCompactSupport fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) :=
    hφc.fderiv_apply (𝕜 := ℝ) (b i)
  have h₁ (i) : Integrable (fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) * ⟪g x, b i⟫_ℝ) μ :=
    (hg.inner_const (𝕜 := ℝ) (b i)).integrable_fderiv_smul hφ hφc (b i)
  have h₂ (i) : Integrable (fun y ↦ h y * ⟪fderiv ℝ
      ((φ : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y (b i), b i⟫_ℝ) μ := by
    have := (hh.integrable_clm_apply_convolution_divergenceKernel
      (ContinuousLinearMap.lsmul ℝ ℝ) (hw i) (hwc i)).inner_const (𝕜 := ℝ) (b i)
    simpa only [ContinuousLinearMap.lsmul_apply, real_inner_smul_left,
      fderiv_convolution_divergenceKernel_apply hφ hφc] using this
  calc ∫ x, ⟪g x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ
      = ∫ x, ∑ i, fderiv ℝ (φ : E → ℝ) x (b i) * ⟪g x, b i⟫_ℝ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simpa only [real_inner_comm] using (b.sum_fderiv_mul_inner φ x (g x)).symm
    _ = -∫ y, ∑ i, h y * ⟪fderiv ℝ
          ((φ : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y (b i), b i⟫_ℝ
          ∂μ := by
        rw [integral_finsetSum _ fun i _ ↦ h₁ i, integral_finsetSum _ fun i _ ↦ h₂ i,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦
          integral_fderiv_mul_inner_convolution_divergenceKernel hh hφ hφc _ _
    _ = -∫ y, φ y * h y ∂μ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [← Finset.mul_sum, mul_comm, ← trace_fderiv_convolution_divergenceKernel (μ := μ) hφ hφc,
          LinearMap.trace_eq_sum_inner _ b]
        simp only [ContinuousLinearMap.coe_coe, real_inner_comm]

end Integrable

end TauCeti
