/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Basic identities and norm bounds for `RCLike` fields

## Main results

* `RCLike.norm_natCast_inv_lt_one`: for a natural number `n > 1`, `‖(n : K)⁻¹‖ < 1`.
* `RCLike.norm_natCast_inv_lt_one_of_ne_one`: for a natural number `n ≠ 1`, `‖(n : K)⁻¹‖ < 1`.
* `RCLike.re_eq_self_of_im_eq_zero`: a scalar with zero imaginary part equals its real part.
* `RCLike.re_mul_star_pos`: `re (z * star z) > 0` for a nonzero scalar `z`.
* `RCLike.re_eq_self_of_nonneg`: a nonnegative scalar equals its real part.
* `RCLike.re_eq_norm`: a scalar has real part equal to its norm exactly when it is nonnegative.
* `RCLike.exists_ofReal_mul_self_eq_of_pos`: a positive scalar is the square of a positive real.
* `TauCeti.RCLike.mul_conj_eq_one_iff`: a scalar times its conjugate is `1` exactly when it has
  norm `1`.
* `TauCeti.RCLike.mem_unitary_iff_norm_eq_one`: a scalar is unitary exactly when it has norm `1`.
* `RCLike.div_conj_eq_div_norm_sq`: division by the conjugate squares the normalized scalar.
* `RCLike.star_inv_norm_smul_mul_self`, `RCLike.star_inv_norm_smul_mul`,
  `RCLike.star_mul_inv_norm_smul`: the phase `ω = ‖z‖⁻¹ • z` of a nonzero scalar `z` satisfies
  `conj ω * ω = 1` and `conj ω * z = conj z * ω = ‖z‖`.
* `RCLike.norm_le_abs_re_add_abs_im`: `‖z‖ ≤ |re z| + |im z|`, the `RCLike` counterpart of
  `Complex.norm_le_abs_re_add_abs_im`.
* `RCLike.abs_re_add_abs_im_le_sqrt_two_mul_norm`: `|re z| + |im z| ≤ √2 * ‖z‖`.
* `RCLike.continuousSMul_of_continuousConstSMul`: on an `RCLike`-module with continuous addition
  and real scalar multiplication, continuous constant `K`-scalar multiplication upgrades to
  jointly continuous `K`-scalar multiplication.
* `RCLike.re_mem_Ioo_of_mem_ball`: for `z ∈ Metric.ball z₀ δ`,
  `re z ∈ Set.Ioo (re z₀ - δ) (re z₀ + δ)`.
* `RCLike.inv_re_le_two_mul_abs_im_inv`: off the real axis, `re z⁻¹ ≤ (2 * |im z|)⁻¹`.
* `RCLike.abs_re_sub_le_of_mem_closedBall`, `RCLike.abs_im_sub_le_of_mem_closedBall`,
  `RCLike.norm_le_abs_re_add_abs_im_add_of_mem_closedBall`, and
  `RCLike.mem_closedBall_of_abs_re_sub_add_abs_im_sub_le`: coordinate bounds on and membership
  in closed balls.
* `RCLike.sub_eq_ofReal_re_sub_of_im_eq`: horizontal differences are real casts.
* `RCLike.sum_mul_inv_le_sum_mul_re_sub_inv`: lower bound for weighted sums of
  `re (((σ : K) - ρ)⁻¹)` over real points `ρ ∈ S` with `0 < σ - re ρ ≤ D`.
* `RCLike.re_sub_inv_le_sq_mul_re_sub_inv`: for real points `σ ≤ σ'` right of `re z`, with
  `σ' - σ ≤ κ δ` and `δ ≤ σ - re z`, `re (σ' - z)⁻¹` is at least `re (σ - z)⁻¹ / (1 + κ) ^ 2`.
* `RCLike.one_sub_re_le_norm_sub_one`: `1 - re z ≤ ‖z - 1‖`.
* `RCLike.norm_one_sub_sq`: `‖1 - z‖ ^ 2 = 1 - 2 * re z + ‖z‖ ^ 2`, the law of cosines in the
  triangle `0, 1, z`.
* `RCLike.norm_one_sub_sq_le`: `‖1 - z‖ ^ 2 ≤ 2 * (1 - re z)` for `‖z‖ ≤ 1`.
* `RCLike.norm_I_le_one`: `‖I‖ ≤ 1`, uniformly over `ℝ` (where `I = 0`) and `ℂ` (where `‖I‖ = 1`).
* `RCLike.reCLM_comp_ofRealCLM`, `RCLike.imCLM_comp_ofRealCLM`: taking the real part of a cast
  real number gives it back, and taking its imaginary part gives zero, as continuous `ℝ`-linear
  maps.
* `RCLike.ext_of_re_eq_of_re_I_mul_eq`: two scalars in `K` with equal real parts before and after
  multiplying by `RCLike.I` are equal (uniformly over `ℝ` and `ℂ`).
* `RCLike.apply_eq_of_re_eq_of_re_I_smul_eq`: the `I`-test equating `f v` and `g v` for `K`-action
  homomorphisms from real-part equalities at `v` and `RCLike.I • v`.
* `RCLike.sum_norm_le_of_forall_norm_sum_mul_le`: if `‖∑ᵢ cᵢ aᵢ‖ ≤ M` for all coefficients `cᵢ`
  from a set whose closure contains the closed unit ball, then `∑ᵢ ‖aᵢ‖ ≤ M`.
* `RCLike.eNorm_ofReal`: a real number cast to `K` keeps its extended norm.
* `RCLike.eNorm_ofReal_inv_toReal`: for a nonzero `a : ℝ≥0∞`, the scalar `a.toReal⁻¹` has
  extended norm `a⁻¹`, the factor rescaling an element of finite nonzero extended norm `a` to
  extended norm `1`.
* `TauCeti.norm_div_toReal_le_of_enorm_le_mul`: an extended norm bound with a mass factor gives
  a real norm bound after division by the real value of that mass.
* `RCLike.mul_div_mul_mul_cancel_of_norm_le`, `RCLike.norm_div_mul_le_abs_of_norm_le`: if
  `‖z‖ ≤ c * a * b` for reals `a` and `b`, then `z = a * (z / (a * b)) * b`, also when
  `a * b = 0`, and `‖z / (a * b)‖ ≤ |c|`.
* `RCLike.selfAdjointEquiv`, `RCLike.finrank_selfAdjoint`: the `ℝ`-linear equivalence
  `selfAdjoint K ≃ₗ[ℝ] ℝ` and `Module.finrank ℝ (selfAdjoint K) = 1`.
-/

public section

open scoped ENNReal

namespace RCLike

open ComplexConjugate

/-- A ring homomorphism between real or complex scalar fields that preserves real parts
preserves norms. -/
theorem _root_.RingHom.norm_map_of_re {K K' : Type*} [RCLike K] [RCLike K']
    (f : K →+* K') (hre : ∀ z, re (f z) = re z) (z : K) : ‖f z‖ = ‖z‖ := by
  have hsq := hre (z * z)
  rw [map_mul, mul_re, mul_re, hre] at hsq
  have hnorm := norm_sq_eq_def (z := f z)
  rw [hre] at hnorm
  nlinarith [norm_sq_eq_def (z := z), norm_nonneg (f z), norm_nonneg z]

/-- A ring equivalence preserving real parts identifies scalar fields with the same norm
of the imaginary unit. -/
theorem _root_.RingEquiv.nnNorm_I_eq_of_re {K K' : Type*} [RCLike K] [RCLike K']
    (e : K ≃+* K') (hre : ∀ z, RCLike.re (e z) = RCLike.re z) :
    ‖(RCLike.I : K')‖₊ = ‖(RCLike.I : K)‖₊ := by
  have hiff : (RCLike.I : K') = 0 ↔ (RCLike.I : K) = 0 := by
    constructor
    · intro h
      apply e.injective
      apply RCLike.ext
      · simpa using hre (RCLike.I : K)
      · simp [RCLike.im_eq_zero h]
    · intro h
      apply e.symm.injective
      apply RCLike.ext
      · simpa using (hre (e.symm (RCLike.I : K'))).symm
      · simp [RCLike.im_eq_zero h]
  apply NNReal.eq
  simp only [coe_nnNorm, RCLike.norm_I, hiff]

variable {K : Type*} [RCLike K]

/-- A real number cast to `K` has the same extended norm as in `ℝ`: the cast form of
`eNorm_algebraMap'`, for `norm_cast` and the `rclike_simps` set. -/
@[rclike_simps, norm_cast]
theorem eNorm_ofReal (r : ℝ) : ‖(r : K)‖ₑ = ‖r‖ₑ :=
  eNorm_algebraMap' K r

/-- For a nonzero `a : ℝ≥0∞`, the scalar `a.toReal⁻¹` has extended norm `a⁻¹`; at `a = ∞` both
sides vanish. -/
theorem eNorm_ofReal_inv_toReal {a : ℝ≥0∞} (h₀ : a ≠ 0) : ‖((a.toReal⁻¹ : ℝ) : K)‖ₑ = a⁻¹ := by
  rw [eNorm_ofReal, ← ENNReal.toReal_inv, Real.eNorm_toReal (ENNReal.inv_ne_top.2 h₀)]

/-- If `‖z‖ₑ ≤ D * m` with `D` finite, then `‖z / m.toReal‖ ≤ D.toReal`. -/
theorem _root_.TauCeti.norm_div_toReal_le_of_enorm_le_mul {𝕜 : Type*} [RCLike 𝕜]
    {z : 𝕜} {m D : ℝ≥0∞}
    (hD : D ≠ ∞) (h : ‖z‖ₑ ≤ D * m) :
    ‖z / (m.toReal : 𝕜)‖ ≤ D.toReal := by
  have hdiv : ‖z‖ₑ / m ≤ D := ENNReal.div_le_of_le_mul h
  simpa [norm_div, RCLike.norm_ofReal, abs_of_nonneg ENNReal.toReal_nonneg] using
    ENNReal.toReal_mono hD hdiv

/-- The norm of a scalar is at most the sum of the absolute values of its real and imaginary
parts. -/
theorem norm_le_abs_re_add_abs_im (z : K) : ‖z‖ ≤ |re z| + |im z| := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [norm_sq_eq_def]
  nlinarith [abs_mul_abs_self (re z), abs_mul_abs_self (im z), abs_nonneg (re z),
    abs_nonneg (im z)]

/-- The sum of the absolute values of the real and imaginary parts of a scalar is at most `√2`
times its norm. Together with `RCLike.norm_le_abs_re_add_abs_im`, this compares the norm with the
`ℓ¹` norm of the real coordinates. -/
theorem abs_re_add_abs_im_le_sqrt_two_mul_norm (z : K) : |re z| + |im z| ≤ √2 * ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul zero_le_two]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [norm_sq_eq_def]
  nlinarith [sq_nonneg (|re z| - |im z|), abs_mul_abs_self (re z), abs_mul_abs_self (im z)]

/-- The imaginary unit has norm at most `1`: it is either `0` (as over `ℝ`) or of norm `1` (as over
`ℂ`). -/
theorem norm_I_le_one : ‖(I : K)‖ ≤ 1 := by
  rw [norm_I]
  split_ifs <;> norm_num

/-- For a natural number `n > 1`, the scalar `(n : K)⁻¹` has norm less than `1`. -/
theorem norm_natCast_inv_lt_one {n : ℕ} (hn : 1 < n) : ‖(n : K)⁻¹‖ < 1 := by
  rw [norm_inv, norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hn)

/-- For a natural number `n ≠ 1`, the scalar `(n : K)⁻¹` has norm less than `1`: the case `n = 0`
holds because `0⁻¹ = 0`. -/
theorem norm_natCast_inv_lt_one_of_ne_one {n : ℕ} (hn : n ≠ 1) : ‖(n : K)⁻¹‖ < 1 := by
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · simp [Nat.lt_one_iff.1 h]
  · exact norm_natCast_inv_lt_one h

/-- A scalar with zero imaginary part is the image of its real part. -/
theorem re_eq_self_of_im_eq_zero {z : K} (h : im z = 0) : (re z : K) = z :=
  conj_eq_iff_re.mp (conj_eq_iff_im.mpr h)

/-- The real part of `z * star z` is positive for a nonzero scalar `z`. -/
theorem re_mul_star_pos {z : K} (hz : z ≠ 0) : 0 < re (z * star z) := by
  rw [star_def, mul_conj, ← ofReal_pow, ofReal_re]
  exact pow_pos (norm_pos_iff.mpr hz) 2

section ComplexOrder

open scoped ComplexOrder

/-- A nonnegative scalar is the image of its real part. -/
theorem re_eq_self_of_nonneg {z : K} (hz : 0 ≤ z) : (re z : K) = z :=
  re_eq_self_of_im_eq_zero (nonneg_iff.1 hz).2

/-- A scalar has real part equal to its norm exactly when it is nonnegative: the `RCLike`
counterpart of `Complex.re_eq_norm`. -/
@[simp]
theorem re_eq_norm {z : K} : re z = ‖z‖ ↔ 0 ≤ z := by
  refine ⟨fun h => ?_, fun hz => (congrArg re (norm_of_nonneg' hz)).symm.trans (ofReal_re _)⟩
  rw [norm_le_re_iff_eq_norm.1 h.ge]
  exact ofReal_nonneg.2 (norm_nonneg z)

/-- A positive scalar in an `RCLike` field is the square of a positive real number. -/
theorem exists_ofReal_mul_self_eq_of_pos {z : K} (hz : 0 < z) :
    ∃ c : ℝ, 0 < c ∧ (c : K) * (c : K) = z := by
  have hre := (pos_iff.mp hz).1
  refine ⟨√(re z), Real.sqrt_pos.2 hre, ?_⟩
  rw [← ofReal_mul, Real.mul_self_sqrt hre.le, re_eq_self_of_nonneg hz.le]

end ComplexOrder

/-- Division by the conjugate squares the normalized scalar `z / ‖z‖`, including at zero. -/
theorem div_conj_eq_div_norm_sq (z : K) : z / conj z = (z / (‖z‖ : K)) ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [div_pow, ← RCLike.mul_conj]
    field_simp

/-- The phase `ω = z / |z|` of a nonzero scalar `z` has `conj ω * ω = 1`. -/
theorem star_inv_norm_smul_mul_self {z : K} (hz : z ≠ 0) :
    star (‖z‖⁻¹ • z) * (‖z‖⁻¹ • z) = 1 := by
  have : ((‖z‖ : ℝ) : K) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [real_smul_eq_coe_mul, star_mul', mul_mul_mul_comm, star_def, conj_ofReal, conj_mul]
  push_cast
  field_simp

/-- The phase `ω = z / |z|` of a nonzero scalar `z` has `conj ω * z = |z|`. -/
theorem star_inv_norm_smul_mul {z : K} (hz : z ≠ 0) : star (‖z‖⁻¹ • z) * z = (‖z‖ : K) := by
  have : ((‖z‖ : ℝ) : K) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [real_smul_eq_coe_mul, star_mul', mul_assoc, star_def, conj_ofReal, conj_mul]
  push_cast
  field_simp

/-- The phase `ω = z / |z|` of a nonzero scalar `z` has `conj z * ω = |z|`. -/
theorem star_mul_inv_norm_smul {z : K} (hz : z ≠ 0) : star z * (‖z‖⁻¹ • z) = (‖z‖ : K) := by
  rw [← star_star (‖z‖⁻¹ • z), ← star_mul, star_inv_norm_smul_mul hz, star_def, conj_ofReal]

/-- On an `RCLike`-module whose addition and real scalar multiplication are jointly continuous,
continuous multiplication by constant `K`-scalars upgrades to joint continuity of `K`-scalar
multiplication. -/
theorem continuousSMul_of_continuousConstSMul {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] [Module ℝ M] [ContinuousSMul ℝ M] [Module K M] [IsScalarTower ℝ K M]
    [ContinuousConstSMul K M] : ContinuousSMul K M := by
  refine ⟨Continuous.congr (f := fun p : K × M ↦ re p.1 • p.2 + im p.1 • (I • p.2))
    (((continuous_re.comp continuous_fst).smul continuous_snd).add
      ((continuous_im.comp continuous_fst).smul
        ((continuous_const_smul (I : K)).comp continuous_snd)))
    fun p ↦ ?_⟩
  conv_rhs => rw [← re_add_im p.1]
  rw [add_smul, mul_smul, algebraMap_smul K (re p.1), algebraMap_smul K (im p.1)]

/-- The real part of any point in the open ball `Metric.ball z₀ δ` lies in
`Set.Ioo (re z₀ - δ) (re z₀ + δ)`. -/
theorem re_mem_Ioo_of_mem_ball {z z₀ : K} {δ : ℝ} (hz : z ∈ Metric.ball z₀ δ) :
    re z ∈ Set.Ioo (re z₀ - δ) (re z₀ + δ) := by
  simpa only [Real.ball_eq_Ioo, NNReal.coe_one, one_mul] using
    lipschitzWith_one_re.mapsTo_ball one_ne_zero z₀ δ hz

/-- Off the real axis, the real part of `z⁻¹` is at most `(2 * |im z|)⁻¹`. -/
theorem inv_re_le_two_mul_abs_im_inv {z : K} (hz : im z ≠ 0) :
    re z⁻¹ ≤ (2 * |im z|)⁻¹ := by
  have : 0 < |im z| := abs_pos.2 hz
  have : 0 < re z * re z + im z * im z :=
    add_pos_of_nonneg_of_pos (mul_self_nonneg (re z)) (mul_self_pos.2 hz)
  rw [inv_re, normSq_apply, div_le_iff₀ this, le_inv_mul_iff₀ (by positivity)]
  nlinarith [sq_nonneg (re z - |im z|), sq_abs (im z)]

/-- On `closedBall z₀ r`, the real part differs from `re z₀` by at most `r`. -/
theorem abs_re_sub_le_of_mem_closedBall {z z₀ : K} {r : ℝ}
    (hz : z ∈ Metric.closedBall z₀ r) : |re z - re z₀| ≤ r := by
  simpa only [← map_sub] using (abs_re_le_norm (z - z₀)).trans (by simpa [dist_eq_norm] using hz)

/-- On `closedBall z₀ r`, the imaginary part differs from `im z₀` by at most `r`. -/
theorem abs_im_sub_le_of_mem_closedBall {z z₀ : K} {r : ℝ}
    (hz : z ∈ Metric.closedBall z₀ r) : |im z - im z₀| ≤ r := by
  simpa only [← map_sub] using (abs_im_le_norm (z - z₀)).trans (by simpa [dist_eq_norm] using hz)

/-- On `closedBall z₀ r`, the norm of `z` is at most `|re z₀| + |im z₀| + r`. -/
theorem norm_le_abs_re_add_abs_im_add_of_mem_closedBall {z z₀ : K} {r : ℝ}
    (hz : z ∈ Metric.closedBall z₀ r) : ‖z‖ ≤ |re z₀| + |im z₀| + r :=
  (norm_le_of_mem_closedBall hz).trans (add_le_add_left (norm_le_abs_re_add_abs_im z₀) r)

/-- If `|re z - re w| + |im z - im w| ≤ r`, then `z ∈ Metric.closedBall w r`. -/
theorem mem_closedBall_of_abs_re_sub_add_abs_im_sub_le {z w : K} {r : ℝ}
    (h : |re z - re w| + |im z - im w| ≤ r) : z ∈ Metric.closedBall w r := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_abs_re_add_abs_im (z - w)).trans (by simpa [map_sub] using h)

/-- Two scalars with the same imaginary part differ by the real cast of the difference of their
real parts. -/
theorem sub_eq_ofReal_re_sub_of_im_eq {z w : K} (h : im z = im w) :
    z - w = ((re z - re w : ℝ) : K) :=
  RCLike.ext (by simp) (by simp [h])

/-- For nonnegative weights `w` on real points `ρ ∈ S` (`im ρ = 0`) satisfying
`0 < σ - re ρ ≤ D`, the weighted reciprocal sum `∑ ρ ∈ S, w ρ * re (((σ : K) - ρ)⁻¹)` is at
least `(∑ ρ ∈ S, w ρ) * D⁻¹`. -/
theorem sum_mul_inv_le_sum_mul_re_sub_inv {S : Finset K} {w : K → ℝ} {σ D : ℝ}
    (hw : ∀ ρ ∈ S, 0 ≤ w ρ) (hρ : ∀ ρ ∈ S, im ρ = 0 ∧ 0 < σ - re ρ ∧ σ - re ρ ≤ D) :
    (∑ ρ ∈ S, w ρ) * D⁻¹ ≤ ∑ ρ ∈ S, w ρ * re (((σ : K) - ρ)⁻¹) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ hρS ↦ ?_
  obtain ⟨him, hpos, hle⟩ := hρ ρ hρS
  have hdiff : (σ : K) - ρ = ((σ - re ρ : ℝ) : K) := by
    simpa using sub_eq_ofReal_re_sub_of_im_eq (z := (σ : K)) (w := ρ) (by simp [him])
  rw [hdiff, ← ofReal_inv, ofReal_re]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hle) (hw ρ hρS)

/-- For a real point `σ` at distance at least `δ > 0` right of `re z` and a real point `σ' ≥ σ`
with `σ' - σ ≤ κ δ`, `re (σ' - z)⁻¹` is at least `re (σ - z)⁻¹ / (1 + κ) ^ 2`. -/
theorem re_sub_inv_le_sq_mul_re_sub_inv {δ κ σ σ' : ℝ} {z : K} (hδ : 0 < δ)
    (hgap : δ ≤ σ - re z) (hσσ' : σ ≤ σ') (hσ' : σ' - σ ≤ κ * δ) :
    re (((σ : K) - z)⁻¹) ≤ (1 + κ) ^ 2 * re (((σ' : K) - z)⁻¹) := by
  have key (t : ℝ) : re (((t : K) - z)⁻¹) = (t - re z) / ((t - re z) ^ 2 + im z ^ 2) := by
    rw [inv_re, normSq_apply]
    simp only [map_sub, ofReal_re, ofReal_im]
    ring
  rw [key, key]
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ κ * δ) hδ
  have hu : σ - re z ≤ σ' - re z := by linarith
  have hA : 0 < (σ - re z) ^ 2 + im z ^ 2 := by nlinarith [sq_nonneg (im z)]
  have hA' : 0 < (σ' - re z) ^ 2 + im z ^ 2 := by nlinarith [sq_nonneg (im z)]
  rw [mul_div_assoc', div_le_div_iff₀ hA hA']
  have h₀ : σ' - re z ≤ (1 + κ) * (σ - re z) := by nlinarith
  have h₁ : (σ' - re z) ^ 2 ≤ ((1 + κ) * (σ - re z)) ^ 2 := pow_le_pow_left₀ (by linarith) h₀ 2
  have h₂ : im z ^ 2 ≤ (1 + κ) ^ 2 * im z ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
  have hsq : (σ' - re z) ^ 2 + im z ^ 2 ≤ (1 + κ) ^ 2 * ((σ - re z) ^ 2 + im z ^ 2) := by
    rw [mul_pow] at h₁
    linarith
  calc (σ - re z) * ((σ' - re z) ^ 2 + im z ^ 2)
      ≤ (σ' - re z) * ((1 + κ) ^ 2 * ((σ - re z) ^ 2 + im z ^ 2)) :=
        mul_le_mul hu hsq hA'.le (by linarith)
    _ = (1 + κ) ^ 2 * (σ' - re z) * ((σ - re z) ^ 2 + im z ^ 2) := by ring

/-- The real part of a scalar falls short of `1` by at most its distance to `1`. -/
theorem one_sub_re_le_norm_sub_one (z : K) : 1 - re z ≤ ‖z - 1‖ := by
  simpa [norm_sub_rev] using re_le_norm (1 - z)

/-- **The law of cosines** in the triangle `0, 1, z`:
`‖1 - z‖ ^ 2 = 1 - 2 * re z + ‖z‖ ^ 2`. -/
theorem norm_one_sub_sq (z : K) : ‖1 - z‖ ^ 2 = 1 - 2 * re z + ‖z‖ ^ 2 := by
  have h := normSq_sub 1 z
  simp only [normSq_eq_def', one_mul, conj_re, norm_one] at h
  linarith

/-- For `z` in the closed unit ball, `‖1 - z‖ ^ 2 ≤ 2 * (1 - re z)`, with equality when
`‖z‖ = 1`. -/
theorem norm_one_sub_sq_le {z : K} (hz : ‖z‖ ≤ 1) : ‖1 - z‖ ^ 2 ≤ 2 * (1 - re z) := by
  have hz2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  linarith [norm_one_sub_sq z]

/-- Two scalars in an `RCLike` field are equal if they have the same real part and their products
with `RCLike.I` also have the same real part. Over `ℝ` the second hypothesis is `0 = 0`; over `ℂ`
it equates the imaginary parts via `re (I * z) = -im z`. -/
theorem ext_of_re_eq_of_re_I_mul_eq {z w : K} (hre : re z = re w)
    (him : re (I * z) = re (I * w)) : z = w := by
  refine ext hre (neg_inj.mp ?_)
  simpa only [I_mul_re] using him

/-- **The `I`-test.** Two `K`-homogeneous maps `f` and `g` take the same value at `v` when their
real parts agree both at `v` and at `(I : K) • v`. Over `ℂ`, testing `I • v` supplies the imaginary
part; a single real-part equality does not suffice (`f 1 = I`, `g 1 = 0` has `re (f 1) = 0`). -/
theorem apply_eq_of_re_eq_of_re_I_smul_eq {V F G : Type*} [SMul K V]
    [FunLike F V K] [MulActionHomClass F K V K] [FunLike G V K] [MulActionHomClass G K V K]
    {f : F} {g : G} {v : V} (hre : re (f v) = re (g v))
    (him : re (f ((I : K) • v)) = re (g ((I : K) • v))) : f v = g v := by
  refine ext_of_re_eq_of_re_I_mul_eq hre ?_
  simpa only [map_smul, smul_eq_mul] using him

/-- Taking the real part of a cast real number gives it back, as continuous `ℝ`-linear maps. -/
@[simp]
theorem reCLM_comp_ofRealCLM : (reCLM (K := K)).comp ofRealCLM = ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp

/-- Taking the imaginary part of a cast real number gives zero, as continuous `ℝ`-linear maps. -/
@[simp]
theorem imCLM_comp_ofRealCLM : (imCLM (K := K)).comp ofRealCLM = 0 := by
  ext
  simp

/-- **The `ℓ¹` norm from phases in a dense set.** If `‖∑ᵢ cᵢ aᵢ‖ ≤ M` for all finite families of
coefficients `cᵢ` from a set `D` whose closure contains the closed unit ball, then
`∑ᵢ ‖aᵢ‖ ≤ M`. -/
theorem sum_norm_le_of_forall_norm_sum_mul_le {ι : Type*} [Fintype ι] {D : Set K}
    (hD : Metric.closedBall (0 : K) 1 ⊆ closure D) {a : ι → K} {M : ℝ}
    (h : ∀ c : ι → K, (∀ i, c i ∈ D) → ‖∑ i, c i * a i‖ ≤ M) : ∑ i, ‖a i‖ ≤ M := by
  -- The phases `conj aᵢ / |aᵢ|` lie in the closure of the families with coefficients in `D`.
  set b : ι → K := fun i => conj (a i) / (‖a i‖ : K)
  have hP : IsClosed {c : ι → K | ‖∑ i, c i * a i‖ ≤ M} :=
    isClosed_le (by fun_prop) continuous_const
  have hb : b ∈ closure (Set.pi Set.univ fun _ : ι => D) := by
    rw [closure_pi_set]
    refine fun i _ => hD (mem_closedBall_zero_iff.2 ?_)
    rcases eq_or_ne (a i) 0 with h | h
    · simp [b, h]
    · simp [b, h]
  have hbP := closure_minimal (fun c (hc : c ∈ Set.pi Set.univ fun _ : ι => D) =>
    h c fun i => hc i (Set.mem_univ _)) hP hb
  have hba (i : ι) : b i * a i = (‖a i‖ : K) := by
    rcases eq_or_ne (a i) 0 with h | h
    · simp [b, h]
    · have : (‖a i‖ : K) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
      simp only [b, div_mul_eq_mul_div, conj_mul]
      field_simp
  simpa only [Set.mem_ofPred_eq, hba, ← ofReal_sum, norm_ofReal,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (a i))] using hbP

/-- If `‖z‖ ≤ c * a * b` for reals `a` and `b`, then `z` is recovered from `z / (a * b)`, also
when `a * b = 0`, since `z = 0` then. -/
theorem mul_div_mul_mul_cancel_of_norm_le {z : K} {c a b : ℝ} (h : ‖z‖ ≤ c * a * b) :
    (a : K) * (z / ((a : K) * (b : K))) * (b : K) = z := by
  rw [mul_right_comm (a : K)]
  refine mul_div_cancel_of_imp' fun hab ↦ norm_le_zero_iff.1 (h.trans_eq ?_)
  rw [← ofReal_mul, ofReal_eq_zero] at hab
  rw [mul_assoc, hab, mul_zero]

/-- If `‖z‖ ≤ c * a * b` for reals `a` and `b`, then `‖z / (a * b)‖ ≤ |c|`. -/
theorem norm_div_mul_le_abs_of_norm_le {z : K} {c a b : ℝ} (h : ‖z‖ ≤ c * a * b) :
    ‖z / ((a : K) * (b : K))‖ ≤ |c| := by
  rw [norm_div, ← ofReal_mul, norm_ofReal]
  refine div_le_of_le_mul₀ (abs_nonneg _) (abs_nonneg c) ?_
  calc ‖z‖ ≤ c * (a * b) := h.trans_eq (mul_assoc c a b)
    _ ≤ |c * (a * b)| := le_abs_self _
    _ = |c| * |a * b| := abs_mul _ _

/-- The `ℝ`-linear equivalence between self-adjoint elements of an `RCLike` field and `ℝ`. -/
def selfAdjointEquiv (K : Type*) [RCLike K] : selfAdjoint K ≃ₗ[ℝ] ℝ where
  toFun x := re x.val
  invFun r := ⟨(r : K), by rw [selfAdjoint.mem_iff, star_def, conj_ofReal]⟩
  left_inv x := Subtype.ext (conj_eq_iff_re.mp x.property)
  right_inv r := ofReal_re r
  map_add' x y := map_add re x.val y.val
  map_smul' r x := by simp [smul_re]

@[simp]
theorem selfAdjointEquiv_apply (x : selfAdjoint K) :
    selfAdjointEquiv K x = re x.val := by
  rfl

@[simp]
theorem coe_selfAdjointEquiv_symm_apply (r : ℝ) :
    ((selfAdjointEquiv K).symm r : K) = (r : K) := by
  rfl

/-- The self-adjoint elements of an `RCLike` field form a `1`-dimensional real vector space. -/
theorem finrank_selfAdjoint (K : Type*) [RCLike K] :
    Module.finrank ℝ (selfAdjoint K) = 1 := by
  rw [(selfAdjointEquiv K).finrank_eq, Module.finrank_self]

end RCLike

namespace TauCeti

open ComplexConjugate

/-- A scalar times its conjugate is `1` exactly when the scalar has norm `1`. -/
@[simp]
theorem RCLike.mul_conj_eq_one_iff {K : Type*} [RCLike K] {z : K} :
    z * conj z = 1 ↔ ‖z‖ = 1 := by
  rw [RCLike.mul_conj]
  norm_cast
  exact pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero

/-- A scalar is unitary exactly when it has norm `1`. -/
theorem RCLike.mem_unitary_iff_norm_eq_one {K : Type*} [RCLike K] {z : K} :
    z ∈ unitary K ↔ ‖z‖ = 1 := by
  rw [Unitary.mem_iff_self_mul_star, RCLike.star_def, RCLike.mul_conj_eq_one_iff]

end TauCeti
