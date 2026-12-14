/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.OrderStatistic.Ranks
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.Independence.InfinitePi

/-!
# The expected maximum of independent Gaussians

Let `g₁, …, gₘ` be independent standard Gaussian random variables. Their largest absolute value
grows like `√(log m)` in expectation. This file proves the lower bound

`√(log m) / 32 ≤ 𝔼 max_j |g_j|`

(`TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_abs`), and in particular the bound
`(1 / 100) √(log m)`. The constant is not optimal.

Lower bounds of this kind measure the average norm on the Euclidean sphere of a finite-dimensional
normed space that has many unit vectors of large norm, which is the input to the logarithmic
dimension bound in Dvoretzky's theorem.

The proof uses a single level `s = √(log m) / 4`. Each `|g_j|` exceeds `s` with probability at
least `p = φ(s + 1)`, where `φ` is the standard Gaussian density
(`TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal`), and
`m p ≥ 1 / 7` by the choice of `s`. By independence the maximum is at most `s` with probability
`(1 - p) ^ m ≤ exp (-m p) ≤ 7 / 8` (`TauCeti.Probability.measureReal_setOf_max_le_iid`), so
Markov's inequality gives `𝔼 max_j |g_j| ≥ s / 8`.

For the coordinates of the standard Gaussian on `EuclideanSpace ℝ ι`, the file also bounds the
expected maximum without absolute values: it is at least `1 / √π` for two or more coordinates
(`TauCeti.Probability.inv_sqrt_pi_le_integral_sup'_stdGaussian`, an equality for two), and at least
`√(log m) / 110` (`TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_stdGaussian`). The latter
combines `√(log m) / 32 ≤ 𝔼 max_j |g_j|` with `𝔼 max_j |g_j| ≤ 2 𝔼 max_j g_j + 𝔼 |g_1|`, which
holds because `max_j (-g_j)` has the same law as `max_j g_j`.

The location of the maximum is uniform: each coordinate of the standard Gaussian on
`EuclideanSpace ℝ ι` is the strict maximum with probability `1 / m`
(`TauCeti.Probability.measureReal_stdGaussian_forall_ne_lt`), because the coordinates are an
i.i.d. sample with null singletons, whose ranks are uniform.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Lemma 13.3.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Nonempty ι] {P : Measure Ω}
  {g : ι → Ω → ℝ}

/-- At the level `s = √(log m) / 4`, the standard Gaussian density at `s + 1` is at least
`1 / (7 m)`. -/
private theorem one_div_seven_le_mul_gaussianPDFReal {m : ℝ} (hm : 1 ≤ m) :
    1 / 7 ≤ m * gaussianPDFReal 0 1 (√(Real.log m) / 4 + 1) := by
  set s := √(Real.log m) / 4 with hs
  have hs2 : s ^ 2 = Real.log m / 16 := by
    rw [hs, div_pow, Real.sq_sqrt (Real.log_nonneg hm)]
    norm_num
  -- `(s + 1) ^ 2 / 2 ≤ s ^ 2 + 1 ≤ log m + 1`, so the density is at least `e⁻¹ / (√(2π) m)`.
  have hexp : rexp (-1) / m ≤ rexp (-((s + 1) ^ 2 / 2)) := by
    rw [div_eq_mul_inv, ← Real.exp_log (zero_lt_one.trans_le hm), ← Real.exp_neg,
      ← Real.exp_add, Real.exp_le_exp]
    nlinarith [Real.log_nonneg hm, sq_nonneg (s - 1)]
  have hπ : √(2 * π) ≤ 2.51 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have hc : 1 / 7 ≤ (√(2 * π))⁻¹ * rexp (-1) := by
    rw [Real.exp_neg, ← mul_inv, one_div]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.sqrt_nonneg (2 * π)]
  calc 1 / 7 ≤ (√(2 * π))⁻¹ * rexp (-1) := hc
    _ = m * ((√(2 * π))⁻¹ * (rexp (-1) / m)) := by field_simp
    _ ≤ m * gaussianPDFReal 0 1 (s + 1) := by
      rw [gaussianPDFReal_zero_one]
      gcongr

/-- The maximum of the absolute values of `m` independent standard Gaussian random variables is
at most `√(log m) / 4` with probability at most `7 / 8`. -/
theorem measureReal_sup'_abs_le_sqrt_log_card_div_four_le (hindep : iIndepFun g P)
    (hlaw : ∀ i, HasLaw (g i) (gaussianReal 0 1) P) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i => |g i ω|) ≤
      √(Real.log (Fintype.card ι)) / 4} ≤ 7 / 8 := by
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  set s : ℝ := √(Real.log m) / 4
  set p : ℝ := gaussianPDFReal 0 1 (s + 1)
  have hmp : 1 / 7 ≤ m * p :=
    one_div_seven_le_mul_gaussianPDFReal (by rw [hm]; exact_mod_cast Fintype.card_pos)
  have hq : cdf ((gaussianReal 0 1).map fun x => |x|) s ≤ 1 - p := by
    rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
    linarith [gaussianPDFReal_add_one_le_measureReal_map_abs_Ioi (s := s) (by positivity)]
  have h7 : rexp (-(1 / 7)) ≤ 7 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1 / 7 : ℝ)]
  -- The absolute values `|g i|` are independent with a common law, so the maximum is at most `s`
  -- with probability `cdf ^ m ≤ (1 - p) ^ m ≤ exp (-m p)`.
  calc _ = cdf ((gaussianReal 0 1).map fun x => |x|) s ^ Fintype.card ι :=
        measureReal_setOf_max_le_iid (hindep.comp (fun _ => abs) fun _ => measurable_abs)
          (fun i => (hasLaw_map measurable_abs.aemeasurable).comp (hlaw i)) s
    _ ≤ rexp (-p) ^ Fintype.card ι :=
        pow_le_pow_left₀ (cdf_nonneg _ s) (hq.trans (Real.one_sub_le_exp_neg p)) _
    _ = rexp (-(m * p)) := by rw [← Real.exp_natCast_mul, hm, mul_neg]
    _ ≤ 7 / 8 := (Real.exp_le_exp.2 (neg_le_neg hmp)).trans h7

/-- The expected maximum of the absolute values of `m` independent standard Gaussian random
variables is at least `√(log m) / 32`. -/
theorem sqrt_log_card_div_le_integral_sup'_abs (hindep : iIndepFun g P)
    (hlaw : ∀ i, HasLaw (g i) (gaussianReal 0 1) P) :
    √(Real.log (Fintype.card ι)) / 32 ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => |g i ω|) ∂P := by
  have _ : IsProbabilityMeasure P := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure
  set s : ℝ := √(Real.log (Fintype.card ι)) / 4 with hs
  set M : Ω → ℝ := fun ω => Finset.univ.sup' Finset.univ_nonempty fun i => |g i ω|
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω => (abs_nonneg _).trans
    (Finset.le_sup' (fun i => |g i ω|) (Finset.mem_univ (Classical.arbitrary ι)))
  -- The maximum is at least `s` with probability at least `1 / 8`.
  have hge : 1 / 8 ≤ P.real {ω | s ≤ M ω} := by
    have h := measureReal_union_le (μ := P) {ω | M ω ≤ s} {ω | s ≤ M ω}
    rw [show {ω | M ω ≤ s} ∪ {ω | s ≤ M ω} = univ from
      eq_univ_of_forall fun ω => le_total (M ω) s, probReal_univ] at h
    linarith [measureReal_sup'_abs_le_sqrt_log_card_div_four_le hindep hlaw]
  -- Markov's inequality for the integrable, nonnegative maximum.
  have hint : Integrable M P := integrable_finset_sup' _ fun i _ =>
    ((hlaw i).integrable IsGaussian.integrable_id).abs
  calc √(Real.log (Fintype.card ι)) / 32 = s * (1 / 8) := by rw [hs]; ring
    _ ≤ s * P.real {ω | s ≤ M ω} := by gcongr
    _ ≤ ∫ ω, M ω ∂P := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hM0) hint s

end TauCeti.Probability

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- Under the standard Gaussian, the maximum of the coordinates is integrable. -/
private theorem integrable_sup'_stdGaussian [Nonempty ι] :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
  integrable_finset_sup' _ fun i _ ↦ IsGaussian.integrable_id.eval_piLp i

/-- The expected maximum of the coordinates is at least the mean of one coordinate, `0`. -/
private theorem integral_sup'_stdGaussian_nonneg [Nonempty ι] :
    0 ≤ ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
      ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  -- The coordinate `x i` has mean zero: the case `m = 0`, `S = 1` of the multivariate mean.
  have h := integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ ι) 1 i
  rw [multivariateGaussian_zero_one, PiLp.zero_apply] at h
  rw [← h]
  exact integral_mono (IsGaussian.integrable_id.eval_piLp i) integrable_sup'_stdGaussian
    fun x ↦ Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)

/-- Under the standard Gaussian, the expected maximum of the absolute values of the coordinates is
at most twice the expected maximum of the coordinates plus `E |g| = √(2 / π)`. -/
private theorem integral_sup'_abs_le_stdGaussian [Nonempty ι] :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      2 * ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
          ∂stdGaussian (EuclideanSpace ℝ ι) + √(2 / π) := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let M (x : EuclideanSpace ℝ ι) := Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i
  let N (x : EuclideanSpace ℝ ι) := Finset.univ.sup' Finset.univ_nonempty fun i ↦ -x i
  have hM : Integrable M μ := integrable_sup'_stdGaussian
  have hN : Integrable N μ :=
    integrable_finset_sup' _ fun i _ ↦ (IsGaussian.integrable_id.eval_piLp (f := id) i).neg
  have hA : Integrable (fun x : EuclideanSpace ℝ ι ↦ |x i₀|) μ :=
    (IsGaussian.integrable_id.eval_piLp i₀).abs
  -- The maximum of `-x i` has the law of the maximum of `x i`, since `-x` is standard Gaussian.
  have hNM : ∫ x, N x ∂μ = ∫ x, M x ∂μ := by
    simpa [M, N] using (LinearIsometryEquiv.neg ℝ).integral_comp_stdGaussian M
  -- The coordinate `x i₀` is standard normal, of mean absolute value `√(2 / π)`.
  have habs : ∫ x, |x i₀| ∂μ = √(2 / π) := by
    simpa [EuclideanSpace.inner_single_left] using
      integral_abs_inner_stdGaussian (EuclideanSpace.single i₀ (1 : ℝ))
  have hsum : ∫ x, M x + N x + |x i₀| ∂μ = 2 * ∫ x, M x ∂μ + √(2 / π) := by
    rw [integral_add (hM.fun_add hN) hA, integral_add hM hN, hNM, habs]
    ring
  -- Pointwise, `|x i| ≤ M x + N x + |x i₀|`, because `M x + |x i₀|` and `N x + |x i₀|` are
  -- nonnegative.
  have hpt (x : EuclideanSpace ℝ ι) :
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) ≤ M x + N x + |x i₀| := by
    have hM (i : ι) : x i ≤ M x := Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)
    have hN (i : ι) : -x i ≤ N x := Finset.le_sup' (fun j ↦ -x j) (Finset.mem_univ i)
    refine Finset.sup'_le _ _ fun i _ ↦ abs_le'.2 ⟨?_, ?_⟩
    · linarith [hM i, hN i₀, le_abs_self (x i₀)]
    · linarith [hN i, hM i₀, neg_le_abs (x i₀)]
  rw [← hsum]
  exact integral_mono
    (integrable_finset_sup' _ fun i _ ↦ (IsGaussian.integrable_id.eval_piLp i).abs)
    ((hM.add hN).add hA) hpt

/-- **The expected maximum of two or more independent standard Gaussians** is at least `1 / √π`,
the expected maximum of two of them. -/
theorem inv_sqrt_pi_le_integral_sup'_stdGaussian [Nontrivial ι] :
    (√π)⁻¹ ≤ ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
      ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single i 1 - EuclideanSpace.single j 1
  have hv : ‖v‖ = √2 := by
    rw [← sqrt_sq (norm_nonneg v), ← real_inner_self_eq_norm_sq]
    simp only [v, inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left, map_one,
      one_mul, PiLp.single_apply, hij, hij.symm]
    norm_num
  -- The increment `x i - x j` has law `N(0, 2)`, of mean absolute value `√(2 / π) * √2 = 2 / √π`.
  have habs : ∫ x, |x i - x j| ∂μ = 2 * (√π)⁻¹ := by
    have h := integral_abs_inner_stdGaussian v
    simp only [v, inner_sub_left, EuclideanSpace.inner_single_left, map_one, one_mul] at h
    rw [h, hv, sqrt_div' 2 pi_pos.le]
    -- Clearing denominators leaves `√2 ^ 2 = 2`.
    field_simp
    exact sq_sqrt zero_le_two
  have hi : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i) μ := IsGaussian.integrable_id.eval_piLp i
  have hj : Integrable (fun x : EuclideanSpace ℝ ι ↦ x j) μ := IsGaussian.integrable_id.eval_piLp j
  have hd : Integrable (fun x : EuclideanSpace ℝ ι ↦ |x i - x j|) μ := (hi.sub hj).abs
  -- Since `x i` and `x j` have mean zero, `𝔼 (x i + x j + |x i - x j|) = 2 / √π`.
  have hmean (k : ι) : ∫ x, x k ∂μ = 0 := by
    simpa [μ] using integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ ι) 1 k
  have hsum : ∫ x, x i + x j + |x i - x j| ∂μ = 2 * (√π)⁻¹ := by
    rw [integral_add (hi.fun_add hj) hd, integral_add hi hj, hmean, hmean, habs, zero_add,
      zero_add]
  -- Pointwise, `x i + x j + |x i - x j| = 2 max (x i) (x j)` is at most twice the maximum.
  have hpt (x : EuclideanSpace ℝ ι) :
      x i + x j + |x i - x j| ≤ 2 * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) := by
    have hi : x i ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) :=
      Finset.le_sup' (fun k ↦ x k) (Finset.mem_univ i)
    have hj : x j ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) :=
      Finset.le_sup' (fun k ↦ x k) (Finset.mem_univ j)
    rcases abs_cases (x i - x j) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hmono : 2 * (√π)⁻¹ ≤
      2 * ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) ∂μ := by
    rw [← hsum, ← integral_const_mul]
    exact integral_mono ((hi.add hj).add hd)
      (integrable_sup'_stdGaussian.const_mul 2) hpt
  linarith

/-- **The expected maximum of independent standard Gaussians.** For `n ≥ 1` coordinates, the
expected maximum under the standard Gaussian is at least `√(log n) / 110`. -/
theorem sqrt_log_card_div_le_integral_sup'_stdGaussian [Nonempty ι] :
    √(Real.log (Fintype.card ι)) / 110 ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rcases subsingleton_or_nontrivial ι with hι | hι
  · have hcard : Fintype.card ι = 1 := le_antisymm (Fintype.card_le_one_iff_subsingleton.2 hι)
      Fintype.card_pos
    simpa [hcard] using integral_sup'_stdGaussian_nonneg (ι := ι)
  -- The coordinates are independent standard Gaussians, so `√(log n) / 32 ≤ E maxᵢ |xᵢ|`.
  have habs : √(Real.log (Fintype.card ι)) / 32 ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
      (Continuous.aestronglyMeasurable (by fun_prop))]
    exact sqrt_log_card_div_le_integral_sup'_abs
      (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
      (fun i ↦ (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw)
  have hle := integral_sup'_abs_le_stdGaussian (ι := ι)
  have hpi := inv_sqrt_pi_le_integral_sup'_stdGaussian (ι := ι)
  set M := ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
    ∂stdGaussian (EuclideanSpace ℝ ι)
  have hM : 0 ≤ M := (inv_nonneg.2 (sqrt_nonneg π)).trans hpi
  have hsqrt2 : √2 ≤ 23 / 16 := by
    rw [sqrt_le_left (by norm_num)]
    norm_num
  -- With `M = E maxᵢ xᵢ ≥ 1 / √π`, the summand `√(2 / π) = √2 / √π` is at most `(23 / 16) M`, so
  -- `√(log n) / 32 ≤ E maxᵢ |xᵢ| ≤ 2 M + √(2 / π) ≤ (55 / 16) M`, and `32 * 55 / 16 = 110`.
  have h2 : √(2 / π) ≤ 23 / 16 * M := by
    rw [sqrt_div' _ pi_pos.le, div_eq_mul_inv]
    calc √2 * (√π)⁻¹ ≤ √2 * M := mul_le_mul_of_nonneg_left hpi (sqrt_nonneg 2)
      _ ≤ 23 / 16 * M := mul_le_mul_of_nonneg_right hsqrt2 hM
  linarith


/-- **Each coordinate is the strict maximum with equal probability.** For a standard Gaussian
vector indexed by a finite type `ι`, the coordinate `j` exceeds every other coordinate with
probability `1 / card ι`. -/
theorem measureReal_stdGaussian_forall_ne_lt (j : ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {z | ∀ i ≠ j, z i < z j} =
      (Fintype.card ι : ℝ)⁻¹ := by
  classical
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  set n := Fintype.card ι
  let e := Fintype.equivFin ι
  set k := e j
  let S := {y : Fin n → ℝ | ∀ i ≠ k, y i < y k}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ measurableSet_lt (by fun_prop) (by fun_prop)
  -- Relabel the coordinates by `Fin n` and read the standard Gaussian as a product measure.
  have hpre : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm) ⁻¹' {z | ∀ i ≠ j, z i < z j} =
      WithLp.ofLp ⁻¹' S := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, S, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, Equiv.symm_symm]
    exact e.forall_congr fun {i} ↦ by simp [k]
  rw [← (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).measurePreserving_stdGaussian
    |>.measureReal_preimage (s := {z | ∀ i ≠ j, z i < z j}) ?_, hpre,
    ← map_pi_eq_stdGaussian, map_measureReal_apply (by fun_prop) (hS.preimage (by fun_prop))]
  · change (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real S = _
    -- Almost surely the coordinates are distinct, so `k` is the strict maximum exactly when its
    -- rank is `n`, and the rank of `k` is uniform on `{1, …, n}`.
    have hrank : ∀ᵐ y ∂Measure.pi fun _ : Fin n ↦ gaussianReal 0 1,
        S.indicator 1 y = if rank y k = n then (1 : ℝ) else 0 := by
      filter_upwards [ae_injective_pi fun _ : Fin n ↦ gaussianReal 0 1] with y hy
      have : rank y k = n ↔ y ∈ S := by
        rw [rank_def]
        conv_lhs => rhs; rw [← Finset.card_fin n]
        simp only [Finset.card_filter_eq_iff, Finset.mem_univ, true_imp_iff, S, mem_ofPred_eq]
        refine ⟨fun h i hi ↦ (h i).lt_of_ne (hy.ne hi), fun h i ↦ ?_⟩
        rcases eq_or_ne i k with rfl | hi
        exacts [le_rfl, (h i hi).le]
      simp [this, indicator_apply]
    rw [← integral_indicator_one hS, integral_congr_ae hrank,
      (gaussianReal 0 1).integral_rank_apply (fun r ↦ if r = n then 1 else 0) k]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos k).ne'
    simp [n, hm]
  · simp only [ofPred_forall]
    exact (MeasurableSet.iInter fun i ↦ .iInter fun _ ↦
      measurableSet_lt (by fun_prop) (by fun_prop)).nullMeasurableSet

end TauCeti.Probability
