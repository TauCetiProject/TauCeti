/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Determinantal.GeneratingFunction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Analytic.MultiIndex.Coeff
import TauCeti.Analysis.Matrix.DeterminantBound.Hadamard
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecificLimits.SqrtFactorial
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Joint count laws of kernels

Let `K : S → S → 𝕜` be a kernel, `μ` a measure on `S` and `B 0, …, B (m - 1)` pairwise disjoint
windows with union `W`. Following Soshnikov, a *joint count law* of `K` on the windows is a
probability measure `Q` on `ℕᵐ` whose generating function on the closed unit polydisc is the
Fredholm determinant `det(I + K M_g)`, `g = ∑ⱼ (z j - 1) 1_{B j}`, written as Fredholm's series of
the kernel `-K(x, y) g(y)` with respect to `μ` restricted to `W` (`TauCeti.IsJointCountLaw`). The
joint law of the counts of a determinantal point process on pairwise disjoint bounded windows is one
(`TauCeti.IsDeterminantal.isJointCountLaw_map`), and so is the law of at most one point of a
rank-one kernel `r φ(x) conj(φ(y))` with `r ∫_W ‖φ‖² dμ ≤ 1`
(`TauCeti.isJointCountLaw_mul_mul_conj`); when `1 < r ∫_W ‖φ‖² dμ` on a single window `W` there is
none (`TauCeti.not_isJointCountLaw_mul_mul_conj`).

The Fredholm determinant `det(I + K M_g)` is a power series in `z`. For an assignment `c` of `k`
points to the windows, with `n j` points assigned to `B j`, the factor `∏ₚ (z (c p) - 1)` of the
`k`-th Fredholm term is `∏ⱼ (z j - 1) ^ n j`, whose coefficient of `z ^ a` is
`∏ⱼ (-1) ^ (n j - a j) * C(n j, a j)` (`TauCeti.hasSum_prod_pow_mul_choose_mul_prod_pow`).
Collecting these gives the *count-law coefficients* (`TauCeti.countLawCoeff`)

`∑ₖ (1 / k!) ∑_{c : Fin k → Fin m} (∏ⱼ (-1) ^ (n j - a j) * C(n j, a j)) ∫ det [K (xᵢ, xⱼ)] dμᵏ`,

the integral being over `B (c 0) × ⋯ × B (c (k - 1))`. When `μ` is finite and `K` is measurable
and bounded by `c` on a set carrying `μ`, Hadamard's inequality bounds the `k`-th term by
`(√k * 2 * m * |c| * μ(S)) ^ k / k!`, and for every `z` the double series over `k` and `a`
converges absolutely, so that `det(I + K M_g) = ∑ₐ countLawCoeff K μ B a * ∏ⱼ z j ^ a j`
(`TauCeti.hasSum_countLawCoeff_mul_prod_pow`). The identity theorem on the polydisc then shows:

* a joint count law is unique (`TauCeti.IsJointCountLaw.unique`), since a law on `ℕᵐ` is
  determined by its generating function on the closed unit polydisc;
* for a bounded measurable kernel, a joint count law gives probability
  `countLawCoeff K (μ.restrict W) B a` to the count vector `a`
  (`TauCeti.IsJointCountLaw.measureReal_singleton_eq_countLawCoeff`); for a determinantal point
  process this is the probability that `N(B j) = a j` for every `j`;
* a joint count law gives the void probability `P(N(W) = 0) = det(I - K)`
  (`TauCeti.IsJointCountLaw.measureReal_singleton_zero_eq_fredholmDet`).

The count-law coefficients are continuous in the kernel under bounded pointwise convergence
(`TauCeti.tendsto_countLawCoeff`), by dominated convergence of their series. This gives the
**convergence criterion** for joint count laws (AGZ §4.2, Soshnikov 2000): if kernels `Kᵢ`,
eventually bounded on a set carrying `μ` restricted to `W`, converge pointwise there to a
measurable `K` and have joint count laws `Qᵢ`, then `K` has a joint count law `Q`, and
`Qᵢ {a} → Q {a}` for every count vector `a`, in particular for the gap probability at `a = 0`
(`TauCeti.exists_isJointCountLaw_tendsto`; under uniform convergence,
`TendstoUniformlyOn.exists_isJointCountLaw_tendsto`; for determinantal point processes,
`TauCeti.IsDeterminantal.exists_isJointCountLaw_tendsto_measureReal`). The limit law is built
from the limits of the count-law coefficients: they are limits of probabilities, so they are
nonnegative reals, and the expansion at `z = 1` shows that they sum to `det(I - 0) = 1`. This is
how joint count laws of scaling limits arise from those of finite ensembles. Under uniform
convergence the correlation functions `det [Kᵢ (xₚ, x_q)]` also converge uniformly
(`TendstoUniformlyOn.tendstoUniformlyOn_det_submatrix`), and almost everywhere positive
semidefiniteness passes to the limit kernel (`TauCeti.IsAEPSDKernel.of_tendsto`).

## Main results

* `TauCeti.countLawCoeff`: the coefficients of `det(I + K M_g)` as a power series in `z`.
* `TauCeti.hasSum_countLawCoeff_mul_prod_pow`: the expansion of `det(I + K M_g)`.
* `TauCeti.tendsto_countLawCoeff`: continuity of the coefficients in the kernel.
* `TauCeti.IsJointCountLaw`: joint count laws of a kernel.
* `TauCeti.IsJointCountLaw.unique`,
  `TauCeti.IsJointCountLaw.measureReal_singleton_eq_countLawCoeff` and
  `TauCeti.IsJointCountLaw.measureReal_singleton_zero_eq_fredholmDet`: uniqueness, the
  probabilities of the count vectors and the void probability.
* `TauCeti.IsDeterminantal.isJointCountLaw_map`: the count laws of determinantal point processes.
* `TauCeti.fredholmDet_neg_mul_mul_conj_mul_sum_indicator`, `TauCeti.isJointCountLaw_mul_mul_conj`
  and `TauCeti.not_isJointCountLaw_mul_mul_conj`: rank-one kernels.
* `TauCeti.exists_isJointCountLaw_tendsto`, `TendstoUniformlyOn.exists_isJointCountLaw_tendsto`
  and `TauCeti.IsDeterminantal.exists_isJointCountLaw_tendsto_measureReal`: the convergence
  criterion.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §§3.4 and 4.2.
* A. Soshnikov, *Determinantal random point fields*, Russian Math. Surveys 55 (2000), Theorem 2
  and (1.28).
-/

public section

noncomputable section

open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal Finset ComplexOrder

namespace TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-! ### The expansion of `∏ₚ (z (c p) + w)` -/

/-- For an assignment `c` of `k` points to `m` windows, with `n j = #{p | c p = j}` points in
window `j`, the product `∏ₚ (z (c p) + w)` is the finite power series
`∑ₐ (∏ⱼ w ^ (n j - a j) * C(n j, a j)) * ∏ⱼ z j ^ a j`. -/
theorem hasSum_prod_pow_mul_choose_mul_prod_pow {k : ℕ} (c : Fin k → Fin m) (z : Fin m → 𝕜)
    (w : 𝕜) :
    HasSum (fun a : Fin m → ℕ ↦
      (∏ j, w ^ (#{p | c p = j} - a j) * ((#{p | c p = j}).choose (a j) : 𝕜)) *
        ∏ j, z j ^ a j)
      (∏ p, (z (c p) + w)) := by
  have hprod : ∏ p, (z (c p) + w) = ∏ j, (z j + w) ^ #{p | c p = j} := by
    rw [← Finset.prod_fiberwise' Finset.univ c fun j ↦ z j + w]
    exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_const _
  have hterm (a : Fin m → ℕ) :
      (∏ j, w ^ (#{p | c p = j} - a j) * ((#{p | c p = j}).choose (a j) : 𝕜)) *
        ∏ j, z j ^ a j =
      ∏ j, z j ^ a j * w ^ (#{p | c p = j} - a j) * ((#{p | c p = j}).choose (a j) : 𝕜) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  simp_rw [hterm, hprod, add_pow, Finset.prod_univ_sum]
  refine hasSum_sum_of_ne_finset_zero fun a ha ↦ ?_
  obtain ⟨j, hj⟩ : ∃ j, a j ∉ Finset.range (#{p | c p = j} + 1) := by
    simpa [Fintype.mem_piFinset] using ha
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hj)]
  simp

/-- The coefficients `∏ⱼ (-1) ^ (n j - a j) * C(n j, a j)` of `∏ₚ (z (c p) - 1)` have norm at most
`2 ^ k`. -/
private theorem norm_prod_neg_one_pow_mul_choose_le {k : ℕ} (c : Fin k → Fin m)
    (a : Fin m → ℕ) :
    ‖∏ j, (-1 : 𝕜) ^ (#{p | c p = j} - a j) * ((#{p | c p = j}).choose (a j) : 𝕜)‖ ≤
      2 ^ k := by
  have h := le_hasSum (hasSum_prod_pow_mul_choose_mul_prod_pow (𝕜 := ℝ) c 1 1) a
    fun _ _ ↦ by
      simp only [Pi.one_apply, one_pow, mul_one, Finset.prod_const_one]
      positivity
  simp only [one_pow, one_mul] at h
  norm_num at h
  simpa [norm_prod, norm_mul, norm_pow] using h

/-! ### Count-law coefficients -/

variable [MeasurableSpace S]

/-- The **count-law coefficients** of a kernel `K` on windows `B 0, …, B (m - 1)` with respect to
`μ`: for `a : Fin m → ℕ`, the series
`∑ₖ (1 / k!) ∑_{c : Fin k → Fin m} (∏ⱼ (-1) ^ (n j - a j) * C(n j, a j)) ∫ det [K (xᵢ, xⱼ)] dμᵏ`
over the assignments `c` of `k` points to the windows, with `n j = #{p | c p = j}` points in
window `j` and the integral over `B (c 0) × ⋯ × B (c (k - 1))`. They are the coefficients of
the Fredholm determinant `det(I + K M_g)`, `g = ∑ⱼ (z j - 1) 1_{B j}`, as a power series in `z`
(`TauCeti.hasSum_countLawCoeff_mul_prod_pow`), so, for a kernel that is measurable and bounded
on a set carrying `μ` restricted to `W = ⋃ⱼ B j`, a joint count law of `K` gives probability
`countLawCoeff K (μ.restrict W) B a` to the count vector `a`
(`TauCeti.IsJointCountLaw.measureReal_singleton_eq_countLawCoeff`). -/
def countLawCoeff (K : S → S → 𝕜) (μ : Measure S) (B : Fin m → Set S) (a : Fin m → ℕ) : 𝕜 :=
  ∑' k : ℕ, (k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m,
    (∏ j, (-1) ^ (#{p | c p = j} - a j) * ((#{p | c p = j}).choose (a j) : 𝕜)) *
      ∫ x in univ.pi fun p ↦ B (c p), ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)

theorem countLawCoeff_def (K : S → S → 𝕜) (μ : Measure S) (B : Fin m → Set S)
    (a : Fin m → ℕ) :
    countLawCoeff K μ B a = ∑' k : ℕ, (k.factorial : 𝕜)⁻¹ * ∑ c : Fin k → Fin m,
      (∏ j, (-1) ^ (#{p | c p = j} - a j) * ((#{p | c p = j}).choose (a j) : 𝕜)) *
        ∫ x in univ.pi fun p ↦ B (c p), ((Matrix.of K).submatrix x x).det
          ∂(Measure.pi fun _ ↦ μ) :=
  (rfl)

variable {K : S → S → 𝕜} {μ : Measure S} {s : Set S} {c : ℝ} {B : Fin m → Set S}

/-- The `k`-th term of the series `TauCeti.countLawCoeff`. -/
private def countLawTerm (K : S → S → 𝕜) (μ : Measure S) (B : Fin m → Set S) (a : Fin m → ℕ)
    (k : ℕ) : 𝕜 :=
  (k.factorial : 𝕜)⁻¹ * ∑ e : Fin k → Fin m,
    (∏ j, (-1) ^ (#{p | e p = j} - a j) * ((#{p | e p = j}).choose (a j) : 𝕜)) *
      ∫ x in univ.pi fun p ↦ B (e p), ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)

private theorem countLawCoeff_eq_tsum (a : Fin m → ℕ) :
    countLawCoeff K μ B a = ∑' k, countLawTerm K μ B a k :=
  (rfl)

/-- The integral of a kernel determinant of a measurable kernel bounded by `c` on a set carrying
the finite measure `μ`, over any set of tuples, has norm at most `(√k * c) ^ k * μ(S) ^ k`. -/
private theorem norm_setIntegral_det_submatrix_le [IsFiniteMeasure μ]
    (hKm : Measurable (uncurry K)) (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    {k : ℕ} (A : Set (Fin k → S)) :
    ‖∫ x in A, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)‖ ≤
      (√(k : ℝ) * c) ^ k * μ.real univ ^ k := by
  have hint : Integrable (fun x : Fin k → S ↦ ((Matrix.of K).submatrix x x).det)
      (Measure.pi fun _ ↦ μ) :=
    Integrable.of_bound (measurable_det_submatrix hKm).aestronglyMeasurable _
      (ae_norm_det_submatrix_le hs hK k)
  calc ‖∫ x in A, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)‖
      ≤ ∫ x in A, ‖((Matrix.of K).submatrix x x).det‖ ∂(Measure.pi fun _ ↦ μ) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖((Matrix.of K).submatrix x x).det‖ ∂(Measure.pi fun _ ↦ μ) :=
        setIntegral_le_integral hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    _ ≤ ∫ _x, (√(k : ℝ) * c) ^ k ∂(Measure.pi fun _ : Fin k ↦ μ) :=
        integral_mono_ae hint.norm (integrable_const _) (ae_norm_det_submatrix_le hs hK k)
    _ = (√(k : ℝ) * c) ^ k * μ.real univ ^ k := by
        simp [measureReal_def, Measure.pi_univ, mul_comm]

/-- The `k`-th term of the count-law series times `∏ⱼ z j ^ a j` has norm at most
`(1 / k!) ∑ₑ (∏ⱼ C(n j, a j)) (∏ⱼ ‖z j‖ ^ a j) (√k * |c|) ^ k * μ(S) ^ k`. -/
private theorem norm_countLawTerm_mul_prod_pow_le [IsFiniteMeasure μ]
    (hKm : Measurable (uncurry K)) (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    (B : Fin m → Set S) (z : Fin m → 𝕜) (a : Fin m → ℕ) (k : ℕ) :
    ‖countLawTerm K μ B a k * ∏ j, z j ^ a j‖ ≤ (k.factorial : ℝ)⁻¹ * ∑ e : Fin k → Fin m,
      ((∏ j, ((#{p | e p = j}).choose (a j) : ℝ)) * ∏ j, ‖z j‖ ^ a j) *
        ((√(k : ℝ) * |c|) ^ k * μ.real univ ^ k) := by
  have hK' : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ |c| :=
    fun x hx y hy ↦ (hK x hx y hy).trans (le_abs_self c)
  rw [countLawTerm, norm_mul, norm_mul, norm_inv, RCLike.norm_natCast, mul_assoc, norm_prod]
  simp only [norm_pow]
  gcongr
  calc _ ≤ (∑ e : Fin k → Fin m, (∏ j, ((#{p | e p = j}).choose (a j) : ℝ)) *
          ((√(k : ℝ) * |c|) ^ k * μ.real univ ^ k)) * ∏ j, ‖z j‖ ^ a j := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
        rw [norm_mul]
        gcongr
        · simp [norm_prod, norm_mul, norm_pow]
        · exact norm_setIntegral_det_submatrix_le hKm hs hK' _
    _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ ↦ mul_right_comm _ _ _

/-- The terms of the count-law series, multiplied by `∏ⱼ z j ^ a j`, are dominated by a summable
family on `ℕ × ℕᵐ`, for a measurable kernel bounded on a set carrying the finite measure `μ`. -/
private theorem summable_norm_countLawTerm_mul_prod_pow [IsFiniteMeasure μ]
    (hKm : Measurable (uncurry K)) (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    (B : Fin m → Set S) (z : Fin m → 𝕜) :
    Summable fun q : ℕ × (Fin m → ℕ) ↦ ‖countLawTerm K μ B q.2 q.1 * ∏ j, z j ^ q.2 j‖ := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ j, ‖z j‖ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun k : ℕ ↦ (√(k : ℝ) * |c|) ^ k * μ.real univ ^ k :=
    ⟨_, rfl⟩
  -- The dominating family of `norm_countLawTerm_mul_prod_pow_le`.
  obtain ⟨G, hG⟩ : ∃ G : ℕ × (Fin m → ℕ) → ℝ, G = fun q ↦ (q.1.factorial : ℝ)⁻¹ *
      ∑ e : Fin q.1 → Fin m,
        ((∏ j, ((#{p | e p = j}).choose (q.2 j) : ℝ)) * ∏ j, ‖z j‖ ^ q.2 j) * D q.1 :=
    ⟨_, rfl⟩
  have hGnn (q : ℕ × (Fin m → ℕ)) : 0 ≤ G q := by
    simp only [hG, hD]
    positivity
  -- For fixed `k`, the dominating family sums to `(1 / k!) ∑ₑ ∏ₚ (‖z (e p)‖ + 1) * D k`.
  have hfib (k : ℕ) : HasSum (fun a ↦ G (k, a))
      ((k.factorial : ℝ)⁻¹ * ∑ e : Fin k → Fin m, (∏ p, (‖z (e p)‖ + 1)) * D k) := by
    have h (e : Fin k → Fin m) : HasSum (fun a : Fin m → ℕ ↦
        ((∏ j, ((#{p | e p = j}).choose (a j) : ℝ)) * ∏ j, ‖z j‖ ^ a j) * D k)
        ((∏ p, (‖z (e p)‖ + 1)) * D k) := by
      have := hasSum_prod_pow_mul_choose_mul_prod_pow (𝕜 := ℝ) e (fun j ↦ ‖z j‖) 1
      simp only [one_pow, one_mul] at this
      exact this.mul_right _
    rw [hG]
    exact (hasSum_sum fun e _ ↦ h e).mul_left _
  have hGsum : Summable G := by
    refine (summable_prod_of_nonneg hGnn).2 ⟨fun k ↦ (hfib k).summable, ?_⟩
    have hmaj := Real.summable_pow_mul_sqrt_mul_pow_div_factorial 0
      (m * (R + 1) * |c| * μ.real univ)
    refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun a ↦ hGnn _) (fun k ↦ ?_) hmaj
    rw [(hfib k).tsum_eq, pow_zero, one_mul]
    calc (k.factorial : ℝ)⁻¹ * ∑ e : Fin k → Fin m, (∏ p, (‖z (e p)‖ + 1)) * D k
        ≤ (k.factorial : ℝ)⁻¹ * ∑ _e : Fin k → Fin m, (R + 1) ^ k * D k := by
          gcongr with e
          · simp only [hD]
            positivity
          calc ∏ p, (‖z (e p)‖ + 1) ≤ ∏ _p : Fin k, (R + 1) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ by
                  gcongr
                  rw [hR]
                  exact Finset.single_le_sum (f := fun j ↦ ‖z j‖) (fun j _ ↦ norm_nonneg _)
                    (Finset.mem_univ _)
            _ = (R + 1) ^ k := by simp
      _ = (√(k : ℝ) * (m * (R + 1) * |c| * μ.real univ)) ^ k / k.factorial := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, hD, mul_pow, div_eq_inv_mul]
          push_cast
          ring
  refine hGsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ ?_
  rw [hG, hD]
  exact norm_countLawTerm_mul_prod_pow_le hKm hs hK B z q.2 q.1

/-- The `k`-th term of the count-law series has norm at most
`(√k * (2 * m * |c| * μ(S))) ^ k / k!`. -/
private theorem norm_countLawTerm_le [IsFiniteMeasure μ] (hKm : Measurable (uncurry K))
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (B : Fin m → Set S)
    (a : Fin m → ℕ) (k : ℕ) :
    ‖countLawTerm K μ B a k‖ ≤ (√(k : ℝ) * (2 * m * |c| * μ.real univ)) ^ k / k.factorial := by
  have hK' : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ |c| :=
    fun x hx y hy ↦ (hK x hx y hy).trans (le_abs_self c)
  rw [countLawTerm, norm_mul, norm_inv, RCLike.norm_natCast, inv_mul_eq_div]
  gcongr
  calc ‖∑ e : Fin k → Fin m,
        (∏ j, (-1 : 𝕜) ^ (#{p | e p = j} - a j) * ((#{p | e p = j}).choose (a j) : 𝕜)) *
          ∫ x in univ.pi fun p ↦ B (e p), ((Matrix.of K).submatrix x x).det
            ∂(Measure.pi fun _ ↦ μ)‖
      ≤ ∑ _e : Fin k → Fin m, 2 ^ k * ((√(k : ℝ) * |c|) ^ k * μ.real univ ^ k) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
        rw [norm_mul]
        gcongr
        · exact norm_prod_neg_one_pow_mul_choose_le e a
        · exact norm_setIntegral_det_submatrix_le hKm hs hK' _
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, mul_pow]
        push_cast
        ring

/-- The `k`-th Fredholm term of `-K(x, y) g(y)`, `g = ∑ⱼ (z j - 1) 1_{B j}`, is the sum over `a`
of the `k`-th terms of the count-law series times `∏ⱼ z j ^ a j`. -/
private theorem hasSum_countLawTerm_mul_prod_pow [IsFiniteMeasure μ]
    (hKm : Measurable (uncurry K)) (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    (hB : ∀ j, MeasurableSet (B j)) (z : Fin m → 𝕜) (k : ℕ) :
    HasSum (fun a ↦ countLawTerm K μ B a k * ∏ j, z j ^ a j)
      ((-1) ^ k / k.factorial * ∫ x : Fin k → S,
        ((Matrix.of fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ z j - 1) y)).submatrix
          x x).det ∂(Measure.pi fun _ ↦ μ)) := by
  have hint : Integrable (fun x : Fin k → S ↦ ((Matrix.of K).submatrix x x).det)
      (Measure.pi fun _ ↦ μ) :=
    Integrable.of_bound (measurable_det_submatrix hKm).aestronglyMeasurable _
      (ae_norm_det_submatrix_le hs hK k)
  have hval : (-1 : 𝕜) ^ k / k.factorial * ∫ x : Fin k → S,
      ((Matrix.of fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ z j - 1) y)).submatrix
        x x).det ∂(Measure.pi fun _ ↦ μ) =
      (k.factorial : 𝕜)⁻¹ * ∑ e : Fin k → Fin m, (∏ p, (z (e p) - 1)) *
        ∫ x in univ.pi fun p ↦ B (e p), ((Matrix.of K).submatrix x x).det
          ∂(Measure.pi fun _ ↦ μ) := by
    simp_rw [det_submatrix_neg_mul_sum_indicator K B (fun j ↦ z j - 1)]
    rw [integral_const_mul, integral_finsetSum _ fun e _ ↦
        (hint.indicator (MeasurableSet.univ_pi fun p ↦ hB (e p))).const_mul _,
      ← mul_assoc, div_mul_eq_mul_div, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_div]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [integral_const_mul, integral_indicator (MeasurableSet.univ_pi fun p ↦ hB (e p))]
  rw [hval]
  have hfun : (fun a ↦ countLawTerm K μ B a k * ∏ j, z j ^ a j) = fun a ↦
      (k.factorial : 𝕜)⁻¹ * ∑ e : Fin k → Fin m,
        ((∏ j, (-1) ^ (#{p | e p = j} - a j) * ((#{p | e p = j}).choose (a j) : 𝕜)) *
          ∏ j, z j ^ a j) *
          ∫ x in univ.pi fun p ↦ B (e p), ((Matrix.of K).submatrix x x).det
            ∂(Measure.pi fun _ ↦ μ) := by
    funext a
    rw [countLawTerm, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hfun]
  refine (hasSum_sum fun e _ ↦ ?_).mul_left _
  have := hasSum_prod_pow_mul_choose_mul_prod_pow e z (-1)
  simp only [← sub_eq_add_neg] at this
  exact this.mul_right _

/-- **The Fredholm determinant `det(I + K M_g)` as a power series.** Let `K` be measurable and
bounded on a set carrying the finite measure `μ`, and let the windows `B j` be measurable. For
every `z : Fin m → 𝕜`, Fredholm's series of the kernel `-K(x, y) g(y)`,
`g = ∑ⱼ (z j - 1) 1_{B j}`, is `∑ₐ countLawCoeff K μ B a * ∏ⱼ z j ^ a j`. -/
theorem hasSum_countLawCoeff_mul_prod_pow [IsFiniteMeasure μ] (hKm : Measurable (uncurry K))
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (hB : ∀ j, MeasurableSet (B j))
    (z : Fin m → 𝕜) :
    HasSum (fun a ↦ countLawCoeff K μ B a * ∏ j, z j ^ a j)
      (fredholmDet (fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ z j - 1) y)) μ) := by
  have hF : Summable fun q : ℕ × (Fin m → ℕ) ↦ countLawTerm K μ B q.2 q.1 * ∏ j, z j ^ q.2 j :=
    (summable_norm_countLawTerm_mul_prod_pow hKm hs hK B z).of_norm
  have htot : HasSum (fun q : ℕ × (Fin m → ℕ) ↦ countLawTerm K μ B q.2 q.1 * ∏ j, z j ^ q.2 j)
      (fredholmDet (fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ z j - 1) y)) μ) := by
    have h := hF.hasSum.prod_fiberwise fun k ↦ hasSum_countLawTerm_mul_prod_pow hKm hs hK hB z k
    rw [fredholmDet_def, h.tsum_eq]
    exact hF.hasSum
  have hswap := (Equiv.prodComm (Fin m → ℕ) ℕ).hasSum_iff.2 htot
  have hrow (a : Fin m → ℕ) : Summable fun k ↦ countLawTerm K μ B a k * ∏ j, z j ^ a j :=
    ((Equiv.prodComm (Fin m → ℕ) ℕ).summable_iff.2 hF).prod_factor a
  refine hswap.prod_fiberwise fun a ↦ ?_
  rw [countLawCoeff_eq_tsum, ← tsum_mul_right]
  exact (hrow a).hasSum

/-- **The count-law coefficients are absolutely summable** when `K` is measurable and bounded on
a set carrying the finite measure `μ`. -/
theorem summable_norm_countLawCoeff [IsFiniteMeasure μ] (hKm : Measurable (uncurry K))
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (B : Fin m → Set S) :
    Summable fun a ↦ ‖countLawCoeff K μ B a‖ := by
  have h := summable_norm_countLawTerm_mul_prod_pow hKm hs hK B fun _ ↦ (1 : 𝕜)
  simp only [one_pow, Finset.prod_const_one, mul_one] at h
  have hswap := (Equiv.prodComm (Fin m → ℕ) ℕ).summable_iff.2 h
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
    ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).1 hswap).2
  rw [countLawCoeff_eq_tsum]
  exact norm_tsum_le_tsum_norm (hswap.prod_factor a)

/-- **Continuity of the count-law coefficients.** Let the finite measure `μ` be carried by `s`,
and let measurable kernels `Kᵢ` be eventually bounded by `c` on `s × s` and converge pointwise on
`s × s` to `K`. Then `countLawCoeff Kᵢ μ B a → countLawCoeff K μ B a` for every `a`. -/
theorem tendsto_countLawCoeff {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [IsFiniteMeasure μ] {Kᵢ : ι → S → S → 𝕜} (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hm : ∀ᶠ i in l, Measurable (uncurry (Kᵢ i)))
    (hb : ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, ‖Kᵢ i x y‖ ≤ c)
    (hlim : ∀ x ∈ s, ∀ y ∈ s, Tendsto (fun i ↦ Kᵢ i x y) l (𝓝 (K x y))) (B : Fin m → Set S)
    (a : Fin m → ℕ) :
    Tendsto (fun i ↦ countLawCoeff (Kᵢ i) μ B a) l (𝓝 (countLawCoeff K μ B a)) := by
  simp only [countLawCoeff_eq_tsum]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k ↦ (√(k : ℝ) * (2 * m * |c| * μ.real univ)) ^ k / k.factorial)
    (by simpa using Real.summable_pow_mul_sqrt_mul_pow_div_factorial 0 _) (fun k ↦ ?_)
    ((hm.and hb).mono fun i hi k ↦ norm_countLawTerm_le hi.1 hs hi.2 B a k)
  simp only [countLawTerm]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun e _ ↦ Tendsto.const_mul _ ?_)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (√(k : ℝ) * |c|) ^ k)
    (hm.mono fun i hi ↦ (measurable_det_submatrix hi).aestronglyMeasurable)
    (hb.mono fun i hi ↦ ae_restrict_of_ae (ae_norm_det_submatrix_le hs
      (fun x hx y hy ↦ (hi x hx y hy).trans (le_abs_self c)) k)) (integrable_const _)
    (ae_restrict_of_ae ((Measure.ae_pi_of_ae (μ := fun _ : Fin k ↦ μ) fun _ ↦ hs).mono
      fun x hx ↦ ?_))
  refine (continuous_id.matrix_det.tendsto _).comp ?_
  exact tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ hlim _ (hx a) _ (hx b)

/-! ### Joint count laws -/

/-- A **joint count law** of a kernel `K` on pairwise disjoint windows `B 0, …, B (m - 1)` with
respect to `μ` (Soshnikov 2000, Theorem 2 and (1.28)): a probability measure `Q` on `ℕᵐ` whose
generating function on the closed unit polydisc is the Fredholm determinant `det(I + K M_g)`,
`g = ∑ⱼ (z j - 1) 1_{B j}`, that is Fredholm's series of the kernel `-K(x, y) g(y)` with respect
to `μ` restricted to `⋃ⱼ B j`. The determinant keeps the blocks of `K` between different
windows. Disjointness is part of the definition: on overlapping windows this determinant is not
the generating function of the counts, whose factor at a point `x` is `∏ⱼ z j ^ 1_{B j}(x)`. -/
structure IsJointCountLaw (K : S → S → 𝕜) (μ : Measure S) (B : Fin m → Set S)
    (Q : Measure (Fin m → ℕ)) : Prop where
  /-- The windows of a joint count law are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on B)
  /-- A joint count law is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure Q
  /-- The generating function of a joint count law is the Fredholm determinant
  `det(I + K M_g)`. -/
  integral_prod_pow (z : Fin m → 𝕜) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ∫ a, ∏ j, z j ^ a j ∂Q =
      fredholmDet (fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ z j - 1) y))
        (μ.restrict (⋃ j, B j))

/-- On the closed unit polydisc, the generating function of a probability measure on `ℕᵐ` is the
series of its masses. -/
private theorem hasSum_measureReal_singleton_mul_prod_pow (Q : Measure (Fin m → ℕ))
    [IsProbabilityMeasure Q] {z : Fin m → 𝕜} (hz : ∀ j, ‖z j‖ ≤ 1) :
    HasSum (fun a ↦ (Q.real {a} : 𝕜) * ∏ j, z j ^ a j) (∫ a, ∏ j, z j ^ a j ∂Q) := by
  have hint : Integrable (fun a : Fin m → ℕ ↦ ∏ j, z j ^ a j) Q := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun a ↦ ?_)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz j)
  simp only [integral_countable hint, RCLike.real_smul_eq_coe_mul]
  refine (Summable.of_norm ?_).hasSum
  simpa only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg] using
    summable_measureReal_mul_norm_of_integrable hint

namespace IsJointCountLaw

variable {Q Q' : Measure (Fin m → ℕ)}

/-- **Uniqueness of joint count laws**: a law on `ℕᵐ` is determined by its generating function
on the closed unit polydisc. -/
theorem unique (h : IsJointCountLaw K μ B Q) (h' : IsJointCountLaw K μ B Q') : Q = Q' := by
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  have hzero (a : Fin m → ℕ) : (Q.real {a} : 𝕜) - Q'.real {a} = 0 := by
    refine eq_zero_of_forall_mem_ball_tsum_prod_pow_smul_eq_zero (𝕜 := 𝕜)
      (c := fun a ↦ (Q.real {a} : 𝕜) - Q'.real {a}) (r := 1) one_pos ?_ (fun z hz ↦ ?_) a
    · simp only [NNReal.coe_one, one_pow, mul_one]
      refine ((summable_measureReal_mul_norm_of_integrable (integrable_const (1 : ℝ)) (ν := Q)).add
        (summable_measureReal_mul_norm_of_integrable (integrable_const (1 : ℝ)) (ν := Q'))
        ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ (norm_sub_le _ _).trans ?_
      simp [abs_of_nonneg measureReal_nonneg]
    · have hz' (j : Fin m) : ‖z j‖ ≤ 1 := (norm_le_pi_norm z j).trans (mem_ball_zero_iff.1 hz).le
      have h1 := hasSum_measureReal_singleton_mul_prod_pow Q hz'
      have h2 := hasSum_measureReal_singleton_mul_prod_pow Q' hz'
      rw [h.integral_prod_pow z hz'] at h1
      rw [h'.integral_prod_pow z hz'] at h2
      rw [show (fun α ↦ (∏ i, z i ^ α i) • ((Q.real {α} : 𝕜) - Q'.real {α})) = fun a ↦
          (Q.real {a} : 𝕜) * ∏ j, z j ^ a j - (Q'.real {a} : 𝕜) * ∏ j, z j ^ a j from
        funext fun α ↦ by rw [smul_eq_mul]; ring]
      exact (h1.sub h2).tsum_eq.trans (sub_self _)
  refine Measure.ext_iff_singleton.2 fun a ↦ ?_
  have ha : Q.real {a} = Q'.real {a} := by exact_mod_cast sub_eq_zero.1 (hzero a)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    (by simpa only [measureReal_def] using ha)

/-- **The probabilities of a joint count law.** If `μ` restricted to `W = ⋃ⱼ B j` is finite and
carried by a set on which `K` is measurable and bounded, and the windows are measurable, a joint
count law of `K` gives probability `countLawCoeff K (μ.restrict W) B a` to the count vector `a`. -/
theorem measureReal_singleton_eq_countLawCoeff (h : IsJointCountLaw K μ B Q)
    [IsFiniteMeasure (μ.restrict (⋃ j, B j))] (hKm : Measurable (uncurry K))
    (hs : ∀ᵐ x ∂μ.restrict (⋃ j, B j), x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    (hB : ∀ j, MeasurableSet (B j)) (a : Fin m → ℕ) :
    (Q.real {a} : 𝕜) = countLawCoeff K (μ.restrict (⋃ j, B j)) B a := by
  have := h.isProbabilityMeasure
  refine sub_eq_zero.1 (eq_zero_of_forall_mem_ball_tsum_prod_pow_smul_eq_zero (𝕜 := 𝕜)
    (c := fun a ↦ (Q.real {a} : 𝕜) - countLawCoeff K (μ.restrict (⋃ j, B j)) B a) (r := 1)
    one_pos ?_ (fun z hz ↦ ?_) a)
  · simp only [NNReal.coe_one, one_pow, mul_one]
    refine ((summable_measureReal_mul_norm_of_integrable (integrable_const (1 : ℝ)) (ν := Q)).add
      (summable_norm_countLawCoeff hKm hs hK B)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun a ↦ (norm_sub_le _ _).trans ?_
    simp [abs_of_nonneg measureReal_nonneg]
  · have hz' (j : Fin m) : ‖z j‖ ≤ 1 := (norm_le_pi_norm z j).trans (mem_ball_zero_iff.1 hz).le
    have h1 := hasSum_measureReal_singleton_mul_prod_pow Q hz'
    rw [h.integral_prod_pow z hz'] at h1
    have h2 := hasSum_countLawCoeff_mul_prod_pow hKm hs hK hB z
    rw [show (fun α ↦ (∏ i, z i ^ α i) •
        ((Q.real {α} : 𝕜) - countLawCoeff K (μ.restrict (⋃ j, B j)) B α)) = fun a ↦
        (Q.real {a} : 𝕜) * ∏ j, z j ^ a j -
          countLawCoeff K (μ.restrict (⋃ j, B j)) B a * ∏ j, z j ^ a j from
      funext fun α ↦ by rw [smul_eq_mul]; ring]
    exact (h1.sub h2).tsum_eq.trans (sub_self _)

/-- **The void probability of a joint count law.** On measurable windows with union `W`, a joint
count law of `K` gives probability `det(I - K)` to the count vector `0`: Fredholm's series of `K`
with respect to `μ` restricted to `W`. -/
theorem measureReal_singleton_zero_eq_fredholmDet (h : IsJointCountLaw K μ B Q)
    (hB : ∀ j, MeasurableSet (B j)) :
    (Q.real {0} : 𝕜) = fredholmDet K (μ.restrict (⋃ j, B j)) := by
  have := h.isProbabilityMeasure
  have hzero : (fun a : Fin m → ℕ ↦ ∏ j, (0 : 𝕜) ^ a j) =
      ({0} : Set (Fin m → ℕ)).indicator fun _ ↦ 1 := by
    funext a
    by_cases ha : a = 0
    · simp [ha]
    · obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by simpa [funext_iff] using ha
      rw [indicator_of_notMem (by simpa using ha)]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
  have h0 := h.integral_prod_pow 0 fun _ ↦ by simp
  simp only [Pi.zero_apply, hzero, integral_indicator_const _ (measurableSet_singleton _),
    RCLike.real_smul_eq_coe_mul, mul_one] at h0
  rw [h0]
  refine fredholmDet_congr (ae_restrict_mem (MeasurableSet.iUnion hB)) fun x _ y hy ↦ ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  rw [Finset.sum_eq_single j (fun i _ hij ↦ indicator_of_notMem
    (fun hi ↦ Set.disjoint_left.1 (h.pairwise_disjoint hij) hi hj) _) (by simp),
    indicator_of_mem hj]
  ring

end IsJointCountLaw

/-- **Fredholm determinants of rank-one kernels on windows.** If `‖φ‖²` is integrable on the
measurable windows `B j`, then for the rank-one kernel `r φ(x) conj(φ(y))` and every `z`,
`det(I + K M_g) = 1 + ∑ⱼ (r ∫_{B j} ‖φ‖² dμ) (z j - 1)`, `g = ∑ⱼ (z j - 1) 1_{B j}`, with respect to
`μ` restricted to `⋃ⱼ B j`. -/
theorem fredholmDet_neg_mul_mul_conj_mul_sum_indicator {φ : S → 𝕜}
    (hB : ∀ j, MeasurableSet (B j)) (hφ : ∀ j, IntegrableOn (fun x ↦ ‖φ x‖ ^ 2) (B j) μ) (r : ℝ)
    (z : Fin m → 𝕜) :
    fredholmDet (fun x y ↦ -((r : 𝕜) * (φ x * (starRingEnd 𝕜) (φ y)) *
      ∑ j, (B j).indicator (fun _ ↦ z j - 1) y)) (μ.restrict (⋃ j, B j)) =
      1 + ∑ j, ((r * ∫ x in B j, ‖φ x‖ ^ 2 ∂μ : ℝ) : 𝕜) * (z j - 1) := by
  have hK : (fun x y ↦ -((r : 𝕜) * (φ x * (starRingEnd 𝕜) (φ y)) *
      ∑ j, (B j).indicator (fun _ ↦ z j - 1) y)) = fun x y ↦ Matrix.vecMulVec
        (fun x ↦ (r : 𝕜) * φ x)
        (fun y ↦ -((starRingEnd 𝕜) (φ y) * ∑ j, (B j).indicator (fun _ ↦ z j - 1) y)) x y := by
    funext x y
    rw [Matrix.vecMulVec_apply]
    ring
  -- Pointwise, the integrand of the rank-one formula is a sum over the windows.
  have hpt (x : S) : (r : 𝕜) * φ x *
      -((starRingEnd 𝕜) (φ x) * ∑ j, (B j).indicator (fun _ ↦ z j - 1) x) =
      -∑ j, (B j).indicator (fun x ↦ (r : 𝕜) * (z j - 1) * ((‖φ x‖ ^ 2 : ℝ) : 𝕜)) x := by
    simp only [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hx : x ∈ B j
    · rw [indicator_of_mem hx, indicator_of_mem hx, RCLike.ofReal_pow, ← RCLike.mul_conj]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, mul_zero]
  rw [hK, fredholmDet_vecMulVec, sub_eq_add_neg, ← integral_neg]
  simp_rw [hpt, neg_neg]
  rw [integral_finsetSum _ fun j _ ↦
    (IntegrableOn.integrable_indicator (((hφ j).ofReal (𝕜 := 𝕜)).const_mul _) (hB j)).restrict]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_indicator (hB j), inter_eq_right.2 (subset_iUnion B j), integral_const_mul,
    integral_ofReal]
  push_cast
  ring

/-- **Rank-one kernels: at most one point.** Let `0 ≤ r`, let `‖φ‖²` be integrable on the
pairwise disjoint measurable windows `B j`, and let `p j = r ∫_{B j} ‖φ‖² dμ` with
`∑ⱼ p j ≤ 1`. The law that puts mass `p j` on the count vector with a single point, in `B j`, and
mass `1 - ∑ⱼ p j` on `0` is a joint count law of the rank-one kernel `r φ(x) conj(φ(y))`: both
generating functions are `1 + ∑ⱼ p j (z j - 1)`. With one window this is the Bernoulli law of
parameter `p 0`; with two windows each carrying half of the mass of `‖φ‖²` and `r = 1` it is
`(z 0 + z 1) / 2`, which keeping only the diagonal blocks of the kernel would turn into
`(1 + z 0) (1 + z 1) / 4`. -/
theorem isJointCountLaw_mul_mul_conj {φ : S → 𝕜} (hB : ∀ j, MeasurableSet (B j))
    (hd : Pairwise (Disjoint on B)) (hφ : ∀ j, IntegrableOn (fun x ↦ ‖φ x‖ ^ 2) (B j) μ)
    {r : ℝ} (hr : 0 ≤ r) (h1 : ∑ j, r * ∫ x in B j, ‖φ x‖ ^ 2 ∂μ ≤ 1) :
    IsJointCountLaw (fun x y ↦ (r : 𝕜) * (φ x * (starRingEnd 𝕜) (φ y))) μ B
      (ENNReal.ofReal (1 - ∑ j, r * ∫ x in B j, ‖φ x‖ ^ 2 ∂μ) • Measure.dirac 0 +
        ∑ j, ENNReal.ofReal (r * ∫ x in B j, ‖φ x‖ ^ 2 ∂μ) • Measure.dirac (Pi.single j 1)) := by
  obtain ⟨p, hp_def⟩ : ∃ p : Fin m → ℝ, p = fun j ↦ r * ∫ x in B j, ‖φ x‖ ^ 2 ∂μ := ⟨_, rfl⟩
  have hpj (j : Fin m) : r * ∫ x in B j, ‖φ x‖ ^ 2 ∂μ = p j := by rw [hp_def]
  have hp (j : Fin m) : 0 ≤ p j := by
    rw [← hpj]
    exact mul_nonneg hr (setIntegral_nonneg (hB j) fun _ _ ↦ by positivity)
  have hp1 : 0 ≤ 1 - ∑ j, p j := by
    simp only [hpj] at h1
    linarith
  refine ⟨hd, ⟨?_⟩, fun z _ ↦ ?_⟩
  · simp only [hpj, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply,
      Pi.smul_apply, Finset.sum_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hp j,
      ← ENNReal.ofReal_add hp1 (Finset.sum_nonneg fun j _ ↦ hp j), sub_add_cancel,
      ENNReal.ofReal_one]
  have hf (a : Fin m → ℕ) (t : ℝ) : Integrable (fun a : Fin m → ℕ ↦ ∏ j, z j ^ a j)
      (ENNReal.ofReal t • Measure.dirac a) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hsingle (j : Fin m) : ∏ i, z i ^ (Pi.single j 1 : Fin m → ℕ) i = z j := by
    rw [Finset.prod_eq_single j (fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij, pow_zero])
      (by simp)]
    simp
  rw [fredholmDet_neg_mul_mul_conj_mul_sum_indicator hB hφ, integral_add_measure (hf _ _)
      (integrable_finsetSum_measure.2 fun j _ ↦ hf _ _),
    integral_finsetSum_measure fun j _ ↦ hf _ _]
  simp only [hpj, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp1,
    ENNReal.toReal_ofReal (hp _), hsingle, Pi.zero_apply, pow_zero, Finset.prod_const_one,
    RCLike.real_smul_eq_coe_mul, mul_one, mul_sub, Finset.sum_sub_distrib]
  push_cast
  ring

/-- **A rank-one kernel with an eigenvalue above `1` has no joint count law.** If
`1 < r ∫_W ‖φ‖² dμ` on a measurable window `W`, the rank-one kernel `r φ(x) conj(φ(y))` has no
joint count law on the single window `W`: its void probability would be
`det(I - K) = 1 - r ∫_W ‖φ‖² dμ < 0`. With `TauCeti.isJointCountLaw_mul_mul_conj`, a rank-one
kernel with `‖φ‖²` integrable on `W` has a joint count law on `W` if and only if
`r ∫_W ‖φ‖² dμ ≤ 1`, for `0 ≤ r`. -/
theorem not_isJointCountLaw_mul_mul_conj {φ : S → 𝕜} {W : Set S} (hW : MeasurableSet W) {r : ℝ}
    (h1 : 1 < r * ∫ x in W, ‖φ x‖ ^ 2 ∂μ) (Q : Measure (Fin 1 → ℕ)) :
    ¬ IsJointCountLaw (fun x y ↦ (r : 𝕜) * (φ x * (starRingEnd 𝕜) (φ y))) μ (fun _ ↦ W) Q := by
  intro h
  have h0 := h.measureReal_singleton_zero_eq_fredholmDet fun _ ↦ hW
  have hK : (fun x y ↦ (r : 𝕜) * (φ x * (starRingEnd 𝕜) (φ y))) =
      fun x y ↦ Matrix.vecMulVec (fun x ↦ (r : 𝕜) * φ x) (fun y ↦ (starRingEnd 𝕜) (φ y)) x y := by
    funext x y
    rw [Matrix.vecMulVec_apply, mul_assoc]
  have hint : ∫ x in W, (r : 𝕜) * φ x * (starRingEnd 𝕜) (φ x) ∂μ =
      ((r * ∫ x in W, ‖φ x‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    simp_rw [mul_assoc, RCLike.mul_conj, integral_const_mul]
    rw [show (fun x ↦ ((‖φ x‖ : 𝕜) ^ 2)) = fun x ↦ ((‖φ x‖ ^ 2 : ℝ) : 𝕜) from
      funext fun x ↦ by push_cast; rfl, integral_ofReal]
    exact (RCLike.ofReal_mul _ _).symm
  rw [iUnion_const, hK, fredholmDet_vecMulVec, hint] at h0
  have hre := congrArg RCLike.re h0
  simp only [RCLike.ofReal_re, map_sub, RCLike.one_re] at hre
  linarith [measureReal_nonneg (μ := Q) (s := {0})]

/-- **The convergence criterion for joint count laws** (AGZ §4.2, Soshnikov 2000). Let `μ`
restricted to `W = ⋃ⱼ B j` be finite and carried by `s`, and let measurable kernels `Kᵢ`,
eventually bounded by `c` on `s × s`, converge pointwise on `s × s` to a measurable kernel `K`.
If `Qᵢ` is eventually a joint count law of `Kᵢ` on the measurable windows `B j` (which are then
pairwise disjoint), then `K` has a joint count law `Q`, and `Qᵢ {a} → Q {a}` for every count
vector `a`. -/
theorem exists_isJointCountLaw_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {Kᵢ : ι → S → S → 𝕜} {Qᵢ : ι → Measure (Fin m → ℕ)}
    (hQ : ∀ᶠ i in l, IsJointCountLaw (Kᵢ i) μ B (Qᵢ i))
    [IsFiniteMeasure (μ.restrict (⋃ j, B j))] (hKm : Measurable (uncurry K))
    (hs : ∀ᵐ x ∂μ.restrict (⋃ j, B j), x ∈ s) (hm : ∀ᶠ i in l, Measurable (uncurry (Kᵢ i)))
    (hb : ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, ‖Kᵢ i x y‖ ≤ c)
    (hlim : ∀ x ∈ s, ∀ y ∈ s, Tendsto (fun i ↦ Kᵢ i x y) l (𝓝 (K x y)))
    (hB : ∀ j, MeasurableSet (B j)) :
    ∃ Q, IsJointCountLaw K μ B Q ∧ ∀ a, Tendsto (fun i ↦ (Qᵢ i).real {a}) l (𝓝 (Q.real {a})) := by
  set ν := μ.restrict (⋃ j, B j)
  have hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c := fun x hx y hy ↦
    le_of_tendsto (hlim x hx y hy).norm (hb.mono fun i hi ↦ hi x hx y hy)
  have hcoef (a : Fin m → ℕ) :
      Tendsto (fun i ↦ ((Qᵢ i).real {a} : 𝕜)) l (𝓝 (countLawCoeff K ν B a)) :=
    (tendsto_countLawCoeff hs hm hb hlim B a).congr' ((hQ.and (hm.and hb)).mono fun i hi ↦
      (hi.1.measureReal_singleton_eq_countLawCoeff hi.2.1 hs hi.2.2 hB a).symm)
  have hre (a : Fin m → ℕ) :
      Tendsto (fun i ↦ (Qᵢ i).real {a}) l (𝓝 (RCLike.re (countLawCoeff K ν B a))) := by
    simpa [Function.comp_def] using (RCLike.continuous_re.tendsto _).comp (hcoef a)
  have him (a : Fin m → ℕ) : RCLike.im (countLawCoeff K ν B a) = 0 := by
    have := (RCLike.continuous_im.tendsto _).comp (hcoef a)
    simp only [Function.comp_def, RCLike.ofReal_im] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hnn (a : Fin m → ℕ) : 0 ≤ RCLike.re (countLawCoeff K ν B a) :=
    ge_of_tendsto (hre a) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have hcoe (a : Fin m → ℕ) :
      ((RCLike.re (countLawCoeff K ν B a) : ℝ) : 𝕜) = countLawCoeff K ν B a :=
    RCLike.ext (by simp) (by simp [him a])
  -- At `z = 1` the kernel vanishes, so the coefficients sum to `det(I - 0) = 1`.
  have hone : HasSum (fun a ↦ RCLike.re (countLawCoeff K ν B a)) 1 := by
    have h1 := hasSum_countLawCoeff_mul_prod_pow hKm hs hK hB fun _ ↦ (1 : 𝕜)
    have hk0 : (fun x y ↦ -(K x y * ∑ j, (B j).indicator (fun _ ↦ (1 : 𝕜) - 1) y)) = 0 := by
      funext x y
      simp
    simp only [one_pow, Finset.prod_const_one, mul_one, hk0, fredholmDet_zero] at h1
    simpa using RCLike.hasSum_re 𝕜 h1
  let p : PMF (Fin m → ℕ) := ⟨fun a ↦ ENNReal.ofReal (RCLike.re (countLawCoeff K ν B a)), by
    rw [CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg hnn hone.summable,
      hone.tsum_eq, ENNReal.ofReal_one]⟩
  have hp (a : Fin m → ℕ) : p.toMeasure.real {a} = RCLike.re (countLawCoeff K ν B a) := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
    exact ENNReal.toReal_ofReal (hnn a)
  -- The windows of the joint count laws `Qᵢ` are pairwise disjoint.
  obtain ⟨i₀, hi₀⟩ := hQ.exists
  refine ⟨p.toMeasure, ⟨hi₀.pairwise_disjoint, inferInstance, fun z hz ↦ ?_⟩,
    fun a ↦ by simpa only [hp] using hre a⟩
  have h1 := hasSum_measureReal_singleton_mul_prod_pow p.toMeasure hz
  simp only [hp, hcoe] at h1
  exact h1.unique (hasSum_countLawCoeff_mul_prod_pow hKm hs hK hB z)

/-- **The convergence criterion under uniform convergence.** Let `μ` restricted to
`W = ⋃ⱼ B j` be finite and carried by `s`, let `K` be measurable and bounded on `s × s`, and let
measurable kernels `Kᵢ` converge to `K` uniformly on `s × s`. If `Qᵢ` is eventually a joint count
law of `Kᵢ` on the measurable windows `B j` (which are then pairwise disjoint), then `K` has a
joint count law `Q`, and `Qᵢ {a} → Q {a}` for every count vector `a`. -/
theorem _root_.TendstoUniformlyOn.exists_isJointCountLaw_tendsto {ι : Type*} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {Kᵢ : ι → S → S → 𝕜} {Qᵢ : ι → Measure (Fin m → ℕ)}
    (h : TendstoUniformlyOn (fun i ↦ uncurry (Kᵢ i)) (uncurry K) l (s ×ˢ s))
    (hQ : ∀ᶠ i in l, IsJointCountLaw (Kᵢ i) μ B (Qᵢ i))
    [IsFiniteMeasure (μ.restrict (⋃ j, B j))] (hKm : Measurable (uncurry K))
    (hs : ∀ᵐ x ∂μ.restrict (⋃ j, B j), x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    (hm : ∀ᶠ i in l, Measurable (uncurry (Kᵢ i))) (hB : ∀ j, MeasurableSet (B j)) :
    ∃ Q, IsJointCountLaw K μ B Q ∧ ∀ a, Tendsto (fun i ↦ (Qᵢ i).real {a}) l (𝓝 (Q.real {a})) :=
  TauCeti.exists_isJointCountLaw_tendsto hQ hKm hs hm
    ((h.eventually_forall_norm_le_add_one fun _ hq ↦ hK _ hq.1 _ hq.2).mono
      fun _ hi x hx y hy ↦ hi (x, y) (mk_mem_prod hx hy))
    (fun _ hx _ hy ↦ h.tendsto_at (mk_mem_prod hx hy)) hB

namespace IsDeterminantal

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace S] {P : Measure Ω}
  {N : Ω → PointMeasure S}

/-- The vector of counts of a measurable point process in measurable windows is measurable. -/
private theorem measurable_toNat_count (h : IsDeterminantal P N K μ)
    (hB : ∀ j, MeasurableSet (B j)) : Measurable fun ω j ↦ ((N ω).count (B j)).toNat :=
  Measurable.of_eval fun j ↦ (PointMeasure.measurable_comp_toNat_count (hB j) id).comp h.measurable

/-- **The counts of a determinantal point process have a joint count law.** For an almost
everywhere positive semidefinite kernel `K`, pairwise disjoint bounded windows `B j` on which the
diagonal of `K` has finite integral, the joint law of the counts `N(B j)` is a joint count law of
`K` on the windows. -/
theorem isJointCountLaw_map [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hB : ∀ j, MeasurableSet (B j))
    (hBc : ∀ j, IsCompact (closure (B j))) (hd : Pairwise (Disjoint on B))
    (hfin : ∀ j, ∫⁻ x in B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) :
    IsJointCountLaw K μ B (P.map fun ω j ↦ ((N ω).count (B j)).toNat) := by
  have hX := h.measurable_toNat_count hB
  have := h.isProbabilityMeasure
  refine ⟨hd, (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance,
    fun z _ ↦ ?_⟩
  rw [integral_map hX.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  exact h.integral_prod_pow_count_eq_fredholmDet hK hB hBc hd hfin z

/-- **Convergence of the count probabilities of determinantal point processes.** Let `Nᵢ` be
determinantal point processes with almost everywhere positive semidefinite kernels `Kᵢ` with
respect to a σ-finite `μ`, and let the windows `B j` be pairwise disjoint, measurable and
bounded, with `μ` restricted to their union `W` finite and carried by `s`. If the kernels `Kᵢ`
converge to a measurable `K` uniformly on `s × s`, and `K` is bounded on `s × s`, then `K` has a
joint count law `Q` on the windows, and the probability that `Nᵢ(B j) = a j` for every `j` tends
to `Q {a}` for every count vector `a`. -/
theorem exists_isJointCountLaw_tendsto_measureReal {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] [SigmaFinite μ] {Pᵢ : ι → Measure Ω}
    {Nᵢ : ι → Ω → PointMeasure S} {Kᵢ : ι → S → S → 𝕜}
    (h : ∀ i, IsDeterminantal (Pᵢ i) (Nᵢ i) (Kᵢ i) μ) (hpsd : ∀ i, IsAEPSDKernel (Kᵢ i) μ)
    (hB : ∀ j, MeasurableSet (B j)) (hBc : ∀ j, IsCompact (closure (B j)))
    (hd : Pairwise (Disjoint on B)) [IsFiniteMeasure (μ.restrict (⋃ j, B j))]
    (hs : ∀ᵐ x ∂μ.restrict (⋃ j, B j), x ∈ s)
    (hu : TendstoUniformlyOn (fun i ↦ uncurry (Kᵢ i)) (uncurry K) l (s ×ˢ s))
    (hKm : Measurable (uncurry K)) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) :
    ∃ Q, IsJointCountLaw K μ B Q ∧ ∀ a, Tendsto (fun i ↦
      (Pᵢ i).real {ω | (fun j ↦ ((Nᵢ i ω).count (B j)).toNat) = a}) l (𝓝 (Q.real {a})) := by
  -- Eventually the diagonals of the kernels are bounded on the windows, so they have finite
  -- integrals there.
  have hfin : ∀ᶠ i in l, ∀ j, ∫⁻ x in B j, ENNReal.ofReal (RCLike.re (Kᵢ i x x)) ∂μ ≠ ∞ := by
    filter_upwards [hu.eventually_forall_norm_le_add_one fun _ hq ↦ hK _ hq.1 _ hq.2]
      with i hi j
    have hsj : ∀ᵐ x ∂μ.restrict (B j), x ∈ s :=
      ae_restrict_of_ae_restrict_of_subset (subset_iUnion B j) hs
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae (hsj.mono fun x hx ↦
      ENNReal.ofReal_le_ofReal ((RCLike.re_le_norm _).trans (hi (x, x) (mk_mem_prod hx hx)))))
    rw [setLIntegral_const]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have := measure_ne_top (μ.restrict (⋃ j, B j)) (B j)
    rwa [Measure.restrict_apply (hB j), inter_eq_left.2 (subset_iUnion B j)] at this
  obtain ⟨Q, hQ, hlim⟩ := hu.exists_isJointCountLaw_tendsto
    (hfin.mono fun i hi ↦ (h i).isJointCountLaw_map (hpsd i) hB hBc hd hi) hKm hs hK
    (Eventually.of_forall fun i ↦ (h i).measurable_kernel) hB
  refine ⟨Q, hQ, fun a ↦ (hlim a).congr fun i ↦ ?_⟩
  rw [map_measureReal_apply ((h i).measurable_toNat_count hB) (measurableSet_singleton a)]
  rfl

end IsDeterminantal

end TauCeti
