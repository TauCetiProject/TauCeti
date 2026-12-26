/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Levy.Basic
public import TauCeti.Probability.RandomWalk.Simple
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Analysis.Normed.Field.UniformRatio
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.LocalLimit.FirstHit
import TauCeti.Probability.LocalLimit.RealLattice
import TauCeti.Probability.RandomWalk.PassageTime

/-!
# Local limit theorems as uniform ratio limits

Let `Sₙ` be the sums of independent identically distributed integer random variables. A local limit
theorem says that `(a n / d) · P(Sₙ = k) - g((k - b n) / a n)` tends to `0` uniformly in the
admissible `k`. This is an asymptotic equivalent for `P(Sₙ = k)` only at points where `g` stays away
from `0`. This file states the local limit theorems in the form

`(a n / d) · P(Sₙ = k) / g((k - b n) / a n) → 1`,

uniformly over the admissible `k` for which `(k - b n) / a n` lies in a compact set on which `g` is
continuous without zeros. This is the form that quotients of local probabilities need, for instance
to compare the law of a random walk with that of the walk conditioned on a late event.

For the first passage times `τₖ` of a left-continuous walk, the error in the local limit theorem is
proportional to the starting point `k`, so the ratio form holds for the same `k ≥ 1` as that for
`P(Sₙ = -k)`. If `b n = 0`, `a n > 0` and `g` is continuous without zeros on `[-A, 0]`, it holds
uniformly over the admissible `k` with `1 ≤ k ≤ A · a n`, and not only for `k` of the order of
`a n`.

For the simple random walk this gives the passage time `Tₙ` to the level `n`. By the hitting-time
theorem `m P(Tₙ = m) = n P(S_m = n)`, and the ratio form for `S_m` is uniform over `n ≤ A √m`. This
turns into

`(n² / 2) · P(Tₙ = m) / g(m / n²) → 1`,

uniformly over all the `m ≥ r n²` with the parity of `n`, for every `r > 0`, where `g` is the
density of the Lévy law. Here the window for `m / n²` is the half-line `[r, ∞)`, along which `g`
tends to `0`. So for large `m / n²` this is sharper than
`TauCeti.Probability.IsSimpleRandomWalk.localLimit_hittingAfter`, whose error is `o(1)` before the
division by `g`.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_lattice_ratio_gaussianPDFReal`: the ratio form of the
  lattice local limit theorem for steps of finite variance.
* `ProbabilityTheory.iIndepFun.localLimit_firstHit_ratio_of_localLimit`: the ratio form for first
  passage times, from a local limit theorem for the walk with any norming, centering and limit
  function.
* `ProbabilityTheory.iIndepFun.localLimit_firstHit_ratio_gaussianPDFReal`: its case of steps of
  finite variance.
* `TauCeti.Probability.IsSimpleRandomWalk.localLimit_hittingAfter_ratio`: the ratio form for the
  passage times of the simple random walk to high levels.

For local limit theorems with other limits, `IsCompact.eventually_forall_norm_div_sub_one_le` gives
the ratio form directly.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.1.2 (p. 114) for the
  ratio form for the simple random walk, Theorem 3.5.3 (p. 162), and Example 3.8.5 (p. 190) for the
  passage times.
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), Lemma 3 (i), p. 550, for the local
  limit theorem for first passage times.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℤ} {d : ℕ}

/-- **The lattice local limit theorem as a ratio limit.** Let `X i` be independent identically
distributed integer random variables whose law has maximal span `d` on `c + dℤ` and a finite second
moment, with mean `m` and variance `σ²`, and let `g` be the density of `N(0, σ²)`. Then, for every
real `A`,
`(√n / d) · P(X 0 + ⋯ + X (n - 1) = j) / g((j - n m) / √n) → 1`
uniformly over the integers `j` with `d ∣ j - n c` and `|j - n m| ≤ A √n`. The second moment is
needed for a positive variance: without it `σ² = 0` by the convention of `variance`, and `g = 0`. -/
theorem localLimit_lattice_ratio_gaussianPDFReal {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hspan : (P.map (X 0)).HasMaximalSpan c d)
    (hmem : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) (A : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, (d : ℤ) ∣ j - n * c →
      |(j : ℝ) - n * P[fun ω ↦ (X 0 ω : ℝ)]| ≤ A * √(n : ℝ) →
      |√(n : ℝ) / d * P.real {ω | ∑ i ∈ range n, X i ω = j} /
          gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
            ((j - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ)) - 1| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hv : (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal ≠ 0 := by
    simpa using hspan.variance_pos hmem
  have h := (isCompact_Icc (a := -A) (b := A)).eventually_forall_norm_div_sub_one_le
    (p := fun (n : ℕ) (j : ℤ) ↦
      (d : ℤ) ∣ j - n * c ∧ |(j : ℝ) - n * P[fun ω ↦ (X 0 ω : ℝ)]| ≤ A * √(n : ℝ))
    (u := fun n j ↦ √(n : ℝ) / d * P.real {ω | ∑ i ∈ range n, X i ω = j})
    (x := fun n j ↦ (j - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ))
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 _ (n := 0)).continuous.continuousOn
    (fun y _ ↦ (gaussianPDFReal_pos 0 _ y hv).ne')
    (by
      filter_upwards [eventually_gt_atTop 0] with n hn j hj
      have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
      exact hj.2)
    fun ε hε ↦ by
      simpa only [Real.norm_eq_abs] using
        (hindep.localLimit_lattice_gaussianPDFReal hident hspan ε hε).mono fun n hn j hj ↦ hn j hj.1
  simpa only [Real.norm_eq_abs, and_imp] using h

section FirstHit

variable {Y : ℕ → Ω → ℤ}

/-- **First passage times: the ratio form.** Let `Y i` be independent identically distributed
integer random variables with `Y 0 ≥ -1` almost surely, and suppose that, uniformly over the
integers `j` in `n c + dℤ`,
`(a n / d) · P(Y 0 + ⋯ + Y (n - 1) = j) - g((j - b n) / a n) → 0`.
Let `τₖ` be the first time at which the walk `k + Y 0 + ⋯` is at `0`, and let `K` be a compact set
on which `g` is continuous without zeros. Then
`(a n / d) · n · P(τₖ = n) / (k g((-k - b n) / a n)) → 1`
uniformly over the `k ≥ 1` with `d ∣ k + n c` and `(-k - b n) / a n ∈ K`. For `k = 0` the quotient
is `0 / 0 = 0`. -/
theorem localLimit_firstHit_ratio_of_localLimit (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    {a b : ℕ → ℝ} {g : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hg0 : ∀ y ∈ K, g y ≠ 0)
    (hloc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, (d : ℤ) ∣ j - n * c →
      |a n / d * P.real {ω | ∑ i ∈ range n, Y i ω = j} - g ((j - b n) / a n)| ≤ ε) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≠ 0 → (d : ℤ) ∣ k + n * c →
      (-k - b n) / a n ∈ K →
      |a n / d * n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} / (k * g ((-k - b n) / a n)) - 1| ≤ ε := by
  have h := hK.eventually_forall_norm_div_sub_one_le (l := atTop)
    (p := fun (n k : ℕ) ↦ k ≠ 0 ∧ (d : ℤ) ∣ k + n * c ∧ (-k - b n) / a n ∈ K)
    (u := fun n k ↦ a n / d * n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
      (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} / k)
    hg hg0 (.of_forall fun n k hk ↦ hk.2.2) fun ε hε ↦ by
      filter_upwards [hindep.localLimit_firstHit_of_localLimit hident hstep hloc ε hε]
        with n hn k hk
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk.1)
      rw [Real.norm_eq_abs, div_sub' hk0.ne', abs_div, Nat.abs_cast, div_le_iff₀ hk0]
      exact hn k hk.2.1
  simpa only [Real.norm_eq_abs, div_div, and_imp] using h

/-- **First passage times at the scale `√n`: the ratio form.** Let `Y i` be independent identically
distributed integer random variables with `Y 0 ≥ -1` almost surely, whose law has maximal span `d`
on `c + dℤ` and a finite second moment, with mean `m` and variance `σ²`. Let `τₖ` be the first time
at which the walk `k + Y 0 + ⋯` is at `0`, and `g` the density of `N(0, σ²)`. Then, for every
real `A`,
`(√n / d) · n · P(τₖ = n) / (k g((-k - n m) / √n)) → 1`
uniformly over the `k ≥ 1` with `d ∣ k + n c` and `|k + n m| ≤ A √n`. For centred steps the last
condition is `k ≤ A √n`. -/
theorem localLimit_firstHit_ratio_gaussianPDFReal (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (hspan : (P.map (Y 0)).HasMaximalSpan c d) (hmem : MemLp (fun ω ↦ (Y 0 ω : ℝ)) 2 P) (A : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≠ 0 → (d : ℤ) ∣ k + n * c →
      |(k : ℝ) + n * P[fun ω ↦ (Y 0 ω : ℝ)]| ≤ A * √(n : ℝ) →
      |√(n : ℝ) / d * n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} /
        (k * gaussianPDFReal 0 (Var[fun ω ↦ (Y 0 ω : ℝ); P]).toNNReal
          ((-k - n * P[fun ω ↦ (Y 0 ω : ℝ)]) / √(n : ℝ))) - 1| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hv : (Var[fun ω ↦ (Y 0 ω : ℝ); P]).toNNReal ≠ 0 := by
    simpa using hspan.variance_pos hmem
  have h := hindep.localLimit_firstHit_ratio_of_localLimit hident hstep
    (isCompact_Icc (a := -A) (b := A))
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 _ (n := 0)).continuous.continuousOn
    (fun y _ ↦ (gaussianPDFReal_pos 0 _ y hv).ne')
    (hindep.localLimit_lattice_gaussianPDFReal hident hspan)
  intro ε hε
  filter_upwards [h ε hε, eventually_gt_atTop 0] with n hn hn0 k hk hdvd hkA
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn0)
  refine hn k hk hdvd ?_
  rwa [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hsn, div_le_iff₀ hsn, ← neg_add', abs_neg]

end FirstHit

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The Lévy density at `m / n²`, in terms of the standard normal density at `n / √m`. For `n = 0`
or `m = 0` both sides are `0`. -/
private theorem levyPDFReal_natCast_div_sq (n m : ℕ) :
    levyPDFReal 0 1 (m / (n : ℝ) ^ 2) =
      n ^ 3 / (m * √(m : ℝ)) * gaussianPDFReal 0 1 (n / √(m : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hn' : (0 : ℝ) < n := by positivity
  have hm' : (0 : ℝ) < m := by positivity
  have hpow : ((m : ℝ) / (n : ℝ) ^ 2) ^ (-(3 / 2 : ℝ)) = n ^ 3 / (m * √(m : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow hm'.le (by positivity), inv_div,
      ← Real.rpow_natCast_mul hn'.le, Real.rpow_three_div_two_eq_mul_sqrt]
    norm_num
  rw [levyPDFReal_of_lt (by positivity), sub_zero, hpow, gaussianPDFReal_zero_one, div_pow,
    Real.sq_sqrt hm'.le, one_div, Real.sqrt_inv]
  field_simp

/-- **Passage times of the simple random walk: the ratio form.** Let `Tₙ` be the first time at which
the simple random walk is at the level `n`, and let `g` be the density of the Lévy law
`levyMeasure 0 1`. Then, for every `r > 0`, `(n² / 2) · P(Tₙ = m) / g(m / n²) → 1` as `n → ∞`,
uniformly over all the `m ≥ r n²` with the parity of `n`. -/
theorem IsSimpleRandomWalk.localLimit_hittingAfter_ratio (h : IsSimpleRandomWalk P ξ) {r : ℝ}
    (hr : 0 < r) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≡ n [MOD 2] → r * (n : ℝ) ^ 2 ≤ m →
      |(n : ℝ) ^ 2 / 2 * P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} /
        levyPDFReal 0 1 (m / (n : ℝ) ^ 2) - 1| ≤ ε := by
  intro ε hε
  have hlaw := (h.hasLaw 0).intCast_of_signLaw
  obtain ⟨M, hM⟩ := eventually_atTop.1 <|
    h.indep.localLimit_lattice_ratio_gaussianPDFReal (h.identDistrib · 0)
      ((h.hasLaw 0).map_eq ▸ hasMaximalSpan_signLaw) (hlaw.memLp_rademacherMeasure 2) (√r)⁻¹ ε hε
  have hlim : Tendsto (fun n : ℕ ↦ r * (n : ℝ) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop hr
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_ge_atTop (M : ℝ)] with n hn hnM m hmn hrm
  have hm : 0 < m := by exact_mod_cast (by positivity : 0 < r * (n : ℝ) ^ 2).trans_le hrm
  have hwin : |(n : ℝ)| ≤ (√r)⁻¹ * √(m : ℝ) := by
    rw [Nat.abs_cast, le_inv_mul_iff₀ (Real.sqrt_pos.2 hr)]
    exact Real.le_sqrt_of_sq_le (by rwa [mul_pow, Real.sq_sqrt hr.le])
  have hratio := hM m (by exact_mod_cast hnM.trans hrm) n
    (by simpa using Nat.modEq_iff_dvd.1 hmn)
  rw [hlaw.integral_rademacherMeasure, hlaw.variance_rademacherMeasure, mul_zero, Int.cast_natCast,
    sub_zero, Real.toNNReal_one, Nat.cast_ofNat] at hratio
  have hhit : (m : ℝ) * P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} =
      n * P.real {ω | ∑ i ∈ range m, ξ i ω = n} := by
    simpa only [partialSum_apply] using h.natCast_mul_measureReal_hittingAfter_natCast_eq n m
  -- The hitting-time theorem and the identity between the densities match the two ratios.
  have hkey : (n : ℝ) ^ 2 / 2 * P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} /
      levyPDFReal 0 1 (m / (n : ℝ) ^ 2) =
        √(m : ℝ) / 2 * P.real {ω | ∑ i ∈ range m, ξ i ω = n} /
          gaussianPDFReal 0 1 (n / √(m : ℝ)) := by
    rw [levyPDFReal_natCast_div_sq]
    field_simp
    rw [mul_comm _ (m : ℝ), hhit]
  rw [hkey]
  exact hratio hwin

end TauCeti.Probability
