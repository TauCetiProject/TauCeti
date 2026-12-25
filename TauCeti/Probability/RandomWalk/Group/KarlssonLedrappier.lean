/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Algebra.Order.Hom.GroupNorm
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences

/-!
# The linear drift of a random walk and additive functions (Karlsson–Ledrappier)

Let `μ` be a probability measure on a countable discrete group `Γ`, the step law of the random
walk that multiplies its position on the right by independent steps of law `μ`, so that started
at the identity its position at time `n` has law `μ^{*n} = μ.mconvolutionPower n`. Let `ℓ` be a
symmetric subadditive function on `Γ` (for instance a word length) with finite first moment
`∫ ℓ dμ`. Karlsson and Ledrappier showed that the linear drift of `ℓ` along the walk is
carried by a function `φ` with `|φ (a * b) - φ b| ≤ ℓ a`: the expected increment of `φ` along one
step from any point is the constant `∫ φ dμ`, and this constant is a limit point of the averaged
expected lengths `E ℓ(X_n) / n = (∫ ℓ dμ^{*n}) / n`.

The function `φ` is a limit, along a subsequence, of the Cesàro averages of
`a ↦ E ℓ(a X_k) - E ℓ(X_k)`; such a subsequence exists by Tychonoff's theorem, since `Γ` is
countable. For each `a`, the function `x ↦ φ (a * x) - φ x` is then bounded and harmonic for the
walk. When every bounded harmonic function is constant (the Liouville property of the walk), `φ`
is additive, and for a symmetric step law the averaged expected lengths have `0` as a limit point.
Together with the convergence of `E ℓ(X_n) / n` to the speed of the walk, this shows that the
speed is the mean `∫ φ dμ` of an additive function, and that a symmetric walk with the Liouville
property has speed `0`.

## Main results

* `MeasureTheory.Measure.exists_forall_integral_mul_eq_add_integral`: there is `φ` with
  `φ 1 = 0`, `|φ (a * b) - φ b| ≤ ℓ a`, `∫ φ (a * g) dμ(g) = φ a + ∫ φ dμ` for every `a`, and
  `∫ φ dμ` a limit point of `(∫ ℓ dμ^{*n}) / n`.
* `MeasureTheory.Measure.exists_hom_mapClusterPt_integral_of_liouville`: if every bounded
  harmonic function of the walk is constant, then `φ` can be taken additive with `|φ| ≤ ℓ`.
* `MeasureTheory.Measure.mapClusterPt_zero_integral_div_of_liouville`: if moreover `μ` is
  invariant under inversion, then `0` is a limit point of `(∫ ℓ dμ^{*n}) / n`.

## References

* A. Karlsson and F. Ledrappier, Linear drift and Poisson boundary for random walks, *Pure Appl.
  Math. Q.* 3 (2007), 1027–1036.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 14.22 and its proof, pp. 482–483.
-/

public section

open Filter Topology Finset TauCeti

namespace MeasureTheory.Measure

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
  {μ : Measure Γ} {ℓ : Γ → ℝ}

section Increment

/-- The expected increment `E (ℓ(a X_k) - ℓ(X_k))` of `ℓ` under left multiplication by `a`, for
the position `X_k` of law `μ^{*k}`. -/
private noncomputable def incr (μ : Measure Γ) (ℓ : Γ → ℝ) (k : ℕ) (a : Γ) : ℝ :=
  ∫ x, (ℓ (a * x) - ℓ x) ∂μ.mconvolutionPower k

/-- The Cesàro average of the first `n` expected increments. -/
private noncomputable def ces (μ : Measure Γ) (ℓ : Γ → ℝ) (n : ℕ) (a : Γ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ range n, incr μ ℓ k a

variable [IsProbabilityMeasure μ] (hmul : ∀ a b, ℓ (a * b) ≤ ℓ a + ℓ b) (hinv : ∀ a, ℓ a⁻¹ = ℓ a)
include hmul hinv

private lemma incr_mul_sub (k : ℕ) (a b : Γ) :
    incr μ ℓ k (a * b) - incr μ ℓ k b =
      ∫ x, (ℓ (a * (b * x)) - ℓ (b * x)) ∂μ.mconvolutionPower k := by
  have hb : Integrable (fun x ↦ ℓ (b * x) - ℓ x) (μ.mconvolutionPower k) :=
    .of_bound Measurable.of_discrete.aestronglyMeasurable _
      (ae_of_all _ (abs_map_mul_sub_le_of_map_mul_le_add hmul hinv b))
  have hab : Integrable (fun x ↦ ℓ (a * b * x) - ℓ x) (μ.mconvolutionPower k) :=
    .of_bound Measurable.of_discrete.aestronglyMeasurable _
      (ae_of_all _ (abs_map_mul_sub_le_of_map_mul_le_add hmul hinv (a * b)))
  rw [incr, incr, ← integral_sub hab hb]
  simp only [mul_assoc, sub_sub_sub_cancel_right]

private lemma abs_incr_mul_sub_le (k : ℕ) (a b : Γ) :
    |incr μ ℓ k (a * b) - incr μ ℓ k b| ≤ ℓ a := by
  have h := norm_integral_le_of_norm_le_const (μ := μ.mconvolutionPower k)
    (ae_of_all _ fun x ↦
      (Real.norm_eq_abs _).symm ▸ abs_map_mul_sub_le_of_map_mul_le_add hmul hinv a (b * x))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs, ← incr_mul_sub hmul hinv] at h

omit [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] hmul hinv in
@[simp] private lemma incr_one (k : ℕ) : incr μ ℓ k 1 = 0 := by
  simp [incr]

private lemma abs_incr_le (k : ℕ) (a : Γ) : |incr μ ℓ k a| ≤ ℓ a := by
  simpa using abs_incr_mul_sub_le (μ := μ) hmul hinv k a 1

private lemma integrable_incr (hℓ : Integrable ℓ μ) (k : ℕ) : Integrable (incr μ ℓ k) μ :=
  hℓ.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ (abs_incr_le hmul hinv k))

private lemma abs_ces_mul_sub_le (n : ℕ) (a b : Γ) :
    |ces μ ℓ n (a * b) - ces μ ℓ n b| ≤ ℓ a := by
  have h0 : 0 ≤ ℓ a := (abs_nonneg _).trans (abs_incr_le (μ := μ) hmul hinv 0 a)
  rw [ces, ces, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h0
  calc (n : ℝ)⁻¹ * |∑ k ∈ range n, (incr μ ℓ k (a * b) - incr μ ℓ k b)|
      ≤ (n : ℝ)⁻¹ * ∑ _k ∈ range n, ℓ a := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun k _ ↦ abs_incr_mul_sub_le hmul hinv k a b)
    _ = ℓ a := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity),
          one_mul]

omit [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] hmul hinv in
@[simp] private lemma ces_one (n : ℕ) : ces μ ℓ n 1 = 0 := by
  simp [ces]

private lemma abs_ces_le (n : ℕ) (a : Γ) : |ces μ ℓ n a| ≤ ℓ a := by
  simpa using abs_ces_mul_sub_le (μ := μ) hmul hinv n a 1

/-- One step of the walk raises the index of the expected increment by one, at the cost of the
mean increment `∫ incr k dμ`. -/
private lemma integral_incr_mul [Countable Γ] (hℓ : Integrable ℓ μ) (k : ℕ) (a : Γ) :
    ∫ g, incr μ ℓ k (a * g) ∂μ = incr μ ℓ (k + 1) a + ∫ g, incr μ ℓ k g ∂μ := by
  have hD : Integrable (fun g ↦ incr μ ℓ k (a * g) - incr μ ℓ k g) μ :=
    .of_bound Measurable.of_discrete.aestronglyMeasurable (ℓ a)
      (ae_of_all _ (abs_incr_mul_sub_le hmul hinv k a))
  have hI := integrable_incr hmul hinv hℓ k
  have hF : Integrable (fun y ↦ ℓ (a * y) - ℓ y) (μ ∗ₘ μ.mconvolutionPower k) :=
    .of_bound Measurable.of_discrete.aestronglyMeasurable _
      (ae_of_all _ (abs_map_mul_sub_le_of_map_mul_le_add hmul hinv a))
  calc ∫ g, incr μ ℓ k (a * g) ∂μ
      = ∫ g, ((incr μ ℓ k (a * g) - incr μ ℓ k g) + incr μ ℓ k g) ∂μ := by simp
    _ = ∫ g, (incr μ ℓ k (a * g) - incr μ ℓ k g) ∂μ + ∫ g, incr μ ℓ k g ∂μ := integral_add hD hI
    _ = incr μ ℓ (k + 1) a + ∫ g, incr μ ℓ k g ∂μ := by
        simp_rw [incr_mul_sub hmul hinv]
        rw [incr, mconvolutionPower_succ', integral_mconv hF]

/-- A symmetric subadditive function integrable under `μ` is integrable under every convolution
power of `μ`, since `ℓ (x * y) ≤ ℓ x + ℓ y`. -/
private lemma integrable_mconvolutionPower [Countable Γ] (hℓ : Integrable ℓ μ) (n : ℕ) :
    Integrable ℓ (μ.mconvolutionPower n) := by
  have h0 (a : Γ) : 0 ≤ ℓ a := (abs_nonneg _).trans
    (abs_map_mul_sub_le_of_map_mul_le_add hmul hinv a 1)
  induction n with
  | zero => exact mconvolutionPower_zero μ ▸ integrable_dirac (by simp)
  | succ n ih =>
    rw [mconvolutionPower_succ', Measure.mconv, integrable_map_measure
      Measurable.of_discrete.aestronglyMeasurable (by fun_prop)]
    refine ((hℓ.comp_fst _).add (ih.comp_snd _)).mono'
      (Measurable.of_discrete.comp measurable_mul).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    simpa [abs_of_nonneg (h0 _)] using hmul p.1 p.2

/-- The mean expected increment is the growth `E ℓ(X_{k+1}) - E ℓ(X_k)` of the expected length. -/
private lemma integral_incr [Countable Γ] (hint : ∀ n, Integrable ℓ (μ.mconvolutionPower n))
    (k : ℕ) :
    ∫ g, incr μ ℓ k g ∂μ =
      ∫ x, ℓ x ∂μ.mconvolutionPower (k + 1) - ∫ x, ℓ x ∂μ.mconvolutionPower k := by
  have hℓ : Integrable ℓ μ := by simpa using hint 1
  have hI := integrable_incr hmul hinv hℓ k
  have hA : ∀ g, ∫ x, ℓ (g * x) ∂μ.mconvolutionPower k =
      incr μ ℓ k g + ∫ x, ℓ x ∂μ.mconvolutionPower k := fun g ↦ by
    rw [incr, ← integral_add (.of_bound Measurable.of_discrete.aestronglyMeasurable _
      (ae_of_all _ (abs_map_mul_sub_le_of_map_mul_le_add hmul hinv g))) (hint k)]
    simp
  have h := integral_mconv (μ := μ) (ν := μ.mconvolutionPower k)
    (by rw [← mconvolutionPower_succ']; exact hint (k + 1))
  rw [← mconvolutionPower_succ'] at h
  simp_rw [h, hA]
  rw [integral_add hI (integrable_const _)]
  simp

/-- One step of the walk moves the Cesàro averages by their mean, up to an error of order
`1 / n`. -/
private lemma integral_ces_mul [Countable Γ] (hℓ : Integrable ℓ μ) (n : ℕ) (a : Γ) :
    ∫ g, ces μ ℓ n (a * g) ∂μ =
      ces μ ℓ n a + (n : ℝ)⁻¹ * (incr μ ℓ n a - incr μ ℓ 0 a) + ∫ g, ces μ ℓ n g ∂μ := by
  have hI : ∀ k ∈ range n, Integrable (fun g ↦ incr μ ℓ k g) μ := fun k _ ↦
    integrable_incr hmul hinv hℓ k
  have hIa : ∀ k ∈ range n, Integrable (fun g ↦ incr μ ℓ k (a * g)) μ := fun k _ ↦
    ((integrable_const (ℓ a)).add hℓ).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun g ↦ (abs_incr_le (μ := μ) hmul hinv k _).trans (hmul a g))
  have hsum : ∑ k ∈ range n, incr μ ℓ (k + 1) a =
      ∑ k ∈ range n, incr μ ℓ k a + (incr μ ℓ n a - incr μ ℓ 0 a) := by
    have h1 := sum_range_succ (fun k ↦ incr μ ℓ k a) n
    have h2 := sum_range_succ' (fun k ↦ incr μ ℓ k a) n
    linarith
  simp only [ces, integral_const_mul, integral_finsetSum _ hI, integral_finsetSum _ hIa,
    integral_incr_mul hmul hinv hℓ, sum_add_distrib, hsum]
  ring

/-- The mean of the Cesàro averages is the averaged growth of the expected length. -/
private lemma integral_ces [Countable Γ] (hint : ∀ n, Integrable ℓ (μ.mconvolutionPower n))
    (n : ℕ) :
    ∫ g, ces μ ℓ n g ∂μ =
      (n : ℝ)⁻¹ * (∫ x, ℓ x ∂μ.mconvolutionPower n - ∫ x, ℓ x ∂μ.mconvolutionPower 0) := by
  have hℓ : Integrable ℓ μ := by simpa using hint 1
  have hI : ∀ k ∈ range n, Integrable (fun g ↦ incr μ ℓ k g) μ := fun k _ ↦
    integrable_incr hmul hinv hℓ k
  simp only [ces, integral_const_mul]
  rw [integral_finsetSum _ hI]
  simp only [integral_incr hmul hinv hint]
  rw [sum_range_sub (fun k ↦ ∫ x, ℓ x ∂μ.mconvolutionPower k)]

end Increment

section Drift

variable [Countable Γ]

/-- **The Karlsson–Ledrappier function.** Let `μ` be a probability measure on a countable discrete
group and `ℓ` a symmetric subadditive, `μ`-integrable function. There is a function `φ` with
`φ 1 = 0` and `|φ (a * b) - φ b| ≤ ℓ a` whose expected increment along one step of the walk is the
same constant `∫ φ dμ` from every point `a`, and this constant is a limit point of the averaged
expected lengths `(∫ ℓ dμ^{*n}) / n`. -/
theorem exists_forall_integral_mul_eq_add_integral (μ : Measure Γ) [IsProbabilityMeasure μ]
    (hmul : ∀ a b, ℓ (a * b) ≤ ℓ a + ℓ b) (hinv : ∀ a, ℓ a⁻¹ = ℓ a)
    (hℓ : Integrable ℓ μ) :
    ∃ φ : Γ → ℝ, φ 1 = 0 ∧ (∀ a b, |φ (a * b) - φ b| ≤ ℓ a) ∧
      (∀ a, ∫ g, φ (a * g) ∂μ = φ a + ∫ g, φ g ∂μ) ∧
      MapClusterPt (∫ g, φ g ∂μ) atTop (fun n : ℕ ↦ (∫ g, ℓ g ∂μ.mconvolutionPower n) / n) := by
  have hint := integrable_mconvolutionPower hmul hinv hℓ
  -- The Cesàro averages lie in the compact set of functions bounded by `ℓ`, which is sequentially
  -- compact because `Γ` is countable.
  obtain ⟨φ, -, ψ, hψ, hlim⟩ :=
    (isCompact_univ_pi fun b ↦ isCompact_Icc (a := -ℓ b) (b := ℓ b)).tendsto_subseq
      (x := fun n ↦ ces μ ℓ n) fun n b _ ↦ abs_le.1 (abs_ces_le hmul hinv n b)
  have hφ (b : Γ) : Tendsto (fun j ↦ ces μ ℓ (ψ j) b) atTop (𝓝 (φ b)) :=
    tendsto_pi_nhds.1 hlim b
  have hφ1 : φ 1 = 0 := tendsto_nhds_unique (hφ 1) (by simp)
  have hbd (a b : Γ) : |φ (a * b) - φ b| ≤ ℓ a :=
    le_of_tendsto' ((hφ (a * b)).sub (hφ b)).abs fun j ↦ abs_ces_mul_sub_le hmul hinv _ a b
  -- Dominated convergence passes the integrals against one step to the limit.
  have hstep (a : Γ) :
      Tendsto (fun j ↦ ∫ g, ces μ ℓ (ψ j) (a * g) ∂μ) atTop (𝓝 (∫ g, φ (a * g) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun g ↦ ℓ a + ℓ g)
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) ((integrable_const _).add hℓ)
      (fun _ ↦ ae_of_all _ fun g ↦
        (Real.norm_eq_abs _).symm ▸ (abs_ces_le hmul hinv _ _).trans (hmul a g))
      (ae_of_all _ fun g ↦ hφ (a * g))
  have hmean : Tendsto (fun j ↦ ∫ g, ces μ ℓ (ψ j) g ∂μ) atTop (𝓝 (∫ g, φ g ∂μ)) := by
    simpa using hstep 1
  have hψ' : Tendsto (fun j ↦ ((ψ j : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)
  have herr (a : Γ) :
      Tendsto (fun j ↦ ((ψ j : ℕ) : ℝ)⁻¹ * (incr μ ℓ (ψ j) a - incr μ ℓ 0 a)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j ↦ ?_) (by simpa using hψ'.mul_const (2 * ℓ a))
    rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
    gcongr
    linarith [abs_sub (incr μ ℓ (ψ j) a) (incr μ ℓ 0 a), abs_incr_le (μ := μ) hmul hinv (ψ j) a,
      abs_incr_le (μ := μ) hmul hinv 0 a]
  refine ⟨φ, hφ1, hbd, fun a ↦ tendsto_nhds_unique (hstep a) ?_, ?_⟩
  · simp_rw [integral_ces_mul hmul hinv hℓ]
    simpa using ((hφ a).add (herr a)).add hmean
  · refine MapClusterPt.of_comp hψ.tendsto_atTop (Tendsto.mapClusterPt ?_)
    have h (n : ℕ) : (∫ g, ℓ g ∂μ.mconvolutionPower n) / n =
        ∫ g, ces μ ℓ n g ∂μ + (n : ℝ)⁻¹ * ∫ g, ℓ g ∂μ.mconvolutionPower 0 := by
      rw [integral_ces hmul hinv hint]
      ring
    simp only [Function.comp_def, h]
    simpa using hmean.add (hψ'.mul_const (∫ g, ℓ g ∂μ.mconvolutionPower 0))

/-- **Karlsson–Ledrappier.** Let `μ` be a probability measure on a countable discrete group and
`ℓ` a symmetric subadditive, `μ`-integrable function. If the walk with step law `μ` has the
Liouville property, that is, every bounded function `u` with `∫ u (x * g) dμ(g) = u x` for all
`x` is constant, then there is an additive function `φ` with
`|φ| ≤ ℓ` whose mean `∫ φ dμ` is a limit point of the averaged expected lengths
`(∫ ℓ dμ^{*n}) / n`. -/
theorem exists_hom_mapClusterPt_integral_of_liouville (μ : Measure Γ) [IsProbabilityMeasure μ]
    (hmul : ∀ a b, ℓ (a * b) ≤ ℓ a + ℓ b) (hinv : ∀ a, ℓ a⁻¹ = ℓ a)
    (hℓ : Integrable ℓ μ)
    (hL : ∀ u : Γ → ℝ, (∃ C, ∀ x, |u x| ≤ C) → (∀ x, ∫ g, u (x * g) ∂μ = u x) →
      ∀ x y, u x = u y) :
    ∃ φ : Γ → ℝ, (∀ a b, φ (a * b) = φ a + φ b) ∧ (∀ g, |φ g| ≤ ℓ g) ∧
      MapClusterPt (∫ g, φ g ∂μ) atTop (fun n : ℕ ↦ (∫ g, ℓ g ∂μ.mconvolutionPower n) / n) := by
  obtain ⟨φ, hφ1, hbd, hstep, hcl⟩ := exists_forall_integral_mul_eq_add_integral μ hmul hinv hℓ
  have hφℓ (b : Γ) : |φ b| ≤ ℓ b := by simpa [hφ1] using hbd b 1
  have hφint (c : Γ) : Integrable (fun g ↦ φ (c * g)) μ :=
    ((integrable_const (ℓ c)).add hℓ).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        linarith [abs_sub_abs_le_abs_sub (φ (c * g)) (φ g), hbd c g, hφℓ g])
  refine ⟨φ, fun a b ↦ ?_, hφℓ, hcl⟩
  -- `x ↦ φ (a * x) - φ x` is bounded and harmonic, hence constant.
  have hu := hL (fun x ↦ φ (a * x) - φ x) ⟨ℓ a, hbd a⟩ (fun x ↦ by
    simp_rw [← mul_assoc]
    rw [integral_sub (hφint (a * x)) (hφint x), hstep, hstep]
    ring) b 1
  simp only [mul_one, hφ1, sub_zero] at hu
  linarith

/-- **Karlsson–Ledrappier, symmetric case.** Let `μ` be a probability measure on a countable
discrete group, invariant under inversion, and `ℓ` a symmetric subadditive, `μ`-integrable
function. If the walk with step law `μ` has the Liouville property, then `0` is a limit point of
the averaged expected lengths `(∫ ℓ dμ^{*n}) / n`. -/
theorem mapClusterPt_zero_integral_div_of_liouville (μ : Measure Γ) [IsProbabilityMeasure μ]
    [μ.IsInvInvariant] (hmul : ∀ a b, ℓ (a * b) ≤ ℓ a + ℓ b) (hinv : ∀ a, ℓ a⁻¹ = ℓ a)
    (hℓ : Integrable ℓ μ)
    (hL : ∀ u : Γ → ℝ, (∃ C, ∀ x, |u x| ≤ C) → (∀ x, ∫ g, u (x * g) ∂μ = u x) →
      ∀ x y, u x = u y) :
    MapClusterPt 0 atTop (fun n : ℕ ↦ (∫ g, ℓ g ∂μ.mconvolutionPower n) / n) := by
  obtain ⟨φ, hadd, -, hcl⟩ := exists_hom_mapClusterPt_integral_of_liouville μ hmul hinv hℓ hL
  have hφinv (g : Γ) : φ g⁻¹ = -φ g := by
    have h1 : φ 1 = 0 := by simpa using hadd 1 1
    have h := hadd g⁻¹ g
    rw [inv_mul_cancel, h1] at h
    linarith
  have h := integral_inv_eq_self φ μ
  simp only [hφinv, integral_neg] at h
  rwa [show ∫ g, φ g ∂μ = 0 by linarith] at hcl

end Drift

end MeasureTheory.Measure
