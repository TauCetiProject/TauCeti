/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Calculus.IteratedDeriv.Polynomial
import TauCeti.Analysis.Calculus.IteratedDeriv.SumAffine
import TauCeti.Probability.Moments.Tail.Independent

/-!
# Independent linear forms in independent random variables

Let `X i` be finitely many independent real random variables, and suppose that the linear forms
`L = ∑ a i * X i` and `M = ∑ b i * X i`, with all coefficients nonzero, are independent. The
Darmois–Skitovich theorem says that every `X i` is then normal. This file does not prove normality
in general; it proves the first two steps towards it:

* every `X i` has finite moments of every finite order;
* if the indices are grouped by the ratio `b i / a i`, then the characteristic function of the part
  `∑ a i * X i` of `L` over each group equals `exp Q` near `0`, for a polynomial `Q` whose degree is
  at most the number of distinct ratios.

For two variables the degree is at most two, which already identifies the laws as normal; this is
the Kac–Bernstein theorem, `ProbabilityTheory.IndepFun.indepFun_add_sub_iff`.

For the moments, let `T = ∑ |X i|`. For a large constant `C`, the event `T ≥ C x` forces two of the
`|X i|` to be at least `x`, or both `|L|` and `|M|` to be at least a fixed multiple of `x`, so
`TauCeti.memLp_of_indepFun_of_sum_abs_le_imp` applies. For the second claim, the characteristic
functions `φ i` of the `X i` are then smooth, and independence gives
`∏ φ i (a i * t + b i * s) = φ_L t * φ_M s`. Taking logarithms near the origin gives the functional
equation of `TauCeti.iteratedDeriv_sum_eventuallyEq_zero_of_sum_add_mul_eq_add`.

## Main results

* `TauCeti.memLp_of_indepFun_sum_mul`: the moments.
* `ProbabilityTheory.iIndepFun.exists_polynomial_charFun_sum_eq_cexp`: the characteristic
  functions near `0`.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz). Page numbers are those of the revised version. Thm 5.3.1, p. 65.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]

/-- If `ε ≤ |c i| ≤ K` for all `i`, only `|z j|` is at least `x`, and `∑ |z i|` is large compared
with `x`, then the linear form `∑ c i * z i` has absolute value at least `K * x`. -/
private lemma mul_le_abs_sum_mul {c z : ι → ℝ} {ε K x : ℝ} (hε : 0 < ε) (hεc : ∀ i, ε ≤ |c i|)
    (hcK : ∀ i, |c i| ≤ K) (hx : 0 ≤ x) {j : ι} (hj : ∀ i, i ≠ j → |z i| ≤ x)
    (h : (Fintype.card ι + (Fintype.card ι + 1) * K / ε) * x ≤ ∑ i, |z i|) :
    K * x ≤ |∑ i, c i * z i| := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hcK j)
  set s := Finset.univ.erase j
  have hsn : (s.card : ℝ) ≤ n := Nat.cast_le.2 (Finset.card_le_univ s)
  -- The variables other than `z j` contribute at most `n x` and `n K x`.
  have hz : ∑ i ∈ s, |z i| ≤ n * x :=
    (Finset.sum_le_card_nsmul s _ x fun i hi ↦ hj i (Finset.ne_of_mem_erase hi)).trans
      (by rw [nsmul_eq_mul]; gcongr)
  have hcz : |∑ i ∈ s, c i * z i| ≤ n * (K * x) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul s _ (K * x)
      fun i hi ↦ ?_).trans (by rw [nsmul_eq_mul]; gcongr))
    rw [abs_mul]
    exact mul_le_mul (hcK i) (hj i (Finset.ne_of_mem_erase hi)) (abs_nonneg _) hK
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hzj : (n + 1) * K / ε * x ≤ |z j| := by linarith
  have hmain : (n + 1) * (K * x) ≤ |c j * z j| := by
    rw [abs_mul]
    calc (n + 1) * (K * x) = ε * ((n + 1) * K / ε * x) := by field_simp
      _ ≤ |c j| * |z j| := mul_le_mul (hεc j) hzj (by positivity) (abs_nonneg _)
  have := abs_sub_abs_le_abs_sub (c j * z j) (-∑ i ∈ s, c i * z i)
  rw [abs_neg, sub_neg_eq_add] at this
  linarith

/-- **Moments from independent linear forms.** Let `X i`, for `i` in a finite type, be pairwise
independent almost everywhere measurable real random variables. If two linear forms
`∑ a i * X i` and `∑ b i * X i` with nonzero coefficients are independent, then every `X i` has
finite moments of every finite order. -/
theorem memLp_of_indepFun_sum_mul [IsFiniteMeasure P] {X : ι → Ω → ℝ}
    (hXm : ∀ i, AEMeasurable (X i) P) (hX : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) {a b : ι → ℝ}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : (fun ω ↦ ∑ i, a i * X i ω) ⟂ᵢ[P] fun ω ↦ ∑ i, b i * X i ω) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (i : ι) : MemLp (X i) p P := by
  have : Nonempty ι := ⟨i⟩
  -- Bounds `ε ≤ |a i|, |b i| ≤ K`.
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i ↦ min |a i| |b i|
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i ↦ max |a i| |b i|
  set ε := min |a i₀| |b i₀|
  set K := max |a i₁| |b i₁|
  have hε : 0 < ε := lt_min (abs_pos.2 (ha i₀)) (abs_pos.2 (hb i₀))
  have hK : 0 < K := lt_max_of_lt_left (abs_pos.2 (ha i₁))
  set n : ℝ := (Fintype.card ι : ℝ)
  refine memLp_of_indepFun_of_sum_abs_le_imp (C := n + (n + 1) * K / ε) (g := fun x ↦ K * x) hXm hX
    (by fun_prop) (h.comp (measurable_const_mul K⁻¹) measurable_id) (fun ω ↦ ?_)
    (tendsto_id.const_mul_atTop hK) (fun x hx ω hω ↦ ?_) hp i
  · rw [Function.comp_apply, abs_mul, abs_of_pos (inv_pos.2 hK), inv_mul_le_iff₀ hK,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (hi₁ k)) (abs_nonneg _)
  · by_cases h2 : ∃ i j, i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|
    · exact Or.inl h2
    push Not at h2
    -- Some index `j` has `|X j ω| ≥ x`, and it is the only one.
    obtain ⟨j, hj⟩ : ∃ j, x ≤ |X j ω| := by
      by_contra! hlt
      have hle : ∑ k, |X k ω| ≤ n * x := (Finset.sum_le_card_nsmul Finset.univ _ x
        fun k _ ↦ (hlt k).le).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ])
      have : 0 < (n + 1) * K / ε * x := by positivity
      linarith
    have hother (k : ι) (hk : k ≠ j) : |X k ω| ≤ x := (h2 j k hk.symm hj).le
    refine Or.inr ⟨?_, mul_le_abs_sum_mul hε (fun k ↦ (hi₀ k).trans (min_le_right _ _))
      (fun k ↦ (le_max_right _ _).trans (hi₁ k)) hx.le hother hω⟩
    rw [Function.comp_apply, abs_mul, abs_of_pos (inv_pos.2 hK), le_inv_mul_iff₀ hK]
    exact mul_le_abs_sum_mul hε (fun k ↦ (hi₀ k).trans (min_le_left _ _))
      (fun k ↦ (le_max_left _ _).trans (hi₁ k)) hx.le hother hω

/-- For independent `X i` with independent linear forms `L = ∑ a i * X i` and `M = ∑ b i * X i`,
the characteristic functions satisfy `∏ φ i (a i * t + b i * s) = φ_L t * φ_M s`. -/
private lemma prod_charFun_add_eq_mul {X : ι → Ω → ℝ} (hX : iIndepFun X P)
    (hXm : ∀ i, AEMeasurable (X i) P) {a b : ι → ℝ}
    (h : (fun ω ↦ ∑ i, a i * X i ω) ⟂ᵢ[P] fun ω ↦ ∑ i, b i * X i ω) (t s : ℝ) :
    ∏ i, charFun (P.map (X i)) (a i * t + b i * s) =
      charFun (P.map fun ω ↦ ∑ i, a i * X i ω) t * charFun (P.map fun ω ↦ ∑ i, b i * X i ω) s := by
  have := hX.isProbabilityMeasure
  have hsum := (hX.comp (fun i x ↦ (a i * t + b i * s) * x)
    fun i ↦ measurable_const_mul _).charFun_map_fun_sum_eq_prod
      fun i ↦ (measurable_const_mul _).comp_aemeasurable (hXm i)
  have hadd := (h.comp (measurable_const_mul t) (measurable_const_mul s)).charFun_map_fun_add_eq_mul
    (by fun_prop) (by fun_prop)
  have hform : (fun ω ↦ ∑ i, ((fun x ↦ (a i * t + b i * s) * x) ∘ X i) ω) =
      fun ω ↦ ((t * ·) ∘ fun ω ↦ ∑ i, a i * X i ω) ω +
        ((s * ·) ∘ fun ω ↦ ∑ i, b i * X i ω) ω := by
    funext ω
    simp only [Function.comp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hform, hadd] at hsum
  have h1 := congrFun hsum 1
  simp only [Finset.prod_apply, Pi.mul_apply, Function.comp_def] at h1
  rw [charFun_map_mul_comp (by fun_prop), charFun_map_mul_comp (by fun_prop)] at h1
  simp_rw [charFun_map_mul_comp (hXm _), mul_one] at h1
  exact h1.symm

/-- Let `φ i : ℝ → ℂ` be continuous at `0` with `φ i 0 = 1`. If
`∏ φ i (a i * t + b i * s) = u t * v s` for all `t` and `s`, then the logarithms of the `φ i`
satisfy the corresponding additive equation near the origin. -/
private lemma eventually_sum_log_eq_add {φ : ι → ℝ → ℂ} (hφ : ∀ i, ContinuousAt (φ i) 0)
    (hφ0 : ∀ i, φ i 0 = 1) {a b : ι → ℝ} {u v : ℝ → ℂ}
    (h : ∀ t s, ∏ i, φ i (a i * t + b i * s) = u t * v s) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ∑ i, log (φ i (a i * p.1 + b i * p.2)) =
      ∑ i, log (φ i (a i * p.1)) + ∑ i, log (φ i (b i * p.2)) := by
  have hφt {l : ℝ × ℝ → ℝ} (hl : Continuous l) (hl0 : l (0, 0) = 0) (i : ι) :
      Tendsto (fun p ↦ φ i (l p)) (𝓝 (0, 0)) (𝓝 1) := by
    have hl' : Tendsto l (𝓝 (0, 0)) (𝓝 0) := by simpa only [hl0] using hl.tendsto (0, 0)
    simpa only [hφ0, Function.comp_def] using (hφ i).tendsto.comp hl'
  have hlog {l : ι → ℝ × ℝ → ℝ} (hl : ∀ i, Continuous (l i)) (hl0 : ∀ i, l i (0, 0) = 0) :
      Tendsto (fun p ↦ ∑ i, log (φ i (l i p))) (𝓝 (0, 0)) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      (hφt (hl i) (hl0 i) i).clog one_mem_slitPlane
  have hne {l : ι → ℝ × ℝ → ℝ} (hl : ∀ i, Continuous (l i)) (hl0 : ∀ i, l i (0, 0) = 0) :
      ∀ᶠ p in 𝓝 (0, 0), exp (∑ i, log (φ i (l i p))) = ∏ i, φ i (l i p) := by
    filter_upwards [eventually_all.2 fun i ↦ (hφt (hl i) (hl0 i) i).eventually_ne one_ne_zero]
      with p hp
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ exp_log (hp i)
  have him {f : ℝ × ℝ → ℂ} (hf : Tendsto f (𝓝 (0, 0)) (𝓝 0)) :
      ∀ᶠ p in 𝓝 (0, 0), -Real.pi < (f p).im ∧ (f p).im ≤ Real.pi := by
    have := (continuous_im.tendsto 0).comp hf
    rw [zero_im] at this
    exact (this.eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)).mono
      fun p hp ↦ ⟨hp.1, hp.2.le⟩
  have huv : u 0 * v 0 = 1 := by
    rw [← h 0 0]
    simp [hφ0]
  have hc (i : ι) : Continuous fun p : ℝ × ℝ ↦ a i * p.1 + b i * p.2 := by fun_prop
  have hc₁ (i : ι) : Continuous fun p : ℝ × ℝ ↦ a i * p.1 := by fun_prop
  have hc₂ (i : ι) : Continuous fun p : ℝ × ℝ ↦ b i * p.2 := by fun_prop
  have hlim₂ := (hlog hc₁ (by simp)).add (hlog hc₂ (by simp))
  rw [add_zero] at hlim₂
  filter_upwards [him (hlog hc (by simp)), him hlim₂, hne hc (by simp), hne hc₁ (by simp),
    hne hc₂ (by simp)] with p h₁ h₂ he he₁ he₂
  refine exp_inj_of_neg_pi_lt_of_le_pi h₁.1 h₁.2 h₂.1 h₂.2 ?_
  have ht := h p.1 0
  have hs := h 0 p.2
  simp only [mul_zero, add_zero, zero_add] at ht hs
  rw [Complex.exp_add, he, he₁, he₂, h, ht, hs]
  linear_combination (-(u p.1 * v p.2)) * huv

/-- **Characteristic functions of independent linear forms.** Let `X i`, for `i` in a finite type,
be independent, and let the linear forms `∑ a i * X i` and `∑ b i * X i` with nonzero coefficients
be independent. Then for every `k` the characteristic function of the partial sum of `a i * X i`
over the indices with `b i / a i = b k / a k` equals `exp Q` near `0`, for a polynomial `Q` whose
degree is at most the number of distinct ratios `b i / a i`. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_polynomial_charFun_sum_eq_cexp {X : ι → Ω → ℝ}
    (hX : iIndepFun X P) (hXm : ∀ i, AEMeasurable (X i) P) {a b : ι → ℝ} (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) (h : (fun ω ↦ ∑ i, a i * X i ω) ⟂ᵢ[P] fun ω ↦ ∑ i, b i * X i ω) (k : ι) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ (Finset.univ.image fun i ↦ b i / a i).card ∧
      ∀ᶠ t : ℝ in 𝓝 0,
        charFun (P.map fun ω ↦ ∑ i with b i / a i = b k / a k, a i * X i ω) t =
          exp (Q.eval (t : ℂ)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hμ (i : ι) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hXm i)).2 this
  set φ : ι → ℝ → ℂ := fun i ↦ charFun (P.map (X i))
  have hφ0 (i : ι) : φ i 0 = 1 := by simp [φ]
  have hφs (i : ι) (N : ℕ) : ContDiff ℝ N (φ i) := contDiff_charFun <|
    (memLp_map_measure_iff aestronglyMeasurable_id (hXm i)).2
      (memLp_of_indepFun_sum_mul hXm (fun _ _ hij ↦ hX.indepFun hij) ha hb h (by simp) i)
  set m := (Finset.univ.image fun i ↦ b i / a i).card
  set L : ι → ℝ → ℂ := fun i t ↦ log (φ i (a i * t)) with hL
  have hLs (i : ι) : ContDiffAt ℝ (m + 1 : ℕ) (L i) 0 := by
    have h1 : ContDiffAt ℝ (m + 1 : ℕ) (fun t ↦ φ i (a i * t)) 0 :=
      ((hφs i _).comp (by fun_prop)).contDiffAt
    refine ((contDiffAt_log ?_).restrict_scalars ℝ).comp (0 : ℝ) h1
    simp [hφ0]
  -- The logarithms solve the additive functional equation, with slopes `b i / a i`.
  have hfun := eventually_sum_log_eq_add (fun i ↦ (hφs i 0).continuous.continuousAt) hφ0
    (prod_charFun_add_eq_mul hX hXm h)
  have hzero := iteratedDeriv_sum_eventuallyEq_zero_of_sum_add_mul_eq_add (N := m + 1)
    (b := fun i ↦ b i / a i) (Q := L) (w₁ := fun t ↦ ∑ i, log (φ i (a i * t)))
    (w₂ := fun s ↦ ∑ i, log (φ i (b i * s)))
    (Nat.lt_succ_of_le (Finset.card_le_card (Finset.erase_subset _ _))) hLs
    (hfun.mono fun p hp ↦ by
      rw [← hp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hL]
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (ha i)])
    (div_ne_zero (hb k) (ha k))
  set S := Finset.univ.filter fun i ↦ b i / a i = b k / a k
  have hsum : ContDiffAt ℝ (m + 1 : ℕ) (∑ i ∈ S, L i) 0 := by
    have := ContDiffAt.sum (s := S) fun i _ ↦ hLs i
    simpa only [Finset.sum_fn] using this
  obtain ⟨Q, hQ, hSQ⟩ := hsum.exists_mem_degreeLT_eventuallyEq_eval_ofReal hzero
  refine ⟨Q, Polynomial.natDegree_le_iff_degree_le.2
    (Order.lt_succ_iff.1 (Polynomial.mem_degreeLT.1 hQ)), ?_⟩
  have hne : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, φ i (a i * t) ≠ 0 := eventually_all.2 fun i ↦
    ((hφs i 0).continuous.comp (continuous_const_mul (a i))).continuousAt.eventually_ne
      (by simp [hφ0])
  have hprod := ((hX.comp (fun i x ↦ a i * x) fun i ↦ measurable_const_mul _).restrict
    S).charFun_map_fun_finsetSum_eq_prod fun i _ ↦
      (measurable_const_mul (a i)).comp_aemeasurable (hXm i)
  filter_upwards [hSQ, hne] with t ht htne
  have hexp : exp ((∑ i ∈ S, L i) t) = ∏ i ∈ S, φ i (a i * t) := by
    rw [Finset.sum_apply, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ exp_log (htne i)
  have hchar : charFun (P.map fun ω ↦ ∑ i ∈ S, a i * X i ω) t = ∏ i ∈ S, φ i (a i * t) := by
    refine (congrFun hprod t).trans ?_
    rw [Finset.prod_apply]
    exact Finset.prod_congr rfl fun i _ ↦ charFun_map_mul_comp (hXm i) (a i) t
  rw [hchar, ← hexp, ht, RCLike.ofReal_eq_complex_ofReal]

end TauCeti
