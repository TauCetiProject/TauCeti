/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.Complex.AnalyticTsum
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The regularized hypergeometric series as a function of its parameters

Mathlib's `Complex.regularizedHGFun a b z` is the sum of the regularized hypergeometric series
`∑ₙ (a₁)ₙ ⋯ (a_p)ₙ zⁿ/(Γ(b₁ + n) ⋯ Γ(b_q + n) n!)`. Write its parameters as vectors
`α : Fin p → ℂ` and `β : Fin q → ℂ`, that is `a = univ.val.map α` and `b = univ.val.map β`. Every
term of the series is then entire in `(α, β, z)`, because `1/Γ` is entire. When `p ≤ q + 1` the
series converges locally uniformly in all variables on `{(α, β, z) | ‖z‖ < 1}`, and when `p ≤ q`
on the whole space. So its sum is jointly holomorphic there (DLMF §16.2(v)).

The local bound is the classical majorant argument. On a ball where every parameter has norm at
most `M - 1` and `‖z‖ ≤ r`, the estimates `|(α)ₙ| ≤ (M)ₙ` and, from the index `M` on,
`|1/Γ(β + M + k)| ≤ C/k!` dominate the term of index `M + k` by a constant times the term of
index `k` of the series with `p` upper parameters `2M` and `q` lower parameters `1` at the point
`r`. That series converges absolutely for every `r` when `p ≤ q`, and for `r < 1` when
`p = q + 1`.

The joint analyticity of `₀F₁(; b; z)` in `(b, z) ∈ ℂ × ℂ` is the case `p = 0`, `q = 1`, proved
here; it makes `₀F₁` an entire function of its parameter, which is what makes the Bessel function
`J_ν(z)` entire in its order. The joint holomorphy of the regularized Kummer function `₁F₁`, of
`₁F₂(1; b₁, b₂; x)` and of Gauss's `₂F₁` (`Complex.differentiable_regularizedHGFun_singleton`,
`Complex.analyticAt_uncurry_regularizedHGFun_one_pair`,
`Complex.analyticAt_uncurry_regularizedGaussHGFun`) are also special cases of the theorem here.

## Main results

* `Complex.analyticOnNhd_uncurry_regularizedHGFun`: for `p ≤ q + 1`,
  `(α, β, z) ↦ regularizedHGFun (univ.val.map α) (univ.val.map β) z` is analytic on
  `(Fin p → ℂ) × (Fin q → ℂ) × ℂ` where `‖z‖ < 1`, and everywhere when `p ≤ q`.
* `AnalyticAt.regularizedHGFun_map_univ`: the same for parameter vectors and argument given by
  analytic maps.
* `Complex.analyticAt_uncurry_regularizedHGFun_zero_singleton`,
  `AnalyticAt.regularizedHGFun_zero_singleton`,
  `DifferentiableWithinAt.regularizedHGFun_zero_singleton`,
  `DifferentiableAt.regularizedHGFun_zero_singleton`,
  `DifferentiableOn.regularizedHGFun_zero_singleton`,
  `Differentiable.regularizedHGFun_zero_singleton`: `₀F₁(; b; z)` is jointly analytic in
  `(b, z) ∈ ℂ × ℂ`, and so entire in the parameter `b`; composition with analytic or holomorphic
  maps on complex normed spaces.
* `Complex.hasSum_deriv_regularizedHGFun_zero_singleton_left`: the series of `₀F₁(; c; w)` may be
  differentiated termwise in the parameter `c`.
* `Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re`: for real `b` and `y`, the real
  part of `₀F₁(; b; y)` is jointly continuous in `(b, y)`.

## References

* NIST Digital Library of Mathematical Functions, §16.2(v).
-/

public section

noncomputable section

open Filter Finset
open scoped Nat

namespace Complex

variable {p q : ℕ}

/-- The norm of the term of index `k` of the majorant series, with `p` upper parameters `N` and
`q` lower parameters `1`, at a point `r ≥ 0`: `((N)ₖ)ᵖ rᵏ / (k!)^(q + 1)`. -/
private theorem norm_regularizedHGFunCoeff_replicate_mul_pow (N k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖regularizedHGFunCoeff (Multiset.replicate p (N : ℂ)) (Multiset.replicate q 1) k *
        (r : ℂ) ^ k‖ =
      (N.ascFactorial k : ℝ) ^ p * ((k ! : ℝ)⁻¹ * ((k ! : ℝ)⁻¹) ^ q) * r ^ k := by
  rw [regularizedHGFunCoeff, Multiset.map_replicate, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.prod_replicate, ascPochhammer_nat_eq_natCast_ascFactorial,
    add_comm (1 : ℂ), Gamma_nat_eq_factorial]
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr]
  ring

/-- The tail estimate behind the joint holomorphy. If every upper parameter has norm at most `M`,
every lower parameter `β` has `‖β‖ + 1 ≤ M` and `‖1/Γ(β + M)‖ ≤ CΓ`, and `‖z‖ ≤ r`, then the term
of index `M + k` of the series is at most a constant times the term of index `k` of the majorant
series with upper parameters `2M` and lower parameters `1` at `r`. -/
private theorem norm_regularizedHGFunCoeff_map_univ_mul_pow_add_le {α : Fin p → ℂ}
    {β : Fin q → ℂ} {z : ℂ} {M k : ℕ} {CΓ r : ℝ} (hα : ∀ i, ‖α i‖ ≤ M)
    (hβ : ∀ j, ‖β j‖ + 1 ≤ M) (hCΓ : ∀ j, ‖(Gamma (β j + M))⁻¹‖ ≤ CΓ) (hz : ‖z‖ ≤ r) :
    ‖regularizedHGFunCoeff (univ.val.map α) (univ.val.map β) (M + k) * z ^ (M + k)‖ ≤
      (M.ascFactorial M : ℝ) ^ p * CΓ ^ q * r ^ M *
        ‖regularizedHGFunCoeff (Multiset.replicate p ((2 * M : ℕ) : ℂ))
            (Multiset.replicate q 1) k * (r : ℂ) ^ k‖ := by
  have hr₀ : 0 ≤ r := (norm_nonneg z).trans hz
  rw [norm_regularizedHGFunCoeff_replicate_mul_pow _ _ hr₀, regularizedHGFunCoeff_map_univ]
  simp only [norm_mul, norm_inv, Complex.norm_prod, norm_pow, Complex.norm_natCast]
  -- `(M)_{M + k} = (M)_M (2M)_k` bounds the upper Pochhammer symbols.
  have hpoch : ∏ i, ‖(ascPochhammer ℂ (M + k)).eval (α i)‖ ≤
      ((M.ascFactorial M : ℝ) * ((2 * M).ascFactorial k : ℝ)) ^ p := by
    have hM : (M.ascFactorial (M + k) : ℝ) = M.ascFactorial M * (2 * M).ascFactorial k := by
      rw [← Nat.ascFactorial_mul_ascFactorial M M k, two_mul, Nat.cast_mul]
    calc ∏ i, ‖(ascPochhammer ℂ (M + k)).eval (α i)‖
        ≤ ∏ _i : Fin p, (M.ascFactorial (M + k) : ℝ) :=
          prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun i _ => TauCeti.norm_ascPochhammer_eval_le_ascFactorial _ (hα i)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, hM]
  -- From the index `M` on, `1/Γ` decays factorially.
  have hgamma : ∏ j, ‖Gamma (β j + ((M + k : ℕ) : ℂ))‖⁻¹ ≤ (CΓ / k !) ^ q := by
    calc ∏ j, ‖Gamma (β j + ((M + k : ℕ) : ℂ))‖⁻¹
        ≤ ∏ _j : Fin q, CΓ / k ! := prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by
          rw [← norm_inv, Nat.cast_add, ← add_assoc]
          exact norm_inv_Gamma_add_natCast_le_of_norm_le (hβ j) (hCΓ j) k
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  have hfac : (((M + k)! : ℕ) : ℝ)⁻¹ ≤ (k ! : ℝ)⁻¹ :=
    inv_anti₀ (mod_cast k.factorial_pos) (mod_cast Nat.factorial_le (Nat.le_add_left k M))
  have hgamma₀ : 0 ≤ (CΓ / k !) ^ q := (prod_nonneg fun _ _ => by positivity).trans hgamma
  calc (∏ i, ‖(ascPochhammer ℂ (M + k)).eval (α i)‖) *
        ((((M + k)! : ℕ) : ℝ)⁻¹ * ∏ j, ‖Gamma (β j + ((M + k : ℕ) : ℂ))‖⁻¹) * ‖z‖ ^ (M + k)
      ≤ ((M.ascFactorial M : ℝ) * ((2 * M).ascFactorial k : ℝ)) ^ p *
          ((k ! : ℝ)⁻¹ * (CΓ / k !) ^ q) * r ^ (M + k) := by
        gcongr
    _ = (M.ascFactorial M : ℝ) ^ p * CΓ ^ q * r ^ M *
          ((((2 * M : ℕ).ascFactorial k : ℕ) : ℝ) ^ p * ((k ! : ℝ)⁻¹ * ((k ! : ℝ)⁻¹) ^ q) *
            r ^ k) := by
        rw [div_eq_mul_inv, pow_add]
        ring

/-- **Joint holomorphy of the regularized hypergeometric series** (DLMF §16.2(v)). With `p` upper
parameters `α : Fin p → ℂ` and `q` lower parameters `β : Fin q → ℂ`, where `p ≤ q + 1`, the sum
`regularizedHGFun (univ.val.map α) (univ.val.map β) z` of the series is jointly analytic in
`(α, β, z)` at every point with `‖z‖ < 1`, and at every point when `p ≤ q`. -/
theorem analyticOnNhd_uncurry_regularizedHGFun (h : p ≤ q + 1) :
    AnalyticOnNhd ℂ (fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
        regularizedHGFun (univ.val.map x.1) (univ.val.map x.2.1) x.2.2)
      {x | p = q + 1 → ‖x.2.2‖ < 1} := by
  intro x₀ hx₀
  -- A ball of radius `δ` about `x₀` on which `‖z‖ ≤ r`, with `r < 1` when `p = q + 1`.
  obtain ⟨δ, hδ, r, hr, hr₁⟩ : ∃ δ > 0, ∃ r, ‖x₀.2.2‖ + δ ≤ r ∧ (p = q + 1 → r < 1) := by
    by_cases hz : ‖x₀.2.2‖ < 1
    · exact ⟨(1 - ‖x₀.2.2‖) / 2, by linarith, (1 + ‖x₀.2.2‖) / 2, by linarith,
        fun _ => by linarith⟩
    · exact ⟨1, one_pos, ‖x₀.2.2‖ + 1, le_rfl, fun hpq => absurd (hx₀ hpq) hz⟩
  have hr₀ : 0 ≤ r := by linarith [norm_nonneg x₀.2.2]
  -- Every parameter on the ball has norm at most `M - 1`, and `1/Γ(s + M)` is bounded by `CΓ` for
  -- `‖s‖ ≤ M`.
  obtain ⟨M, hM⟩ := exists_nat_ge (‖x₀‖ + δ + 1)
  obtain ⟨CΓ, hCΓ⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
    (differentiable_one_div_Gamma.comp
      (by fun_prop : Differentiable ℂ fun s : ℂ => s + M)).continuous.continuousOn
  have hu : Summable fun k => (M.ascFactorial M : ℝ) ^ p * CΓ ^ q * r ^ M *
      ‖regularizedHGFunCoeff (Multiset.replicate p ((2 * M : ℕ) : ℂ))
          (Multiset.replicate q 1) k * (r : ℂ) ^ k‖ := by
    refine Summable.mul_left _ (summable_norm_regularizedHGFun_of_mem_eball ?_)
    rcases h.lt_or_eq with h | h
    · have hc : (Multiset.replicate p ((2 * M : ℕ) : ℂ)).card ≤
          (Multiset.replicate q (1 : ℂ)).card := by
        simp only [Multiset.card_replicate]
        omega
      rw [radius_regularizedHGFunSeries_eq_top hc]
      simp
    · rw [Metric.mem_eball, edist_zero_right]
      refine enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one (by simp [h]) ?_
      rw [Complex.norm_of_nonneg hr₀]
      exact hr₁ h
  refine (TauCeti.analyticAt_tsum_of_norm_add_le
    differentiable_regularizedHGFunCoeff_map_univ_mul_pow hδ (M := M) hu fun k y hy => ?_).congr
      (Eventually.of_forall fun y => (regularizedHGFun_eq_tsum _ _ _).symm)
  have hyx : ‖y - x₀‖ < δ := mem_ball_iff_norm.1 hy
  have hy_norm : ‖y‖ + 1 ≤ M := by linarith [norm_le_insert' y x₀]
  have hy₁ (i : Fin p) : ‖y.1 i‖ ≤ ‖y‖ := (norm_le_pi_norm y.1 i).trans (norm_fst_le y)
  have hy₂ (j : Fin q) : ‖y.2.1 j‖ ≤ ‖y‖ :=
    ((norm_le_pi_norm y.2.1 j).trans (norm_fst_le y.2)).trans (norm_snd_le y)
  have hz : ‖y.2.2‖ ≤ r := by
    have : ‖y.2.2 - x₀.2.2‖ ≤ ‖y - x₀‖ := (norm_snd_le (y - x₀).2).trans (norm_snd_le (y - x₀))
    linarith [norm_le_insert' y.2.2 x₀.2.2]
  refine norm_regularizedHGFunCoeff_map_univ_mul_pow_add_le
    (fun i => by linarith [hy₁ i]) (fun j => by linarith [hy₂ j]) (fun j => hCΓ _ ?_) hz
  rw [mem_closedBall_zero_iff]
  linarith [hy₂ j]

/-- The regularized hypergeometric series with parameter vectors `f w` and `g w` and argument
`h w`, for maps `f`, `g` and `h` analytic at `x`, is analytic at `x` provided `p ≤ q + 1` and, when
`p = q + 1`, `‖h x‖ < 1`. -/
theorem _root_.AnalyticAt.regularizedHGFun_map_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → Fin p → ℂ} {g : E → Fin q → ℂ} {h : E → ℂ} {x : E}
    (hpq : p ≤ q + 1) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x)
    (hx : p = q + 1 → ‖h x‖ < 1) :
    AnalyticAt ℂ (fun w => regularizedHGFun (univ.val.map (f w)) (univ.val.map (g w)) (h w)) x :=
  (analyticOnNhd_uncurry_regularizedHGFun hpq _ hx).comp (hf.prod (hg.prod hh))

/-- `₀F₁(; b; z)` is jointly analytic in the parameter `b` and the argument `z`, at every point
of `ℂ × ℂ`. -/
theorem analyticAt_uncurry_regularizedHGFun_zero_singleton (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => regularizedHGFun 0 {q.1} q.2) p :=
  -- The `p = 0`, `q = 1` case of the joint holomorphy of the generalized series.
  (AnalyticAt.regularizedHGFun_map_univ (f := fun _ => ![]) (g := fun q : ℂ × ℂ => ![q.1])
    (by omega) analyticAt_const (.pi (Fin.forall_fin_one.2 analyticAt_fst)) analyticAt_snd
    (by simp)).congr (Eventually.of_forall fun q => by simp)

section Comp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {fb fz : E → ℂ} {s : Set E} {x : E}

/-- `₀F₁(; b; z)` composed with two functions analytic at `x` is analytic at `x`. -/
@[fun_prop]
theorem _root_.AnalyticAt.regularizedHGFun_zero_singleton (hb : AnalyticAt ℂ fb x)
    (hz : AnalyticAt ℂ fz x) : AnalyticAt ℂ (fun w => regularizedHGFun 0 {fb w} (fz w)) x :=
  (analyticAt_uncurry_regularizedHGFun_zero_singleton (fb x, fz x)).comp₂ hb hz

/-- `₀F₁(; b; z)` composed with two functions complex-differentiable at `x` within `s` is
complex-differentiable at `x` within `s`. -/
@[fun_prop]
theorem _root_.DifferentiableWithinAt.regularizedHGFun_zero_singleton
    (hb : DifferentiableWithinAt ℂ fb s x) (hz : DifferentiableWithinAt ℂ fz s x) :
    DifferentiableWithinAt ℂ (fun w => regularizedHGFun 0 {fb w} (fz w)) s x := by
  have h := (analyticAt_uncurry_regularizedHGFun_zero_singleton (fb x, fz x)).differentiableAt
  exact h.comp_differentiableWithinAt x (hb.prodMk hz)

/-- `₀F₁(; b; z)` composed with two functions complex-differentiable at `x` is
complex-differentiable at `x`. -/
@[fun_prop]
theorem _root_.DifferentiableAt.regularizedHGFun_zero_singleton (hb : DifferentiableAt ℂ fb x)
    (hz : DifferentiableAt ℂ fz x) :
    DifferentiableAt ℂ (fun w => regularizedHGFun 0 {fb w} (fz w)) x := by
  have h := (analyticAt_uncurry_regularizedHGFun_zero_singleton (fb x, fz x)).differentiableAt
  exact h.comp x (hb.prodMk hz)

/-- `₀F₁(; b; z)` composed with two functions complex-differentiable on `s` is
complex-differentiable on `s`. -/
@[fun_prop]
theorem _root_.DifferentiableOn.regularizedHGFun_zero_singleton (hb : DifferentiableOn ℂ fb s)
    (hz : DifferentiableOn ℂ fz s) :
    DifferentiableOn ℂ (fun w => regularizedHGFun 0 {fb w} (fz w)) s := fun x hx =>
  (hb x hx).regularizedHGFun_zero_singleton (hz x hx)

/-- `₀F₁(; b; z)` composed with two complex-differentiable functions is complex-differentiable;
in particular `b ↦ ₀F₁(; b; z)` is entire. -/
@[fun_prop]
theorem _root_.Differentiable.regularizedHGFun_zero_singleton (hb : Differentiable ℂ fb)
    (hz : Differentiable ℂ fz) : Differentiable ℂ fun w => regularizedHGFun 0 {fb w} (fz w) :=
  fun x => (hb x).regularizedHGFun_zero_singleton (hz x)

end Comp

/-- The series `∑ₖ wᵏ / (k! Γ(c + k))` of the regularized `₀F₁(; c; w)` may be differentiated
termwise in the parameter `c`: its derivative at `c₀` is `∑ₖ wᵏ / k! (1/Γ)′(c₀ + k)`.

Adapted from B. Braams, `lean-DLMF`, `DLMF/Bessel/WeberSeries.lean`
(`hasSum_deriv_regularized0F1_param`). -/
theorem hasSum_deriv_regularizedHGFun_zero_singleton_left (w c₀ : ℂ) :
    HasSum (fun k : ℕ => w ^ k / k ! * deriv (fun s => (Gamma s)⁻¹) (c₀ + k))
      (deriv (fun c => regularizedHGFun 0 {c} w) c₀) := by
  set T : ℕ → ℂ → ℂ := fun k c => w ^ k / k ! * (Gamma (c + k))⁻¹
  have hT (k : ℕ) : Differentiable ℂ (T k) :=
    (differentiable_const _).mul (differentiable_one_div_Gamma.comp (by fun_prop))
  have hF : (fun c => regularizedHGFun 0 {c} w) = fun c => ∑' k, T k c := by
    funext c
    rw [regularizedHGFun_eq_tsum]
    exact tsum_congr fun k => by simp only [regularizedHGFunCoeff_zero_singleton, T]; ring
  -- a majorant on the unit ball around `c₀`: compactness for the first `N` terms, and the
  -- factorial decay of `1/Γ(c + N + k)` for the others
  obtain ⟨N, hN⟩ := exists_nat_ge (‖c₀‖ + 2)
  have hK := isCompact_closedBall c₀ 1
  choose B hB using fun k => hK.exists_bound_of_continuousOn (hT k).continuous.continuousOn
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn
    (f := fun c => (Gamma (c + N))⁻¹)
    (differentiable_one_div_Gamma.comp (by fun_prop)).continuous.continuousOn
  set u : ℕ → ℝ := fun k => if k < N then B k else ‖w‖ ^ N * B' * (‖w‖ ^ (k - N) / (k - N)!)
  have hu : Summable u := by
    rw [← summable_nat_add_iff N]
    refine ((Real.summable_pow_div_factorial ‖w‖).mul_left (‖w‖ ^ N * B')).congr fun k => ?_
    simp [u]
  rw [hF]
  refine (hasSum_deriv_of_summable_norm hu (fun k => (hT k).differentiableOn) Metric.isOpen_ball
    (fun k c hc => ?_) (Metric.mem_ball_self one_pos)).congr_fun fun k => ?_
  · have hc' : c ∈ Metric.closedBall c₀ 1 := Metric.ball_subset_closedBall hc
    by_cases hk : k < N
    · simpa [u, hk] using hB k c hc'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk)
    have hcN : ‖c‖ + 1 ≤ (N : ℝ) := by
      have := norm_le_norm_add_norm_sub' c c₀
      rw [Metric.mem_ball, dist_eq_norm] at hc
      linarith
    have hΓ := norm_inv_Gamma_add_natCast_le_of_norm_le hcN (hB' c hc') j
    simp only [u, hk, ite_false, Nat.add_sub_cancel_left, T, norm_mul, norm_div, norm_pow,
      norm_natCast]
    rw [Nat.cast_add, ← add_assoc]
    calc ‖w‖ ^ (N + j) / ((N + j)! : ℝ) * ‖(Gamma (c + N + j))⁻¹‖
        ≤ ‖w‖ ^ (N + j) / 1 * (B' / j !) := by
          gcongr
          · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      _ = ‖w‖ ^ N * B' * (‖w‖ ^ j / j !) := by ring
  · simp only [T]
    have hd : DifferentiableAt ℂ (fun c : ℂ => (Gamma (c + k))⁻¹) c₀ :=
      (differentiable_one_div_Gamma.comp (f := fun c : ℂ => c + k) (by fun_prop)) c₀
    rw [deriv_const_mul _ hd, deriv_comp_add_const (f := fun s : ℂ => (Gamma s)⁻¹)]

/-- The real part of `₀F₁(; b; y)` is jointly continuous in the real parameter `b` and the real
argument `y`. -/
theorem continuous_regularizedHGFun_zero_singleton_ofReal_re :
    Continuous fun p : ℝ × ℝ => (regularizedHGFun 0 {(p.1 : ℂ)} p.2).re :=
  continuous_re.comp <| continuous_iff_continuousAt.2 fun p =>
    (analyticAt_uncurry_regularizedHGFun_zero_singleton _).continuousAt.comp
      (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) (by fun_prop)

end Complex
