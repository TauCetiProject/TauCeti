/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.SchneiderLang.Vanishing
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.ExpPolynomial.Growth
import TauCeti.NumberTheory.Transcendental.Baker.TaylorCoeff

/-!
# The extrapolation step of the Schneider–Lang criterion

This file carries out steps 5 and 6 of Waldschmidt's direct proof of the criterion of Schneider
and Lang on `ℂ^d₀ × (ℂˣ)^d₁`: the upper bound for the first coefficient of the auxiliary function
that does not vanish on the grid, and the comparison with Liouville's lower bound which ends the
argument.

Let `y₁, …, yₙ` be a basis of `ℂⁿ`, quantified by a constant `B` with `‖z‖ ≤ B ‖∑ⱼ zⱼ yⱼ‖`.
If an entire function `F ≠ 0` has `D^σ F(s y) = 0` at the grid points `s y = ∑ⱼ sⱼ yⱼ` with all
`sⱼ < S₁`, for every `σ` of total degree `‖σ‖ < S₀`, then some `D^σ F(s y)` on the grid with
`‖σ‖ ≥ S₀` does not vanish, while every derivative on the grid of smaller total degree does.
Schwarz's lemma for Cartesian products, applied to `z ↦ F (∑ⱼ zⱼ yⱼ)` on the grid
`{0, …, S₁ - 1}ⁿ` with the radii `r = S₁ + B` and `R = 18ⁿ E r`, and Cauchy's inequality on the
polydisc of radius `1` about `s y` bound this first nonvanishing derivative by
`σ! E ^ (-⌊‖σ‖ / n⌋ S₁)` times the maximum of `|F|` on the polydisc of radius
`18ⁿ E (S₁ + B) ∑ⱼ ‖yⱼ‖`, for every `E ≥ 1`
(`TauCeti.SchneiderLang.exists_mDeriv_ne_zero_norm_le`).

Waldschmidt measures the order of vanishing by `max_v σ_v`, and applies Schwarz's lemma after the
change of variables `z ↦ ∑ⱼ zⱼ yⱼ` to the same order in each coordinate. A linear change of
variables does not preserve vanishing to a given order in each coordinate, only in each total
degree, so the order is measured here by the total degree `‖σ‖`, and the order in each
coordinate that Schwarz's lemma receives is `⌊‖σ‖ / n⌋`.

Together with the auxiliary function and its first vanishing
(`TauCeti.SchneiderLang.exists_ne_zero_int_mDeriv_eq_zero`) this proves that Waldschmidt's
conditions (4.15), (4.17) and (4.18) on the parameters, with the constants and the bounds
`E ≥ e` and `L ≥ 6 ^ (2n + 2) n ^ (2n) c₁` of that step, together with a comparison condition
replacing his (4.19), are incompatible with Liouville's lower bound (4.14)
(`TauCeti.SchneiderLang.false_of_le_log_norm_mDeriv`). The comparison condition is not one of
Waldschmidt's conditions: it asks directly that, for every possible first nonvanishing order
`M ≥ S₀`, some radius parameter `E' ≥ 1` make Liouville's lower bound exceed the upper bound of
step 5, which is the inequality that (4.19) is meant to ensure. Meeting it is left to the choice
of the parameters. In particular, if the coordinates of the `xᵢ`, the
first `d₀` coordinates of the `yⱼ` and the numbers `exp (xᵢ · yⱼ)` all lie in a number field,
then there is a constant `c₁ ≥ 1` for which no choice of the parameters satisfies all the
hypotheses of `TauCeti.SchneiderLang.false_of_le_log_norm_mDeriv` for the auxiliary family of the
criterion: the relations between the constants `c₂, c₃, c₄, c₇, c₈` and `c₁`, `E ≥ e`, the lower
bound `L ≥ 6 ^ (2n + 2) n ^ (2n) c₁` on the number `L` of members of the family, the definitions
of `U` and `N`, the conditions (4.15), (4.17) and (4.18), and the comparison condition
(`TauCeti.SchneiderLang.exists_forall_false_auxiliaryExponent`).

## Main results

* `TauCeti.SchneiderLang.exists_mDeriv_ne_zero_norm_le`: the upper bound for the first
  nonvanishing derivative on the grid (Waldschmidt, §4.6, step 5).
* `TauCeti.SchneiderLang.false_of_le_log_norm_mDeriv`: Waldschmidt's conditions (4.15), (4.17)
  and (4.18), together with the comparison condition in place of (4.19), are incompatible with
  Liouville's lower bound (§4.6, step 6).
* `TauCeti.SchneiderLang.exists_forall_false_auxiliaryExponent`: for data in a number field, there
  is a Liouville constant `c₁` for which no parameters satisfy all the hypotheses of
  `TauCeti.SchneiderLang.false_of_le_log_norm_mDeriv`, including the relations between the
  constants, `E ≥ e` and the lower bound on `L`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, §4.3, Proposition 4.7, and §4.6, steps 5
  and 6, pp. 140–141.
-/

public section

open Finset Metric
open TauCeti.Baker

namespace TauCeti.SchneiderLang

/-- A constant `B` with `‖z‖ ≤ B ‖∑ⱼ zⱼ yⱼ‖` for all `z ∈ ℂⁿ` is nonnegative when `n > 0`. -/
private theorem nonneg_of_forall_norm_le_mul_norm_sum {n : ℕ} (hn : 0 < n)
    {y : Fin n → Fin n → ℂ} {B : ℝ} (hB : ∀ z : Fin n → ℂ, ‖z‖ ≤ B * ‖∑ j, z j • y j‖) :
    0 ≤ B := by
  by_contra! hB0
  have h1 := hB fun _ ↦ 1
  have : ‖fun _ : Fin n ↦ (1 : ℂ)‖ = 1 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp
  nlinarith [norm_nonneg (∑ j, (fun _ : Fin n ↦ (1 : ℂ)) j • y j)]

/-- An entire function `F ≠ 0` on `ℂⁿ` has a derivative `D^σ F(s y)` at a grid point
`s y = ∑ⱼ sⱼ yⱼ` with all `sⱼ < S₁` that does not vanish, while every derivative on the grid of
smaller total degree does. -/
private theorem exists_mDeriv_ne_zero_forall_lt {n : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (hF0 : F ≠ 0) (y : Fin n → Fin n → ℂ) {S₁ : ℕ} (hS₁ : 0 < S₁) :
    ∃ σ s : Fin n → ℕ, (∀ j, s j < S₁) ∧ mDeriv σ F (∑ j, (s j : ℂ) • y j) ≠ 0 ∧
      ∀ α t : Fin n → ℕ, ∑ v, α v < ∑ v, σ v → (∀ j, t j < S₁) →
        mDeriv α F (∑ j, (t j : ℂ) • y j) = 0 := by
  classical
  -- Some derivative of `F` at the grid point `0` is nonzero, by the identity theorem.
  have hex : ∃ m, ∃ σ s : Fin n → ℕ, ∑ v, σ v = m ∧ (∀ j, s j < S₁) ∧
      mDeriv σ F (∑ j, (s j : ℂ) • y j) ≠ 0 := by
    by_contra! h
    have hFa : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦
      hF.differentiableOn.analyticAt_of_finiteDimensional Filter.univ_mem
    refine hF0 (AnalyticOnNhd.eq_of_eventuallyEq hFa analyticOnNhd_const
      ((hFa 0 (Set.mem_univ _)).eventuallyEq_zero_iff_forall_mvTaylorCoeff_eq_zero.2
        fun α ↦ ?_))
    simpa [mDeriv_apply_eq_zero_iff hF] using h _ α 0 rfl fun _ ↦ hS₁
  -- The least total degree of a nonvanishing derivative on the grid.
  obtain ⟨σ, s, hσm, hs, hne⟩ := Nat.find_spec hex
  refine ⟨σ, s, hs, hne, fun α t hα ht ↦ ?_⟩
  by_contra h
  exact Nat.find_min hex (hσm ▸ hα) ⟨α, t, rfl, ht, h⟩

/-- If `‖z‖ ≤ B ‖∑ⱼ zⱼ yⱼ‖` for all `z ∈ ℂⁿ`, then the polydisc of radius `1` about a grid point
`s y = ∑ⱼ sⱼ yⱼ` with all `sⱼ ≤ S₁` is the image under `z ↦ ∑ⱼ zⱼ yⱼ` of points of the closed
polydisc of radius `S₁ + B`. -/
private theorem ball_subset_image_closedBall {n : ℕ} {y : Fin n → Fin n → ℂ} {B : ℝ}
    (hB : ∀ z : Fin n → ℂ, ‖z‖ ≤ B * ‖∑ j, z j • y j‖) (hB0 : 0 ≤ B) {S₁ : ℕ}
    {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S₁) :
    ball (∑ j, (s j : ℂ) • y j) 1 ⊆
      (fun z : Fin n → ℂ ↦ ∑ j, z j • y j) '' closedBall 0 (S₁ + B) := by
  -- The change of variables `z ↦ ∑ⱼ zⱼ yⱼ` is injective, hence surjective.
  have hsurj : Function.Surjective (Fintype.linearCombination ℂ y) := by
    refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun z hz ↦ ?_)
    have := hB z
    rw [← Fintype.linearCombination_apply, hz, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  intro w hw
  obtain ⟨z, hz⟩ := hsurj (w - ∑ j, (s j : ℂ) • y j)
  rw [Fintype.linearCombination_apply] at hz
  refine ⟨(fun j ↦ (s j : ℂ)) + z, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun j ↦ ?_
      rw [Complex.norm_natCast]
      exact_mod_cast hs j
    · have := hB z
      rw [hz] at this
      rw [mem_ball, dist_eq_norm] at hw
      nlinarith [norm_nonneg (w - ∑ j, (s j : ℂ) • y j)]
  · simp only [Pi.add_apply, add_smul, sum_add_distrib, hz, add_sub_cancel]

/-- The extrapolated bound for a derivative `D^σ F(s y)` on the grid `sⱼ < S₁` below which every
derivative on the grid of smaller total degree vanishes: `|D^σ F(s y)| ≤ σ! E ^ (-⌊‖σ‖ / n⌋ S₁) M`
for every `E ≥ 1` and every bound `M` for `|F|` on the closed polydisc of radius
`18ⁿ E (S₁ + B) ∑ⱼ ‖yⱼ‖`. -/
private theorem norm_mDeriv_le_of_forall_lt {n : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hF : Differentiable ℂ F) {y : Fin n → Fin n → ℂ} {B : ℝ}
    (hB : ∀ z : Fin n → ℂ, ‖z‖ ≤ B * ‖∑ j, z j • y j‖) (hB0 : 0 ≤ B) {S₁ : ℕ} (hS₁ : 0 < S₁)
    {σ s : Fin n → ℕ} (hs : ∀ j, s j < S₁)
    (hmin : ∀ α t : Fin n → ℕ, ∑ v, α v < ∑ v, σ v → (∀ j, t j < S₁) →
      mDeriv α F (∑ j, (t j : ℂ) • y j) = 0)
    {E M : ℝ} (hE : 1 ≤ E)
    (hM : ∀ z : Fin n → ℂ, ‖z‖ ≤ 18 ^ n * E * (S₁ + B) * ∑ j, ‖y j‖ → ‖F z‖ ≤ M) :
    ‖mDeriv σ F (∑ j, (s j : ℂ) • y j)‖ ≤
      (∏ v, ((σ v).factorial : ℝ)) * (E⁻¹ ^ ((∑ v, σ v) / n * S₁) * M) := by
  have : 0 < E := by linarith
  have : (0 : ℝ) < S₁ := by exact_mod_cast hS₁
  let A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℂ y)
  have hA : ⇑A = fun z ↦ ∑ j, z j • y j := funext fun z ↦ by
    simp [A, Fintype.linearCombination_apply]
  -- Schwarz's lemma on the grid `{0, …, S₁ - 1}ⁿ` with `r = S₁ + B` and `R = 18ⁿ E r`.
  let G : Fin n → Finset ℂ := fun _ ↦ (range S₁).image Nat.cast
  have hG (i : Fin n) : S₁ ≤ #(G i) := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hGr (i : Fin n) : ∀ ζ ∈ G i, ‖ζ‖ ≤ S₁ + B := by
    simp only [G, mem_image, mem_range]
    rintro _ ⟨k, hk, rfl⟩
    rw [Complex.norm_natCast]
    have : (k : ℝ) ≤ S₁ := by exact_mod_cast hk.le
    linarith
  have hrR : 18 ^ n * (S₁ + B) ≤ 18 ^ n * E * (S₁ + B) := by
    have : 0 ≤ 18 ^ n * ((S₁ : ℝ) + B) := by positivity
    nlinarith
  have hMA (w : Fin n → ℂ) (hw : ‖w‖ ≤ 18 ^ n * E * (S₁ + B)) : ‖F (A w)‖ ≤ M := by
    refine hM _ ?_
    rw [hA, mul_comm _ (∑ j, ‖y j‖)]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ ↦ ?_).trans_eq (sum_mul _ _ _).symm)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm w j).trans hw) (norm_nonneg _)
  have hvanA (ξ : Fin n → ℂ) (hξ : ∀ i, ξ i ∈ G i) (α : Fin n → ℕ)
      (hα : ∑ i, α i < ∑ v, σ v) : mvTaylorCoeff F (A ξ) α = 0 := by
    simp only [G, mem_image, mem_range] at hξ
    choose t ht hξt using hξ
    obtain rfl : (fun j ↦ (t j : ℂ)) = ξ := funext hξt
    rw [hA, ← mDeriv_apply_eq_zero_iff hF]
    exact hmin α t hα ht
  have hc := norm_mvTaylorCoeff_le_of_mvTaylorCoeff_eq_zero hF A hG hGr (by positivity) hrR hMA
    hvanA one_pos (hA ▸ ball_subset_image_closedBall hB hB0 fun j ↦ (hs j).le) σ
  have hrE : 18 ^ n * ((S₁ : ℝ) + B) / (18 ^ n * E * (S₁ + B)) = E⁻¹ := by field_simp
  rw [hrE, inv_one, one_pow, mul_one] at hc
  rw [mDeriv_apply_eq_prod_factorial_mul_mvTaylorCoeff hF, norm_mul, norm_prod]
  simp only [Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- **The upper bound for the first nonvanishing derivative on the grid** (Waldschmidt, §4.6,
step 5). Let `F : ℂⁿ → ℂ` be entire and not identically zero, and let `y₁, …, yₙ ∈ ℂⁿ` satisfy
`‖z‖ ≤ B ‖∑ⱼ zⱼ yⱼ‖` for all `z`, so that they form a basis of `ℂⁿ`. Suppose that `S₁ ≥ 1` and that
`D^σ F(s y) = 0` at every grid point `s y = ∑ⱼ sⱼ yⱼ` with all `sⱼ < S₁`, for every `σ` of total
degree `‖σ‖ < S₀`. Then there are `σ` of total degree `‖σ‖ ≥ S₀` and a grid point `s y` with
`D^σ F(s y) ≠ 0`, such that every derivative on the grid of smaller total degree vanishes and,
for every `E ≥ 1` and every bound `M` for `|F|` on the closed polydisc of radius
`18ⁿ E (S₁ + B) ∑ⱼ ‖yⱼ‖`, `|D^σ F(s y)| ≤ σ! E ^ (-⌊‖σ‖ / n⌋ S₁) M`. -/
theorem exists_mDeriv_ne_zero_norm_le {n : ℕ} {F : (Fin n → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (hF0 : F ≠ 0) {y : Fin n → Fin n → ℂ} {B : ℝ}
    (hB : ∀ z : Fin n → ℂ, ‖z‖ ≤ B * ‖∑ j, z j • y j‖) {S₀ S₁ : ℕ} (hS₁ : 0 < S₁)
    (hvan : ∀ σ s : Fin n → ℕ, ∑ v, σ v < S₀ → (∀ j, s j < S₁) →
      mDeriv σ F (∑ j, (s j : ℂ) • y j) = 0) :
    ∃ σ s : Fin n → ℕ, S₀ ≤ ∑ v, σ v ∧ (∀ j, s j < S₁) ∧
      mDeriv σ F (∑ j, (s j : ℂ) • y j) ≠ 0 ∧
      (∀ α t : Fin n → ℕ, ∑ v, α v < ∑ v, σ v → (∀ j, t j < S₁) →
        mDeriv α F (∑ j, (t j : ℂ) • y j) = 0) ∧
      ∀ E M : ℝ, 1 ≤ E →
        (∀ z : Fin n → ℂ, ‖z‖ ≤ 18 ^ n * E * (S₁ + B) * ∑ j, ‖y j‖ → ‖F z‖ ≤ M) →
        ‖mDeriv σ F (∑ j, (s j : ℂ) • y j)‖ ≤
          (∏ v, ((σ v).factorial : ℝ)) * (E⁻¹ ^ ((∑ v, σ v) / n * S₁) * M) := by
  obtain ⟨σ, s, hs, hne, hmin⟩ := exists_mDeriv_ne_zero_forall_lt hF hF0 y hS₁
  -- The first nonvanishing total degree is at least `S₀`.
  have hS₀ : S₀ ≤ ∑ v, σ v := by
    by_contra! h
    exact hne (hvan σ s h hs)
  refine ⟨σ, s, hS₀, hs, hne, hmin, fun E M hE hM ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  -- On `ℂ⁰` the derivative is `F 0`, and the polydisc is `{0}`.
  · obtain rfl : σ = 0 := Subsingleton.elim _ _
    rw [mDeriv_zero]
    simpa using hM 0 (by simp)
  exact norm_mDeriv_le_of_forall_lt hF hB (nonneg_of_forall_norm_le_mul_norm_sum hn hB) hS₁ hs
    hmin hE hM

/-- **The conclusion of the argument** (Waldschmidt, §4.6, step 6). Take the family of exponential
monomials `z ^ {τ_λ} exp ((t_λ x) · z)` and the parameters of
`TauCeti.SchneiderLang.exists_ne_zero_int_mDeriv_eq_zero`, subject to Waldschmidt's conditions
(4.15), (4.17) and (4.18), and suppose that Liouville's lower bound (4.14) holds with the constant
`c₁` for every nonzero derivative `D^σ F_p(s y)` on the grid `sⱼ < S₁` of every combination `F_p`
with integer coefficients `|p_λ| ≤ e ^ N`; write `L = |Λ|` for the number of members of the
family. Let `y₁, …, yₙ` satisfy `‖z‖ ≤ B ‖∑ⱼ zⱼ yⱼ‖`. In place
of Waldschmidt's (4.19), the comparison condition `hcomp` asks directly that for every possible
first nonvanishing order `M ≥ S₀` there be `E' ≥ 1` for which Liouville's lower bound exceeds the
upper bound of `TauCeti.SchneiderLang.exists_mDeriv_ne_zero_norm_le`, with `σ! ≤ M ^ M` and with
the bound `L e ^ N (1 + R') ^ (d₀ T₀) e ^ (T₁ (∑ᵢ ∑_v ‖x_{i,v}‖) R')` for `|F_p|` on the polydisc
of radius `R' = 18ⁿ E' (S₁ + B) ∑ⱼ ‖yⱼ‖`:
`c₁ (N + M log T₁ + T₀ log (S₁ + M) + T₁ S₁) + M log M + log L + N + d₀ T₀ log (1 + R') +
T₁ (∑ᵢ ∑_v ‖x_{i,v}‖) R' < ⌊M / n⌋ S₁ log E'`. These conditions cannot all hold. -/
theorem false_of_le_log_norm_mDeriv {n d₀ d₁ : ℕ} {Λ : Type*} [Fintype Λ]
    {τ : Λ → Fin n → ℕ} {t : Λ → Fin d₁ → ℕ} (hτt : Function.Injective fun a ↦ (τ a, t a))
    {x : Fin d₁ → Fin n → ℂ} (hx : LinearIndependent ℚ x) {y : Fin n → Fin n → ℂ} {B : ℝ}
    (hB : ∀ z : Fin n → ℂ, ‖z‖ ≤ B * ‖∑ j, z j • y j‖)
    {T₀ T₁ S₀ S₁ : ℕ} (hτ : ∀ a, ∑ v, τ a v ≤ d₀ * T₀) (ht : ∀ a i, t a i ≤ T₁)
    (hcard : Fintype.card Λ ≤ (T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁) (hT₁ : 1 ≤ T₁) (hS₁ : 2 ≤ S₁)
    {c₁ c₂ c₃ c₄ c₇ c₈ E U N : ℝ} (hc₁ : 1 ≤ c₁) (hc₂ : ∑ j, ‖y j‖ + 2 ≤ c₂)
    (hc₄ : c₄ = 1 / (2 * c₁)) (hc₃ : c₃ = c₄ ^ (n⁻¹ : ℝ) * 6 ^ (-1 - (n⁻¹ : ℝ)))
    (hc₇ : 2 * c₁ / c₃ * (n + 1 + Real.log (n + 1)) ≤ c₇) (hc₈ : 2 * n * c₃ ≤ c₈)
    (hE : Real.exp 1 ≤ E) (hL : 6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ ≤ Fintype.card Λ)
    (h415 : T₀ * Real.log (S₁ * E) + T₁ * S₁ * E ≤
      c₃ / (c₂ * (d₀ + d₁ + ∑ i, ∑ v, ‖x i v‖)) * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) *
        Real.log E)
    (h417 : c₇ * (S₀ * Real.log (S₀ * T₁) + T₀ * Real.log (S₀ * S₁ * E) + T₁ * S₁ * E) <
      (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) * Real.log E)
    (h418 : c₈ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) ≤ S₀ * S₁)
    (hU : U = c₃ * (Fintype.card Λ : ℝ) ^ (n⁻¹ : ℝ) * Real.log E) (hN : N = c₄ * U)
    (hcomp : ∀ M : ℕ, S₀ ≤ M → ∃ E' : ℝ, 1 ≤ E' ∧
      c₁ * (N + M * Real.log T₁ + T₀ * Real.log (S₁ + M) + T₁ * S₁) + M * Real.log M +
          Real.log (Fintype.card Λ) + N +
          d₀ * T₀ * Real.log (1 + 18 ^ n * E' * (S₁ + B) * ∑ j, ‖y j‖) +
          T₁ * (∑ i, ∑ v, ‖x i v‖) * (18 ^ n * E' * (S₁ + B) * ∑ j, ‖y j‖) <
        ((M / n * S₁ : ℕ) : ℝ) * Real.log E')
    (hLiouville : ∀ (p : Λ → ℤ) (σ s : Fin n → ℕ), (∀ a, |(p a : ℝ)| ≤ Real.exp N) →
      (∀ j, s j < S₁) →
      mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
        Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j) ≠ 0 →
      -c₁ * (N + (∑ v, σ v) * Real.log T₁ + T₀ * Real.log (S₁ + ∑ v, σ v) + T₁ * S₁) ≤
        Real.log ‖mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
          Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j)‖) :
    False := by
  -- Steps 3 and 4: the auxiliary function, nonzero and vanishing on the grid.
  obtain ⟨p, hp0, hpN, hF0, -, hvan, -⟩ := exists_ne_zero_int_mDeriv_eq_zero hτt hx y hτ ht
    hcard hT₁ hS₁ hc₁ hc₂ hc₄ hc₃ hc₇ hc₈ hE hL h415 h417 h418 hU hN hLiouville
  set F : (Fin n → ℂ) → ℂ := fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
    Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))
  have hF : Differentiable ℂ F := by fun_prop
  -- Step 5: the first nonvanishing derivative on the grid and its upper bound.
  obtain ⟨σ, s, hS₀σ, hs, hne, -, hup⟩ := exists_mDeriv_ne_zero_norm_le hF hF0 hB (by omega)
    fun σ s hσ hs ↦ hvan σ s
      (fun v ↦ (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v)).trans_lt hσ) hs
  rcases n.eq_zero_or_pos with rfl | hn
  · exact hne (hvan σ s (fun v ↦ v.elim0) hs)
  have hB0 := nonneg_of_forall_norm_le_mul_norm_sum hn hB
  obtain ⟨E', hE', hlt⟩ := hcomp _ hS₀σ
  set R : ℝ := 18 ^ n * E' * (S₁ + B) * ∑ j, ‖y j‖
  set X : ℝ := ∑ i, ∑ v, ‖x i v‖
  have : 0 ≤ R := by positivity
  -- The growth of `F` on the polydisc of radius `R`.
  have hM (z : Fin n → ℂ) (hz : ‖z‖ ≤ R) :
      ‖F z‖ ≤ Fintype.card Λ * Real.exp N * (1 + R) ^ (d₀ * T₀) * Real.exp (T₁ * X * R) := by
    simpa only [card_univ] using norm_sum_mul_prod_pow_mul_cexp_le_of_le (s := univ)
      (c := fun a ↦ (p a : ℂ)) (fun a _ ↦ by rw [Complex.norm_intCast]; exact hpN a)
      (fun a _ ↦ hτ a) (fun a _ ↦ sum_norm_sum_natCast_mul_le x (ht a)) hz
  -- Liouville's lower bound against the upper bound of step 5, in logarithms.
  have hcard0 : (0 : ℝ) < Fintype.card Λ := by
    obtain ⟨a, -⟩ := Function.ne_iff.1 hp0
    exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  have hlow := hLiouville p σ s hpN hs hne
  have hupper := Real.log_le_log (norm_pos_iff.2 hne) (hup E' _ hE' hM)
  have hlogM : Real.log (Fintype.card Λ * Real.exp N * (1 + R) ^ (d₀ * T₀) *
      Real.exp (T₁ * X * R)) = Real.log (Fintype.card Λ) + N + d₀ * T₀ * Real.log (1 + R) +
        T₁ * X * R := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp, Real.log_pow]
    push_cast
    ring
  have hfac : Real.log (∏ v, ((σ v).factorial : ℝ)) ≤
      (∑ v, σ v : ℕ) * Real.log (∑ v, σ v : ℕ) := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.prod_factorial_dvd_factorial_sum univ σ)).trans (Nat.factorial_le_pow _)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_inv, hlogM] at hupper
  linarith

/-- **The conditions of step 6 cannot hold for algebraic data** (Waldschmidt, §4.6). Let
`x₁, …, x_{d₁} ∈ ℂⁿ` be `ℚ`-linearly independent, and let `y₁, …, yₙ ∈ ℂⁿ` satisfy
`‖z‖ ≤ B ‖∑ⱼ zⱼ yⱼ‖`. Suppose that the coordinates of the `xᵢ`, the first `d₀` coordinates of the
`yⱼ` and the numbers `exp (xᵢ · yⱼ)` are the images of elements of a number field under `φ`. Then
there is `c₁ ≥ 1` such that no parameters `T₀`, `T₁ ≥ 2`, `S₀`, `S₁ ≥ 2` and
`c₂, c₃, c₄, c₇, c₈, E, U, N` satisfy all the hypotheses of
`TauCeti.SchneiderLang.false_of_le_log_norm_mDeriv` for the auxiliary family of the criterion,
indexed by `(Fin d₀ → Fin (T₀ + 1)) × (Fin d₁ → Fin (T₁ + 1))`, with
`L = (T₀ + 1) ^ d₀ (T₁ + 1) ^ d₁` members. These hypotheses are: `c₂ ≥ ∑ⱼ ‖yⱼ‖ + 2`,
`c₄ = 1 / (2 c₁)`, `c₃ = c₄ ^ (1 / n) 6 ^ (-1 - 1 / n)`, `c₇ ≥ (2 c₁ / c₃) (n + 1 + log (n + 1))`,
`c₈ ≥ 2 n c₃`, `E ≥ e`, `L ≥ 6 ^ (2n + 2) n ^ (2n) c₁`, Waldschmidt's conditions (4.15), (4.17)
and (4.18), `U = c₃ L ^ (1 / n) log E`, `N = c₄ U`, and the comparison condition. -/
theorem exists_forall_false_auxiliaryExponent {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) {n d₀ d₁ : ℕ} (h : d₀ ≤ n) {x : Fin d₁ → Fin n → ℂ}
    (hx : LinearIndependent ℚ x) {xK : Fin d₁ → Fin n → K} (hxK : ∀ i v, φ (xK i v) = x i v)
    {y : Fin n → Fin n → ℂ} {yK : Fin n → Fin n → K}
    (hy : ∀ j (k : Fin d₀), φ (yK j (Fin.castLE h k)) = y j (Fin.castLE h k))
    {αK : Fin d₁ → Fin n → K} (hα : ∀ i j, φ (αK i j) = Complex.exp (∑ v, x i v * y j v))
    {B : ℝ} (hB : ∀ z : Fin n → ℂ, ‖z‖ ≤ B * ‖∑ j, z j • y j‖) :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧ ∀ (T₀ T₁ S₀ S₁ : ℕ) (c₂ c₃ c₄ c₇ c₈ E U N : ℝ), 2 ≤ T₁ → 2 ≤ S₁ →
      ∑ j, ‖y j‖ + 2 ≤ c₂ → c₄ = 1 / (2 * c₁) → c₃ = c₄ ^ (n⁻¹ : ℝ) * 6 ^ (-1 - (n⁻¹ : ℝ)) →
      2 * c₁ / c₃ * (n + 1 + Real.log (n + 1)) ≤ c₇ → 2 * n * c₃ ≤ c₈ → Real.exp 1 ≤ E →
      6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ ≤ (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) →
      T₀ * Real.log (S₁ * E) + T₁ * S₁ * E ≤ c₃ / (c₂ * (d₀ + d₁ + ∑ i, ∑ v, ‖x i v‖)) *
        (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E →
      c₇ * (S₀ * Real.log (S₀ * T₁) + T₀ * Real.log (S₀ * S₁ * E) + T₁ * S₁ * E) <
        (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E →
      c₈ * (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) ≤ S₀ * S₁ →
      U = c₃ * (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E →
      N = c₄ * U →
      (∀ M : ℕ, S₀ ≤ M → ∃ E' : ℝ, 1 ≤ E' ∧
        c₁ * (N + M * Real.log T₁ + T₀ * Real.log (S₁ + M) + T₁ * S₁) + M * Real.log M +
            Real.log (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) + N +
            d₀ * T₀ * Real.log (1 + 18 ^ n * E' * (S₁ + B) * ∑ j, ‖y j‖) +
            T₁ * (∑ i, ∑ v, ‖x i v‖) * (18 ^ n * E' * (S₁ + B) * ∑ j, ‖y j‖) <
          ((M / n * S₁ : ℕ) : ℝ) * Real.log E') →
      False := by
  obtain ⟨c₁, hc₁, hLiouville⟩ := exists_le_log_norm_mDeriv_auxiliaryExponent φ h hxK hy hα
  refine ⟨c₁, hc₁, fun T₀ T₁ S₀ S₁ c₂ c₃ c₄ c₇ c₈ E U N hT₁ hS₁ hc₂ hc₄ hc₃ hc₇ hc₈ hE hL h415
    h417 h418 hU hN hcomp ↦ ?_⟩
  -- The auxiliary family of the criterion and its `L` members.
  have hcard : Fintype.card ((Fin d₀ → Fin (T₀ + 1)) × (Fin d₁ → Fin (T₁ + 1))) =
      (T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ := by
    simp
  have hτt : Function.Injective fun a : (Fin d₀ → Fin (T₀ + 1)) × (Fin d₁ → Fin (T₁ + 1)) ↦
      (auxiliaryExponent h a.1, fun i ↦ (a.2 i : ℕ)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    refine Prod.ext (funext fun j ↦ Fin.ext ?_) (funext fun i ↦ Fin.ext (congrFun hab.2 i))
    simpa only [auxiliaryExponent_castLE] using congrFun hab.1 (Fin.castLE h j)
  rw [← hcard] at hL h415 h417 h418 hU hcomp
  exact false_of_le_log_norm_mDeriv hτt hx hB (fun a ↦ sum_auxiliaryExponent_le h a.1)
    (fun a i ↦ Nat.lt_succ_iff.1 (a.2 i).isLt) hcard.le (by omega) hS₁ hc₁ hc₂ hc₄ hc₃ hc₇ hc₈
    hE hL h415 h417 h418 hU hN hcomp fun p σ s hp hs h0 ↦ hLiouville T₀ T₁ S₁ p N σ s hT₁ hp hs h0

end TauCeti.SchneiderLang
