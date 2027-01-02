/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Linear recurrences with variable coefficients

Two solutions of a first-order recurrence `a k * t (k + 1) = b k * t k` with `a k ≠ 0` for
large `k` are eventually proportional. This file mainly collects elementary facts about the
second-order linear difference equation

  `w (n + 2) + f n * w (n + 1) + g n * w n = 0`

with arbitrary coefficient sequences `f` and `g`, phrased through the Casoratian
`w n * v (n + 1) - w (n + 1) * v n` of two solutions `w` and `v`. Each step multiplies the
Casoratian by `g n`, a vanishing Casoratian makes two solutions proportional, and when `g`
vanishes nowhere a solution for large `n` extends backwards to a solution for all `n`.

For the two-sided recurrence `y (n + 1) + y (n - 1) = β n * y n`, `n ∈ ℤ`, the Casoratian is
constant, so two solutions that tend to zero at `+∞` are proportional.

It also introduces the predicate `TauCeti.IsRecurrenceSolution a b y` for the three-term
recurrence in continued-fraction form `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`), with 1-indexed
coefficients, and its elementary API.

The majorant-step estimate is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/Heun/LocalSeries.lean` (`majorant_step`). The
proportionality of two solutions of the two-sided recurrence that tend to zero is adapted from
`DLMF/Mathieu/SecondSolutions/Ince.lean` of the same library.

## Main definitions

* `TauCeti.IsRecurrenceSolution a b y` — `y` solves `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`).

## Main results

* `TauCeti.eventually_forall_ge_mul_eq_mul_of_mul_eq_mul` — two solutions `s`, `t` of the
  first-order recurrence `aₖ x(k + 1) = bₖ x(k)`, with `aₖ ≠ 0` for large `k`, satisfy
  `t(N) s(k) = s(N) t(k)` for all `k ≥ N`, for every large `N`.
* `TauCeti.max_mul_norm_sub_le_of_eq_mul_add_mul` — a weighted maximum of the norm and first
  difference grows by at most `r` in a recurrence step close to one with roots `1` and `μ`.

* `TauCeti.casoratian_add_one_of_difference_eq_zero` — for two solutions of
  `w(n + 2) + fₙ w(n + 1) + gₙ w(n) = 0`, each step multiplies the Casoratian by `gₙ`.
* `TauCeti.norm_casoratian_add_le_of_difference_eq_zero` — if moreover `‖gₙ‖ ≤ γ` for `n ≥ n₁`,
  the Casoratian at `n₁ + k` is at most `γᵏ` times its value at `n₁`.
* `TauCeti.exists_eventuallyEq_const_mul_of_casoratian` — if `w₁` is eventually nonzero and the
  Casoratian of `w₁` and `w` eventually vanishes, then `w` is eventually a constant multiple
  of `w₁`.
* `TauCeti.exists_difference_solution_eventuallyEq` — if `g` vanishes nowhere, a solution of
  `w(n + 2) + fₙ w(n + 1) + gₙ w(n) = 0` for large `n` agrees for large `n` with a solution for
  all `n`.
* `TauCeti.eq_zero_of_add_eq_mul_of_eq_zero` — a solution of `y(n + 1) + y(n - 1) = βₙ y(n)`,
  `n ∈ ℤ`, with two consecutive zeros vanishes.
* `TauCeti.exists_eq_smul_of_add_eq_mul_of_tendsto_zero` — two solutions of that recurrence that
  tend to zero at `+∞` are proportional.
* `TauCeti.IsRecurrenceSolution.add`, `TauCeti.IsRecurrenceSolution.smul`,
  `TauCeti.IsRecurrenceSolution.neg`, `TauCeti.IsRecurrenceSolution.sub` — solutions are closed
  under sums, scalar multiples, negation and differences.
* `TauCeti.IsRecurrenceSolution.mul_of_succ_eq_mul` — scaling a solution by successive products
  with factors `cₙ` scales the coefficients by `cₙ₋₁ cₙ` and `cₙ`, respectively.
* `TauCeti.IsRecurrenceSolution.eq_zero_of_zero_of_one` — a solution vanishing at `0` and `1`
  vanishes.
* `TauCeti.IsRecurrenceSolution.frequently_ne_zero` — if `aₙ ≠ 0` for `n ≥ 1`, a solution `f ≠ 0`
  does not terminate.
* `TauCeti.IsRecurrenceSolution.mul_left_of_rescaling` — multiplying a solution by a sequence
  gives a solution of the correspondingly rescaled recurrence.
* `TauCeti.IsRecurrenceSolution.mul_add_mul_eq` — for a solution `y` and a solution `g` of the
  adjoint backward recurrence `g(n) = bₙ₊₁ g(n + 1) + aₙ₊₂ g(n + 2)`, the quantity
  `y(n + 1) g(n) + aₙ₊₁ y(n) g(n + 1)` does not depend on `n`, as far as the recurrence for
  `g` holds.
* `TauCeti.isRecurrenceSolution_of_backward` — such a `g` gives the solution
  `(-1)ⁿ a₁ ⋯ aₙ g(n)`.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

/-- **A majorant step for a second-order recurrence.** If `c₂ = A * c₁ + B * c₀`,
`A + B` is close to `1`, and `B` is close to `-μ`, the weighted maximum of the norm and first
difference grows by at most `r`, provided `‖μ‖ + ε ≤ r` and `1 + η * (‖μ‖ + ε) ≤ r`. -/
theorem max_mul_norm_sub_le_of_eq_mul_add_mul {K : Type*} [SeminormedRing K]
    {A B μ c₀ c₁ c₂ : K} {η ε r : ℝ} (hη : 0 ≤ η)
    (hr₁ : ‖μ‖ + ε ≤ r) (hr₂ : 1 + η * (‖μ‖ + ε) ≤ r)
    (hc₂ : c₂ = A * c₁ + B * c₀) (hA : ‖A + B - 1‖ ≤ η * ε / 2)
    (hB : ‖B + μ‖ ≤ ε / 2) :
    max (η * ‖c₂‖) ‖c₂ - c₁‖ ≤ r * max (η * ‖c₁‖) ‖c₁ - c₀‖ := by
  have hε : 0 ≤ ε := by linarith [norm_nonneg (B + μ)]
  set N := max (η * ‖c₁‖) ‖c₁ - c₀‖
  have hc : η * ‖c₁‖ ≤ N := le_max_left _ _
  have hx : ‖c₁ - c₀‖ ≤ N := le_max_right _ _
  have he : c₂ - c₁ = μ * (c₁ - c₀) +
      ((A + B - 1) * c₁ - (B + μ) * (c₁ - c₀)) := by
    rw [hc₂]
    noncomm_ring
  have hx' : ‖c₂ - c₁‖ ≤ (‖μ‖ + ε) * N := by
    have e1 : ‖A + B - 1‖ * ‖c₁‖ ≤ ε / 2 * N := by
      calc ‖A + B - 1‖ * ‖c₁‖ ≤ η * ε / 2 * ‖c₁‖ := by gcongr
        _ = ε / 2 * (η * ‖c₁‖) := by ring
        _ ≤ ε / 2 * N := by gcongr
    have e2 : ‖B + μ‖ * ‖c₁ - c₀‖ ≤ ε / 2 * N := by gcongr
    have e3 : ‖μ‖ * ‖c₁ - c₀‖ ≤ ‖μ‖ * N := by gcongr
    have h3 := norm_add_le (μ * (c₁ - c₀))
      ((A + B - 1) * c₁ - (B + μ) * (c₁ - c₀))
    have h4 := norm_sub_le ((A + B - 1) * c₁) ((B + μ) * (c₁ - c₀))
    rw [he]
    linarith [norm_mul_le μ (c₁ - c₀), norm_mul_le (A + B - 1) c₁,
      norm_mul_le (B + μ) (c₁ - c₀)]
  have hc' : η * ‖c₂‖ ≤ r * N := by
    calc η * ‖c₂‖ ≤ η * (‖c₁‖ + ‖c₂ - c₁‖) := by gcongr; exact norm_le_norm_add_norm_sub' _ _
      _ ≤ N + η * ((‖μ‖ + ε) * N) := by rw [mul_add]; gcongr
      _ = (1 + η * (‖μ‖ + ε)) * N := by ring
      _ ≤ r * N := by gcongr
  exact max_le hc' (hx'.trans (by gcongr))

/-! ### First-order recurrences -/

/-- **Solutions of a first-order recurrence are proportional.** If `s` and `t` both satisfy
`a k * x (k + 1) = b k * x k` for large `k`, and `a k ≠ 0` for large `k`, then for every large
`N` the ratio `s / t` is frozen from `N` on: `t N * s k = s N * t k` for every `k ≥ N`. -/
theorem eventually_forall_ge_mul_eq_mul_of_mul_eq_mul {M : Type*} [CommMonoidWithZero M]
    [IsLeftCancelMulZero M] {a b s t : ℕ → M} (ha : ∀ᶠ k in atTop, a k ≠ 0)
    (hs : ∀ᶠ k in atTop, a k * s (k + 1) = b k * s k)
    (ht : ∀ᶠ k in atTop, a k * t (k + 1) = b k * t k) :
    ∀ᶠ N in atTop, ∀ k ≥ N, t N * s k = s N * t k := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ha.and (hs.and ht))
  refine eventually_atTop.2 ⟨N₀, fun N hN k hk ↦ ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact mul_comm _ _
  | succ k hk ih =>
    obtain ⟨hak, hsk, htk⟩ := hN₀ k (hN.trans hk)
    refine mul_left_cancel₀ hak ?_
    calc a k * (t N * s (k + 1)) = t N * (a k * s (k + 1)) := by ac_rfl
      _ = b k * (t N * s k) := by rw [hsk]; ac_rfl
      _ = s N * (a k * t (k + 1)) := by rw [ih, htk]; ac_rfl
      _ = a k * (s N * t (k + 1)) := by ac_rfl

/-! ### The Casoratian of two solutions -/

/-- **One step of the Casoratian.** If `w` and `v` both satisfy
`y (n + 2) + f n * y (n + 1) + g n * y n = 0` at `n`, then their Casoratian
`w n * v (n + 1) - w (n + 1) * v n` is multiplied by `g n` from `n` to `n + 1`. -/
theorem casoratian_add_one_of_difference_eq_zero {R : Type*} [CommRing R] {f g w v : ℕ → R}
    {n : ℕ} (hw : w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hv : v (n + 2) + f n * v (n + 1) + g n * v n = 0) :
    w (n + 1) * v (n + 1 + 1) - w (n + 1 + 1) * v (n + 1) =
      g n * (w n * v (n + 1) - w (n + 1) * v n) := by
  linear_combination w (n + 1) * hv - v (n + 1) * hw

/-- **Geometric bound on the Casoratian.** If `w` and `v` both satisfy
`y (n + 2) + f n * y (n + 1) + g n * y n = 0` for `n ≥ n₁`, where `‖g n‖ ≤ γ`, then their
Casoratian `w n * v (n + 1) - w (n + 1) * v n` at `n₁ + k` is at most `γ ^ k` times its value
at `n₁`. -/
theorem norm_casoratian_add_le_of_difference_eq_zero {R : Type*} [SeminormedCommRing R]
    {f g w v : ℕ → R} {γ : ℝ} {n₁ : ℕ}
    (hw : ∀ n, n₁ ≤ n → w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hv : ∀ n, n₁ ≤ n → v (n + 2) + f n * v (n + 1) + g n * v n = 0)
    (hg : ∀ n, n₁ ≤ n → ‖g n‖ ≤ γ) (k : ℕ) :
    ‖w (n₁ + k) * v (n₁ + k + 1) - w (n₁ + k + 1) * v (n₁ + k)‖ ≤
      γ ^ k * ‖w n₁ * v (n₁ + 1) - w (n₁ + 1) * v n₁‖ := by
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hg n₁ le_rfl)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, casoratian_add_one_of_difference_eq_zero (hw _ (by omega)) (hv _ (by omega)),
      pow_succ, mul_right_comm]
    exact (norm_mul_le _ _).trans <|
      (mul_le_mul (hg _ (by omega)) ih (norm_nonneg _) hγ0).trans_eq (by ring)

/-! ### Proportional solutions and backward extension -/

section Field

variable {K : Type*} [Field K]

/-- If `w₁` is eventually nonzero and the Casoratian `w₁ n * w (n + 1) - w₁ (n + 1) * w n`
eventually vanishes, then `w` is eventually a constant multiple of `w₁`. -/
theorem exists_eventuallyEq_const_mul_of_casoratian {w₁ w : ℕ → K}
    (hw₁0 : ∀ᶠ n in atTop, w₁ n ≠ 0)
    (hC : ∀ᶠ n in atTop, w₁ n * w (n + 1) - w₁ (n + 1) * w n = 0) :
    ∃ c : K, w =ᶠ[atTop] fun n ↦ c * w₁ n := by
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hw₁0.and hC)
  refine ⟨w n₂ / w₁ n₂, eventually_atTop.2 ⟨n₂, fun m hm ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero =>
    rw [add_zero]
    field_simp [(hn₂ n₂ le_rfl).1]
  | succ k ih =>
    obtain ⟨h₀, hC0⟩ := hn₂ (n₂ + k) (by omega)
    rw [ih (by omega)] at hC0
    rw [← add_assoc]
    exact mul_left_cancel₀ h₀ (by linear_combination hC0)

end Field

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- Extend a solution backwards from `k`, preserving every value from `k` onwards.
Only the coefficients strictly before the cutoff must be invertible. -/
theorem exists_difference_solution_eq_of_le {f g w : ℕ → K} {k : ℕ}
    (hg : ∀ n < k, g n ≠ 0)
    (hw : ∀ n ≥ k, w (n + 2) + f n * w (n + 1) + g n * w n = 0) :
    ∃ v : ℕ → K, (∀ n, v (n + 2) + f n * v (n + 1) + g n * v n = 0) ∧
      ∀ n ≥ k, v n = w n := by
  induction k generalizing w with
  | zero => exact ⟨w, fun n ↦ hw n (Nat.zero_le n), fun _ _ ↦ rfl⟩
  | succ k ih =>
    let v := Function.update w k ((g k)⁻¹ * -(w (k + 2) + f k * w (k + 1)))
    have hv (n : ℕ) (hn : k < n) : v n = w n := Function.update_of_ne hn.ne' _ _
    have hvsol (n : ℕ) (hn : k ≤ n) : v (n + 2) + f n * v (n + 1) + g n * v n = 0 := by
      rw [hv _ (by omega), hv _ (by omega)]
      rcases hn.eq_or_lt with rfl | h
      · simp only [v, Function.update_self, mul_inv_cancel_left₀ (hg k (by omega)), add_neg_cancel]
      · rw [hv _ h]
        exact hw n h
    obtain ⟨u, hu, huv⟩ := ih (fun n hn ↦ hg n (by omega)) hvsol
    exact ⟨u, hu, fun n hn ↦ (huv n (by omega)).trans (hv n hn)⟩

/-- **Extension of a solution backwards.** If `g` vanishes nowhere, a solution of
`w (n + 2) + f n * w (n + 1) + g n * w n = 0` for large `n` agrees for large `n` with a solution
for all `n`. -/
theorem exists_difference_solution_eventuallyEq {f g w : ℕ → K}
    (hg : ∀ n, g n ≠ 0) (hw : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0) :
    ∃ w' : ℕ → K, (∀ n, w' (n + 2) + f n * w' (n + 1) + g n * w' n = 0) ∧ w' =ᶠ[atTop] w := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hw
  obtain ⟨v, hv, he⟩ := exists_difference_solution_eq_of_le (fun n _ ↦ hg n) hn₀
  exact ⟨v, hv, eventually_atTop.2 ⟨n₀, he⟩⟩

end DivisionRing

/-! ### Two-sided recurrences `y(n + 1) + y(n - 1) = βₙ y(n)`, `n ∈ ℤ` -/

/-- A solution `u : ℤ → R` of `y (n + 1) + y (n - 1) = β n * y n` with two consecutive zeros
vanishes. -/
theorem eq_zero_of_add_eq_mul_of_eq_zero {R : Type*} [NonUnitalNonAssocSemiring R]
    {β u : ℤ → R} (hu : ∀ n, u (n + 1) + u (n - 1) = β n * u n) {m : ℤ} (h₀ : u m = 0)
    (h₁ : u (m + 1) = 0) : u = 0 := by
  have key (n : ℤ) : u (m + n) = 0 ∧ u (m + n + 1) = 0 := by
    induction n using Int.induction_on with
    | zero => simpa using ⟨h₀, h₁⟩
    | succ n ih =>
      rw [← add_assoc]
      refine ⟨ih.2, ?_⟩
      have h := hu (m + n + 1)
      rwa [ih.2, add_sub_cancel_right, ih.1, mul_zero, add_zero] at h
    | pred n ih =>
      have h := hu (m + -n)
      rw [ih.1, ih.2, mul_zero, zero_add] at h
      rw [← add_sub_assoc, sub_add_cancel]
      exact ⟨h, ih.1⟩
  funext n
  simpa using (key (n - m)).1

/-- **Solutions that tend to zero are proportional.** If `u ≠ 0` and `v` solve the two-sided
recurrence `y (n + 1) + y (n - 1) = β n * y n`, `n ∈ ℤ`, and both tend to `0` at `+∞`, then `v` is a
constant multiple of `u`: their Casoratian `u n * v (n + 1) - u (n + 1) * v n` does not depend
on `n`. -/
theorem exists_eq_smul_of_add_eq_mul_of_tendsto_zero {K : Type*} [Field K] [TopologicalSpace K]
    [ContinuousMul K] [ContinuousSub K] [T2Space K] {β u v : ℤ → K}
    (hu : ∀ n, u (n + 1) + u (n - 1) = β n * u n) (hv : ∀ n, v (n + 1) + v (n - 1) = β n * v n)
    (hu₀ : Tendsto u atTop (𝓝 0)) (hv₀ : Tendsto v atTop (𝓝 0)) (hne : u ≠ 0) :
    ∃ c : K, v = c • u := by
  set W : ℤ → K := fun n ↦ u n * v (n + 1) - u (n + 1) * v n with hW
  have hper : Function.Periodic W 1 := fun n ↦ by
    have h₁ := hu (n + 1)
    have h₂ := hv (n + 1)
    rw [add_sub_cancel_right] at h₁ h₂
    simp only [hW]
    linear_combination u (n + 1) * h₂ - v (n + 1) * h₁
  have hconst (n : ℤ) : W n = W 0 := by simpa using hper.int_mul n 0
  have hshift : Tendsto (fun n : ℤ ↦ n + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hlim : Tendsto W atTop (𝓝 0) := by
    simpa using (hu₀.mul (hv₀.comp hshift)).sub ((hu₀.comp hshift).mul hv₀)
  have hzero (n : ℤ) : W n = 0 := by
    rw [hconst]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) hlim
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hne
  rw [Pi.zero_apply] at hm
  refine ⟨v m / u m, sub_eq_zero.1 (eq_zero_of_add_eq_mul_of_eq_zero (β := β) (m := m) ?_ ?_ ?_)⟩
  · intro n
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hv n - v m / u m * hu n
  · simp [hm]
  · have h := hzero m
    simp only [hW] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h

/-! ### The three-term recurrence `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` -/

section Recurrence

variable {K : Type*}

/-- `y` solves the three-term recurrence `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` for `n ≥ 1`. -/
def IsRecurrenceSolution [Add K] [Mul K] (a b y : ℕ → K) : Prop :=
  ∀ n, 1 ≤ n → y (n + 1) = b n * y n + a n * y (n - 1)

/-- Unfolding `IsRecurrenceSolution`. -/
theorem isRecurrenceSolution_iff [Add K] [Mul K] {a b y : ℕ → K} :
    IsRecurrenceSolution a b y ↔ ∀ n, 1 ≤ n → y (n + 1) = b n * y n + a n * y (n - 1) :=
  Iff.rfl

/-- The recurrence step `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` of a solution, for `n ≥ 1`. -/
theorem IsRecurrenceSolution.eq [Add K] [Mul K] {a b y : ℕ → K} (hy : IsRecurrenceSolution a b y)
    {n : ℕ} (hn : 1 ≤ n) : y (n + 1) = b n * y n + a n * y (n - 1) :=
  hy n hn

/-- The step of the recurrence with the indices `n`, `n + 1`, `n + 2`. -/
theorem IsRecurrenceSolution.add_two [Add K] [Mul K] {a b f : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (n : ℕ) :
    f (n + 2) = b (n + 1) * f (n + 1) + a (n + 1) * f n :=
  hf.eq (Nat.le_add_left 1 n)

/-- The step of the recurrence in the form of the Poincaré–Perron theorem. -/
theorem IsRecurrenceSolution.add_two_eq_zero [NonUnitalNonAssocRing K] {a b f : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (n : ℕ) :
    f (n + 2) + -b (n + 1) * f (n + 1) + -a (n + 1) * f n = 0 := by
  rw [hf.add_two, neg_mul, neg_mul, add_assoc, ← neg_add, add_neg_cancel]

/-- The zero sequence solves every recurrence. -/
@[simp]
theorem isRecurrenceSolution_zero [NonUnitalNonAssocSemiring K] (a b : ℕ → K) :
    IsRecurrenceSolution a b 0 :=
  fun _ _ => by simp

/-- The sum of two solutions is a solution. -/
theorem IsRecurrenceSolution.add [NonUnitalNonAssocSemiring K] {a b f u : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (hu : IsRecurrenceSolution a b u) :
    IsRecurrenceSolution a b (f + u) := by
  intro n hn
  simp only [Pi.add_apply]
  rw [hf.eq hn, hu.eq hn, mul_add, mul_add, add_add_add_comm]

/-- A scalar multiple of a solution is a solution. -/
theorem IsRecurrenceSolution.smul [CommSemiring K] {a b f : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (c : K) : IsRecurrenceSolution a b (c • f) := by
  intro n hn
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf.eq hn]
  ring

/-- Scale a recurrence solution by successive products. The first factor is immaterial
when the initial value vanishes, as it does for the denominator continuants. -/
theorem IsRecurrenceSolution.mul_of_succ_eq_mul [NonUnitalCommSemiring K]
    {a b c d f : ℕ → K}
    (hf : IsRecurrenceSolution a b f)
    (hd : ∀ n, 1 ≤ n → d (n + 1) = d n * c n) (h₀ : d 1 * f 0 = d 0 * c 0 * f 0) :
    IsRecurrenceSolution (fun n => c (n - 1) * c n * a n) (fun n => c n * b n)
      (fun n => d n * f n) := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  have hprev : d n * f (n - 1) = d (n - 1) * c (n - 1) * f (n - 1) := by
    rcases hn.eq_or_lt with rfl | h
    · exact h₀
    · rw [← hd _ (by omega : 1 ≤ n - 1), Nat.sub_add_cancel hn]
  rw [hd n hn, hf.eq hn]
  rw [mul_add, ← mul_assoc (d n * c n) (a n), mul_right_comm (d n * c n) (a n),
    mul_right_comm (d n) (c n) (f (n - 1)), hprev]
  congr 1 <;> ac_rfl

/-- The negation of a solution is a solution. -/
theorem IsRecurrenceSolution.neg [NonUnitalNonAssocRing K] {a b f : ℕ → K}
    (hf : IsRecurrenceSolution a b f) : IsRecurrenceSolution a b (-f) := by
  intro n hn
  simp only [Pi.neg_apply]
  rw [hf.eq hn, mul_neg, mul_neg, neg_add]

/-- The difference of two solutions is a solution. -/
theorem IsRecurrenceSolution.sub [NonUnitalNonAssocRing K] {a b f u : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (hu : IsRecurrenceSolution a b u) :
    IsRecurrenceSolution a b (f - u) := by
  rw [sub_eq_add_neg]
  exact hf.add hu.neg

/-- A solution vanishing at `0` and `1` vanishes identically. -/
theorem IsRecurrenceSolution.eq_zero_of_zero_of_one [NonUnitalNonAssocSemiring K]
    {a b y : ℕ → K} (hy : IsRecurrenceSolution a b y) (h0 : y 0 = 0) (h1 : y 1 = 0) : y = 0 := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more m ih0 ih1 => rw [hy.eq (Nat.succ_pos m), Nat.succ_sub_one, ih0, ih1]; simp

/-- If the coefficients `aₙ` (`n ≥ 1`) are nonzero, a solution `f ≠ 0` has nonzero terms of
arbitrarily large index: no nonzero solution terminates. -/
theorem IsRecurrenceSolution.frequently_ne_zero [NonUnitalNonAssocSemiring K] [NoZeroDivisors K]
    {a b f : ℕ → K} (hf : IsRecurrenceSolution a b f) (ha : ∀ ⦃n : ℕ⦄, 1 ≤ n → a n ≠ 0)
    (hf0 : f ≠ 0) : ∃ᶠ n in atTop, f n ≠ 0 := by
  classical
  intro h
  simp only [not_not] at h
  have hN := eventually_atTop.1 h
  -- the least index from which on `f` vanishes is `0`
  rcases hk : Nat.find hN with _ | k
  · exact hf0 (funext fun n => Nat.find_spec hN n (hk ▸ n.zero_le))
  · have hz (n : ℕ) (hn : k + 1 ≤ n) : f n = 0 := Nat.find_spec hN n (hk ▸ hn)
    have h1 := hf.eq (Nat.le_add_left 1 k)
    rw [hz _ (by omega), hz _ le_rfl, mul_zero, zero_add, Nat.add_sub_cancel] at h1
    have hfk : f k = 0 := (mul_eq_zero.1 h1.symm).resolve_left (ha (Nat.le_add_left 1 k))
    refine Nat.find_min hN (m := k) (by omega) fun n hn => ?_
    rcases hn.eq_or_lt with rfl | hn
    exacts [hfk, hz n hn]

/-- **Rescaling a solution.** If `a'ₙ s(n - 1) = s(n + 1) aₙ` and `b'ₙ s(n) = s(n + 1) bₙ` for
`n ≥ 1`, then multiplication by `s` turns the solutions for `a, b` into solutions for `a', b'`. -/
theorem IsRecurrenceSolution.mul_left_of_rescaling [NonUnitalSemiring K] {a b a' b' s f : ℕ → K}
    (hf : IsRecurrenceSolution a b f)
    (ha : ∀ ⦃n : ℕ⦄, 1 ≤ n → a' n * s (n - 1) = s (n + 1) * a n)
    (hb : ∀ ⦃n : ℕ⦄, 1 ≤ n → b' n * s n = s (n + 1) * b n) :
    IsRecurrenceSolution a' b' (s * f) := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  simp only [Pi.mul_apply]
  rw [hf.eq hn, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ha hn, hb hn]

/-- If `y` solves `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`) and `g` solves the adjoint backward
recurrence `g(k) = bₖ₊₁ g(k + 1) + aₖ₊₂ g(k + 2)` for `k < n`, then
`y(n + 1) g(n) + aₙ₊₁ y(n) g(n + 1)` equals its value `y(1) g(0) + a₁ y(0) g(1)` at `0`. -/
theorem IsRecurrenceSolution.mul_add_mul_eq [CommSemiring K] {a b g y : ℕ → K}
    (hy : IsRecurrenceSolution a b y) {n : ℕ}
    (hg : ∀ k < n, g k = b (k + 1) * g (k + 1) + a (k + 2) * g (k + 2)) :
    y (n + 1) * g n + a (n + 1) * y n * g (n + 1) = y 1 * g 0 + a 1 * y 0 * g 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih fun k hk => hg k (hk.trans n.lt_succ_self), hy.eq (Nat.le_add_left 1 n),
      Nat.add_sub_cancel, hg n n.lt_succ_self]
    ring

/-- A solution `g` of the backward recurrence `g(n) = bₙ₊₁ g(n + 1) + aₙ₊₂ g(n + 2)` gives the
solution `f(n) = (-1)ⁿ a₁ ⋯ aₙ g(n)` of `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`). -/
theorem isRecurrenceSolution_of_backward [CommRing K] {a b g : ℕ → K}
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) :
    IsRecurrenceSolution a b fun n => (-1) ^ n * (∏ j ∈ Finset.Icc 1 n, a j) * g n := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, Finset.prod_Icc_succ_top (Nat.le_add_left 1 _), pow_succ]
  linear_combination
    (-1) ^ (n + 1) * (∏ j ∈ Finset.Icc 1 n, a j) * a (n + 1) * hg n

/-- If `y` solves the three-term recurrence with coefficients `aₙ`, `bₙ`, the shifted sequence
`n ↦ y (n + k)` solves the one with coefficients `aₙ₊ₖ`, `bₙ₊ₖ`. -/
theorem IsRecurrenceSolution.comp_add [Add K] [Mul K] {a b y : ℕ → K}
    (hy : IsRecurrenceSolution a b y) (k : ℕ) :
    IsRecurrenceSolution (fun i ↦ a (i + k)) (fun i ↦ b (i + k)) fun i ↦ y (i + k) := by
  refine isRecurrenceSolution_iff.2 fun n hn ↦ ?_
  have h := hy.eq (hn.trans (Nat.le_add_right n k))
  rwa [Nat.sub_add_comm hn, Nat.add_right_comm] at h

/-- A shifted solution extends backwards if the coefficients on the omitted prefix are nonzero. -/
theorem IsRecurrenceSolution.exists_forall_add_eq [DivisionRing K] {a b u : ℕ → K} {k : ℕ}
    (hu : IsRecurrenceSolution (fun i ↦ a (i + k)) (fun i ↦ b (i + k)) u)
    (ha : ∀ n, 1 ≤ n → n ≤ k → a n ≠ 0) :
    ∃ y, IsRecurrenceSolution a b y ∧ ∀ n, y (n + k) = u n := by
  obtain ⟨y, hy, he⟩ := exists_difference_solution_eq_of_le
    (f := fun n ↦ -b (n + 1)) (g := fun n ↦ -a (n + 1)) (w := fun n ↦ u (n - k))
    (k := k) (fun n hn ↦ neg_ne_zero.2 (ha _ (by omega) hn)) (by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h := hu.eq (Nat.le_add_left 1 m)
      rw [Nat.add_sub_cancel, Nat.add_right_comm m 1 k] at h
      rw [Nat.add_right_comm m k 2, Nat.add_right_comm m k 1,
        Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, h,
        Nat.add_right_comm m k 1, neg_mul, neg_mul]
      abel)
  refine ⟨y, isRecurrenceSolution_iff.2 fun n hn ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel]
    simpa only [neg_mul, ← sub_eq_add_neg, sub_sub, sub_eq_zero] using hy m
  · simpa using he (n + k) (Nat.le_add_left _ _)

/-- If `aᵢ ≠ 0` for `1 ≤ i ≤ n`, a solution vanishing at `n` and `n + 1` is zero. -/
theorem IsRecurrenceSolution.eq_zero_of_eq_zero_of_succ
    [NonUnitalNonAssocSemiring K] [NoZeroDivisors K] {a b f : ℕ → K}
    (hf : IsRecurrenceSolution a b f)
    {n : ℕ} (ha : ∀ i, 1 ≤ i → i ≤ n → a i ≠ 0)
    (h₀ : f n = 0) (h₁ : f (n + 1) = 0) : f = 0 := by
  induction n with
  | zero => exact hf.eq_zero_of_zero_of_one h₀ h₁
  | succ n ih =>
    have h := hf.eq (Nat.le_add_left 1 n)
    rw [h₁, h₀, mul_zero, zero_add, Nat.add_sub_cancel, eq_comm] at h
    exact ih (fun i hi hi' ↦ ha i hi (by omega))
      ((mul_eq_zero.1 h).resolve_left (ha _ (Nat.le_add_left 1 n) le_rfl)) h₀

/-- **Growth.** Let `1 ≤ R` and `‖aₙ‖ + R ≤ ‖bₙ‖` for `N < n ≤ N + m`. If the norm does not
decrease from `N` to `N + 1`, it grows by a factor of at least `R` for the next `m` steps. -/
theorem IsRecurrenceSolution.pow_mul_norm_le [NormedDivisionRing K] {a b f : ℕ → K}
    (hf : IsRecurrenceSolution a b f) {R : ℝ} (hR : 1 ≤ R) {N : ℕ}
    (m : ℕ) (hN : ∀ n > N, n ≤ N + m → ‖a n‖ + R ≤ ‖b n‖) (h : ‖f N‖ ≤ ‖f (N + 1)‖) :
    R ^ m * ‖f (N + 1)‖ ≤ ‖f (N + 1 + m)‖ ∧ ‖f (N + m)‖ ≤ ‖f (N + 1 + m)‖ := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hrec := hf.eq (Nat.le_add_left 1 (N + m))
    rw [Nat.add_sub_cancel] at hrec
    have hi : N + 1 + m = N + m + 1 := by omega
    specialize ih (fun i hi hi' ↦ hN i hi (by omega))
    rw [hi] at ih
    have h₁ := norm_sub_le_norm_add (b (N + m + 1) * f (N + m + 1)) (a (N + m + 1) * f (N + m))
    rw [← hrec, norm_mul, norm_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (hN (N + m + 1) (by omega) (by omega))
      (norm_nonneg (f (N + m + 1)))
    have h₃ := mul_le_mul_of_nonneg_left ih.2 (norm_nonneg (a (N + m + 1)))
    have h₄ : R * ‖f (N + m + 1)‖ ≤ ‖f (N + m + 1 + 1)‖ := by linarith
    have hi' : N + 1 + (m + 1) = N + m + 1 + 1 := by omega
    rw [hi', ← add_assoc, pow_succ']
    refine ⟨?_, (le_mul_of_one_le_left (norm_nonneg _) hR).trans h₄⟩
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih.1 (by linarith)).trans h₄

end Recurrence

end TauCeti
