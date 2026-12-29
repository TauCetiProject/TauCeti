/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.SpecialFunctions.Exp.Decay

/-!
# The distinguished logarithm

A continuous function `φ : ℝ → ℂ` with no zeros and `φ 0 = 1` has exactly one continuous
logarithm vanishing at `0`: a continuous `ψ` with `ψ 0 = 0` and `exp (ψ t) = φ t` for all `t`.
This is the **distinguished logarithm** `TauCeti.distLog φ`. It is the logarithm of a
characteristic function used throughout the theory of infinitely divisible laws: the principal
branch `Complex.log ∘ φ` jumps whenever `φ` crosses the negative real axis, while `distLog φ` does
not, and so it lets one take `n`-th roots and logarithms of characteristic functions continuously.

Existence lifts `φ` through the covering map `exp : ℂ → ℂ ∖ {0}`
(`Complex.isCoveringMapOn_exp`) from the simply connected line, by Mathlib's
`IsCoveringMapOn.existsUnique_continuousMap_lifts`; uniqueness, also on any preconnected set
containing `0`, is uniqueness of lifts (`IsCoveringMap.eqOn_of_comp_eqOn`).

## Main definitions and results

* `TauCeti.distLog`: the distinguished logarithm, `0` when `φ` has no continuous logarithm
  vanishing at `0` (`TauCeti.distLog_of_not_exists`, with the special cases
  `TauCeti.distLog_of_not_continuous`, `TauCeti.distLog_of_apply_zero_ne_one` and
  `TauCeti.distLog_of_apply_eq_zero`).
* `TauCeti.existsUnique_distLog`: existence and uniqueness of that logarithm, with
  `TauCeti.distLog_eq_iff` characterizing `distLog φ` among all functions.
* `TauCeti.eqOn_distLog`: a continuous logarithm on a preconnected set containing `0`, vanishing
  at `0`, is `distLog φ` there.
* `TauCeti.distLog_mul`, `TauCeti.distLog_inv`, `TauCeti.distLog_div`, `TauCeti.distLog_pow`:
  the distinguished logarithm turns products, inverses, quotients and powers into sums,
  negatives, differences and multiples.
* `TauCeti.existsUnique_continuous_pow_eq` and `TauCeti.eq_cexp_distLog_div`: for `n ≠ 0`,
  `exp (distLog φ / n)` is the only continuous `n`-th root of `φ` equal to `1` at `0`.
* `TauCeti.norm_distLog_sub_distLog_le`: `‖distLog φ - distLog χ‖ ≤ 3/2 ‖φ / χ - 1‖` on a
  preconnected set containing `0` where `φ / χ` stays within `1/2` of `1`.
* `TauCeti.tendstoUniformlyOn_distLog` and `TauCeti.tendstoLocallyUniformly_distLog`: uniform
  convergence of such functions on a compact preconnected set containing `0`, or on compact sets,
  gives the same convergence of their distinguished logarithms.
* `TauCeti.tendsto_pow_cexp_mul_distLog`: for continuous `f i` with `f i 0 = 1`, if the powers
  `f i ^ k i`, with `k i ≠ 0` eventually, converge locally uniformly to a function `φ` without zeros
  and `j i / k i → c`, then `f i ^ j i → exp (c * distLog φ)` pointwise. The functions `f i` may
  have zeros.
* `TauCeti.tendsto_natCast_mul_sub_one_distLog`: for the same `f i`, if the powers `f i ^ k i`, with
  `k i → ∞`, converge locally uniformly to a function `φ` without zeros, then
  `k i * (f i - 1) → distLog φ` pointwise.
* `ContinuousOn.mul_norm_one_sub_pow_le`: for `φ` continuous between `0` and `T` with `φ 0 = 1` and
  `‖φ T‖ ≤ 1`, if `φ ^ k` stays within `1/2` of `1` between `0` and `T`, then
  `k ‖1 - φ T ^ j‖ ≤ 3/2 j ‖1 - φ T ^ k‖` for every `j`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, §7 (the distinguished logarithm).
* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, §16.1.
-/

public section

noncomputable section

namespace TauCeti

open Complex Filter Set Topology

variable {φ χ ψ : ℝ → ℂ}

/-- The **distinguished logarithm** of `φ : ℝ → ℂ`: the unique continuous `ψ` with `ψ 0 = 0` and
`exp (ψ t) = φ t` for every `t`. Such a `ψ` exists exactly when `φ` is continuous, has no zeros and
satisfies `φ 0 = 1` (`TauCeti.existsUnique_distLog`); otherwise `distLog φ` is `0`. -/
def distLog (φ : ℝ → ℂ) : ℝ → ℂ :=
  open Classical in
  if h : ∃ ψ : ℝ → ℂ, Continuous ψ ∧ ψ 0 = 0 ∧ ∀ t, cexp (ψ t) = φ t then h.choose else 0

/-- **Existence and uniqueness of the distinguished logarithm.** A continuous function with no
zeros and value `1` at `0` has exactly one continuous logarithm vanishing at `0`. -/
theorem existsUnique_distLog (hφ : Continuous φ) (h0 : φ 0 = 1) (hne : ∀ t, φ t ≠ 0) :
    ∃! ψ : ℝ → ℂ, Continuous ψ ∧ ψ 0 = 0 ∧ ∀ t, cexp (ψ t) = φ t := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨φ, hφ⟩
    (a₀ := 0) (e₀ := 0) (by simp [h0]) hne
  refine ⟨F, ⟨F.continuous, hF0, fun t ↦ congrFun hF t⟩, ?_⟩
  rintro ψ ⟨hψ, hψ0, hψφ⟩
  refine isCoveringMap_exp.eq_of_comp_eq hψ F.continuous ?_ 0 (by simp [hψ0, hF0])
  ext1 t
  exact Subtype.ext ((hψφ t).trans (congrFun hF t).symm)

/-- The defining properties of `distLog φ`, for continuous `φ` without zeros and with `φ 0 = 1`. -/
private theorem distLog_spec (hφ : Continuous φ) (h0 : φ 0 = 1) (hne : ∀ t, φ t ≠ 0) :
    Continuous (distLog φ) ∧ distLog φ 0 = 0 ∧ ∀ t, cexp (distLog φ t) = φ t := by
  have h := (existsUnique_distLog hφ h0 hne).exists
  simp only [distLog, h, ↓reduceDIte]
  exact h.choose_spec

/-- The distinguished logarithm vanishes at `0`; this holds also for the junk value `0`. -/
@[simp]
theorem distLog_apply_zero (φ : ℝ → ℂ) : distLog φ 0 = 0 := by
  rw [distLog]
  split_ifs with h
  · exact h.choose_spec.2.1
  · rfl

/-- The junk value: when `φ` has no continuous logarithm vanishing at `0`, `distLog φ` is `0`. -/
theorem distLog_of_not_exists (h : ¬ ∃ ψ : ℝ → ℂ, Continuous ψ ∧ ψ 0 = 0 ∧ ∀ t, cexp (ψ t) = φ t) :
    distLog φ = 0 := by
  simp only [distLog, h, ↓reduceDIte]

/-- The distinguished logarithm of a discontinuous function is `0`. -/
theorem distLog_of_not_continuous (hφ : ¬ Continuous φ) : distLog φ = 0 :=
  distLog_of_not_exists fun ⟨_, hψ, _, hψφ⟩ ↦ hφ <| funext hψφ ▸ continuous_exp.comp' hψ

/-- The distinguished logarithm of a function with `φ 0 ≠ 1` is `0`. -/
theorem distLog_of_apply_zero_ne_one (h0 : φ 0 ≠ 1) : distLog φ = 0 :=
  distLog_of_not_exists fun ⟨_, _, hψ0, hψφ⟩ ↦ h0 <| by rw [← hψφ, hψ0, exp_zero]

/-- The distinguished logarithm of a function with a zero is `0`. -/
theorem distLog_of_apply_eq_zero {t : ℝ} (ht : φ t = 0) : distLog φ = 0 :=
  distLog_of_not_exists fun ⟨_, _, _, hψφ⟩ ↦ exp_ne_zero _ <| (hψφ t).trans ht

/-- The distinguished logarithm is continuous. -/
theorem continuous_distLog (hφ : Continuous φ) (h0 : φ 0 = 1) (hne : ∀ t, φ t ≠ 0) :
    Continuous (distLog φ) :=
  (distLog_spec hφ h0 hne).1

/-- The distinguished logarithm is a logarithm. -/
theorem cexp_distLog (hφ : Continuous φ) (h0 : φ 0 = 1) (hne : ∀ t, φ t ≠ 0) (t : ℝ) :
    cexp (distLog φ t) = φ t :=
  (distLog_spec hφ h0 hne).2.2 t

/-- **Characterization of the distinguished logarithm**: `distLog φ` is the continuous logarithm of
`φ` vanishing at `0`. -/
theorem distLog_eq_iff (hφ : Continuous φ) (h0 : φ 0 = 1) (hne : ∀ t, φ t ≠ 0) :
    distLog φ = ψ ↔ Continuous ψ ∧ ψ 0 = 0 ∧ ∀ t, cexp (ψ t) = φ t :=
  ⟨by rintro rfl; exact distLog_spec hφ h0 hne,
    fun h ↦ (existsUnique_distLog hφ h0 hne).unique (distLog_spec hφ h0 hne) h⟩

/-- The distinguished logarithm of `exp ∘ ψ`, for continuous `ψ` vanishing at `0`, is `ψ`. -/
theorem distLog_cexp (hψ : Continuous ψ) (hψ0 : ψ 0 = 0) : distLog (fun t ↦ cexp (ψ t)) = ψ :=
  (distLog_eq_iff (by fun_prop) (by simp [hψ0]) fun _ ↦ exp_ne_zero _).2
    ⟨hψ, hψ0, fun _ ↦ rfl⟩

/-- The distinguished logarithm of the constant function `1` is `0`. -/
@[simp]
theorem distLog_one : distLog 1 = 0 :=
  (distLog_eq_iff continuous_const rfl fun _ ↦ one_ne_zero).2
    ⟨continuous_const, rfl, fun _ ↦ by simp⟩

/-- **Local uniqueness.** On a preconnected set `s` containing `0`, a logarithm of `φ` continuous on
`s` and vanishing at `0` agrees with the distinguished logarithm. -/
theorem eqOn_distLog (hφ : Continuous φ) (h0 : φ 0 = 1) (hne : ∀ t, φ t ≠ 0) {s : Set ℝ}
    (hs : IsPreconnected s) (h0s : 0 ∈ s) (hψ : ContinuousOn ψ s) (hψ0 : ψ 0 = 0)
    (hψφ : ∀ t ∈ s, cexp (ψ t) = φ t) : EqOn (distLog φ) ψ s :=
  isCoveringMap_exp.eqOn_of_comp_eqOn hs (continuous_distLog hφ h0 hne).continuousOn hψ
    (fun t ht ↦ Subtype.ext ((cexp_distLog hφ h0 hne t).trans (hψφ t ht).symm)) h0s
    (by simp [hψ0])

/-! ### Products, quotients and powers -/

section Algebra

/-- The distinguished logarithm of an inverse is the negative of the distinguished logarithm. This
holds also for the junk value `0`. -/
@[simp]
theorem distLog_inv (φ : ℝ → ℂ) : distLog φ⁻¹ = -distLog φ := by
  by_cases h : ∃ ψ : ℝ → ℂ, Continuous ψ ∧ ψ 0 = 0 ∧ ∀ t, cexp (ψ t) = φ t
  · obtain ⟨ψ, hψ, hψ0, hψφ⟩ := h
    obtain rfl : (fun t ↦ cexp (ψ t)) = φ := funext hψφ
    have hinv : (fun t ↦ cexp (ψ t))⁻¹ = fun t ↦ cexp ((-ψ) t) := by
      ext t
      simp [exp_neg]
    rw [hinv, distLog_cexp hψ hψ0, distLog_cexp hψ.neg (by simp [hψ0])]
  · rw [distLog_of_not_exists h, neg_zero]
    exact distLog_of_not_exists fun ⟨ψ, hψ, hψ0, hψφ⟩ ↦
      h ⟨-ψ, hψ.neg, by simp [hψ0], fun t ↦ by simp [exp_neg, hψφ]⟩

variable (hφ : Continuous φ) (h0 : φ 0 = 1) (hne : ∀ t, φ t ≠ 0)
include hφ h0 hne

/-- The distinguished logarithm of a product is the sum of the distinguished logarithms. -/
theorem distLog_mul (hχ : Continuous χ) (hχ0 : χ 0 = 1) (hχne : ∀ t, χ t ≠ 0) :
    distLog (φ * χ) = distLog φ + distLog χ :=
  (distLog_eq_iff (hφ.mul hχ) (by simp [h0, hχ0]) fun t ↦ mul_ne_zero (hne t) (hχne t)).2
    ⟨(continuous_distLog hφ h0 hne).add (continuous_distLog hχ hχ0 hχne), by simp, fun t ↦ by
      simp [exp_add, cexp_distLog hφ h0 hne, cexp_distLog hχ hχ0 hχne]⟩

/-- The distinguished logarithm of a quotient is the difference of the distinguished logarithms. -/
theorem distLog_div (hχ : Continuous χ) (hχ0 : χ 0 = 1) (hχne : ∀ t, χ t ≠ 0) :
    distLog (φ / χ) = distLog φ - distLog χ := by
  rw [div_eq_mul_inv, distLog_mul hφ h0 hne (hχ.inv₀ hχne) (by simp [hχ0])
    (fun t ↦ inv_ne_zero (hχne t)), distLog_inv, sub_eq_add_neg]

/-- The distinguished logarithm of a power is the corresponding multiple of the distinguished
logarithm. -/
theorem distLog_pow (n : ℕ) : distLog (φ ^ n) = n • distLog φ :=
  (distLog_eq_iff (hφ.pow n) (by simp [h0]) fun t ↦ pow_ne_zero n (hne t)).2
    ⟨(continuous_distLog hφ h0 hne).const_smul n, by simp, fun t ↦ by
      simp [nsmul_eq_mul, exp_natCast_mul, cexp_distLog hφ h0 hne]⟩

/-- `exp (distLog φ / n)` is an `n`-th root of `φ`. -/
theorem cexp_distLog_div_pow {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    cexp (distLog φ t / n) ^ n = φ t := by
  rw [← exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), cexp_distLog hφ h0 hne]

end Algebra

/-! ### Roots -/

/-- **Uniqueness of continuous roots.** A continuous `n`-th root `χ` of a function `φ` without
zeros, with `χ 0 = 1` and `n ≠ 0`, is `exp (distLog φ / n)`. -/
theorem eq_cexp_distLog_div (hne : ∀ t, φ t ≠ 0) (hχ : Continuous χ) (hχ0 : χ 0 = 1) {n : ℕ}
    (hn : n ≠ 0) (hχφ : ∀ t, χ t ^ n = φ t) : χ = fun t ↦ cexp (distLog φ t / n) := by
  have hχne (t : ℝ) : χ t ≠ 0 := fun h ↦ hne t (by rw [← hχφ, h, zero_pow hn])
  obtain rfl : φ = χ ^ n := funext fun t ↦ (hχφ t).symm
  ext t
  rw [distLog_pow hχ hχ0 hχne, Pi.smul_apply, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn), cexp_distLog hχ hχ0 hχne]

/-- **Existence and uniqueness of continuous roots.** For `n ≠ 0`, a continuous function without
zeros and with value `1` at `0` has exactly one continuous `n`-th root with value `1` at `0`,
namely `exp (distLog φ / n)` (`TauCeti.eq_cexp_distLog_div`). -/
theorem existsUnique_continuous_pow_eq (hφ : Continuous φ) (h0 : φ 0 = 1) (hne : ∀ t, φ t ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃! χ : ℝ → ℂ, Continuous χ ∧ χ 0 = 1 ∧ ∀ t, χ t ^ n = φ t :=
  ⟨fun t ↦ cexp (distLog φ t / n),
    ⟨((continuous_distLog hφ h0 hne).div_const _).cexp, by simp,
      cexp_distLog_div_pow hφ h0 hne hn⟩,
    fun _ ⟨hχ, hχ0, hχφ⟩ ↦ eq_cexp_distLog_div hne hχ hχ0 hn hχφ⟩

/-! ### Continuity -/

/-- **Stability of the distinguished logarithm.** On a preconnected set `s` containing `0` on which
`φ / χ` stays within `1/2` of `1`, the distinguished logarithms of `φ` and `χ` differ by at most
`3/2 ‖φ / χ - 1‖`. There `distLog φ - distLog χ` is the principal logarithm of `φ / χ`. -/
theorem norm_distLog_sub_distLog_le (hφ : Continuous φ) (h0 : φ 0 = 1) (hne : ∀ t, φ t ≠ 0)
    (hχ : Continuous χ) (hχ0 : χ 0 = 1) (hχne : ∀ t, χ t ≠ 0) {s : Set ℝ} (hs : IsPreconnected s)
    (h0s : 0 ∈ s) (hφχ : ∀ t ∈ s, ‖φ t / χ t - 1‖ ≤ 1 / 2) {t : ℝ} (ht : t ∈ s) :
    ‖distLog φ t - distLog χ t‖ ≤ 3 / 2 * ‖φ t / χ t - 1‖ := by
  have hslit (t : ℝ) (ht : t ∈ s) : φ t / χ t ∈ slitPlane := by
    simpa using mem_slitPlane_of_norm_lt_one ((hφχ t ht).trans_lt (by norm_num))
  have hlog : EqOn (distLog (φ / χ)) (fun t ↦ log (φ t / χ t)) s :=
    eqOn_distLog (hφ.div hχ hχne) (by simp [h0, hχ0]) (fun t ↦ div_ne_zero (hne t) (hχne t)) hs
      h0s ((hφ.div hχ hχne).continuousOn.clog hslit) (by simp [h0, hχ0])
      fun t ht ↦ exp_log (slitPlane_ne_zero (hslit t ht))
  have hdiv := congrFun (distLog_div hφ h0 hne hχ hχ0 hχne) t
  rw [Pi.sub_apply] at hdiv
  rw [← hdiv, hlog ht]
  simpa only [add_sub_cancel] using norm_log_one_add_half_le_self (hφχ t ht)

/-- **Continuity of the distinguished logarithm, on a compact set.** If continuous functions `φ i`
without zeros and with value `1` at `0` converge uniformly on a compact preconnected set `s`
containing `0` to a continuous function `φ₀` without zeros, then their distinguished logarithms
converge uniformly on `s` to that of `φ₀`. -/
theorem tendstoUniformlyOn_distLog {ι : Type*} {l : Filter ι} {φ : ι → ℝ → ℂ} {φ₀ : ℝ → ℂ}
    (hφ : ∀ i, Continuous (φ i)) (h0 : ∀ i, φ i 0 = 1) (hne : ∀ i t, φ i t ≠ 0)
    (hφ₀ : Continuous φ₀) (hne₀ : ∀ t, φ₀ t ≠ 0) {s : Set ℝ} (hs : IsCompact s)
    (hs' : IsPreconnected s) (h0s : 0 ∈ s) (h : TendstoUniformlyOn φ φ₀ l s) :
    TendstoUniformlyOn (fun i ↦ distLog (φ i)) (distLog φ₀) l s := by
  rcases l.eq_or_neBot with rfl | hl
  · exact Metric.tendstoUniformlyOn_iff.2 fun _ _ ↦ eventually_bot
  have h0₀ : φ₀ 0 = 1 := tendsto_nhds_unique (h.tendsto_at h0s) (by simp [h0])
  -- `‖φ₀‖` is bounded below on `s` by some `m > 0`
  obtain ⟨t₀, -, hmin⟩ := hs.exists_isMinOn ⟨0, h0s⟩ hφ₀.norm.continuousOn
  set m := ‖φ₀ t₀‖
  have hm : 0 < m := norm_pos_iff.2 (hne₀ t₀)
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  -- once `‖φ i - φ₀‖ < δ` on `s`, the ratio `φ i / φ₀` is within `δ / m ≤ 1/2` of `1` there
  set δ := min (m / 2) (ε * m / 2)
  have hδm : δ / m ≤ 1 / 2 := by
    rw [div_le_iff₀ hm]
    linarith [min_le_left (m / 2) (ε * m / 2)]
  have hδε : 3 / 2 * (δ / m) < ε := by
    have : δ / m ≤ ε / 2 := by
      rw [div_le_iff₀ hm]
      linarith [min_le_right (m / 2) (ε * m / 2)]
    linarith
  filter_upwards [h δ (by positivity)] with i hi
  have hratio (t : ℝ) (ht : t ∈ s) : ‖φ i t / φ₀ t - 1‖ ≤ δ / m := by
    rw [div_sub_one (hne₀ t), norm_div, ← dist_eq_norm']
    exact div_le_div₀ (by positivity) (hi t ht).le hm (hmin ht)
  intro t ht
  rw [dist_eq_norm']
  calc ‖distLog (φ i) t - distLog φ₀ t‖ ≤ 3 / 2 * ‖φ i t / φ₀ t - 1‖ :=
        norm_distLog_sub_distLog_le (hφ i) (h0 i) (hne i) hφ₀ h0₀ hne₀ hs' h0s
          (fun t ht ↦ (hratio t ht).trans hδm) ht
    _ ≤ 3 / 2 * (δ / m) := by gcongr; exact hratio t ht
    _ < ε := hδε

/-- **Continuity of the distinguished logarithm.** If continuous functions `φ i` without zeros and
with value `1` at `0` converge locally uniformly to a function `φ₀` without zeros, then their
distinguished logarithms converge locally uniformly to that of `φ₀`. -/
theorem tendstoLocallyUniformly_distLog {ι : Type*} {l : Filter ι} {φ : ι → ℝ → ℂ}
    {φ₀ : ℝ → ℂ} (hφ : ∀ i, Continuous (φ i)) (h0 : ∀ i, φ i 0 = 1) (hne : ∀ i t, φ i t ≠ 0)
    (hne₀ : ∀ t, φ₀ t ≠ 0) (h : TendstoLocallyUniformly φ φ₀ l) :
    TendstoLocallyUniformly (fun i ↦ distLog (φ i)) (distLog φ₀) l := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ _ ↦ ⟨univ, univ_mem, eventually_bot⟩
  have hφ₀ : Continuous φ₀ := h.continuous (Frequently.of_forall hφ)
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  -- a compact set lies in some `[-T, T]`, which is compact, preconnected and contains `0`
  obtain ⟨T, hKT⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hK.isBounded
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hKT
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty (by linarith), subset_empty_iff] at hKT
    exact hKT ▸ tendstoUniformlyOn_empty
  exact (tendstoUniformlyOn_distLog hφ h0 hne hφ₀ hne₀ isCompact_Icc isPreconnected_Icc
    ⟨by linarith, hT⟩ (h _ isCompact_Icc)).mono hKT

/-! ### Powers with a locally uniform limit -/

/-- Let the `f i` be continuous with `f i 0 = 1`. If the powers `f i ^ k i`, with `k i ≠ 0`
eventually, converge locally uniformly to a continuous function `φ` without zeros, then at every `t`
the values `f i t` eventually have logarithms `L i` with `k i * L i → distLog φ t`. -/
private theorem exists_tendsto_mul_distLog {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℂ} {φ : ℝ → ℂ}
    (hf : ∀ i, Continuous (f i)) (h0 : ∀ i, f i 0 = 1) (hφ : Continuous φ)
    (hne : ∀ t, φ t ≠ 0) {k : ι → ℕ} (h : TendstoLocallyUniformly (fun i ↦ f i ^ k i) φ l)
    (hk : ∀ᶠ i in l, k i ≠ 0) (t : ℝ) :
    ∃ L : ι → ℂ, (∀ᶠ i in l, cexp (L i) = f i t) ∧
      Tendsto (fun i ↦ k i * L i) l (𝓝 (distLog φ t)) := by
  -- `p` is the retraction of the line onto `[-|t|, |t|]`
  have hT : -|t| ≤ |t| := neg_le_self (abs_nonneg t)
  have h0T : (0 : ℝ) ∈ Icc (-|t|) |t| := by simp
  have htT : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  let p (x : ℝ) : ℝ := projIcc (-|t|) |t| hT x
  have hp : Continuous p := continuous_subtypeVal.comp continuous_projIcc
  have hpT (x : ℝ) : p x ∈ Icc (-|t|) |t| := (projIcc _ _ hT x).property
  have hpx {x : ℝ} (hx : x ∈ Icc (-|t|) |t|) : p x = x := by simp [p, projIcc_of_mem hT hx]
  have hu : TendstoUniformlyOn (fun i ↦ f i ^ k i) φ l (Icc (-|t|) |t|) :=
    tendstoLocallyUniformly_iff_forall_isCompact.1 h _ isCompact_Icc
  -- on this compact interval `φ` is bounded away from `0`, so `f i` has no zeros there eventually
  obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0T⟩ hφ.norm.continuousOn
  have hfne : ∀ᶠ i in l, ∀ x, f i (p x) ≠ 0 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu _ (norm_pos_iff.2 (hne t₀)), hk]
      with i hi hki x hx
    have := hi (p x) (hpT x)
    rw [Pi.pow_apply, hx, zero_pow hki, dist_zero_right] at this
    exact this.not_ge (hmin (hpT x))
  classical
  let g (i : ι) : ℝ → ℂ := if ∀ x, f i (p x) ≠ 0 then f i ∘ p else 1
  have hg (i : ι) : Continuous (g i) ∧ g i 0 = 1 ∧ ∀ x, g i x ≠ 0 := by
    by_cases hi : ∀ x, f i (p x) ≠ 0
    · simp only [g, ite_eq_left hi]
      exact ⟨(hf i).comp hp, by simp [hpx h0T, h0 i], hi⟩
    · simpa only [g, ite_eq_right hi] using ⟨continuous_const, by simp, by simp⟩
  have hgf : ∀ᶠ i in l, ∀ x ∈ Icc (-|t|) |t|, g i x = f i x := by
    filter_upwards [hfne] with i hi x hx
    simp [g, hi, hpx hx]
  have hlim : TendstoUniformlyOn (fun i ↦ distLog (g i ^ k i)) (distLog φ) l (Icc (-|t|) |t|) := by
    refine tendstoUniformlyOn_distLog (fun i ↦ (hg i).1.pow _) (by simp [hg])
      (fun i x ↦ pow_ne_zero _ ((hg i).2.2 x)) hφ hne isCompact_Icc isPreconnected_Icc h0T
      (hu.congr ?_)
    filter_upwards [hgf] with i hi x hx
    simp [hi x hx]
  refine ⟨fun i ↦ distLog (g i) t, ?_, (hlim.tendsto_at htT).congr fun i ↦ ?_⟩
  · filter_upwards [hgf] with i hi
    rw [cexp_distLog (hg i).1 (hg i).2.1 (hg i).2.2, hi t htT]
  · rw [distLog_pow (hg i).1 (hg i).2.1 (hg i).2.2, Pi.smul_apply, nsmul_eq_mul]

/-- **Fractional powers of a locally uniform limit of powers.** Let the `f i` be continuous with
`f i 0 = 1`, and let the powers `f i ^ k i`, with `k i ≠ 0` eventually, converge locally uniformly
to a function `φ` without zeros. If `j i / k i → c`, then the powers `f i ^ j i` converge pointwise
to `exp (c * distLog φ)`. The functions `f i` may have zeros. -/
theorem tendsto_pow_cexp_mul_distLog {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℂ} {φ : ℝ → ℂ}
    (hf : ∀ i, Continuous (f i)) (h0 : ∀ i, f i 0 = 1)
    (hne : ∀ t, φ t ≠ 0) {k j : ι → ℕ} (h : TendstoLocallyUniformly (fun i ↦ f i ^ k i) φ l)
    (hk : ∀ᶠ i in l, k i ≠ 0) {c : ℝ} (hj : Tendsto (fun i ↦ (j i / k i : ℝ)) l (𝓝 c))
    (t : ℝ) : Tendsto (fun i ↦ f i t ^ j i) l (𝓝 (cexp (c * distLog φ t))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hφ : Continuous φ := h.continuous (Frequently.of_forall fun i ↦ (hf i).pow _)
  obtain ⟨L, hLf, hL⟩ := exists_tendsto_mul_distLog hf h0 hφ hne h hk t
  refine (hj.ofReal.mul hL).cexp.congr' ?_
  filter_upwards [hLf, hk] with i hi hki
  push_cast
  rw [← hi, ← exp_natCast_mul, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hki)]

/-- **Scaled increments from a locally uniform limit of powers.** Let the `f i` be continuous with
`f i 0 = 1`, and let the powers `f i ^ k i`, with `k i → ∞`, converge locally uniformly to a
function `φ` without zeros. Then `k i * (f i - 1)` converges pointwise to `distLog φ`. The functions
`f i` may have zeros. -/
theorem tendsto_natCast_mul_sub_one_distLog {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℂ}
    {φ : ℝ → ℂ} (hf : ∀ i, Continuous (f i)) (h0 : ∀ i, f i 0 = 1) (hne : ∀ t, φ t ≠ 0)
    {k : ι → ℕ} (h : TendstoLocallyUniformly (fun i ↦ f i ^ k i) φ l) (hk : Tendsto k l atTop)
    (t : ℝ) : Tendsto (fun i ↦ k i * (f i t - 1)) l (𝓝 (distLog φ t)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hφ : Continuous φ := h.continuous (Frequently.of_forall fun i ↦ (hf i).pow _)
  have hk0 := hk.eventually_ne_atTop 0
  obtain ⟨L, hLf, hL⟩ := exists_tendsto_mul_distLog hf h0 hφ hne h hk0 t
  have hk' : Tendsto (fun i ↦ (k i : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp hk
  -- `L i = (k i)⁻¹ (k i L i)` tends to `0`, and the derivative of `exp` at `0` is `1`.
  have hL0 : Tendsto L l (𝓝 0) := by
    have := hk'.ofReal.mul hL
    simp only [ofReal_zero, zero_mul] at this
    refine this.congr' (hk0.mono fun i hi ↦ ?_)
    push_cast
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hi) _
  have hlim := (hasDerivAt_exp 0).hasDerivWithinAt.hasFDerivWithinAt.lim (s := univ)
    (c := fun i ↦ (k i : ℂ)) hL0 (.of_forall fun _ ↦ mem_univ _) hL
  simp only [zero_add, exp_zero, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply,
    mul_one] at hlim
  exact hlim.congr' (hLf.mono fun i hi ↦ by rw [hi])

/-! ### Comparison of powers -/

/-- **Comparison of powers along a path from `1`.** Let `φ` be continuous between `0` and `T`, with
`φ 0 = 1` and `‖φ T‖ ≤ 1`. If `φ ^ k` stays within `1/2` of `1` between `0` and `T`, then
`k ‖1 - φ T ^ j‖ ≤ 3/2 j ‖1 - φ T ^ k‖` for every `j`. The bound along the whole path is needed: a
`k`-th root of unity `z ≠ 1` has `z ^ k = 1`. -/
theorem _root_.ContinuousOn.mul_norm_one_sub_pow_le {T : ℝ} (hφ : ContinuousOn φ (uIcc 0 T))
    (h0 : φ 0 = 1) (hT : ‖φ T‖ ≤ 1) {k : ℕ} (hk : ∀ t ∈ uIcc 0 T, ‖1 - φ t ^ k‖ ≤ 1 / 2) (j : ℕ) :
    k * ‖1 - φ T ^ j‖ ≤ 3 / 2 * j * ‖1 - φ T ^ k‖ := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  -- `χ` is `φ` between `0` and `T`, extended by constants
  set χ : ℝ → ℂ := IccExtend inf_le_sup ((uIcc 0 T).domRestrict φ)
  have hχ : Continuous χ := (continuousOn_iff_continuous_domRestrict.1 hφ).Icc_extend'
  have hχ0 : χ 0 = 1 := (IccExtend_of_mem _ _ left_mem_uIcc).trans h0
  have hχT : χ T = φ T := IccExtend_of_mem _ _ right_mem_uIcc
  have hχk (s : ℝ) : ‖1 - χ s ^ k‖ ≤ 1 / 2 := hk _ (projIcc _ _ inf_le_sup s).property
  have hne (s : ℝ) : χ s ≠ 0 := fun h ↦ by
    have := hχk s
    rw [h, zero_pow hk0, sub_zero, norm_one] at this
    norm_num at this
  set L := distLog χ T
  have hL : cexp L = φ T := (cexp_distLog hχ hχ0 hne T).trans hχT
  -- the distinguished logarithm `k L` of `χ ^ k` is small because `χ ^ k` stays close to `1`
  have hkL : k * ‖L‖ ≤ 3 / 2 * ‖1 - φ T ^ k‖ := by
    have h := norm_distLog_sub_distLog_le (hχ.pow k) (by simp [hχ0]) (fun s ↦ pow_ne_zero k (hne s))
      (χ := 1) continuous_const rfl (fun _ ↦ one_ne_zero) isPreconnected_univ (mem_univ 0)
      (fun s _ ↦ by simpa [norm_sub_rev] using hχk s) (mem_univ T)
    rw [distLog_pow hχ hχ0 hne] at h
    simpa [L, hχT, norm_sub_rev] using h
  have hre : L.re ≤ 0 := by rwa [← hL, norm_exp, Real.exp_le_one_iff] at hT
  have hj : ‖1 - φ T ^ j‖ ≤ j * ‖L‖ := by
    have h := norm_one_sub_exp_neg_le (ζ := -(j * L)) (by
      simpa using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) hre)
    rwa [neg_neg, exp_natCast_mul, hL, norm_neg, norm_mul, Complex.norm_natCast] at h
  calc k * ‖1 - φ T ^ j‖ ≤ k * (j * ‖L‖) := by gcongr
    _ = j * (k * ‖L‖) := by ring
    _ ≤ j * (3 / 2 * ‖1 - φ T ^ k‖) := by gcongr
    _ = 3 / 2 * j * ‖1 - φ T ^ k‖ := by ring

end TauCeti
