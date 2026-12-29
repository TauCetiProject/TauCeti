/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.ReductionOfOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Bornology.BoundedOperation
import TauCeti.Analysis.Asymptotics.Sum.Divergence

/-!
# Minimal solutions of three-term recurrences and Pincherle's theorem

Let `a, b : ℕ → K` be 1-indexed coefficient sequences, and consider the three-term recurrence
`y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`) and the continued fraction
`contFrac a b = a₁/(b₁ + a₂/(b₂ + ⋯))` (`TauCeti.contFrac`). A solution `f` is *minimal* when
`f ≠ 0` and every solution `u` that is not a scalar multiple of `f` is eventually nonzero with
`f(n)/u(n) → 0`. Pincherle's theorem says that the continued fraction converges, with eventually
nonzero denominators, exactly when the recurrence has a minimal solution `f` with `f(0) ≠ 0`, and
that its value is then `-f(1)/f(0)`.

The solutions are `TauCeti.IsRecurrenceSolution`. The continuants `n ↦ Aₙ₋₁`, `n ↦ Bₙ₋₁` of
`contFrac a b` are the solutions with initial values `(1, 0)`, `(0, 1)`, and the Casoratian
identity is `TauCeti.casoratian_of_recurrence`; summing it gives, when `f` is nonzero throughout
`[N, n]`, `u(n)/f(n) - u(N)/f(N) = W ∑_{m = N}^{n - 1} (-1)^m a₁ ⋯ aₘ/(f(m) f(m + 1))` with
`W = f(0) u(1) - f(1) u(0)` (`TauCeti.IsRecurrenceSolution.div_sub_div_eq_mul_sum`), from which
every result here follows. No hypothesis `aₙ ≠ 0` is needed, except in the ratio criterion
`TauCeti.IsRecurrenceSolution.isMinimalSolution_of_tendsto_div`. The convergence statements hold
over any topological field with continuous inversion away from `0` and `T1` topology; the
reduction-of-order criterion is stated over a normed field.

## Main definitions

* `TauCeti.IsMinimalSolution a b f`: `f` is a minimal solution.

## Main results

* `TauCeti.IsRecurrenceSolution.exists_eq_smul_of_casoratian_eq_zero`,
  `TauCeti.not_exists_eq_smul_of_casoratian_ne_zero`: a solution `u` is a scalar multiple of a
  solution `f ≠ 0` exactly when their Casoratian vanishes.
* `TauCeti.IsRecurrenceSolution.frequently_ne_zero`: if `aₙ ≠ 0` for `n ≥ 1`, a solution `f ≠ 0`
  does not terminate.
* `TauCeti.IsRecurrenceSolution.mul_left_of_rescaling`, `TauCeti.isMinimalSolution_mul_left_iff`:
  solutions and minimal solutions under multiplication by a sequence.
* `TauCeti.IsMinimalSolution.eventually_ne_zero`,
  `TauCeti.IsMinimalSolution.eventually_dens_ne_zero`: if a minimal solution is eventually nonzero,
  so are all nonzero solutions and the denominators of the continued fraction.
* `TauCeti.isMinimalSolution_iff`: the reduction-of-order criterion for minimality, for `f`
  nonzero from some index `N` on.
* `TauCeti.IsRecurrenceSolution.isMinimalSolution_of_tendsto_div`: a ratio criterion for
  minimality, `f(n + 2) / (aₙ₊₁ f(n)) → 0`.
* `TauCeti.tendsto_convs_of_isMinimalSolution`: a minimal solution with `f(0) ≠ 0` gives the value
  `-f(1)/f(0)`.
* `TauCeti.pincherle`: Pincherle's theorem.
* `TauCeti.IsRecurrenceSolution.isMinimalSolution_of_tendsto_convs`: conversely, a solution with
  `f(0) ≠ 0` for which the fraction converges to `-f(1)/f(0)` is minimal.

## References

* W. Gautschi, *Computational aspects of three-term recurrence relations*, SIAM Rev. 9 (1967),
  24–82, Theorem 1.1.
* A. Cuyt, V. B. Petersen, B. Verdonk, H. Waadeland, W. B. Jones, *Handbook of Continued Fractions
  for Special Functions*, Springer (2008), Theorems 3.6.1 and 3.6.2.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti

/-! ### Solutions of the three-term recurrence -/

section Recurrence

variable {K : Type*}

/-- If the coefficients `aₙ` (`n ≥ 1`) are nonzero, a solution `f ≠ 0` has nonzero terms of
arbitrarily large index: no solution terminates. -/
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
theorem IsRecurrenceSolution.mul_left_of_rescaling [CommSemiring K] {a b a' b' s f : ℕ → K}
    (hf : IsRecurrenceSolution a b f)
    (ha : ∀ ⦃n : ℕ⦄, 1 ≤ n → a' n * s (n - 1) = s (n + 1) * a n)
    (hb : ∀ ⦃n : ℕ⦄, 1 ≤ n → b' n * s n = s (n + 1) * b n) :
    IsRecurrenceSolution a' b' (s * f) := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  simp only [Pi.mul_apply]
  rw [hf.eq hn, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ha hn, hb hn]

section DivisionRing

variable [DivisionRing K] {a b f : ℕ → K}

/-- A solution `f ≠ 0` has a solution with nonzero Casoratian against it: one of the continuant
solutions. -/
theorem IsRecurrenceSolution.exists_casoratian_ne_zero (hf : IsRecurrenceSolution a b f)
    (hf0 : f ≠ 0) : ∃ u, IsRecurrenceSolution a b u ∧ f 0 * u 1 - f 1 * u 0 ≠ 0 := by
  by_cases h0 : f 0 = 0
  · refine ⟨_, contFrac_contsAux_a_recurrence a b, ?_⟩
    have h1 : f 1 ≠ 0 := fun h1 => hf0 (hf.eq_zero_of_zero_of_one h0 h1)
    simpa using h1
  · exact ⟨_, contFrac_contsAux_b_recurrence a b, by simpa using h0⟩

end DivisionRing

variable [Field K] {a b f u : ℕ → K}

/-- A sequence `u` with nonzero Casoratian `f(0) u(1) - f(1) u(0)` against `f` is not a scalar
multiple of `f`. -/
theorem not_exists_eq_smul_of_casoratian_ne_zero (h : f 0 * u 1 - f 1 * u 0 ≠ 0) :
    ¬∃ c : K, u = c • f := by
  rintro ⟨c, rfl⟩
  exact h (by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Two solutions with vanishing Casoratian `f(0) u(1) - f(1) u(0)` are proportional, if `f ≠ 0`.
-/
theorem IsRecurrenceSolution.exists_eq_smul_of_casoratian_eq_zero
    (hf : IsRecurrenceSolution a b f) (hf0 : f ≠ 0) (hu : IsRecurrenceSolution a b u)
    (h : f 0 * u 1 - f 1 * u 0 = 0) : ∃ c : K, u = c • f := by
  have hfe := eq_contsAux_of_recurrence hf
  have hue := eq_contsAux_of_recurrence hu
  by_cases h0 : f 0 = 0
  · have h1 : f 1 ≠ 0 := fun h1 => hf0 (hf.eq_zero_of_zero_of_one h0 h1)
    have hu0 : u 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    refine ⟨u 1 / f 1, funext fun n => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hue n, hfe n, hu0, h0]
    field_simp
    ring
  · refine ⟨u 0 / f 0, funext fun n => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hue n, hfe n]
    field_simp
    linear_combination ((contFrac a b).contsAux n).b * h

end Recurrence

/-! ### Minimal solutions -/

section Minimal

variable {K : Type*} [Field K] [TopologicalSpace K] {a b f : ℕ → K}

/-- A *minimal* solution `f` of the recurrence: `f ≠ 0`, and every solution `u` that is not a
scalar multiple of `f` is eventually nonzero with `f(n)/u(n) → 0`. -/
def IsMinimalSolution (a b f : ℕ → K) : Prop :=
  IsRecurrenceSolution a b f ∧ f ≠ 0 ∧
    ∀ u, IsRecurrenceSolution a b u → (¬ ∃ c : K, u = c • f) →
      (∀ᶠ n in atTop, u n ≠ 0) ∧ Tendsto (fun n => f n / u n) atTop (𝓝 0)

/-- Unfolding `IsMinimalSolution`. -/
theorem isMinimalSolution_def :
    IsMinimalSolution a b f ↔ IsRecurrenceSolution a b f ∧ f ≠ 0 ∧
      ∀ u, IsRecurrenceSolution a b u → (¬ ∃ c : K, u = c • f) →
        (∀ᶠ n in atTop, u n ≠ 0) ∧ Tendsto (fun n => f n / u n) atTop (𝓝 0) :=
  Iff.rfl

/-- Constructing a minimal solution from its three defining properties. -/
theorem IsMinimalSolution.intro (hf : IsRecurrenceSolution a b f) (hf0 : f ≠ 0)
    (h : ∀ u, IsRecurrenceSolution a b u → (¬ ∃ c : K, u = c • f) →
      (∀ᶠ n in atTop, u n ≠ 0) ∧ Tendsto (fun n => f n / u n) atTop (𝓝 0)) :
    IsMinimalSolution a b f :=
  ⟨hf, hf0, h⟩

/-- A minimal solution solves the recurrence. -/
theorem IsMinimalSolution.isRecurrenceSolution (hf : IsMinimalSolution a b f) :
    IsRecurrenceSolution a b f :=
  hf.1

/-- A minimal solution is nonzero. -/
theorem IsMinimalSolution.ne_zero (hf : IsMinimalSolution a b f) : f ≠ 0 :=
  hf.2.1

/-- A solution that is not a multiple of a minimal solution is eventually nonzero. -/
theorem IsMinimalSolution.eventually_ne {u : ℕ → K} (hf : IsMinimalSolution a b f)
    (hu : IsRecurrenceSolution a b u) (hnot : ¬ ∃ c : K, u = c • f) :
    ∀ᶠ n in atTop, u n ≠ 0 :=
  (hf.2.2 u hu hnot).1

/-- A minimal solution is `o(u)` for every solution `u` that is not a multiple of it. -/
theorem IsMinimalSolution.tendsto_div {u : ℕ → K} (hf : IsMinimalSolution a b f)
    (hu : IsRecurrenceSolution a b u) (hnot : ¬ ∃ c : K, u = c • f) :
    Tendsto (fun n => f n / u n) atTop (𝓝 0) :=
  (hf.2.2 u hu hnot).2

/-- If a minimal solution is eventually nonzero, so is every solution `u ≠ 0`. -/
theorem IsMinimalSolution.eventually_ne_zero {u : ℕ → K} (hf : IsMinimalSolution a b f)
    (hfne : ∀ᶠ n in atTop, f n ≠ 0) (hu : IsRecurrenceSolution a b u) (hu0 : u ≠ 0) :
    ∀ᶠ n in atTop, u n ≠ 0 := by
  by_cases h : ∃ c : K, u = c • f
  · obtain ⟨c, rfl⟩ := h
    have hc : c ≠ 0 := fun hc => hu0 (by rw [hc, zero_smul])
    exact hfne.mono fun n hn => smul_ne_zero hc hn
  · exact hf.eventually_ne hu h

/-- If the recurrence has a minimal solution that is eventually nonzero, all but finitely many
denominators of `contFrac a b` are nonzero. -/
theorem IsMinimalSolution.eventually_dens_ne_zero (hf : IsMinimalSolution a b f)
    (hfne : ∀ᶠ n in atTop, f n ≠ 0) : ∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0 := by
  simp only [contFrac_dens_eq]
  exact (tendsto_add_atTop_nat 1).eventually (hf.eventually_ne_zero hfne
    (contFrac_contsAux_b_recurrence a b) fun h => by simpa using congrFun h 1)

/-- The zero sequence solves every recurrence and is not minimal. -/
@[simp]
theorem not_isMinimalSolution_zero (a b : ℕ → K) : ¬ IsMinimalSolution a b 0 :=
  fun h => h.ne_zero rfl

/-- **Rescaling a minimal solution.** If `s` vanishes nowhere, `a'ₙ s(n - 1) = s(n + 1) aₙ` and
`b'ₙ s(n) = s(n + 1) bₙ` for `n ≥ 1`, then `s * f` is a minimal solution for `a', b'` if and only if
`f` is a minimal solution for `a, b`. -/
theorem isMinimalSolution_mul_left_iff {a' b' s : ℕ → K} (hs : ∀ n, s n ≠ 0)
    (ha : ∀ ⦃n : ℕ⦄, 1 ≤ n → a' n * s (n - 1) = s (n + 1) * a n)
    (hb : ∀ ⦃n : ℕ⦄, 1 ≤ n → b' n * s n = s (n + 1) * b n) :
    IsMinimalSolution a' b' (s * f) ↔ IsMinimalSolution a b f := by
  -- One direction, for arbitrary data; the other one is the same statement for `s⁻¹`.
  have key {a b a' b' s f : ℕ → K} (hs : ∀ n, s n ≠ 0)
      (ha : ∀ ⦃n : ℕ⦄, 1 ≤ n → a' n * s (n - 1) = s (n + 1) * a n)
      (hb : ∀ ⦃n : ℕ⦄, 1 ≤ n → b' n * s n = s (n + 1) * b n)
      (ha' : ∀ ⦃n : ℕ⦄, 1 ≤ n → a n * s⁻¹ (n - 1) = s⁻¹ (n + 1) * a' n)
      (hb' : ∀ ⦃n : ℕ⦄, 1 ≤ n → b n * s⁻¹ n = s⁻¹ (n + 1) * b' n)
      (hf : IsMinimalSolution a b f) : IsMinimalSolution a' b' (s * f) := by
    have hss : s * s⁻¹ = 1 := funext fun n => mul_inv_cancel₀ (hs n)
    refine .intro (hf.isRecurrenceSolution.mul_left_of_rescaling ha hb) (fun h => hf.ne_zero ?_)
      fun u hu hnot => ?_
    · rw [← one_mul f, ← hss, mul_comm s, mul_assoc, h, mul_zero]
    have hu' := hu.mul_left_of_rescaling ha' hb'
    have hnot' : ¬ ∃ c : K, s⁻¹ * u = c • f := fun ⟨c, hc⟩ =>
      hnot ⟨c, by rw [← mul_smul_comm, ← hc, ← mul_assoc, hss, one_mul]⟩
    refine ⟨(hf.eventually_ne hu' hnot').mono fun n hn => right_ne_zero_of_mul hn,
      (hf.tendsto_div hu' hnot').congr fun n => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, div_mul_eq_div_div, div_inv_eq_mul,
      mul_comm (f n)]
  have hs' (n : ℕ) : s⁻¹ n ≠ 0 := inv_ne_zero (hs n)
  have ha' (n : ℕ) (hn : 1 ≤ n) : a n * s⁻¹ (n - 1) = s⁻¹ (n + 1) * a' n := by
    rw [Pi.inv_apply, Pi.inv_apply, ← div_eq_mul_inv, ← div_eq_inv_mul,
      div_eq_div_iff (hs _) (hs _), ha hn, mul_comm]
  have hb' (n : ℕ) (hn : 1 ≤ n) : b n * s⁻¹ n = s⁻¹ (n + 1) * b' n := by
    rw [Pi.inv_apply, Pi.inv_apply, ← div_eq_mul_inv, ← div_eq_inv_mul,
      div_eq_div_iff (hs _) (hs _), hb hn, mul_comm]
  refine ⟨fun h => ?_, key hs ha hb ha' hb'⟩
  have h' := key hs' ha' hb' (by simpa only [inv_inv] using ha) (by simpa only [inv_inv] using hb) h
  rwa [← mul_assoc, show s⁻¹ * s = 1 from funext fun n => inv_mul_cancel₀ (hs n), one_mul] at h'

end Minimal

section NormedField

variable {K : Type*} [NormedField K] {a b f : ℕ → K}

/-- **The reduction-of-order criterion.** A solution `f` with `f(n) ≠ 0` for `n ≥ N` is minimal if
and only if the partial sums of `∑_{m ≥ N} (-1)^m a₁ ⋯ aₘ/(f(m) f(m + 1))` tend to infinity in
norm. -/
theorem isMinimalSolution_iff (hf : IsRecurrenceSolution a b f) {N : ℕ}
    (hfN : ∀ n, N ≤ n → f n ≠ 0) :
    IsMinimalSolution a b f ↔
      Tendsto (fun n => ‖∑ m ∈ Ico N n, (-1) ^ m * (∏ j ∈ Icc 1 m, a j) / (f m * f (m + 1))‖)
        atTop atTop := by
  have hf0 : f ≠ 0 := fun h => hfN N le_rfl (by rw [h]; rfl)
  constructor
  · intro hmin
    obtain ⟨u, hu, hW⟩ := hf.exists_casoratian_ne_zero hf0
    have hnot := not_exists_eq_smul_of_casoratian_ne_zero hW
    -- `u(n)/f(n) → ∞`, the reciprocal of `f(n)/u(n) → 0` in `𝓝[≠] 0`.
    have hinf : Tendsto (fun n => u n / f n) atTop (Bornology.cobounded K) :=
      (tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hmin.tendsto_div hu hnot, by
          filter_upwards [hmin.eventually_ne hu hnot, eventually_ge_atTop N] with n hn hnN
          exact div_ne_zero (hfN n hnN) hn⟩)).congr fun n => by simp [inv_div]
    -- the partial sums are `W⁻¹ (u(n)/f(n) - u(N)/f(N))` for `n ≥ N`
    rw [tendsto_norm_atTop_iff_cobounded]
    refine ((tendsto_mul_left_cobounded (inv_ne_zero hW)).comp
      ((tendsto_sub_const_cobounded (u N / f N)).comp hinf)).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Function.comp_apply, Function.comp_apply,
      hf.div_sub_div_eq_mul_sum hu hn fun k hk _ => hfN k hk, inv_mul_cancel_left₀ hW]
  · intro hdiv
    refine .intro hf hf0 fun u hu hnot => ?_
    have hW : f 0 * u 1 - f 1 * u 0 ≠ 0 := fun h =>
      hnot (hf.exists_eq_smul_of_casoratian_eq_zero hf0 hu h)
    exact eventually_ne_zero_and_tendsto_div_of_tendsto_norm_div_atTop
      (hf.tendsto_norm_div_atTop hu hW (eventually_atTop.2 ⟨N, hfN⟩) hdiv)

/-- **A ratio criterion for minimality.** If the partial numerators `aₙ` (`n ≥ 1`) are nonzero, a
solution `f` that is eventually nonzero with `f(n + 2) / (aₙ₊₁ f(n)) → 0` is minimal. -/
theorem IsRecurrenceSolution.isMinimalSolution_of_tendsto_div (hf : IsRecurrenceSolution a b f)
    (ha : ∀ ⦃n : ℕ⦄, 1 ≤ n → a n ≠ 0) (hne : ∀ᶠ n in atTop, f n ≠ 0)
    (hlim : Tendsto (fun n => f (n + 2) / (a (n + 1) * f n)) atTop (𝓝 0)) :
    IsMinimalSolution a b f := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hne
  refine (isMinimalSolution_iff hf hN).2 (tendsto_norm_sum_Ico_atTop_of_mul_norm_le le_rfl ?_
    ((eventually_ge_atTop N).mono fun m hm => ?_).frequently N)
  · filter_upwards [hlim.norm.eventually (ge_mem_nhds (by norm_num : ‖(0 : K)‖ < 2⁻¹)),
      eventually_ge_atTop N] with m hm hmN
    have h0 := hN m hmN
    have h1 := hN (m + 1) (by omega)
    have h2 := hN (m + 2) (by omega)
    have ha1 : a (m + 1) ≠ 0 := ha (Nat.le_add_left 1 m)
    rw [norm_div, norm_mul, div_le_iff₀ (by positivity)] at hm
    have hratio : 2 / ‖f m‖ ≤ ‖a (m + 1)‖ / ‖f (m + 2)‖ := by
      rw [div_le_div_iff₀ (norm_pos_iff.2 h0) (norm_pos_iff.2 h2)]
      linarith
    -- Each reduction-of-order summand grows in norm by at least a factor of two.
    have hstep : 2 * ‖(-1) ^ m * (∏ j ∈ Icc 1 m, a j) / (f m * f (m + 1))‖ ≤
        ‖(-1) ^ (m + 1) * (∏ j ∈ Icc 1 (m + 1), a j) /
          (f (m + 1) * f (m + 2))‖ := by
      calc
        _ = (‖∏ j ∈ Icc 1 m, a j‖ / ‖f (m + 1)‖) * (2 / ‖f m‖) := by
          simp [norm_div, norm_mul, norm_pow]
          ring
        _ ≤ (‖∏ j ∈ Icc 1 m, a j‖ / ‖f (m + 1)‖) *
            (‖a (m + 1)‖ / ‖f (m + 2)‖) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = _ := by
          simp [prod_Icc_succ_top (Nat.le_add_left 1 m), norm_div, norm_mul, norm_pow]
          ring
    exact hstep
  · refine norm_pos_iff.2 (div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (prod_ne_zero_iff.2 fun j hj => ha (mem_Icc.1 hj).1)) (mul_ne_zero (hN m hm) (hN _ ?_)))
    omega

end NormedField

section TopologicalField

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {a b f : ℕ → K}

/-- Every nonzero scalar multiple of a minimal solution is minimal. -/
theorem IsMinimalSolution.smul (hf : IsMinimalSolution a b f) {c : K} (hc : c ≠ 0) :
    IsMinimalSolution a b (c • f) := by
  refine .intro (hf.isRecurrenceSolution.smul c) (smul_ne_zero hc hf.ne_zero) fun u hu hnot => ?_
  have hnot' : ¬ ∃ d : K, u = d • f := by
    rintro ⟨d, rfl⟩
    exact hnot ⟨d / c, by rw [smul_smul, div_mul_cancel₀ _ hc]⟩
  refine ⟨hf.eventually_ne hu hnot', ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_zero] using
    (hf.tendsto_div hu hnot').const_mul c

/-- Two minimal solutions are proportional. -/
theorem IsMinimalSolution.exists_eq_smul [T1Space K] {g : ℕ → K}
    (hf : IsMinimalSolution a b f) (hg : IsMinimalSolution a b g) : ∃ c : K, g = c • f := by
  by_contra hnot
  have hnot' : ¬ ∃ c : K, f = c • g := by
    rintro ⟨c, hcf⟩
    have hc : c ≠ 0 := by
      rintro rfl
      exact hf.ne_zero (by simpa using hcf)
    exact hnot ⟨c⁻¹, by rw [hcf, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  have hlim := (hf.tendsto_div hg.isRecurrenceSolution hnot).mul
    (hg.tendsto_div hf.isRecurrenceSolution hnot')
  have hlim' : Tendsto (fun _ : ℕ => (1 : K)) atTop (𝓝 0) := by
    simp only [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hf.eventually_ne hg.isRecurrenceSolution hnot,
      hg.eventually_ne hf.isRecurrenceSolution hnot'] with n hgn hfn
    exact (div_mul_div_cancel₀ hgn).trans (div_self hfn)
  exact zero_ne_one (tendsto_nhds_unique hlim' tendsto_const_nhds)

/-- **The value of the continued fraction given by a minimal solution.** If `f` is a minimal
solution with `f(0) ≠ 0`, the denominators of `contFrac a b` are eventually nonzero and its
convergents tend to `-f(1)/f(0)`. -/
theorem tendsto_convs_of_isMinimalSolution (hf : IsMinimalSolution a b f) (hf0 : f 0 ≠ 0) :
    (∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0) ∧
      Tendsto (contFrac a b).convs atTop (𝓝 (-(f 1 / f 0))) := by
  -- The denominator continuants `B` are not a multiple of `f`: their Casoratian is `f(0)`.
  set B : ℕ → K := fun n => ((contFrac a b).contsAux n).b with hBdef
  have hB := contFrac_contsAux_b_recurrence a b
  have hnot : ¬ ∃ c : K, B = c • f :=
    not_exists_eq_smul_of_casoratian_ne_zero (by simpa [hBdef] using hf0)
  have hdens (n : ℕ) : (contFrac a b).dens n = B (n + 1) := contFrac_dens_eq a b n
  have hB' : ∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0 :=
    ((tendsto_add_atTop_nat 1).eventually (hf.eventually_ne hB hnot)).mono fun n hn => by
      rwa [hdens]
  refine ⟨hB', ?_⟩
  rw [← neg_div]
  refine tendsto_convs_contFrac_of_tendsto_div_dens hf.isRecurrenceSolution hf0 hB' ?_
  simpa only [hdens, Function.comp_def] using
    (hf.tendsto_div hB hnot).comp (tendsto_add_atTop_nat 1)

variable [ContinuousInv₀ K] [T1Space K]

/-- **Pincherle's theorem** (Gautschi 1967, Theorem 1.1): `contFrac a b` converges, with eventually
nonzero denominators, if and only if the recurrence has a minimal solution `f` with `f(0) ≠ 0`.
The value is then `-f(1)/f(0)` (`TauCeti.tendsto_convs_of_isMinimalSolution`). -/
theorem pincherle :
    (∃ v, (∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0) ∧
        Tendsto (contFrac a b).convs atTop (𝓝 v)) ↔
      ∃ f, IsMinimalSolution a b f ∧ f 0 ≠ 0 := by
  refine ⟨fun ⟨v, hd, hc⟩ => ?_,
    fun ⟨f, hf, hf0⟩ => ⟨_, tendsto_convs_of_isMinimalSolution hf hf0⟩⟩
  set A : ℕ → K := fun n => ((contFrac a b).contsAux n).a with hAdef
  set B : ℕ → K := fun n => ((contFrac a b).contsAux n).b with hBdef
  have hA0 : A 0 = 1 := by simp [hAdef]
  have hB0 : B 0 = 0 := by simp [hBdef]
  -- `B` is eventually nonzero and `A / B → v`.
  have hBne : ∀ᶠ n in atTop, B n ≠ 0 := by
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [hd] with n hn
    rwa [contFrac_dens_eq] at hn
  have hAB : Tendsto (fun n => A n / B n) atTop (𝓝 v) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hc.congr fun n => ?_
    rw [contFrac_convs_eq]
  -- The minimal solution `f = A - v • B`, with `f / B → 0`.
  set f : ℕ → K := A - v • B with hfdef
  have hf : IsRecurrenceSolution a b f :=
    (contFrac_contsAux_a_recurrence a b).sub ((contFrac_contsAux_b_recurrence a b).smul v)
  have hf0 : f 0 = 1 := by simp [hfdef, hA0, hB0]
  have hfB : Tendsto (fun n => f n / B n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => A n / B n - v) atTop (𝓝 0) := by
      simpa using hAB.sub_const v
    refine hlim.congr' ?_
    filter_upwards [hBne] with n hn
    simp only [hfdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨f, .intro hf (fun h => one_ne_zero (hf0 ▸ congr_fun h 0)) fun u hu hnot => ?_,
    hf0 ▸ one_ne_zero⟩
  -- Every solution is `u = u(0) f + d B` with `d = u(0) v + u(1) ≠ 0`.
  have hue (n : ℕ) : u n = u 0 * f n + (u 0 * v + u 1) * B n := by
    rw [eq_contsAux_of_recurrence hu n]
    simp only [hfdef, hAdef, hBdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd0 : u 0 * v + u 1 ≠ 0 := fun h0 => hnot ⟨u 0, funext fun n => by
    rw [hue n, h0, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul]⟩
  have huB : Tendsto (fun n => u n / B n) atTop (𝓝 (u 0 * v + u 1)) := by
    have hlim : Tendsto (fun n => u 0 * (f n / B n) + (u 0 * v + u 1))
        atTop (𝓝 (u 0 * v + u 1)) := by
      simpa using (hfB.const_mul (u 0)).add_const (u 0 * v + u 1)
    refine hlim.congr' ?_
    filter_upwards [hBne] with n hn
    rw [hue n]
    field_simp
  refine ⟨(huB.eventually_ne hd0).mono fun n hn h => hn (by rw [h, zero_div]), ?_⟩
  have hlim := hfB.div huB hd0
  simp only [zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [hBne] with n hn
  exact div_div_div_cancel_right₀ hn _ _

/-- **A solution that gives the value of the continued fraction is minimal**: the converse of
`TauCeti.tendsto_convs_of_isMinimalSolution`. If `f(0) ≠ 0` and `contFrac a b` converges, with
eventually nonzero denominators, to `-f(1)/f(0)`, then the solution `f` is minimal. -/
theorem IsRecurrenceSolution.isMinimalSolution_of_tendsto_convs (hf : IsRecurrenceSolution a b f)
    (hf0 : f 0 ≠ 0) (hdens : ∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0)
    (hconvs : Tendsto (contFrac a b).convs atTop (𝓝 (-f 1 / f 0))) : IsMinimalSolution a b f := by
  obtain ⟨g, hg, hg0⟩ := pincherle.1 ⟨_, hdens, hconvs⟩
  have h := tendsto_nhds_unique hconvs (tendsto_convs_of_isMinimalSolution hg hg0).2
  rw [neg_div, neg_inj, div_eq_div_iff hf0 hg0] at h
  obtain ⟨c, rfl⟩ := hg.isRecurrenceSolution.exists_eq_smul_of_casoratian_eq_zero hg.ne_zero hf
    (by linear_combination h)
  exact hg.smul fun hc => hf0 (by simp [hc])

end TopologicalField

end TauCeti
