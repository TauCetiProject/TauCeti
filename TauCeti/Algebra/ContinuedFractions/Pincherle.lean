/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.ReductionOfOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Bornology.BoundedOperation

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
`W = f(0) u(1) - f(1) u(0)` (`TauCeti.IsRecurrenceSolution.div_sub_div`), from which every result
here follows. No hypothesis `aₙ ≠ 0` is needed.

## Main definitions

* `TauCeti.IsMinimalSolution a b f`: `f` is a minimal solution.

## Main results

* `TauCeti.IsRecurrenceSolution.exists_eq_smul_of_casoratian_eq_zero`: solutions with vanishing
  Casoratian are proportional.
* `TauCeti.contFrac_convs_eq_of_eq_zero`: if `a_N = 0` and every denominator from index `N - 1`
  on is nonzero, the convergents are constant from index `N - 1` on.
* `TauCeti.isMinimalSolution_iff`: the reduction-of-order criterion for minimality.
* `TauCeti.tendsto_convs_of_isMinimalSolution`: a minimal solution with `f(0) ≠ 0` gives the value
  `-f(1)/f(0)`.
* `TauCeti.pincherle`: Pincherle's theorem.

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

section CommSemiring

variable [CommSemiring K] {a b f u : ℕ → K}

/-- Linear combinations of solutions are solutions. -/
theorem IsRecurrenceSolution.const_mul_add_const_mul (hf : IsRecurrenceSolution a b f)
    (hu : IsRecurrenceSolution a b u) (c d : K) :
    IsRecurrenceSolution a b fun n => c * f n + d * u n := fun n hn => by
  change c * f (n + 1) + d * u (n + 1) =
    b n * (c * f n + d * u n) + a n * (c * f (n - 1) + d * u (n - 1))
  rw [hf n hn, hu n hn]
  ring

end CommSemiring

section DivisionRing

variable [DivisionRing K] {a b f : ℕ → K}

/-- A solution `f ≠ 0` has a solution with nonzero Casoratian against it: one of the continuant
solutions. -/
theorem IsRecurrenceSolution.exists_casoratian_ne_zero (hf : IsRecurrenceSolution a b f)
    (hf0 : f ≠ 0) : ∃ u, IsRecurrenceSolution a b u ∧ f 0 * u 1 - f 1 * u 0 ≠ 0 := by
  by_cases h0 : f 0 = 0
  · refine ⟨_, contFrac_contsAux_a_recurrence a b, ?_⟩
    have h1 : f 1 ≠ 0 := fun h1 => hf0 (funext fun n => by
      rw [eq_contsAux_of_recurrence (fun k hk => hf k hk) n, h0, h1]; simp)
    simpa [GenContFract.zeroth_contAux_eq_one_zero, GenContFract.first_contAux_eq_h_one] using h1
  · exact ⟨_, contFrac_contsAux_b_recurrence a b,
      by simpa [GenContFract.zeroth_contAux_eq_one_zero, GenContFract.first_contAux_eq_h_one]
        using h0⟩

end DivisionRing

variable [Field K] {a b f u : ℕ → K}

/-- Two solutions with vanishing Casoratian `f(0) u(1) - f(1) u(0)` are proportional, if `f ≠ 0`.
-/
theorem IsRecurrenceSolution.exists_eq_smul_of_casoratian_eq_zero
    (hf : IsRecurrenceSolution a b f) (hf0 : f ≠ 0) (hu : IsRecurrenceSolution a b u)
    (h : f 0 * u 1 - f 1 * u 0 = 0) : ∃ c : K, u = c • f := by
  have hfe := eq_contsAux_of_recurrence (fun k hk => hf k hk)
  have hue := eq_contsAux_of_recurrence (fun k hk => hu k hk)
  by_cases h0 : f 0 = 0
  · have h1 : f 1 ≠ 0 := fun h1 => hf0 (funext fun n => by rw [hfe n, h0, h1]; simp)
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

/-- **Termination.** If `a_N = 0` for some `N ≥ 1` and the denominators `Bₙ` do not vanish for
`n ≥ N - 1`, the convergents of `contFrac a b` are constant from index `N - 1`. -/
theorem contFrac_convs_eq_of_eq_zero {N : ℕ} (hN : 1 ≤ N) (haN : a N = 0)
    (hB : ∀ n, N - 1 ≤ n → (contFrac a b).dens n ≠ 0) {n : ℕ} (hn : N - 1 ≤ n) :
    (contFrac a b).convs n = (contFrac a b).convs (N - 1) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih, GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
      div_eq_div_iff (hB _ (by omega)) (hB n hn)]
    have hdet := contFrac_contsAux_det a b (n + 1)
    rw [prod_eq_zero (i := N) (mem_Icc.2 ⟨hN, by omega⟩) haN, mul_zero] at hdet
    simp only [GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
      GenContFract.nth_cont_eq_succ_nth_contAux]
    linear_combination -hdet

end Recurrence

/-! ### Minimal solutions -/

section Minimal

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- A *minimal* solution `f` of the recurrence: `f ≠ 0`, and every solution `u` that is not a
scalar multiple of `f` is eventually nonzero with `f(n)/u(n) → 0`. -/
def IsMinimalSolution (a b f : ℕ → K) : Prop :=
  IsRecurrenceSolution a b f ∧ f ≠ 0 ∧
    ∀ u, IsRecurrenceSolution a b u → (¬ ∃ c : K, u = c • f) →
      (∀ᶠ n in atTop, u n ≠ 0) ∧ Tendsto (fun n => f n / u n) atTop (𝓝 0)

/-- The zero sequence solves every recurrence and is not minimal. -/
@[simp]
theorem not_isMinimalSolution_zero (a b : ℕ → K) : ¬ IsMinimalSolution a b 0 :=
  fun h => h.2.1 rfl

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
  constructor
  · rintro ⟨-, hf0, hmin⟩
    obtain ⟨u, hu, hW⟩ := hf.exists_casoratian_ne_zero hf0
    obtain ⟨hu0, hlim⟩ := hmin u hu fun ⟨c, hc⟩ => hW (by simp [hc]; ring)
    -- `‖u(n)/f(n)‖ → ∞`, the reciprocal of `f(n)/u(n) → 0` in `𝓝[≠] 0`.
    have hinf : Tendsto (fun n => u n / f n) atTop (Bornology.cobounded K) :=
      tendsto_norm_atTop_iff_cobounded.1 <| (tendsto_norm_inv_nhdsNE_zero_atTop.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, by
          filter_upwards [hu0, eventually_ge_atTop N] with n hn hnN
          exact div_ne_zero (hfN n hnN) hn⟩)).congr fun n => by simp [inv_div]
    -- the partial sums are `W⁻¹ (u(n)/f(n) - u(N)/f(N))` for `n ≥ N`
    rw [tendsto_norm_atTop_iff_cobounded]
    refine ((tendsto_mul_left_cobounded (inv_ne_zero hW)).comp
      ((tendsto_sub_const_cobounded (u N / f N)).comp hinf)).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Function.comp_apply, Function.comp_apply,
      hf.div_sub_div hu hn fun k hk _ => hfN k hk, inv_mul_cancel_left₀ hW]
  · intro hdiv
    refine ⟨hf, fun h => hfN N le_rfl (by rw [h]; rfl), fun u hu hnot => ?_⟩
    have hW : f 0 * u 1 - f 1 * u 0 ≠ 0 := fun h =>
      hnot (hf.exists_eq_smul_of_casoratian_eq_zero (fun h' => hfN N le_rfl (by rw [h']; rfl))
        hu h)
    have hinf := hf.tendsto_norm_div_atTop hu hW hfN hdiv
    refine ⟨(eventually_ne_of_tendsto_norm_atTop hinf 0).mono fun n hn h0 => hn (by
      rw [h0, zero_div]), ?_⟩
    exact (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 hinf)).congr
      fun n => by simp [inv_div]

/-- **The value of the continued fraction given by a minimal solution.** If `f` is a minimal
solution with `f(0) ≠ 0`, the denominators of `contFrac a b` are eventually nonzero and its
convergents tend to `-f(1)/f(0)`. -/
theorem tendsto_convs_of_isMinimalSolution (hf : IsMinimalSolution a b f) (hf0 : f 0 ≠ 0) :
    (∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0) ∧
      Tendsto (contFrac a b).convs atTop (𝓝 (-(f 1 / f 0))) := by
  -- The denominator continuants `B` are not a multiple of `f`: their Casoratian is `f(0)`.
  set B : ℕ → K := fun n => ((contFrac a b).contsAux n).b with hBdef
  have hB0 : B 0 = 0 := by simp [hBdef, GenContFract.zeroth_contAux_eq_one_zero]
  have hB1 : B 1 = 1 := by simp [hBdef, GenContFract.first_contAux_eq_h_one]
  obtain ⟨hB, hlim⟩ := hf.2.2 B (contFrac_contsAux_b_recurrence a b)
    fun ⟨c, hc⟩ => hf0 (by
      have h0 := congr_fun hc 0
      have h1 := congr_fun hc 1
      simp only [Pi.smul_apply, smul_eq_mul, hB0, hB1] at h0 h1
      rcases mul_eq_zero.mp h0.symm with hc0 | hf0'
      · rw [hc0, zero_mul] at h1; exact absurd h1 one_ne_zero
      · exact hf0')
  have hdens (n : ℕ) : (contFrac a b).dens n = B (n + 1) := by
    rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
  have hB' : ∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0 :=
    ((tendsto_add_atTop_nat 1).eventually hB).mono fun n hn => by rwa [hdens]
  refine ⟨hB', ?_⟩
  rw [← neg_div]
  refine tendsto_convs_contFrac_of_tendsto_div_dens (fun _ hn => hf.1 _ hn) hf0 hB' ?_
  simpa only [hdens, Function.comp_def] using hlim.comp (tendsto_add_atTop_nat 1)

/-- **Pincherle's theorem** (Gautschi 1967, Theorem 1.1): `contFrac a b` converges, with eventually
nonzero denominators, if and only if the recurrence has a minimal solution `f` with `f(0) ≠ 0`.
The value is then `-f(1)/f(0)` (`TauCeti.tendsto_convs_of_isMinimalSolution`), and the minimal
solution is `Aₙ₋₁ - v Bₙ₋₁` for the value `v`. -/
theorem pincherle :
    (∃ v, (∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0) ∧
        Tendsto (contFrac a b).convs atTop (𝓝 v)) ↔
      ∃ f, IsMinimalSolution a b f ∧ f 0 ≠ 0 := by
  refine ⟨fun ⟨v, hd, hc⟩ => ?_,
    fun ⟨f, hf, hf0⟩ => ⟨_, tendsto_convs_of_isMinimalSolution hf hf0⟩⟩
  set A : ℕ → K := fun n => ((contFrac a b).contsAux n).a with hAdef
  set B : ℕ → K := fun n => ((contFrac a b).contsAux n).b with hBdef
  have hA0 : A 0 = 1 := by simp [hAdef, GenContFract.zeroth_contAux_eq_one_zero]
  have hB0 : B 0 = 0 := by simp [hBdef, GenContFract.zeroth_contAux_eq_one_zero]
  -- `B` is eventually nonzero and `A / B → v`.
  have hBne : ∀ᶠ n in atTop, B n ≠ 0 := by
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [hd] with n hn
    rwa [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux] at hn
  have hAB : Tendsto (fun n => A n / B n) atTop (𝓝 v) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hc.congr fun n => ?_
    rw [GenContFract.conv_eq_num_div_den, GenContFract.num_eq_conts_a,
      GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
  -- The minimal solution `f = A - v B`, with `f / B → 0`.
  set f : ℕ → K := fun n => 1 * A n + -v * B n with hfdef
  have hf : IsRecurrenceSolution a b f :=
    (contFrac_contsAux_a_recurrence a b).const_mul_add_const_mul
      (contFrac_contsAux_b_recurrence a b) 1 (-v)
  have hf0 : f 0 = 1 := by simp [hfdef, hA0, hB0]
  have hfB : Tendsto (fun n => f n / B n) atTop (𝓝 0) := by
    refine (sub_self v ▸ hAB.sub_const v).congr' ?_
    filter_upwards [hBne] with n hn
    simp only [hfdef]
    field_simp
    ring
  refine ⟨f, ⟨hf, fun h => one_ne_zero (hf0 ▸ congr_fun h 0), fun u hu hnot => ?_⟩,
    hf0 ▸ one_ne_zero⟩
  -- Every solution is `u = u(0) f + d B` with `d = u(0) v + u(1) ≠ 0`.
  have hue (n : ℕ) : u n = u 0 * f n + (u 0 * v + u 1) * B n := by
    rw [eq_contsAux_of_recurrence (fun k hk => hu k hk) n]
    simp only [hfdef, hAdef, hBdef]
    ring
  have hd0 : u 0 * v + u 1 ≠ 0 := fun h0 => hnot ⟨u 0, funext fun n => by
    rw [hue n, h0, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul]⟩
  have huB : Tendsto (fun n => u n / B n) atTop (𝓝 (u 0 * v + u 1)) := by
    refine ((zero_add (u 0 * v + u 1)) ▸ (mul_zero (u 0)) ▸
      (hfB.const_mul (u 0)).add_const (u 0 * v + u 1)).congr' ?_
    filter_upwards [hBne] with n hn
    rw [hue n]
    field_simp
  refine ⟨(huB.eventually_ne hd0).mono fun n hn h => hn (by rw [h, zero_div]), ?_⟩
  refine (zero_div (u 0 * v + u 1) ▸ hfB.div huB hd0).congr' ?_
  filter_upwards [hBne] with n hn
  exact div_div_div_cancel_right₀ hn _ _

end NormedField

end TauCeti
