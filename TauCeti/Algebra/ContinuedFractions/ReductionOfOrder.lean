/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Determinant
public import Mathlib.Analysis.Normed.Field.Lemmas
public import TauCeti.Algebra.LinearRecurrence.VariableCoefficient
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Bornology.BoundedOperation
import TauCeti.Analysis.Asymptotics.Sum.Divergence

/-!
# Three-term recurrences, Casoratians, and reduction-of-order convergence of continued fractions

Let `a, b : ℕ → K` be 1-indexed coefficient sequences, and let
`contFrac a b : GenContFract K` be the continued fraction `a₁ / (b₁ + a₂ / (b₂ + ⋯))` with head
`0` and `(n + 1)`-st partial numerator and denominator `(a (n + 1), b (n + 1))`. Its continuant
sequences `n ↦ Aₙ₋₁ = ((contFrac a b).contsAux n).a` and `n ↦ Bₙ₋₁ = ((contFrac a b).contsAux n).b`
form the basis of solutions of the three-term recurrence
`y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`) with initial values `(1, 0)` and `(0, 1)`.

Following Gautschi (1967, §1), every solution `f` is the linear combination
`f(n) = Aₙ₋₁ f(0) + Bₙ₋₁ f(1)`, so Mathlib's determinant formula `GenContFract.determinant` yields
the Casoratian identity
`f(m) u(m + 1) - f(m + 1) u(m) = (-1)^m (a₁ ⋯ aₘ) (f(0) u(1) - f(1) u(0))`
for any pair of recurrence solutions `f` and `u`. Dividing it by `f(m) f(m + 1)` and summing
telescopes `u(n) / f(n)` for any solution `u`, on a range where `f` does not vanish. Over a
topological field, when `f(0) ≠ 0`, the denominators `Bₙ` are eventually nonzero and
`f(n + 1) / Bₙ → 0`, the convergents `Aₙ / Bₙ` tend to `-f(1) / f(0)`. Over a normed field the
second condition follows when `f` is eventually nonzero and the reduction-of-order partial sums
`∑_{m = N}^{n - 1} (-1)^m (a₁ ⋯ aₘ) / (f(m) f(m + 1))` diverge in norm, since then
`‖Bₙ / f(n + 1)‖ → ∞`. If some partial numerator `a_N` (`N ≥ 1`) vanishes, the continued fraction
terminates: every convergent of index `n ≥ N - 1` with `Bₙ ≠ 0` equals the one of index `N - 1`.
Minimal solutions, the converse direction and Pincherle's theorem are in
`TauCeti.Algebra.ContinuedFractions.Pincherle`.

## Main definitions

* `TauCeti.contFrac a b` — the `GenContFract K` with head `0` and 1-indexed partial numerators `a`
  and partial denominators `b`.

## Main results

* `TauCeti.eq_contsAux_of_recurrence` — any solution `f` of `f(n + 1) = bₙ f(n) + aₙ f(n - 1)`
  (`n ≥ 1`) satisfies `f(n) = Aₙ₋₁ f(0) + Bₙ₋₁ f(1)`.
* `TauCeti.contFrac_contsAux_det` — `Aₘ₋₁ Bₘ - Bₘ₋₁ Aₘ = (-1)^m ∏_{j = 1}^m aⱼ`.
* `TauCeti.contFrac_convs_eq_zero_of_partDen_eq_zero` — if all partial denominators vanish, every
  convergent is `0`.
* `TauCeti.contFrac_convs_stable_of_partNum_eq_zero` — if `a_N = 0` with `N ≥ 1`, the convergent
  of any index `n ≥ N - 1` with `Bₙ ≠ 0` equals the one of index `N - 1`.
* `TauCeti.contFrac_contsAux_mul_mul`, `TauCeti.contFrac_nums_mul_mul`,
  `TauCeti.contFrac_dens_mul_mul`, `TauCeti.contFrac_convs_mul_mul` — under the transformation
  `aₙ ↦ cₙ₋₁ cₙ aₙ`, `bₙ ↦ cₙ bₙ`, the factors for `contsAux n` are `c₀ ⋯ cₙ₋₁` and `c₁ ⋯ cₙ₋₁`.
  Thus `Aₙ` scales by `c₀ ⋯ cₙ`, `Bₙ` by `c₁ ⋯ cₙ`, and the convergent by `c₀` when
  `c₁, …, cₙ` are nonzero.
* `TauCeti.casoratian_of_recurrence`, `TauCeti.casoratian_contFrac_contsAux_b` — the Casoratian
  identities for general solutions and against the denominator continuants.
* `TauCeti.IsRecurrenceSolution.div_sub_div_eq_mul_sum` — the reduction-of-order telescoping sum
  for `u(n) / f(n)`, for two solutions `f` and `u` with `f` nonzero on the summation range.
* `TauCeti.IsRecurrenceSolution.tendsto_norm_div_atTop`,
  `TauCeti.tendsto_norm_contFrac_dens_div_atTop` — for `f` eventually nonzero, divergence of
  `‖u(n) / f(n)‖` (Casoratian of `u` against `f` nonzero), and of `‖Bₙ / f(n + 1)‖`
  (`f(0) ≠ 0`), from norm divergence of the reduction-of-order partial sums.
* `TauCeti.tendsto_convs_contFrac_of_tendsto_div_dens`,
  `TauCeti.tendsto_convs_contFrac_of_tendsto_norm_sum` — for `f(0) ≠ 0`, convergence of
  `(contFrac a b).convs` to `-f(1) / f(0)` over a topological field from eventually nonzero `Bₙ`
  and `f(n + 1) / Bₙ → 0`, and over a normed field, for `f` eventually nonzero, from norm
  divergence of the reduction-of-order partial sums.

## References

* W. Gautschi, *Computational aspects of three-term recurrence relations*, SIAM Rev. 9 (1967),
  24–82, §1.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti

/-! ### The continued fraction `a₁ / (b₁ + a₂ / (b₂ + ⋯))` -/

section Zero

variable {K : Type*} [Zero K]

/-- The generalized continued fraction `a₁ / (b₁ + a₂ / (b₂ + ⋯))` with head `0` and 1-indexed
partial numerators `a (n + 1)` and partial denominators `b (n + 1)`. -/
def contFrac (a b : ℕ → K) : GenContFract K :=
  ⟨0, Stream'.Seq.ofStream fun n => ⟨a (n + 1), b (n + 1)⟩⟩

/-- Unfolding `contFrac` to its head `0` and stream of 1-indexed numerator-denominator pairs. -/
theorem contFrac_def (a b : ℕ → K) :
    contFrac a b = ⟨0, Stream'.Seq.ofStream fun n => ⟨a (n + 1), b (n + 1)⟩⟩ := (rfl)

/-- The head term of `contFrac a b` is `0`. -/
@[simp]
theorem contFrac_h (a b : ℕ → K) : (contFrac a b).h = 0 := (rfl)

/-- The `n`-th 0-indexed pair of `contFrac a b` consists of `a (n + 1)` and `b (n + 1)`. -/
@[simp]
theorem contFrac_s_get? (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).s.get? n = some ⟨a (n + 1), b (n + 1)⟩ := (rfl)

/-- The `n`-th 0-indexed partial numerator of `contFrac a b` is `a (n + 1)`. -/
@[simp]
theorem contFrac_partNums_get? (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).partNums.get? n = some (a (n + 1)) := by
  simp [GenContFract.partNums]

/-- The `n`-th 0-indexed partial denominator of `contFrac a b` is `b (n + 1)`. -/
@[simp]
theorem contFrac_partDens_get? (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).partDens.get? n = some (b (n + 1)) := by
  simp [GenContFract.partDens]

/-- The infinite continued fraction `contFrac a b` never terminates in `Stream'.Seq`. -/
@[simp]
theorem not_terminatedAt_contFrac (a b : ℕ → K) (n : ℕ) :
    ¬(contFrac a b).TerminatedAt n := by
  simp [GenContFract.terminatedAt_iff_s_none]

/-- `contFrac a b` depends only on the values of `a` and `b` at positive indices `n ≥ 1`. -/
theorem contFrac_congr {a a' b b' : ℕ → K} (ha : ∀ ⦃n : ℕ⦄, 1 ≤ n → a n = a' n)
    (hb : ∀ ⦃n : ℕ⦄, 1 ≤ n → b n = b' n) : contFrac a b = contFrac a' b' := by
  ext
  · simp
  · simp [ha (Nat.succ_pos _), hb (Nat.succ_pos _)]

end Zero

/-! ### Continuant recurrences and the linear-combination formula -/

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- The numerator continuants `n ↦ Aₙ₋₁ = ((contFrac a b).contsAux n).a` solve the three-term
recurrence `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` for `n ≥ 1`; their initial values are `(1, 0)`. -/
theorem contFrac_contsAux_a_recurrence (a b : ℕ → K) :
    IsRecurrenceSolution a b fun n => ((contFrac a b).contsAux n).a := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 + m + 1 = m + 2 := by omega
  have h2 : 1 + m = m + 1 := by omega
  have h3 : m + 1 - 1 = m := by omega
  rw [h1, h2, h3, GenContFract.contsAux_recurrence (contFrac_s_get? a b m) rfl rfl]

/-- The denominator continuants `n ↦ Bₙ₋₁ = ((contFrac a b).contsAux n).b` solve the three-term
recurrence `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` for `n ≥ 1`; their initial values are `(0, 1)`. -/
theorem contFrac_contsAux_b_recurrence (a b : ℕ → K) :
    IsRecurrenceSolution a b fun n => ((contFrac a b).contsAux n).b := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 + m + 1 = m + 2 := by omega
  have h2 : 1 + m = m + 1 := by omega
  have h3 : m + 1 - 1 = m := by omega
  rw [h1, h2, h3, GenContFract.contsAux_recurrence (contFrac_s_get? a b m) rfl rfl]

/-- The `n`-th numerator `Aₙ` of `contFrac a b` is the numerator continuant
`((contFrac a b).contsAux (n + 1)).a`. -/
theorem contFrac_nums_eq (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).nums n = ((contFrac a b).contsAux (n + 1)).a := by
  rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux]

/-- The `n`-th denominator `Bₙ` of `contFrac a b` is the denominator continuant
`((contFrac a b).contsAux (n + 1)).b`. -/
theorem contFrac_dens_eq (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).dens n = ((contFrac a b).contsAux (n + 1)).b := by
  rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]

/-- The `n`-th convergent of `contFrac a b` is the ratio of the continuants at `n + 1`. -/
theorem contFrac_convs_eq (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).convs n =
      ((contFrac a b).contsAux (n + 1)).a / ((contFrac a b).contsAux (n + 1)).b := by
  rw [GenContFract.conv_eq_num_div_den, contFrac_nums_eq, contFrac_dens_eq]

/-- Every solution `f` of `f(n + 1) = bₙ f(n) + aₙ f(n - 1)` (`n ≥ 1`) is the linear combination
`Aₙ₋₁ f(0) + Bₙ₋₁ f(1)` of the continuants of `contFrac a b`. -/
theorem eq_contsAux_of_recurrence {a b f : ℕ → K} (hf : IsRecurrenceSolution a b f) (n : ℕ) :
    f n = ((contFrac a b).contsAux n).a * f 0 + ((contFrac a b).contsAux n).b * f 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    have hm2 : m + 2 = (m + 1) + 1 := by omega
    have hm1 : m + 1 - 1 = m := by omega
    rw [GenContFract.contsAux_recurrence (contFrac_s_get? a b m) rfl rfl, hm2,
      hf.eq (Nat.succ_pos m), hm1, ih1, ih0]
    simp only [Nat.succ_eq_add_one, mul_add, add_mul, mul_assoc]
    abel

/-- If all partial denominators `bₙ` (`n ≥ 1`) vanish, every convergent of `contFrac a b` is `0`:
at each index one of the continuants `Aₙ`, `Bₙ` vanishes. -/
theorem contFrac_convs_eq_zero_of_partDen_eq_zero {a b : ℕ → K}
    (hb : ∀ ⦃n : ℕ⦄, 1 ≤ n → b n = 0) (n : ℕ) : (contFrac a b).convs n = 0 := by
  have key (m : ℕ) : ((contFrac a b).contsAux m).a = 0 ∨ ((contFrac a b).contsAux m).b = 0 := by
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more m ih0 _ =>
      rw [GenContFract.contsAux_recurrence (contFrac_s_get? a b m) rfl rfl,
        hb (Nat.le_add_left 1 m), zero_mul, zero_add, zero_mul, zero_add]
      rcases ih0 with h | h <;> simp [h]
  rw [contFrac_convs_eq]
  rcases key (n + 1) with h | h <;> simp [h]

end DivisionRing

/-! ### Determinant, Casoratian, termination, and reduction-of-order telescoping -/

section Field

variable {K : Type*} [Field K]

/-- Determinant identity for the continuants of `contFrac a b`:
`Aₘ₋₁ Bₘ - Bₘ₋₁ Aₘ = (-1)^m ∏_{j = 1}^m aⱼ`. -/
theorem contFrac_contsAux_det (a b : ℕ → K) (m : ℕ) :
    ((contFrac a b).contsAux m).a * ((contFrac a b).contsAux (m + 1)).b -
        ((contFrac a b).contsAux m).b * ((contFrac a b).contsAux (m + 1)).a =
      (-1) ^ m * ∏ j ∈ Icc 1 m, a j := by
  rcases m with _ | k
  · simp
  · have hIcc : Icc 1 (k + 1) = Ico 1 (k + 1 + 1) := by
      ext
      simp only [mem_Icc, mem_Ico]
      omega
    have hshift : (∏ j ∈ Ico 1 (k + 1 + 1), a j) = ∏ i ∈ range (k + 1), a (i + 1) := by
      have h := prod_Ico_eq_prod_range a 1 (k + 1 + 1)
      have hsub : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub] at h
      exact h.trans (prod_congr rfl fun i _ => congr_arg a (Nat.add_comm 1 i))
    simp only [← GenContFract.nth_cont_eq_succ_nth_contAux, ← GenContFract.num_eq_conts_a,
      ← GenContFract.den_eq_conts_b]
    rw [(contFrac a b).determinant, hIcc, hshift]
    simp [prod_neg]

/-- **Termination.** If `a_N = 0` for some `N ≥ 1`, then for `n ≥ N - 1` the convergent of index
`n` with `Bₙ ≠ 0` equals the one of index `N - 1`: from index `N - 1` on, the continuant pairs
`(Aₙ, Bₙ)` are multiples of `(A_{N - 1}, B_{N - 1})`. -/
theorem contFrac_convs_stable_of_partNum_eq_zero {a b : ℕ → K} {N : ℕ} (hN : 1 ≤ N)
    (haN : a N = 0) {n : ℕ} (hn : N - 1 ≤ n) (hBn : (contFrac a b).dens n ≠ 0) :
    (contFrac a b).convs n = (contFrac a b).convs (N - 1) := by
  set A : ℕ → K := fun k => ((contFrac a b).contsAux k).a
  set B : ℕ → K := fun k => ((contFrac a b).contsAux k).b
  have hAr : IsRecurrenceSolution a b A := contFrac_contsAux_a_recurrence a b
  have hBr : IsRecurrenceSolution a b B := contFrac_contsAux_b_recurrence a b
  -- from index `N` on, the continuant pairs are multiples of the pair at index `N`
  have key (m : ℕ) : (∃ c, A (N + m) = c * A N ∧ B (N + m) = c * B N) ∧
      ∃ c, A (N + m + 1) = c * A N ∧ B (N + m + 1) = c * B N := by
    induction m with
    | zero =>
      refine ⟨⟨1, by simp, by simp⟩, b N, ?_, ?_⟩
      · rw [add_zero, hAr.eq hN, haN, zero_mul, add_zero]
      · rw [add_zero, hBr.eq hN, haN, zero_mul, add_zero]
    | succ m ih =>
      obtain ⟨⟨c₀, hA₀, hB₀⟩, c₁, hA₁, hB₁⟩ := ih
      refine ⟨⟨c₁, hA₁, hB₁⟩, b (N + m + 1) * c₁ + a (N + m + 1) * c₀, ?_, ?_⟩
      · rw [← add_assoc, hAr.eq (by omega), Nat.add_sub_cancel, hA₁, hA₀]
        ring
      · rw [← add_assoc, hBr.eq (by omega), Nat.add_sub_cancel, hB₁, hB₀]
        ring
  have hN1 : N - 1 + 1 = N := by omega
  rw [contFrac_dens_eq] at hBn
  obtain ⟨m, hm⟩ : ∃ m, n + 1 = N + m := ⟨n + 1 - N, by omega⟩
  obtain ⟨c, hAc, hBc⟩ := (key m).1
  dsimp only [A, B] at hAc hBc
  rw [contFrac_convs_eq, contFrac_convs_eq, hN1, hm, hAc, hBc]
  rw [hm] at hBn
  have hc : c ≠ 0 := by
    rintro rfl
    exact hBn (by rw [zero_mul] at hBc; exact hBc)
  exact mul_div_mul_left _ _ hc

/-- **Casoratian identity** for two solutions `f` and `u` of
`y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`):
`f(m) u(m + 1) - f(m + 1) u(m) = (-1)^m (∏_{j = 1}^m aⱼ) (f(0) u(1) - f(1) u(0))`. -/
theorem casoratian_of_recurrence {a b f u : ℕ → K} (hf : IsRecurrenceSolution a b f)
    (hu : IsRecurrenceSolution a b u) (m : ℕ) :
    f m * u (m + 1) - f (m + 1) * u m =
      (-1) ^ m * (∏ j ∈ Icc 1 m, a j) * (f 0 * u 1 - f 1 * u 0) := by
  rw [eq_contsAux_of_recurrence hf m, eq_contsAux_of_recurrence hf (m + 1),
    eq_contsAux_of_recurrence hu m, eq_contsAux_of_recurrence hu (m + 1)]
  linear_combination (f 0 * u 1 - f 1 * u 0) * contFrac_contsAux_det a b m

/-- Casoratian of a recurrence solution `f` against the denominator continuants `Bₘ₋₁` of
`contFrac a b`: `f(m) Bₘ - f(m + 1) Bₘ₋₁ = (-1)^m (∏_{j = 1}^m aⱼ) f(0)`. -/
theorem casoratian_contFrac_contsAux_b {a b f : ℕ → K} (hf : IsRecurrenceSolution a b f)
    (m : ℕ) :
    f m * ((contFrac a b).contsAux (m + 1)).b - f (m + 1) * ((contFrac a b).contsAux m).b =
      (-1) ^ m * (∏ j ∈ Icc 1 m, a j) * f 0 := by
  simpa using casoratian_of_recurrence hf (contFrac_contsAux_b_recurrence a b) m

/-- **Reduction-of-order telescoping.** If `f` and `u` solve the recurrence and `f` vanishes
nowhere on `[N, n]`, then `u(n) / f(n) - u(N) / f(N)` equals
`(f(0) u(1) - f(1) u(0)) ∑_{m = N}^{n - 1} (-1)^m (∏_{j = 1}^m aⱼ) / (f(m) f(m + 1))`. -/
theorem IsRecurrenceSolution.div_sub_div_eq_mul_sum {a b f u : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (hu : IsRecurrenceSolution a b u) {N n : ℕ} (hn : N ≤ n)
    (hfN : ∀ k, N ≤ k → k ≤ n → f k ≠ 0) :
    u n / f n - u N / f N = (f 0 * u 1 - f 1 * u 0) *
      ∑ m ∈ Ico N n, (-1) ^ m * (∏ j ∈ Icc 1 m, a j) / (f m * f (m + 1)) := by
  rw [← sum_Ico_sub (fun m => u m / f m) hn, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hmN, hmn⟩ := mem_Ico.1 hm
  have hfm : f m ≠ 0 := hfN m hmN hmn.le
  have hfm1 : f (m + 1) ≠ 0 := hfN (m + 1) (by omega) hmn
  have hcas := casoratian_of_recurrence hf hu m
  field_simp
  linear_combination hcas

/-- Scale a recurrence solution by successive products. The first factor is immaterial
when the initial value vanishes, as it does for the denominator continuants. -/
private theorem scaled_recurrence {R : Type*} [CommSemiring R] {a b c d f : ℕ → R}
    (hf : IsRecurrenceSolution a b f)
    (hd : ∀ n, 1 ≤ n → d (n + 1) = d n * c n) (h₀ : d 1 = d 0 * c 0 ∨ f 0 = 0) :
    IsRecurrenceSolution (fun n => c (n - 1) * c n * a n) (fun n => c n * b n)
      (fun n => d n * f n) := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  have hprev : d n * f (n - 1) = d (n - 1) * c (n - 1) * f (n - 1) := by
    rcases hn.eq_or_lt with rfl | h
    · rcases h₀ with h | h <;> simp [h]
    · rw [← hd _ (by omega : 1 ≤ n - 1), Nat.sub_add_cancel hn]
  rw [hd n hn, isRecurrenceSolution_iff.1 hf n hn]
  rw [mul_add, ← mul_assoc (d n * c n) (a n), mul_right_comm (d n * c n) (a n),
    mul_right_comm (d n) (c n) (f (n - 1)), hprev]
  ring

/-- **Equivalence transformation**, continuants. Multiplying each partial numerator `aₙ` by
`cₙ₋₁ cₙ` and each partial denominator `bₙ` by `cₙ` scales `Aₙ₋₁` by `c₀ ⋯ cₙ₋₁` and
`Bₙ₋₁` by `c₁ ⋯ cₙ₋₁`. -/
theorem contFrac_contsAux_mul_mul {a b c : ℕ → K} (n : ℕ) :
    (contFrac (fun n => c (n - 1) * c n * a n) fun n => c n * b n).contsAux n =
      ⟨(∏ k ∈ range n, c k) * ((contFrac a b).contsAux n).a,
        (∏ k ∈ Ico 1 n, c k) * ((contFrac a b).contsAux n).b⟩ := by
  have ha := scaled_recurrence (c := c) (d := fun m => ∏ k ∈ range m, c k)
    (contFrac_contsAux_a_recurrence a b) (fun m _ => prod_range_succ c m) (Or.inl (by simp))
  have hb := scaled_recurrence (c := c) (d := fun m => ∏ k ∈ Ico 1 m, c k)
    (contFrac_contsAux_b_recurrence a b) (fun _ hm => prod_Ico_succ_top hm c) (Or.inr (by simp))
  rw [eq_contsAux_of_recurrence ha n, eq_contsAux_of_recurrence hb n]
  simp

/-- **Equivalence transformation**, numerators. Multiplying each partial numerator `aₙ` by
`cₙ₋₁ cₙ` and each partial denominator `bₙ` by `cₙ` scales `Aₙ` by `c₀ ⋯ cₙ` for any `c₀`. -/
theorem contFrac_nums_mul_mul {a b c : ℕ → K} (n : ℕ) :
    (contFrac (fun n => c (n - 1) * c n * a n) fun n => c n * b n).nums n =
      (∏ k ∈ range (n + 1), c k) * (contFrac a b).nums n := by
  rw [contFrac_nums_eq, contFrac_nums_eq, contFrac_contsAux_mul_mul]

/-- **Equivalence transformation**, denominators. Multiplying each partial numerator `aₙ` by
`cₙ₋₁ cₙ` and each partial denominator `bₙ` by `cₙ` scales `Bₙ` by `c₁ ⋯ cₙ`. -/
theorem contFrac_dens_mul_mul {a b c : ℕ → K} (n : ℕ) :
    (contFrac (fun n => c (n - 1) * c n * a n) fun n => c n * b n).dens n =
      (∏ k ∈ Ico 1 (n + 1), c k) * (contFrac a b).dens n := by
  rw [contFrac_dens_eq, contFrac_dens_eq, contFrac_contsAux_mul_mul]

/-- **Equivalence transformation**, convergents. Multiplying each partial numerator `aₙ` by
`cₙ₋₁ cₙ` and each partial denominator `bₙ` by `cₙ` scales convergent `n` by `c₀` provided
`c₁, …, cₙ` are nonzero. -/
theorem contFrac_convs_mul_mul {a b c : ℕ → K} {n : ℕ} (hc : ∀ k, 1 ≤ k → k ≤ n → c k ≠ 0) :
    (contFrac (fun n => c (n - 1) * c n * a n) fun n => c n * b n).convs n =
      c 0 * (contFrac a b).convs n := by
  have hp : (∏ k ∈ Ico 1 (n + 1), c k) ≠ 0 :=
    prod_ne_zero_iff.2 fun k hk => hc k (mem_Ico.1 hk).1 (Nat.lt_succ_iff.1 (mem_Ico.1 hk).2)
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
    contFrac_nums_mul_mul, contFrac_dens_mul_mul, prod_range_eq_mul_Ico c (Nat.succ_pos n),
    mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hp]

end Field

/-! ### Convergence over a topological field -/

section TopologicalField

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]

/-- If `f` solves `f(n + 1) = bₙ f(n) + aₙ f(n - 1)` (`n ≥ 1`) with `f(0) ≠ 0`, the denominators
`(contFrac a b).dens n` are eventually nonzero, and `f(n + 1) / (contFrac a b).dens n → 0`, then
`(contFrac a b).convs` tends to `-f(1) / f(0)`. -/
theorem tendsto_convs_contFrac_of_tendsto_div_dens {a b f : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (hf0 : f 0 ≠ 0)
    (hdens : ∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0)
    (hlim : Tendsto (fun n => f (n + 1) / (contFrac a b).dens n) atTop (𝓝 0)) :
    Tendsto (contFrac a b).convs atTop (𝓝 (-f 1 / f 0)) := by
  have hlim' : Tendsto (fun n => (f (n + 1) / (contFrac a b).dens n) / f 0 - f 1 / f 0)
      atTop (𝓝 (-f 1 / f 0)) := by
    simpa [neg_div] using (hlim.div_const (f 0)).sub_const (f 1 / f 0)
  refine hlim'.congr' ?_
  filter_upwards [hdens] with n hdn
  -- `f(n + 1) = Aₙ f(0) + Bₙ f(1)`
  have hcomb := eq_contsAux_of_recurrence hf (n + 1)
  rw [contFrac_dens_eq] at hdn
  rw [contFrac_convs_eq, contFrac_dens_eq]
  field_simp [hdn, hf0]
  linear_combination hcomb

end TopologicalField

/-! ### Reduction-of-order convergence over a normed field -/

section NormedField

variable {K : Type*} [NormedField K]

/-- If `‖u(n) / f(n)‖ → ∞` along a filter, then eventually `u(n) ≠ 0` and `f(n) / u(n) → 0`. -/
theorem eventually_ne_zero_and_tendsto_div_of_tendsto_norm_div_atTop {α : Type*}
    {l : Filter α} {f u : α → K} (h : Tendsto (fun n => ‖u n / f n‖) l atTop) :
    (∀ᶠ n in l, u n ≠ 0) ∧ Tendsto (fun n => f n / u n) l (𝓝 0) := by
  rw [tendsto_norm_atTop_iff_cobounded] at h
  refine ⟨(h.eventually_ne_cobounded 0).mono fun n hn h0 => hn (by rw [h0, zero_div]), ?_⟩
  exact (tendsto_inv₀_cobounded.comp h).congr fun n => by simp [inv_div]

/-- If `f` is eventually nonzero and the reduction-of-order partial sums
`∑_{m = N}^{n - 1} (-1)^m (∏_{j = 1}^m aⱼ) / (f(m) f(m + 1))` diverge in norm, then
`‖u(n) / f(n)‖ → ∞` for every solution `u` whose Casoratian `f(0) u(1) - f(1) u(0)` against `f` is
nonzero. -/
theorem IsRecurrenceSolution.tendsto_norm_div_atTop {a b f u : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (hu : IsRecurrenceSolution a b u)
    (hW : f 0 * u 1 - f 1 * u 0 ≠ 0) (hne : ∀ᶠ n in atTop, f n ≠ 0) {N : ℕ}
    (hdiv : Tendsto (fun n =>
      ‖∑ m ∈ Ico N n, (-1) ^ m * (∏ j ∈ Icc 1 m, a j) / (f m * f (m + 1))‖) atTop atTop) :
    Tendsto (fun n => ‖u n / f n‖) atTop atTop := by
  obtain ⟨M, hfM⟩ := eventually_atTop.1 hne
  have hdivM := (tendsto_norm_sum_Ico_atTop_iff N M).1 hdiv
  rw [tendsto_norm_atTop_iff_cobounded] at hdivM ⊢
  -- `u(n) / f(n) = u(M) / f(M) + W S(n)` for `n ≥ M`
  refine ((tendsto_const_add_cobounded (u M / f M)).comp
    ((tendsto_mul_left_cobounded hW).comp hdivM)).congr' ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  rw [Function.comp_apply, Function.comp_apply,
    ← hf.div_sub_div_eq_mul_sum hu hn fun k hk _ => hfM k hk]
  ring

/-- Over a normed field, if `f` solves `f(n + 1) = bₙ f(n) + aₙ f(n - 1)` (`n ≥ 1`) with
`f(0) ≠ 0`, `f` is eventually nonzero, and the reduction-of-order partial sums diverge in norm,
then `‖(contFrac a b).dens n / f(n + 1)‖ → ∞`. -/
theorem tendsto_norm_contFrac_dens_div_atTop {a b f : ℕ → K} (hf : IsRecurrenceSolution a b f)
    (hf0 : f 0 ≠ 0) (hne : ∀ᶠ n in atTop, f n ≠ 0) {N : ℕ}
    (hdiv : Tendsto (fun n =>
      ‖∑ m ∈ Ico N n, (-1) ^ m * (∏ j ∈ Icc 1 m, a j) / (f m * f (m + 1))‖) atTop atTop) :
    Tendsto (fun n => ‖(contFrac a b).dens n / f (n + 1)‖) atTop atTop := by
  -- the denominator continuants have Casoratian `f(0)` against `f`
  have h := hf.tendsto_norm_div_atTop (contFrac_contsAux_b_recurrence a b)
    (by simpa using hf0) hne hdiv
  exact (h.comp (tendsto_add_atTop_nat 1)).congr fun n => by
    rw [Function.comp_apply, contFrac_dens_eq]

/-- **Reduction-of-order convergence of `contFrac a b`**: if `f` solves
`f(n + 1) = bₙ f(n) + aₙ f(n - 1)` (`n ≥ 1`) with `f(0) ≠ 0`, `f` is eventually nonzero, and the
partial sums `∑_{m = N}^{n - 1} (-1)^m (a₁ ⋯ aₘ) / (f(m) f(m + 1))` diverge in norm, then the
denominators `(contFrac a b).dens n` are eventually nonzero and `(contFrac a b).convs` tends to
`-f(1) / f(0)`. -/
theorem tendsto_convs_contFrac_of_tendsto_norm_sum {a b f : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (hf0 : f 0 ≠ 0) (hne : ∀ᶠ n in atTop, f n ≠ 0) {N : ℕ}
    (hdiv : Tendsto (fun n =>
      ‖∑ m ∈ Ico N n, (-1) ^ m * (∏ j ∈ Icc 1 m, a j) / (f m * f (m + 1))‖) atTop atTop) :
    (∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0) ∧
      Tendsto (contFrac a b).convs atTop (𝓝 (-f 1 / f 0)) := by
  obtain ⟨hdens_ne, hlim⟩ := eventually_ne_zero_and_tendsto_div_of_tendsto_norm_div_atTop
    (tendsto_norm_contFrac_dens_div_atTop hf hf0 hne hdiv)
  exact ⟨hdens_ne, tendsto_convs_contFrac_of_tendsto_div_dens hf hf0 hdens_ne hlim⟩

end NormedField

end TauCeti
