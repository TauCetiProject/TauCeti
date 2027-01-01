/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable
import TauCeti.Analysis.Real.OfDigits
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.Topology.MetricSpace.HausdorffDimension.OfDigits

/-!
# Jarník's theorem: badly approximable numbers have Hausdorff dimension one

The set of badly approximable real numbers is Lebesgue-null, but it is large in the sense of
Hausdorff dimension: Jarník showed that it has dimension `1`.

## Main results

* `TauCeti.dimH_setOf_badlyApproximable`: `dimH {x : ℝ | BadlyApproximable x} = 1`.

## Proof

Fix a base `R ≥ 2`. After a word `w` of `n` base-`R` digits, call a digit `d` admissible if every
number whose expansion begins with `w d` keeps distance at least `R⁻⁽ⁿ⁺¹⁾ / 2` from every fraction
`a / q` with `R² q² < Rⁿ⁺¹`. Two different such fractions are more than `(R + 1) R⁻⁽ⁿ⁺¹⁾` apart,
so a single fraction removes digits after `w`, and it removes at most two adjacent ones. Every
number all of whose digits are admissible is badly approximable, with constant `1 / (2 R³)`, and
by `TauCeti.log_div_log_le_dimH_ofDigits_prefixRestricted` these numbers form a set of dimension
at least `log (R - 2) / log R`. Letting `R = 2ʲ` with `j → ∞` gives the lower bound `1`.

## References

* V. Jarník, *Zur metrischen Theorie der diophantischen Approximationen*, Prace Mat.-Fiz. 36
  (1928/29), 91-106.
* V. Beresnevich, F. Ramírez, S. Velani, *Metric Diophantine approximation: aspects of recent
  work*, in: Dynamics and Analytic Number Theory, LMS Lecture Note Ser. 437 (2016), Lemma 7.1
  and Theorem 7.1.
-/

public section

namespace TauCeti

variable {R : ℕ}

/-- The digit `d` is admissible after the word `w`: every expansion beginning with `w d` stays at
distance at least `R⁻⁽ⁿ⁺¹⁾ / 2` from every fraction `a / q` with `R² q² < Rⁿ⁺¹`, where `n` is the
length of `w`. -/
private def Far (R : ℕ) (w : List (Fin R)) (d : Fin R) : Prop :=
  ∀ ω : ℕ → Fin R, (∀ j (hj : j < w.length), ω j = w[j]'hj) → ω w.length = d →
    ∀ q : ℕ, ∀ a : ℤ, 0 < q → R ^ 2 * q ^ 2 < R ^ (w.length + 1) →
      ((R : ℝ) ^ (w.length + 1))⁻¹ / 2 ≤ |Real.ofDigits ω - a / q|

/-- Two digits that are not admissible after the same word differ by at most one. -/
private theorem le_add_one_of_not_far {w : List (Fin R)} {d d' : Fin R}
    (hd : ¬Far R w d) (hd' : ¬Far R w d') : (d' : ℕ) ≤ d + 1 := by
  rcases lt_or_ge R 2 with hR | hR
  · have := d'.isLt
    omega
  simp only [Far, not_forall, not_le] at hd hd'
  obtain ⟨ω, hω, rfl, q, a, hq, hq2, hx⟩ := hd
  obtain ⟨ω', hω', rfl, q', a', hq', hq2', hx'⟩ := hd'
  set n := w.length
  set H : ℝ := (R : ℝ) ^ (n + 1) with hH
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hH0 : 0 < H := by positivity
  have hRn : ((R : ℝ) ^ n)⁻¹ = R * H⁻¹ := by
    rw [hH, pow_succ]
    field_simp
  have hagree : ∀ j < n, ω j = ω' j := fun j hj ↦ (hω j hj).trans (hω' j hj).symm
  have hclose := Real.abs_ofDigits_sub_ofDigits_le hagree
  -- Step 1: both fractions are the same, since they are closer than `R² H⁻¹`.
  have hR2 : (R : ℝ) + 1 ≤ R ^ 2 := by nlinarith [(show (2 : ℝ) ≤ R by exact_mod_cast hR)]
  have hfr : (a : ℝ) / q = a' / q' := by
    by_contra hne
    have key := one_div_mul_le_abs_div_sub_div (K := ℝ) (a := a) (a' := a')
      (q := (q : ℤ)) (q' := (q' : ℤ)) (by exact_mod_cast hne)
    push_cast at key
    have h12 : (R : ℝ) ^ 2 * q ^ 2 < H ∧ (R : ℝ) ^ 2 * q' ^ 2 < H := by
      rw [hH]; exact_mod_cast And.intro hq2 hq2'
    have hlt : (R : ℝ) ^ 2 / H < 1 / ((q : ℝ) * q') := by
      rw [div_lt_div_iff₀ hH0 (by positivity)]
      nlinarith [h12.1, h12.2, mul_nonneg (sq_nonneg (R : ℝ)) (sq_nonneg ((q : ℝ) - q'))]
    refine (not_le_of_gt ?_) key
    have t1 := abs_sub_le ((a : ℝ) / q) (Real.ofDigits ω) (a' / q')
    have t2 := abs_sub_le (Real.ofDigits ω) (Real.ofDigits ω') (a' / q')
    have t3 := abs_sub_comm ((a : ℝ) / q) (Real.ofDigits ω)
    have t4 : ((R : ℝ) + 1) * H⁻¹ ≤ R ^ 2 / H := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hR2 (inv_pos.2 hH0).le
    rw [hRn] at hclose
    linarith
  -- Step 2: digits two apart give expansions at least `H⁻¹` apart, but both expansions lie
  -- within `H⁻¹ / 2` of the same fraction.
  by_contra! hlt
  have h := Real.ofDigits_add_le_ofDigits (a := ω) (a' := ω') (n := n)
    fun j hj ↦ (hagree j hj).le
  rw [← hH] at h
  have hlt' : ((ω n : ℕ) : ℝ) + 2 ≤ (ω' n : ℕ) := by
    exact_mod_cast (show (ω n : ℕ) + 2 ≤ ω' n by omega)
  have hgap := mul_le_mul_of_nonneg_right hlt' (inv_pos.2 hH0).le
  rw [hfr] at hx
  rw [abs_lt] at hx hx'
  linarith

/-- At most two digits are not admissible after any word. -/
private theorem sub_two_le_card_filter_far (w : List (Fin R))
    [DecidablePred (Far R w)] :
    R - 2 ≤ (Finset.univ.filter (Far R w)).card := by
  set s := Finset.univ.filter (Far R w)
  have hB : sᶜ.card ≤ 2 := by
    rcases sᶜ.eq_empty_or_nonempty with h | hne
    · simp [h]
    · have hnf : ∀ d ∈ sᶜ, ¬Far R w d := fun d hd ↦ by simpa [s] using hd
      have hsub : sᶜ.map Fin.valEmbedding ⊆
          Finset.Icc ((sᶜ.min' hne : Fin R) : ℕ) ((sᶜ.min' hne : Fin R) + 1) := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_map.1 hy
        exact Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hd,
          le_add_one_of_not_far (hnf _ (Finset.min'_mem _ _)) (hnf d hd)⟩
      calc sᶜ.card = (sᶜ.map Fin.valEmbedding).card := (Finset.card_map _).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ = 2 := by rw [Nat.card_Icc]; omega
  have hc := Finset.card_compl s
  have hle := Finset.card_le_univ s
  rw [Fintype.card_fin] at hc hle
  omega

/-- A number all of whose digits are admissible is badly approximable. -/
private theorem badlyApproximable_ofDigits_of_forall_far (hR : 2 ≤ R) {ω : ℕ → Fin R}
    (hω : ∀ n, Far R (List.ofFn fun i : Fin n ↦ ω i) (ω n)) :
    BadlyApproximable (Real.ofDigits ω) := by
  rw [badlyApproximable_iff_forall_ratCast]
  refine ⟨1 / (2 * (R : ℝ) ^ 3), by positivity, fun r ↦ ?_⟩
  have hq := r.den_pos
  have hN : R ^ 2 * r.den ^ 2 ≠ 0 := by positivity
  have h1 := Nat.pow_log_le_self R hN
  have h2 := Nat.lt_pow_succ_log_self (show 1 < R by omega) (R ^ 2 * r.den ^ 2)
  set n := Nat.log R (R ^ 2 * r.den ^ 2)
  have hfar := hω n ω (fun j _ ↦ by simp) (by simp) r.den r.num hq
    (by rw [List.length_ofFn]; exact h2)
  rw [List.length_ofFn] at hfar
  rw [Rat.cast_def]
  refine le_trans ?_ hfar
  have h3 : R ^ (n + 1) ≤ R ^ 3 * r.den ^ 2 :=
    calc R ^ (n + 1) = R ^ n * R := pow_succ _ _
      _ ≤ R ^ 2 * r.den ^ 2 * R := Nat.mul_le_mul_right R h1
      _ = R ^ 3 * r.den ^ 2 := by ring
  have h3' : (R : ℝ) ^ (n + 1) ≤ R ^ 3 * r.den ^ 2 := by exact_mod_cast h3
  calc 1 / (2 * (R : ℝ) ^ 3) / (r.den : ℝ) ^ 2 = 1 / (2 * ((R : ℝ) ^ 3 * r.den ^ 2)) := by ring
    _ ≤ 1 / (2 * (R : ℝ) ^ (n + 1)) := by gcongr
    _ = ((R : ℝ) ^ (n + 1))⁻¹ / 2 := by ring

/-- **Jarník's theorem.** The set of badly approximable real numbers has Hausdorff
dimension `1`. -/
theorem dimH_setOf_badlyApproximable : dimH {x : ℝ | BadlyApproximable x} = 1 := by
  refine le_antisymm ((dimH_mono (Set.subset_univ _)).trans Real.dimH_univ.le) ?_
  have hbound : ∀ R : ℕ, 2 ≤ R → ENNReal.ofReal (Real.log ((R - 2 : ℕ) : ℝ) / Real.log R) ≤
      dimH {x : ℝ | BadlyApproximable x} := by
    intro R hR
    classical
    refine (log_div_log_le_dimH_ofDigits_prefixRestricted (fun w ↦ Finset.univ.filter (Far R w))
      fun w ↦ sub_two_le_card_filter_far w).trans (dimH_mono ?_)
    rintro _ ⟨ω, hω, rfl⟩
    exact badlyApproximable_ofDigits_of_forall_far hR fun n ↦ (Finset.mem_filter.1 (hω n)).2
  have hlim : Filter.Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 - 1 / (j : ℝ))) Filter.atTop
      (nhds 1) := by
    have h := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop
      (nhds 1)).sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h
    simpa using ENNReal.tendsto_ofReal h
  refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨2, fun j hj ↦ ?_⟩)
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  have ht : 2 ≤ 2 ^ (m + 1) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ≤ 2 ^ (m + 2) := by rw [pow_succ]; omega
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hbound (2 ^ (m + 2)) h4)
  have hsub : 2 ^ (m + 1) ≤ 2 ^ (m + 2) - 2 := by rw [pow_succ 2 (m + 1)]; omega
  have hle := Real.log_le_log (by positivity)
    (show ((2 ^ (m + 1) : ℕ) : ℝ) ≤ ((2 ^ (m + 2) - 2 : ℕ) : ℝ) by exact_mod_cast hsub)
  rw [Nat.cast_pow, Real.log_pow] at hle
  have hlog : Real.log ((2 ^ (m + 2) : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hlog, le_div_iff₀ (by positivity)]
  push_cast at hle ⊢
  have hm : (1 - 1 / ((m : ℝ) + 2)) * (((m : ℝ) + 2) * Real.log 2) =
      ((m : ℝ) + 1) * Real.log 2 := by
    rw [sub_mul, one_div, inv_mul_cancel_left₀ (by positivity)]
    ring
  linarith

end TauCeti
