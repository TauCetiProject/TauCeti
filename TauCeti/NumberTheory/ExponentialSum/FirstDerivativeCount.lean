/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.NumberTheory.ExponentialSum.NearIntegerCount
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Data.Int.Interval

/-!
# First-derivative test for near-integer points

Bounds on the absolute slopes between lattice points control how often a phase comes within
`δ` of an integer. Group the counted inputs by the nearest integer to their phase values.
The lower slope bound limits each fibre, and the upper slope bound limits the number of fibres.
The mean value theorem gives the first-derivative test from the secant estimate. It can be
applied to the differenced phases in the second-derivative method.

See Z. C. Zhao, *Integral Points Close to Smooth Plane Curves*, arXiv:2407.01778, Theorem 2.5.
-/

public section

open Finset

namespace TauCeti

private theorem cast_card_filter_round_eq_le {s : Finset ℤ} {f : ℝ → ℝ} {δ L : ℝ}
    (hδ : 0 ≤ δ) (hL : 0 < L) (hclose : ∀ n ∈ s, distInt (f n) < δ)
    (hlower : ∀ m ∈ s, ∀ n ∈ s, m ≤ n → L * ((n : ℝ) - m) ≤ |f n - f m|)
    (k : ℤ) : (#{n ∈ s | round (f (n : ℤ)) = k} : ℝ) ≤ 2 * δ / L + 1 := by
  have hδL : 0 ≤ 2 * δ / L := by positivity
  refine Int.cast_card_le_of_forall_sub_le _ (by linarith) ?_
  intro m hm n hn hmn
  obtain ⟨hm, em⟩ := mem_filter.mp hm
  obtain ⟨hn, en⟩ := mem_filter.mp hn
  have hm' := hclose m hm
  have hn' := hclose n hn
  rw [distInt_def, em] at hm'
  rw [distInt_def, en] at hn'
  have hdiff : |f n - f m| ≤ 2 * δ := by
    rw [abs_le]
    constructor <;> linarith [(abs_lt.mp hm').1, (abs_lt.mp hm').2,
      (abs_lt.mp hn').1, (abs_lt.mp hn').2]
  exact (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using (hlower m hm n hn hmn).trans hdiff)

private theorem cast_card_image_round_le {s : Finset ℤ} {f : ℝ → ℝ} {δ B : ℝ}
    (hδ : δ ≤ 1 / 4) (hB : 0 ≤ B) (hclose : ∀ n ∈ s, distInt (f n) < δ)
    (hspan : ∀ m ∈ s, ∀ n ∈ s, |f n - f m| ≤ B) :
    (#(s.image fun n : ℤ ↦ round (f n)) : ℝ) ≤ 2 * B + 1 := by
  refine Int.cast_card_le_of_forall_sub_le _ (by linarith) ?_
  intro j hj k hk hjk
  rcases eq_or_lt_of_le hjk with rfl | hjk
  · simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB)
  obtain ⟨m, hm, em⟩ := mem_image.mp hj
  obtain ⟨n, hn, en⟩ := mem_image.mp hk
  have hm' := hclose m hm
  have hn' := hclose n hn
  rw [distInt_def, em] at hm'
  rw [distInt_def, en] at hn'
  have hgap : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j + 1 ≤ k by omega)
  have hdiff := (le_abs_self (f n - f m)).trans (hspan m hm n hn)
  -- Distinct integer labels are at least one unit apart, so the rounding errors
  -- account for at most half of their separation.
  linarith [(abs_lt.mp hm').2, (abs_lt.mp hn').1]

/-- **First-derivative test, secant form.** If the absolute slope between every pair of
integer inputs in `[a, a + N]` lies between `L` and `U`, then the near-integer count is at most
`(2 * U * N + 1) * (2 * δ / L + 1)`. -/
theorem nearIntegerCount_le_of_abs_sub_bounds {f : ℝ → ℝ} {a N δ L U : ℝ}
    (hN : 0 ≤ N) (hδ : 0 ≤ δ) (hL : 0 < L) (hU : 0 ≤ U)
    (hslope : ∀ m n : ℤ, (m : ℝ) ∈ Set.Icc a (a + N) → (n : ℝ) ∈ Set.Icc a (a + N) →
      m ≤ n → L * ((n : ℝ) - m) ≤ |f n - f m| ∧ |f n - f m| ≤ U * ((n : ℝ) - m)) :
    (nearIntegerCount f a N δ : ℝ) ≤ (2 * U * N + 1) * (2 * δ / L + 1) := by
  let s := {n ∈ Icc ⌈a⌉ ⌊a + N⌋ | distInt (f (n : ℤ)) < δ}
  have hmem (n : ℤ) (hn : n ∈ s) : (n : ℝ) ∈ Set.Icc a (a + N) :=
    Int.cast_mem_Icc_iff.mpr (mem_filter.mp hn).1
  by_cases hsmall : δ ≤ 1 / 4
  · have hclose (n : ℤ) (hn : n ∈ s) : distInt (f n) < δ := (mem_filter.mp hn).2
    have hspan (m : ℤ) (hm : m ∈ s) (n : ℤ) (hn : n ∈ s) : |f n - f m| ≤ U * N := by
      rcases le_total m n with hmn | hnm
      · exact (hslope m n (hmem m hm) (hmem n hn) hmn).2.trans
          (mul_le_mul_of_nonneg_left (by linarith [(hmem m hm).1, (hmem n hn).2]) hU)
      · rw [abs_sub_comm]
        exact (hslope n m (hmem n hn) (hmem m hm) hnm).2.trans
          (mul_le_mul_of_nonneg_left (by linarith [(hmem n hn).1, (hmem m hm).2]) hU)
    let r (n : ℤ) := round (f n)
    have himage := cast_card_image_round_le hsmall (mul_nonneg hU hN) hclose hspan
    have hfibre := cast_card_filter_round_eq_le hδ hL hclose
      (fun m hm n hn hmn ↦ (hslope m n (hmem m hm) (hmem n hn) hmn).1)
    rw [nearIntegerCount_def]
    calc
      (#s : ℝ) = ∑ k ∈ s.image r, (#{n ∈ s | r n = k} : ℝ) := by
        exact_mod_cast card_eq_sum_card_image r s
      _ ≤ ∑ _k ∈ s.image r, (2 * δ / L + 1) := sum_le_sum fun k _ ↦ hfibre k
      _ = (#(s.image r) : ℝ) * (2 * δ / L + 1) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ (2 * U * N + 1) * (2 * δ / L + 1) :=
        mul_le_mul_of_nonneg_right (by simpa only [mul_assoc] using himage) (by positivity)
  · by_cases hfew : #s ≤ 1
    · rw [nearIntegerCount_def]
      have hwidth : 0 ≤ 2 * U * N := by positivity
      have hδL : 0 ≤ 2 * δ / L := by positivity
      exact (by exact_mod_cast hfew : (#s : ℝ) ≤ 1).trans
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    -- For large tolerances the length bound suffices once two inputs force `L ≤ U`.
    have hLU : L ≤ U := by
      obtain ⟨m, hm, n, hn, hmn⟩ := Finset.one_lt_card.mp (lt_of_not_ge hfew)
      have hordered (i j : ℤ) (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) : L ≤ U := by
        have h := hslope i j (hmem i hi) (hmem j hj) hij.le
        exact le_of_mul_le_mul_right (h.1.trans h.2) (sub_pos.mpr (Int.cast_lt.mpr hij))
      exact (lt_or_gt_of_ne hmn).elim (hordered m n hm hn) (hordered n m hn hm)
    refine (nearIntegerCount_le f a δ (by linarith)).trans ?_
    have hratio : 1 ≤ 2 * U * (2 * δ / L) := by
      rw [← mul_div_assoc, le_div_iff₀ hL, one_mul]
      nlinarith [mul_nonneg hU (show 0 ≤ δ - 1 / 4 by linarith)]
    have hδL : 0 ≤ 2 * δ / L := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hratio hN, mul_nonneg hU hN]

/-- **First-derivative test for near-integer points.** If `f` is continuous on `[a, a + N]`
and the absolute derivative is between `L` and `c * L` on its interior, then
`R(f, a, N, δ) ≤ 2 * c * N * L + 4 * c * N * δ + 2 * δ / L + 1`. -/
theorem nearIntegerCount_le_of_hasDerivAt {f f' : ℝ → ℝ} {a N δ L c : ℝ}
    (hN : 0 ≤ N) (hδ : 0 ≤ δ) (hL : 0 < L) (hf : ContinuousOn f (Set.Icc a (a + N)))
    (hderiv : ∀ x ∈ Set.Ioo a (a + N), HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo a (a + N), L ≤ |f' x| ∧ |f' x| ≤ c * L) :
    (nearIntegerCount f a N δ : ℝ) ≤ 2 * c * N * L + 4 * c * N * δ + 2 * δ / L + 1 := by
  rcases hN.eq_or_lt with hzero | hN
  · subst N
    have hδL : 0 ≤ 2 * δ / L := by positivity
    simpa using (nearIntegerCount_le f a δ (N := 0) (by norm_num)).trans
      (add_le_add_left hδL 1)
  have hU : 0 ≤ c * L := by
    have hmid := hbound (a + N / 2) ⟨by linarith, by linarith⟩
    exact (abs_nonneg _).trans hmid.2
  have hslope (m n : ℤ) (hm : (m : ℝ) ∈ Set.Icc a (a + N))
      (hn : (n : ℝ) ∈ Set.Icc a (a + N)) (hmn : m ≤ n) :
      L * ((n : ℝ) - m) ≤ |f n - f m| ∧ |f n - f m| ≤ c * L * ((n : ℝ) - m) := by
    rcases eq_or_lt_of_le hmn with rfl | hmn
    · simp
    have hmn' : (m : ℝ) < n := Int.cast_lt.mpr hmn
    have hsub : Set.Ioo (m : ℝ) n ⊆ Set.Ioo a (a + N) := Set.Ioo_subset_Ioo hm.1 hn.2
    obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope f f' hmn'
      (hf.mono (Set.Icc_subset_Icc hm.1 hn.2)) (fun x hx ↦ hderiv x (hsub hx))
    have hb := hbound x (hsub hx)
    rw [heq, abs_div, abs_of_pos (sub_pos.mpr hmn'), le_div_iff₀ (sub_pos.mpr hmn'),
      div_le_iff₀ (sub_pos.mpr hmn')] at hb
    exact ⟨hb.1, by simpa only [mul_comm] using hb.2⟩
  refine (nearIntegerCount_le_of_abs_sub_bounds hN.le hδ hL hU hslope).trans_eq ?_
  field_simp
  ring

end TauCeti
