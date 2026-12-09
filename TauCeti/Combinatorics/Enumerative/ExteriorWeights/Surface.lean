/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExteriorWeights.Extremal
import TauCeti.Algebra.BigOperators.Pi

/-!
# Exterior powers with a two-entry Eulerian row

If an interior exterior power has two consecutive weights with the same positive multiplicity,
the exterior degree is half the length of the standard weight list. All but one standard
weight are equal, and the remaining weight differs from the common value by one. The common
exterior multiplicity counts the subsets which avoid the exceptional index.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Appendix B, Lemma B.4.
-/

public section

namespace TauCeti

open Finset

variable {m k d : ℕ} {w : Fin m → ℤ} {s : ℤ}

/-- A two-entry Eulerian row has total standard-weight deviation one from its common
extremal threshold. -/
private theorem surface_exterior_exists_sum_abs_eq_one (h : hasEulerianExteriorWeights w k 2 d s)
    (hk : 1 < k) (hkm : k < m - 1) : ∃ v : ℤ, ∑ j, |w j - v| = 1 := by
  obtain ⟨l, t, hl, hlm, h⟩ :
      ∃ (l : ℕ) (t : ℤ), 1 < l ∧ 2 * l ≤ m ∧ hasEulerianExteriorWeights w l 2 d t := by
    by_cases hle : 2 * k ≤ m
    · exact ⟨k, s, hk, hle, h⟩
    · exact ⟨m - k, _, by omega, by omega, h.compl (by omega)⟩
  have hdim : m.choose l = 2 * d := by simpa using h.choose_eq (by decide)
  have hchoose : 0 < m.choose l := Nat.choose_pos (by omega)
  have hd : 0 < d := by omega
  obtain ⟨S, hS, hSs⟩ := h.exists_card_eq_sum_eq (by decide) hd
  obtain ⟨T, hT, hTs⟩ := h.exists_card_eq_sum_eq' (by decide) hd
  let v := (S.image w).max' ((card_pos.mp (by omega : 0 < S.card)).image w)
  let v' := (T.image w).min' ((card_pos.mp (by omega : 0 < T.card)).image w)
  have hv : IsGreatest (w '' (S : Set (Fin m))) v := by
    simpa only [← coe_image] using (S.image w).isGreatest_max' _
  have hv' : IsLeast (w '' (T : Set (Fin m))) v' := by
    simpa only [← coe_image] using (T.image w).isLeast_min' _
  have hle := h.le_of_mem_image_of_sum_eq hlm hS hSs hT hTs hv.1 hv'.1
  have hwidth := h.width_eq hS hSs hT hTs hv hv'
  have hlower : 0 ≤ ∑ j with w j < v, (v - w j) :=
    sum_nonneg fun j hj => sub_nonneg.mpr (mem_filter.mp hj).2.le
  have hupper : 0 ≤ ∑ j with v' < w j, (w j - v') :=
    sum_nonneg fun j hj => sub_nonneg.mpr (mem_filter.mp hj).2.le
  have heq : v' = v := by
    by_contra hne
    have hgap : 1 ≤ v' - v := by omega
    have hmul := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg l)
    simp only [mul_one] at hmul
    omega
  rw [heq, sub_self, mul_zero, add_zero] at hwidth
  refine ⟨v, ?_⟩
  calc
    _ = ∑ j, ((if w j < v then v - w j else 0) + (if v < w j then w j - v else 0)) := by
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy (w j) v with hj | hj | hj
      · simp [hj, hj.asymm, abs_of_neg (sub_neg.mpr hj)]
      · simp [hj]
      · simp [hj, hj.asymm, abs_of_pos (sub_pos.mpr hj)]
    _ = 1 := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      simpa using hwidth

/-- The subsets of weight `k * v` are precisely those avoiding the sole exception to `v`. -/
private theorem wedgeMultiplicity_eq_choose_of_eq_off_singleton {i : Fin m} {v : ℤ}
    (hw : ∀ j ≠ i, w j = v) (hi : w i ≠ v) :
    wedgeMultiplicity w k (k * v) = (m - 1).choose k := by
  let U := (univ : Finset (Fin m)).erase i
  have hfilter : (univ.powersetCard k).filter (fun A => ∑ j ∈ A, w j = k * v) =
      U.powersetCard k := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, U, subset_erase]
    by_cases hai : i ∈ A
    · have hsum : ∑ j ∈ A, w j = w i + ((A.card : ℤ) - 1) * v := by
        rw [← sum_erase_add _ _ hai, sum_congr rfl (fun j hj => hw j (mem_erase.mp hj).1),
          sum_const, nsmul_eq_mul, card_erase_of_mem hai, Nat.cast_sub (card_pos.mpr ⟨i, hai⟩),
          Nat.cast_one, add_comm]
      refine iff_of_false ?_ (fun hA => hA.1 hai)
      rintro ⟨hA, hsum'⟩
      have heq : (A.card : ℤ) = k := by exact_mod_cast hA
      rw [hsum, heq] at hsum'
      apply hi
      linarith
    · have hsum : ∑ j ∈ A, w j = (A.card : ℤ) * v := by
        rw [sum_congr rfl (fun j hj => hw j (fun e => hai (e ▸ hj))), sum_const, nsmul_eq_mul]
      simp +contextual [hai, hsum]
  rw [wedgeMultiplicity_def, hfilter, card_powersetCard]
  simp [U]

/-- The surface Eulerian row forces `m = 2 * k` for an interior exterior degree. Its common
multiplicity is `choose (2 * k - 1) k`, and all standard weights coincide except for one
index at distance one from their common value. This includes the exterior square in length four. -/
theorem surface_exterior_classification (h : hasEulerianExteriorWeights w k 2 d s)
    (hk : 1 < k) (hkm : k < m - 1) :
    m = 2 * k ∧ d = (2 * k - 1).choose k ∧
      ∃ (i : Fin m) (v : ℤ), (∀ j ≠ i, w j = v) ∧ |w i - v| = 1 := by
  obtain ⟨v, hv⟩ := surface_exterior_exists_sum_abs_eq_one h hk hkm
  have hex : ∃ i, (∀ j ≠ i, w j = v) ∧ |w i - v| = 1 := by
    obtain ⟨i, hi | hi⟩ := sum_abs_eq_one_iff.mp hv
    all_goals
      refine ⟨i, fun j hj => ?_, ?_⟩
      · exact sub_eq_zero.mp (by simpa [hj] using congrFun hi j)
      · rw [congrFun hi i]
        simp
  obtain ⟨i, hw, hgap⟩ := hex
  have hi : w i ≠ v := by
    intro e
    simp [e] at hgap
  have hcount := wedgeMultiplicity_eq_choose_of_eq_off_singleton (k := k) hw hi
  have hp : 0 < (m - 1).choose k := Nat.choose_pos hkm.le
  have hdim : m.choose k = 2 * d := by simpa using h.choose_eq (by decide)
  have hd : 0 < d := by
    have := Nat.choose_pos (by omega : k ≤ m)
    omega
  have hrow := (h.multiplicity_pos_iff hd _).mp (hcount ▸ hp)
  have hendpoint : wedgeMultiplicity w k (k * v) = d := by
    obtain ht | ht : (k : ℤ) * v = s ∨ (k : ℤ) * v = s + 2 - 1 := by omega
    · rw [ht]
      exact h.multiplicity_left (by decide)
    · rw [ht]
      exact h.multiplicity_right (by decide)
  have hdcount := hendpoint.symm.trans hcount
  have hratio := Nat.choose_mul_succ_eq (m - 1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m), ← hdcount, hdim] at hratio
  have hm : m = 2 * (m - k) :=
    Nat.eq_of_mul_eq_mul_left hd (by simpa only [mul_comm 2 d, mul_assoc] using hratio)
  have hm' : m = 2 * k := by omega
  exact ⟨hm', by simpa only [hm'] using hdcount, i, v, hw, hgap⟩

end TauCeti
