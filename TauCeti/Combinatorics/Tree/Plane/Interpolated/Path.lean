/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Vervaat
public import TauCeti.Topology.ContinuousMap.Vervaat
import TauCeti.Topology.UnitInterval

/-!
# Interpolated Łukasiewicz paths: the Vervaat transform and the reversed word

The Łukasiewicz path `W_0, …, W_n` of a word `w` of length `n`, divided by a scale `c` and
interpolated linearly, is a continuous path on `[0, 1]`. This file shows that the continuous
Vervaat transform `ContinuousMap.vervaat` of this path is, up to a linear term, the interpolated
path of the word given by the discrete Vervaat transform, the rotation of `w` at
`List.vervaatIndex w`.

The linear term comes from the end point: if `w.sum + 1 = w.length`, then `W_n = -1`, and the
continuous transform, which vanishes at `0` and `1`, first removes the drift `-1 / c`. The identity
is exact for every such word and every `c ≥ 0`. Since the continuous transform is continuous at
paths whose drift-corrected path has a unique minimum over `[0, 1)`, it can be used to pass from
limits of the interpolated paths of words with `w.sum + 1 = w.length` to limits of the interpolated
Łukasiewicz paths of plane trees.

The interpolated path of the reversed word is also computed: it reads the increments of the path
backwards from the time `1`.

## Main results

* `TauCeti.cyclicShift_interpolate_lukasiewiczPath`: for every word, the cyclic shift by `m / n`
  of the interpolated path is the drift-corrected interpolated path of `w.rotate m`.
* `TauCeti.natCast_mul_firstArgmin_driftCorrected_interpolate_lukasiewiczPath`: if
  `w.sum + 1 = w.length` and `0 < c`, the drift-corrected path first attains its minimum at the
  grid point given by the Vervaat index modulo `n`.
* `TauCeti.vervaat_interpolate_lukasiewiczPath`: the identity between the two transforms, if
  `w.sum + 1 = w.length` and `0 ≤ c`.
* `TauCeti.dist_interpolate_lukasiewiczPath_rotate_vervaatIndex_vervaat`: their uniform distance
  is then `c⁻¹`.
* `TauCeti.interpolate_lukasiewiczPath_reverse_apply`: for every word, the interpolated path of the
  reversed word in terms of that of the word.

## References

* W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7 (1979),
  143-149.
-/

public section

open ContinuousMap unitInterval

namespace TauCeti

variable {w : List ℕ} {c : ℝ}

/-- The cyclic shift by a grid point `u = m / w.length`, stated as `w.length * u = m`, of the
interpolated Łukasiewicz path of a word is the drift-corrected interpolated path of the word
rotated by `m`. For the empty word, `m = 0` and both sides are the zero path. -/
theorem cyclicShift_interpolate_lukasiewiczPath {m : ℕ} {u : I}
    (hu : (w.length : ℝ) * u = m) :
    cyclicShift (interpolate w.length fun k ↦ (w.lukasiewiczPath k : ℝ) / c) u =
      driftCorrected
        (interpolate w.length fun k ↦ ((w.rotate m).lukasiewiczPath k : ℝ) / c) := by
  have hm : m ≤ w.length :=
    Nat.cast_le.1 (hu.symm.trans_le (mul_le_of_le_one_right w.length.cast_nonneg (le_one u)))
  rw [cyclicShift_interpolate _ hu]
  congr 1
  refine interpolate_congr fun k hk ↦ ?_
  rw [List.lukasiewiczPath_rotate_of_le hm hk]
  by_cases h : m + k ≤ w.length
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    push_cast
    ring
  · have hsub : m + k - w.length = k - (w.length - m) := by omega
    rw [ite_eq_right h, ite_eq_right (by omega), hsub]
    push_cast [List.lukasiewiczPath_zero]
    ring

/-- If `w.sum + 1 = w.length`, the Łukasiewicz path of `w` ends at `-1`, so removing the drift of
the interpolated path adds the linear path `t ↦ t / c`. -/
theorem driftCorrected_interpolate_lukasiewiczPath (hsum : w.sum + 1 = w.length) :
    driftCorrected (interpolate w.length fun k ↦ (w.lukasiewiczPath k : ℝ) / c) =
      interpolate w.length (fun k ↦ (w.lukasiewiczPath k : ℝ) / c) +
        c⁻¹ • ContinuousMap.subtypeVal I := by
  ext t
  simp [List.lukasiewiczPath_length_eq_neg_one hsum]
  ring

/-- If `w.sum + 1 = w.length`, the first minimum over `k ≤ w.length` of the drift-corrected
sequence `W_k + k / w.length` is at the Vervaat index modulo `w.length`. -/
private theorem lukasiewiczPath_add_div_vervaatIndex_mod_length (hsum : w.sum + 1 = w.length) :
    (∀ k < w.vervaatIndex % w.length,
      (w.lukasiewiczPath (w.vervaatIndex % w.length) : ℝ) +
          (w.vervaatIndex % w.length : ℕ) / w.length <
        w.lukasiewiczPath k + (k : ℝ) / w.length) ∧
    ∀ k, w.vervaatIndex % w.length ≤ k → k ≤ w.length →
      (w.lukasiewiczPath (w.vervaatIndex % w.length) : ℝ) +
          (w.vervaatIndex % w.length : ℕ) / w.length ≤
        w.lukasiewiczPath k + (k : ℝ) / w.length := by
  have hw : w ≠ [] := by rintro rfl; simp at hsum
  have hn : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.2 hw
  have hend := List.lukasiewiczPath_length_eq_neg_one hsum
  obtain ⟨-, hMn, hlt, hle⟩ := (List.vervaatIndex_eq_iff hw).1 rfl
  have hdiv (k : ℕ) : 0 ≤ (k : ℝ) / w.length := by positivity
  rcases hMn.eq_or_lt with hM | hM
  · -- `W` stays nonnegative before the end point, where the drift-corrected path returns to `0`.
    simp only [hM, Nat.mod_self, not_lt_zero, false_implies, implies_true, true_and,
      List.lukasiewiczPath_zero, Int.cast_zero, Nat.cast_zero, zero_div, add_zero]
    intro k _ hk
    rcases hk.eq_or_lt with rfl | hk
    · simp [hend, hn.ne']
    · have hk' : 0 ≤ w.lukasiewiczPath k := by
        have := (List.isForestCode_iff.1
          ((List.isForestCode_one_iff_vervaatIndex_eq_length hsum).2 hM)).1 k hk
        omega
      exact add_nonneg (by exact_mod_cast hk') (hdiv k)
  · rw [Nat.mod_eq_of_lt hM]
    refine ⟨fun k hk ↦ ?_, fun k hkM hk ↦ ?_⟩
    · -- `W` takes integer values and `w.vervaatIndex / w.length < 1`.
      have hk' : w.lukasiewiczPath w.vervaatIndex + 1 ≤ w.lukasiewiczPath k := by
        rcases k.eq_zero_or_pos with rfl | hk₀
        · have := hle w.length hMn le_rfl
          rw [List.lukasiewiczPath_zero]
          omega
        · exact hlt k hk₀ hk
      have h₁ : (w.lukasiewiczPath w.vervaatIndex : ℝ) + 1 ≤ w.lukasiewiczPath k := by
        exact_mod_cast hk'
      have h₂ : (w.vervaatIndex : ℝ) / w.length < 1 := (div_lt_one hn).2 (by exact_mod_cast hM)
      linarith [hdiv k]
    · have h₁ : (w.lukasiewiczPath w.vervaatIndex : ℝ) ≤ w.lukasiewiczPath k := by
        exact_mod_cast hle k hkM hk
      have h₂ : (w.vervaatIndex : ℝ) / w.length ≤ (k : ℝ) / w.length := by gcongr
      exact add_le_add h₁ h₂

/-- If `w.sum + 1 = w.length` and `0 < c`, the drift-corrected interpolated Łukasiewicz path of `w`
first attains its minimum at the grid point `m / w.length`, where `m` is the Vervaat index of `w`
modulo `w.length`. -/
theorem natCast_mul_firstArgmin_driftCorrected_interpolate_lukasiewiczPath
    (hsum : w.sum + 1 = w.length) (hc : 0 < c) :
    (w.length : ℝ) * firstArgmin (driftCorrected
        (interpolate w.length fun k ↦ (w.lukasiewiczPath k : ℝ) / c)) =
      (w.vervaatIndex % w.length : ℕ) := by
  have hf (k : ℕ) : (w.lukasiewiczPath k : ℝ) / c - (k : ℝ) / w.length *
      ((w.lukasiewiczPath w.length : ℝ) / c - (w.lukasiewiczPath 0 : ℝ) / c) =
        (w.lukasiewiczPath k + (k : ℝ) / w.length) / c := by
    simp [List.lukasiewiczPath_length_eq_neg_one hsum]
    ring
  obtain ⟨hlt, hle⟩ := lukasiewiczPath_add_div_vervaatIndex_mod_length hsum
  rw [driftCorrected_interpolate]
  simp only [hf]
  exact natCast_mul_firstArgmin_interpolate (Nat.mod_lt _ (by omega)).le
    (fun k hk ↦ div_lt_div_of_pos_right (hlt k hk) hc)
    fun k hk hkn ↦ div_le_div_of_nonneg_right (hle k hk hkn) hc.le

/-- **The discrete and the continuous Vervaat transforms.** If `w.sum + 1 = w.length`, the
continuous Vervaat transform of the interpolated Łukasiewicz path of `w`, divided by `c ≥ 0`, is
the interpolated path of the word `w` rotated at its Vervaat index, divided by `c`, plus the linear
path `t ↦ t / c`. By `List.isForestCode_one_rotate_iff` the rotated word codes a plane tree, and
`w.vervaatIndex % w.length` is the only index below `w.length` with this property. For `c = 0` both
sides are the zero path. -/
theorem vervaat_interpolate_lukasiewiczPath (hsum : w.sum + 1 = w.length) (hc : 0 ≤ c) :
    vervaat (interpolate w.length fun k ↦ (w.lukasiewiczPath k : ℝ) / c) =
      interpolate w.length
          (fun k ↦ ((w.rotate (w.vervaatIndex % w.length)).lukasiewiczPath k : ℝ) / c) +
        c⁻¹ • ContinuousMap.subtypeVal I := by
  rcases hc.eq_or_lt with rfl | hc
  · ext t
    simp [vervaat_def, cyclicShift_apply]
  have hsum' : (w.rotate (w.vervaatIndex % w.length)).sum + 1 =
      (w.rotate (w.vervaatIndex % w.length)).length := by
    rw [List.length_rotate, List.sum_rotate, hsum]
  rw [vervaat_def, cyclicShift_interpolate_lukasiewiczPath
    (natCast_mul_firstArgmin_driftCorrected_interpolate_lukasiewiczPath hsum hc)]
  simpa only [List.length_rotate] using driftCorrected_interpolate_lukasiewiczPath hsum'

/-- If `w.sum + 1 = w.length` and `0 ≤ c`, the interpolated Łukasiewicz path of `w` rotated at its
Vervaat index, divided by `c`, is at uniform distance `c⁻¹` from the continuous Vervaat transform of
the interpolated path of `w`, divided by `c`. For `c = 0` both paths are zero and `c⁻¹ = 0`. -/
theorem dist_interpolate_lukasiewiczPath_rotate_vervaatIndex_vervaat
    (hsum : w.sum + 1 = w.length) (hc : 0 ≤ c) :
    dist (interpolate w.length fun k ↦ ((w.rotate w.vervaatIndex).lukasiewiczPath k : ℝ) / c)
      (vervaat (interpolate w.length fun k ↦ (w.lukasiewiczPath k : ℝ) / c)) = c⁻¹ := by
  have hid : ‖ContinuousMap.subtypeVal I‖ = 1 :=
    le_antisymm ((ContinuousMap.norm_le _ zero_le_one).2 abs_coe_le_one)
      (by simpa using (ContinuousMap.subtypeVal I).norm_coe_le_norm 1)
  rw [vervaat_interpolate_lukasiewiczPath hsum hc, List.rotate_mod, dist_self_add_right, norm_smul,
    hid, mul_one, Real.norm_of_nonneg (inv_nonneg.2 hc)]

/-- The interpolated path of the reversed word, divided by `c`, at time `s` is the increment of the
interpolated path of the word, divided by `c`, between the times `1 - s` and `1`. -/
theorem interpolate_lukasiewiczPath_reverse_apply (w : List ℕ) (c : ℝ) (s : I) :
    interpolate w.length (fun k ↦ (w.reverse.lukasiewiczPath k : ℝ) / c) s =
      interpolate w.length (fun k ↦ (w.lukasiewiczPath k : ℝ) / c) 1 -
        interpolate w.length (fun k ↦ (w.lukasiewiczPath k : ℝ) / c) (σ s) := by
  have hrev : interpolate w.length (fun k ↦ (w.lukasiewiczPath (w.length - k) : ℝ) / c) s =
      interpolate w.length (fun k ↦ (w.lukasiewiczPath k : ℝ) / c) (σ s) :=
    (DFunLike.congr_fun (interpolate_comp_symm w.length fun k ↦ (w.lukasiewiczPath k : ℝ) / c)
      s).symm
  simp only [List.lukasiewiczPath_reverse, Int.cast_sub, sub_div]
  rw [interpolate_sub, interpolate_const, sub_apply, ContinuousMap.const_apply,
    interpolate_apply_one, hrev]

end TauCeti
