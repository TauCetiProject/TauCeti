/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.LowDimTopology.Plumbing.StringDeterminant

/-!
# Checks for determinants and cokernels of string plumbings

These examples exercise the endpoint, empty, two-vertex, constant-two, and reversal cases of the
string-plumbing cokernel computation through an ordinary import.
-/

public section

namespace TauCeti

open HirzebruchJung

example (b₁ b₂ : ℕ) :
    (stringPlumbing [b₁, b₂]).intersectionMatrix.det = (b₁ : ℤ) * b₂ - 1 := by
  rw [det_stringPlumbing_intersectionMatrix, hjMatrix_pair_zero_zero]
  simp

noncomputable example (b₁ b₂ : ℕ) :
    (stringPlumbing [b₁, b₂]).intersectionCokernel ≃+
      ZMod ((b₁ : ℤ) * b₂ - 1).natAbs := by
  apply stringPlumbingIntersectionCokernelEquivZModOfOrder
  rw [hjMatrix_pair_zero_zero]

example (n : ℕ) :
    (stringPlumbing (List.replicate n 2)).intersectionMatrix.det =
      (-1 : ℤ) ^ n * (n + 1) := by
  rw [det_stringPlumbing_intersectionMatrix, (hjMatrix_replicate_two_col_zero n).1]
  simp

noncomputable example (n : ℕ) :
    (stringPlumbing (List.replicate n 2)).intersectionCokernel ≃+ ZMod (n + 1) := by
  apply stringPlumbingIntersectionCokernelEquivZModOfOrder
  rw [(hjMatrix_replicate_two_col_zero n).1]
  exact_mod_cast Int.natAbs_of_nonneg (show (0 : ℤ) ≤ (n : ℤ) + 1 by omega)

example (n : ℕ) : (stringPlumbing [n]).intersectionMatrix.det = -(n : ℤ) := by
  rw [det_stringPlumbing_intersectionMatrix]
  have h00 : hjMatrix [n] 0 0 = (n : ℤ) := by
    rw [hjMatrix_cons, hjMatrix_nil, mul_one, hjStepMatrix_zero_zero]
  rw [h00]
  simp

noncomputable example (n : ℕ) :
    (stringPlumbing [n]).intersectionCokernel ≃+ ZMod n := by
  apply stringPlumbingIntersectionCokernelEquivZModOfOrder
  have h00 : hjMatrix [n] 0 0 = (n : ℤ) := by
    rw [hjMatrix_cons, hjMatrix_nil, mul_one, hjStepMatrix_zero_zero]
  rw [h00, Int.natAbs_natCast]

noncomputable example : (stringPlumbing [0]).intersectionCokernel ≃+ ℤ := by
  apply stringPlumbingIntersectionCokernelEquivZModOfOrder [0] 0
  have h00 : hjMatrix [0] 0 0 = (0 : ℤ) := by
    rw [hjMatrix_cons, hjMatrix_nil, mul_one, hjStepMatrix_zero_zero]
    norm_num
  rw [h00]
  norm_num

example : Subsingleton (stringPlumbing [1]).intersectionCokernel := by
  let e : (stringPlumbing [1]).intersectionCokernel ≃+ ZMod 1 :=
    stringPlumbingIntersectionCokernelEquivZModOfOrder [1] 1 (by
      have h00 : hjMatrix [1] 0 0 = (1 : ℤ) := by
        rw [hjMatrix_cons, hjMatrix_nil, mul_one, hjStepMatrix_zero_zero]
        norm_num
      rw [h00]
      norm_num)
  exact e.toEquiv.subsingleton

example : (stringPlumbing []).intersectionMatrix.det = 1 := by
  rw [det_stringPlumbing_intersectionMatrix]
  simp

example : Subsingleton (stringPlumbing []).intersectionCokernel := by
  let e : (stringPlumbing []).intersectionCokernel ≃+ ZMod 1 :=
    stringPlumbingIntersectionCokernelEquivZModOfOrder [] 1 (by
      rw [hjMatrix_nil]
      norm_num)
  exact e.toEquiv.subsingleton

example : (stringPlumbing [3, 2]).intersectionMatrix.det = 5 := by
  rw [det_stringPlumbing_intersectionMatrix, hjMatrix_pair_zero_zero]
  norm_num

example : (stringPlumbing [2, 3]).intersectionMatrix.det = 5 := by
  rw [det_stringPlumbing_intersectionMatrix, hjMatrix_pair_zero_zero]
  norm_num

end TauCeti
