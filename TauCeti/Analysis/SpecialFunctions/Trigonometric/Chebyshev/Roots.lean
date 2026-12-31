/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The Chebyshev points of the first kind

The Chebyshev points of the first kind are `chebyshevRoot n i = cos ((2 i + 1) π / (2 n))`. For
`i < n` they are the `n` zeros of the Chebyshev polynomial `T n`, they are distinct, and they lie
in `[-1, 1]`. The corresponding angles lie between `π / (2 n)` and `π - π / (2 n)` and
reversing the indices replaces each angle by its supplement.

These points are not Mathlib's `Polynomial.Chebyshev.node n i = cos (i π / n)`, which are the
extreme points of `T n` on `[-1, 1]`.

## Main declarations

* `TauCeti.chebyshevRootAngle`: the angles `(2 i + 1) π / (2 n)` of the Chebyshev points.
* `TauCeti.cos_chebyshevRootAngle`: the cosine of each angle is the corresponding point.
* `TauCeti.chebyshevRootAngle_mem_Icc` and `TauCeti.chebyshevRootAngle_reflect`: the bounds
  and reflection formula for `i < n`.
* `TauCeti.chebyshevRoot`: the Chebyshev points of the first kind.
* `TauCeti.eval_T_real_chebyshevRoot`: for `n ≠ 0`, every `chebyshevRoot n i` is a zero of
  `T n`.
* `TauCeti.chebyshevRoot_injOn`: the points `chebyshevRoot n i`, `i < n`, are distinct.
* `TauCeti.strictAntiOn_chebyshevRoot`: for `i < n` the points `chebyshevRoot n i` decrease in `i`.
* `TauCeti.chebyshevRoot_sub_one_sub`: the points are symmetric about `0`,
  `chebyshevRoot n (n - 1 - i) = -chebyshevRoot n i` for `i < n`.
* `TauCeti.abs_chebyshevRoot_le_chebyshevRoot_zero`: `chebyshevRoot n 0` is the largest of the
  points in absolute value.
* `TauCeti.chebyshevRoot_mem_Icc`: every `chebyshevRoot n i` lies in `[-1, 1]`.
* `TauCeti.two_mul_add_one_mul_pi_div_four_mul_mem_Ioo`: for `i < n`, the half angle
  `(2 i + 1) π / (4 n)` lies in `(0, π / 2)`.
* `TauCeti.roots_T_real_eq_map_chebyshevRoot`: the roots of `T n` over `ℝ` are the points
  `chebyshevRoot n i`, `i < n`, each with multiplicity one.
* `TauCeti.sum_range_eval_T_real_chebyshevRoot`: discrete orthogonality, `T k` sums to zero over
  the points `chebyshevRoot n i`, `i < n`, for `0 < k < 2 n`.

## References

The identification of the points with the roots of `T n` comes from Mathlib's
`Polynomial.Chebyshev.roots_T_real` and `Polynomial.Chebyshev.roots_T_real_nodup` in
`Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/RootsExtrema.lean` (Yuval Filmus).
-/

public section

noncomputable section

namespace TauCeti

open Polynomial Polynomial.Chebyshev Real

/-- The Chebyshev points of the first kind: `chebyshevRoot n i = cos ((2 i + 1) π / (2 n))`.
For `i < n` these are the `n` zeros of `T n`. -/
def chebyshevRoot (n i : ℕ) : ℝ :=
  cos ((2 * i + 1) * π / (2 * n))

/-- The defining formula of `chebyshevRoot`. -/
@[simp]
theorem chebyshevRoot_def (n i : ℕ) :
    chebyshevRoot n i = cos ((2 * i + 1) * π / (2 * n)) :=
  (rfl)

/-- Every Chebyshev point lies in `[-1, 1]`. -/
theorem chebyshevRoot_mem_Icc (n i : ℕ) : chebyshevRoot n i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [chebyshevRoot_def]
  exact cos_mem_Icc _

/-- The angle of the Chebyshev point of index `i` among `n` points, for `i < n`. -/
def chebyshevRootAngle (n i : ℕ) : ℝ :=
  (2 * i + 1) * π / (2 * n)

/-- The defining formula of `chebyshevRootAngle`. -/
@[simp low]
theorem chebyshevRootAngle_def (n i : ℕ) :
    chebyshevRootAngle n i = (2 * i + 1) * π / (2 * n) :=
  (rfl)

/-- The cosine of the Chebyshev angle of index `i` is the corresponding Chebyshev point. -/
theorem cos_chebyshevRootAngle (n i : ℕ) :
    cos (chebyshevRootAngle n i) = chebyshevRoot n i := by
  rw [chebyshevRootAngle_def, chebyshevRoot_def]

/-- Every node angle is at least half a mesh width from both ends of `[0, π]`. -/
theorem chebyshevRootAngle_mem_Icc {n i : ℕ} (hi : i < n) :
    chebyshevRootAngle n i ∈ Set.Icc (π / (2 * n)) (π - π / (2 * n)) := by
  rw [chebyshevRootAngle_def]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  constructor
  · gcongr
    nlinarith [pi_pos]
  · field_simp
    nlinarith [pi_pos]

/-- Reversing the node indices reflects the Chebyshev angles about `π / 2`. -/
theorem chebyshevRootAngle_reflect {n i : ℕ} (hi : i < n) :
    chebyshevRootAngle n (n - 1 - i) = π - chebyshevRootAngle n i := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [chebyshevRootAngle_def, Nat.cast_sub (by omega : i ≤ n - 1),
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  field_simp
  ring

/-- For `i < n`, the angle `(2 i + 1) π / (4 n)`, half the angle of the Chebyshev point
`chebyshevRoot n i`, lies in `(0, π / 2)`. -/
theorem two_mul_add_one_mul_pi_div_four_mul_mem_Ioo {n i : ℕ} (hi : i < n) :
    (2 * i + 1) * π / (4 * n) ∈ Set.Ioo 0 (π / 2) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hin : (2 * i + 1 : ℝ) < 2 * n := by exact_mod_cast (by omega : 2 * i + 1 < 2 * n)
  refine ⟨div_pos (by positivity) (by linarith), ?_⟩
  rw [div_lt_div_iff₀ (by linarith) two_pos]
  nlinarith [pi_pos]

/-- The Chebyshev points `chebyshevRoot n i`, `i < n`, are distinct. -/
theorem chebyshevRoot_injOn (n : ℕ) : Set.InjOn (chebyshevRoot n) (Finset.range n) := by
  rw [funext (chebyshevRoot_def n)]
  exact (Finset.range n).nodup_map_iff_injOn.mp (roots_T_real_nodup n)

/-- The Chebyshev points `chebyshevRoot n i`, `i < n`, are strictly decreasing in `i`. -/
theorem strictAntiOn_chebyshevRoot (n : ℕ) : StrictAntiOn (chebyshevRoot n) (Finset.range n) := by
  have hmem {i : ℕ} (hi : i < n) : (2 * i + 1) * π / (2 * n) ∈ Set.Icc 0 π := by
    obtain ⟨h₀, h₁⟩ := two_mul_add_one_mul_pi_div_four_mul_mem_Ioo hi
    have h : (2 * i + 1) * π / (2 * n) = 2 * ((2 * i + 1) * π / (4 * n)) := by ring
    constructor <;> linarith
  intro i hi j hj hij
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [chebyshevRoot_def, chebyshevRoot_def]
  refine strictAntiOn_cos (hmem hi) (hmem hj) ?_
  gcongr

/-- The Chebyshev points `chebyshevRoot n i`, `i < n`, are symmetric about `0`: reversing their
order changes their sign. -/
theorem chebyshevRoot_sub_one_sub {n i : ℕ} (hi : i < n) :
    chebyshevRoot n (n - 1 - i) = -chebyshevRoot n i := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((n - 1 - i : ℕ) : ℝ) = n - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [chebyshevRoot_def, chebyshevRoot_def, ← cos_pi_sub, hcast]
  congr 1
  field_simp
  ring

/-- The roots of `T n` over `ℝ` are the Chebyshev points `chebyshevRoot n i`, `i < n`, each with
multiplicity one. -/
theorem roots_T_real_eq_map_chebyshevRoot (n : ℕ) :
    (T ℝ n).roots = (Multiset.range n).map (chebyshevRoot n) := by
  rw [roots_T_real, ← funext (chebyshevRoot_def n),
    Finset.image_val_of_injOn (chebyshevRoot_injOn n), Finset.range_val]

/-- For `n ≠ 0`, every Chebyshev point `chebyshevRoot n i` is a zero of `T n`. -/
theorem eval_T_real_chebyshevRoot {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    (T ℝ n).eval (chebyshevRoot n i) = 0 := by
  rw [chebyshevRoot_def, T_real_cos, cos_eq_zero_iff]
  refine ⟨i, ?_⟩
  field_simp
  push_cast
  ring

/-- The Chebyshev point `chebyshevRoot n 0 = cos (π / (2 n))` is the largest in absolute value. -/
theorem abs_chebyshevRoot_le_chebyshevRoot_zero (n i : ℕ) :
    |chebyshevRoot n i| ≤ chebyshevRoot n 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- Every `chebyshevRoot n i` is a root of `T n`, hence one of the points with index below `n`.
  have hroot : chebyshevRoot n i ∈ (T ℝ n).roots := by
    rw [mem_roots (T_ne_zero ℝ n)]
    exact eval_T_real_chebyshevRoot hn i
  rw [roots_T_real_eq_map_chebyshevRoot, Multiset.mem_map] at hroot
  obtain ⟨j, hj, hji⟩ := hroot
  rw [Multiset.mem_range] at hj
  have hle {k : ℕ} (hk : k < n) : chebyshevRoot n k ≤ chebyshevRoot n 0 :=
    (strictAntiOn_chebyshevRoot n).antitoneOn (by simpa using hn.bot_lt) (by simpa using hk)
      k.zero_le
  rw [← hji, abs_le', ← chebyshevRoot_sub_one_sub hj]
  exact ⟨hle hj, hle (by omega)⟩

/-- **Discrete orthogonality of the Chebyshev polynomials.** For `0 < k < 2 n`, the values of
`T k` at the `n` Chebyshev points `chebyshevRoot n i`, `i < n`, sum to zero. -/
theorem sum_range_eval_T_real_chebyshevRoot {n k : ℕ} (hk₀ : k ≠ 0) (hk : k < 2 * n) :
    ∑ i ∈ Finset.range n, (T ℝ k).eval (chebyshevRoot n i) = 0 := by
  -- With `θ = k π / (2 n)`, `2 sin θ · T k (chebyshevRoot n i) = sin ((2 i + 2) θ) - sin (2 i θ)`
  -- telescopes to `sin (k π) = 0`, and `sin θ ≠ 0` since `0 < θ < π`.
  set θ := k * π / (2 * n) with hθ
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsin : sin θ ≠ 0 := by
    refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [hθ, div_lt_iff₀ (by positivity)]
    have : (k : ℝ) < 2 * n := by exact_mod_cast hk
    nlinarith [pi_pos]
  have hterm (i : ℕ) : 2 * sin θ * (T ℝ k).eval (chebyshevRoot n i) =
      sin ((2 * (i + 1 : ℕ)) * θ) - sin ((2 * i) * θ) := by
    rw [chebyshevRoot_def, T_real_cos, two_mul_sin_mul_cos, sub_eq_neg_add _ (sin _),
      ← sin_neg]
    congr 2 <;> · rw [hθ]; push_cast; field_simp; ring
  refine (mul_eq_zero_iff_left (mul_ne_zero two_ne_zero hsin)).mp ?_
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Finset.sum_range_sub (fun i : ℕ ↦ sin ((2 * i) * θ)), hθ]
  push_cast
  rw [show 2 * n * (k * π / (2 * n)) = (k : ℕ) * π by field_simp, sin_nat_mul_pi]
  simp

end TauCeti
