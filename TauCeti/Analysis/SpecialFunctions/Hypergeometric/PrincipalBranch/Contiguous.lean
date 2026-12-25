/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous

/-!
# Gauss's contiguous relations on the principal branch

The three-term relations of DLMF §15.5(ii) generate recurrences for integer shifts of the
parameters. In regularized form they involve no division and remain valid at the poles of
`Gamma`. They also hold off the cut plane, where all three functions vanish.

We continue the disk identities of
`TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous` in the argument.
We also derive six contiguous relations from the parameter shifts in `PrincipalBranch.Basic`.
See also Andrews, Askey and Roy, *Special Functions*, §2.5.
-/

public section

namespace Complex

local notation "𝐅" => regularizedGaussHypergeometric

private theorem contiguous_of_disk {a b c d e f g h i : ℂ} {p q r : ℂ → ℂ}
    (ha : ∀ z : ℂ, 1 - z ∈ slitPlane →
      AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧ AnalyticAt ℂ r z)
    (hd : ∀ z : ℂ, ‖z‖ < 1 →
      p z * regularizedGaussHGFun a b c z + q z * regularizedGaussHGFun d e f z +
        r z * regularizedGaussHGFun g h i z = 0) :
    ∀ z, p z * 𝐅 a b c z + q z * 𝐅 d e f z + r z * 𝐅 g h i z = 0 := by
  intro z
  by_cases hz : 1 - z ∈ slitPlane
  · refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
      (f := fun w => p w * 𝐅 a b c w + q w * 𝐅 d e f w + r w * 𝐅 g h i w)
      (g := fun _ => 0) ?_ analyticOnNhd_const ?_ hz
    · intro w hw
      obtain ⟨hp, hq, hr⟩ := ha w hw
      have hol (x y t : ℂ) := analyticOnNhd_regularizedGaussHypergeometric x y t w hw
      fun_prop
    · intro w hw
      have hball := mem_ball_zero_iff.mp hw
      simpa only [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hball] using
        hd w hball
  · simp [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz]

/-- DLMF 15.5.11 for the regularized principal branch. -/
theorem regularizedGaussHypergeometric_contiguous_15_5_11 (a b c z : ℂ) :
    (c - a) * 𝐅 (a - 1) b c z +
      (2 * a - c + (b - a) * z) * 𝐅 a b c z +
      a * (z - 1) * 𝐅 (a + 1) b c z = 0 := by
  revert z
  apply contiguous_of_disk
  · intro w _
    exact ⟨by fun_prop, by fun_prop, by fun_prop⟩
  · intro w hw
    exact regularizedGaussHGFun_contiguous_15_5_11 a b c hw

/-- DLMF 15.5.12 for the regularized principal branch. -/
theorem regularizedGaussHypergeometric_contiguous_15_5_12 (a b c z : ℂ) :
    (b - a) * 𝐅 a b c z + a * 𝐅 (a + 1) b c z -
      b * 𝐅 a (b + 1) c z = 0 := by
  simp only [sub_eq_add_neg, ← neg_mul]
  revert z
  apply contiguous_of_disk
  · intro w _
    exact ⟨by fun_prop, by fun_prop, by fun_prop⟩
  · intro w hw
    simpa only [sub_eq_add_neg, neg_mul, one_mul] using
      regularizedGaussHGFun_contiguous_15_5_12 a b c hw

/-- DLMF 15.5.13 for the regularized principal branch. -/
theorem regularizedGaussHypergeometric_contiguous_15_5_13 (a b c z : ℂ) :
    (c - a - b) * 𝐅 a b c z +
      a * (1 - z) * 𝐅 (a + 1) b c z -
      (c - b) * 𝐅 a (b - 1) c z = 0 := by
  simp only [sub_eq_add_neg, ← neg_mul]
  revert z
  apply contiguous_of_disk
  · intro w _
    exact ⟨by fun_prop, by fun_prop, by fun_prop⟩
  · intro w hw
    simpa only [sub_eq_add_neg, neg_mul, one_mul] using
      regularizedGaussHGFun_contiguous_15_5_13 a b c hw

/-- DLMF 15.5.14 for the regularized principal branch. -/
theorem regularizedGaussHypergeometric_contiguous_15_5_14 (a b c z : ℂ) :
    (a + (b - c) * z) * 𝐅 a b c z -
      a * (1 - z) * 𝐅 (a + 1) b c z +
      (c - a) * (c - b) * z * 𝐅 a b (c + 1) z = 0 := by
  simp only [sub_eq_add_neg, ← neg_mul]
  revert z
  apply contiguous_of_disk
  · intro w _
    exact ⟨by fun_prop, by fun_prop, by fun_prop⟩
  · intro w hw
    simpa only [sub_eq_add_neg, neg_mul, one_mul] using
      regularizedGaussHGFun_contiguous_15_5_14 a b c hw

/-- DLMF 15.5.16 for the regularized principal branch. -/
theorem regularizedGaussHypergeometric_contiguous_15_5_16 (a b c z : ℂ) :
    (1 - z) * 𝐅 a b c z - 𝐅 (a - 1) b c z +
      (c - b) * z * 𝐅 a b (c + 1) z = 0 := by
  rw [← one_mul (𝐅 (a - 1) b c z)]
  simp only [sub_eq_add_neg, ← neg_mul]
  revert z
  apply contiguous_of_disk
  · intro w _
    exact ⟨by fun_prop, by fun_prop, by fun_prop⟩
  · intro w hw
    simpa only [sub_eq_add_neg, neg_mul, one_mul] using
      regularizedGaussHGFun_contiguous_15_5_16 a b c hw

/-- DLMF 15.5.17 for the regularized principal branch. -/
theorem regularizedGaussHypergeometric_contiguous_15_5_17 (a b c z : ℂ) :
    (a - 1 + (b + 1 - c) * z) * 𝐅 a b c z +
      (c - a) * 𝐅 (a - 1) b c z -
      (1 - z) * 𝐅 a b (c - 1) z = 0 := by
  simp only [sub_eq_add_neg, ← neg_mul]
  revert z
  apply contiguous_of_disk
  · intro w _
    exact ⟨by fun_prop, by fun_prop, by fun_prop⟩
  · intro w hw
    simpa only [sub_eq_add_neg, neg_mul, one_mul] using
      regularizedGaussHGFun_contiguous_15_5_17 a b c hw

/-- DLMF 15.5.18 for the regularized principal branch. -/
theorem regularizedGaussHypergeometric_contiguous_15_5_18 (a b c z : ℂ) :
    (z - 1) * 𝐅 a b (c - 1) z +
      (c - 1 - (2 * c - a - b - 1) * z) * 𝐅 a b c z +
      (c - a) * (c - b) * z * 𝐅 a b (c + 1) z = 0 := by
  revert z
  apply contiguous_of_disk
  · intro w _
    exact ⟨by fun_prop, by fun_prop, by fun_prop⟩
  · intro w hw
    exact regularizedGaussHGFun_contiguous_15_5_18 a b c hw

/-! ### Elimination of the derivative

On the cut plane, the derivative of `𝐅(a, b; c; ·)` is `a b 𝐅(a + 1, b + 1; c + 1; ·)`.
The following relations express it, after multiplication by `z`, `1 - z` or `z (1 - z)`, through
`𝐅(a, b; c; z)` and one function with shifted parameters. -/

/-- On the cut plane, the left side is `z` times the derivative of `𝐅(a, b; c; ·)`.
This relation eliminates it through `𝐅(a, b; c - 1; z)`. -/
theorem regularizedGaussHypergeometric_contiguous_c_sub_one (a b c z : ℂ) :
    z * (a * b * 𝐅 (a + 1) (b + 1) (c + 1) z) =
      𝐅 a b (c - 1) z -
        (c - 1) * 𝐅 a b c z := by
  have hc := regularizedGaussHypergeometric_shift_c a b (c - 1) z
  rw [sub_add_cancel] at hc
  linear_combination a * regularizedGaussHypergeometric_shift_a a b c z - hc

/-- On the cut plane, the left side is `1 - z` times the derivative of `𝐅(a, b; c; ·)`.
This relation eliminates it through `𝐅(a + 1, b; c + 1; z)`. -/
theorem regularizedGaussHypergeometric_contiguous_a_add_one_c_add_one (a b c z : ℂ) :
    (1 - z) * (a * b * 𝐅 (a + 1) (b + 1) (c + 1) z) =
      a * 𝐅 a b c z -
        a * (c - b) * 𝐅 (a + 1) b (c + 1) z := by
  linear_combination -a * regularizedGaussHypergeometric_shift_a a b c z -
    a * regularizedGaussHypergeometric_shift_c_right (a + 1) b c z

/-- On the cut plane, the left side is `1 - z` times the derivative of `𝐅(a, b; c; ·)`.
This relation eliminates it through `𝐅(a, b; c + 1; z)`. -/
theorem regularizedGaussHypergeometric_contiguous_c_add_one (a b c z : ℂ) :
    (1 - z) * (a * b * 𝐅 (a + 1) (b + 1) (c + 1) z) =
      (c - a) * (c - b) * 𝐅 a b (c + 1) z +
        (a + b - c) * 𝐅 a b c z := by
  linear_combination regularizedGaussHypergeometric_contiguous_a_add_one_c_add_one a b c z +
    (c - b) * regularizedGaussHypergeometric_shift_c a b c z

/-- On the cut plane, the left side is `z (1 - z)` times the derivative of `𝐅(a, b; c; ·)`.
This relation eliminates it through `𝐅(a - 1, b; c - 1; z)`. -/
theorem regularizedGaussHypergeometric_contiguous_a_sub_one_c_sub_one (a b c z : ℂ) :
    z * (1 - z) * (a * b * 𝐅 (a + 1) (b + 1) (c + 1) z) =
      𝐅 (a - 1) b (c - 1) z -
        (c - 1 - b * z) * 𝐅 a b c z := by
  have ha := regularizedGaussHypergeometric_shift_a (a - 1) b (c - 1) z
  have hc := regularizedGaussHypergeometric_shift_c_right a b (c - 1) z
  simp only [sub_add_cancel] at ha hc
  linear_combination
    (1 - z) * regularizedGaussHypergeometric_contiguous_c_sub_one a b c z - ha - z * hc

/-- On the cut plane, the left side is `z (1 - z)` times the derivative of `𝐅(a, b; c; ·)`.
This relation eliminates it through `𝐅(a - 1, b - 1; c - 1; z)`. -/
theorem regularizedGaussHypergeometric_contiguous_a_sub_one_b_sub_one_c_sub_one (a b c z : ℂ) :
    z * (1 - z) * (a * b * 𝐅 (a + 1) (b + 1) (c + 1) z) =
      𝐅 (a - 1) (b - 1) (c - 1) z -
        (c - 1 - (a + b - 1) * z) * 𝐅 a b c z := by
  have hb := regularizedGaussHypergeometric_shift_b (a - 1) (b - 1) (c - 1) z
  simp only [sub_add_cancel] at hb
  linear_combination regularizedGaussHypergeometric_contiguous_a_sub_one_c_sub_one a b c z - hb

/-- On the cut plane, the left side is `z (1 - z)` times the derivative of `𝐅(a, b; c; ·)`.
This relation eliminates it through `𝐅(a - 1, b; c; z)`. -/
theorem regularizedGaussHypergeometric_contiguous_a_sub_one (a b c z : ℂ) :
    z * (1 - z) * (a * b * 𝐅 (a + 1) (b + 1) (c + 1) z) =
      (c - a) * 𝐅 (a - 1) b c z -
        (c - a - b * z) * 𝐅 a b c z := by
  have hc := regularizedGaussHypergeometric_shift_c (a - 1) b (c - 1) z
  simp only [sub_add_cancel] at hc
  linear_combination regularizedGaussHypergeometric_contiguous_a_sub_one_c_sub_one a b c z + hc

end Complex
