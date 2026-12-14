/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The `ℓ²` norm of a real function

This file defines the `ℓ²` norm `TauCeti.l2Norm f = √(∑' x, f x ^ 2)` of a real function on an
arbitrary index type and proves its basic properties:

* `TauCeti.l2Norm_coe_lp`: for an element of Mathlib's space `ℓ²(ι, ℝ)` it is the norm there;
* `TauCeti.l2Norm_smul`, `TauCeti.l2Norm_neg` and `TauCeti.l2Norm_eq_zero_iff`: it is absolutely
  homogeneous, and for functions with summable squares it vanishes only at `0`;
* `TauCeti.l2Norm_add_le`: the triangle inequality `‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂` for functions with
  summable squares, whose sum again has summable squares (`TauCeti.summable_add_sq`);
* `TauCeti.abs_tsum_mul_le_l2Norm_mul_l2Norm`: the Cauchy–Schwarz inequality
  `|∑' x, f x * g x| ≤ ‖f‖₂ ‖g‖₂`, and its squared form `TauCeti.sq_tsum_mul_le`.

Working with `l2Norm` on plain functions rather than with elements of `lp` lets the statements
about it be applied to functions such as convolutions without first packaging them as elements of
`ℓ²`; the Cauchy–Schwarz inequality is proved through Mathlib's inner product on `ℓ²`.
-/

public section

namespace TauCeti

variable {ι : Type*}

/-- The `ℓ²` norm `‖f‖₂ = √(∑' x, f x ^ 2)` of a real function. If the squares of `f` are not
summable, the sum is `0` by convention and so is `l2Norm f`; the statements about it assume summable
squares. For such `f` it is the norm of `f` in Mathlib's space `ℓ²(ι, ℝ)`
(`TauCeti.l2Norm_coe_lp`). -/
noncomputable def l2Norm (f : ι → ℝ) : ℝ :=
  √(∑' x, f x ^ 2)

theorem l2Norm_def (f : ι → ℝ) : l2Norm f = √(∑' x, f x ^ 2) :=
  (rfl)

theorem l2Norm_nonneg (f : ι → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

@[simp]
theorem sq_l2Norm (f : ι → ℝ) : l2Norm f ^ 2 = ∑' x, f x ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- The `ℓ²` norm of an element of Mathlib's space `ℓ²(ι, ℝ)` is its norm there. -/
@[simp]
theorem l2Norm_coe_lp (f : lp (fun _ : ι ↦ ℝ) 2) : l2Norm ⇑f = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp), l2Norm_def, Real.sqrt_eq_rpow]
  simp

@[simp]
theorem l2Norm_zero : l2Norm (0 : ι → ℝ) = 0 := by
  simp [l2Norm_def]

/-- The `ℓ²` norm is absolutely homogeneous: `‖c • f‖₂ = |c| ‖f‖₂`. -/
@[simp]
theorem l2Norm_smul (c : ℝ) (f : ι → ℝ) : l2Norm (c • f) = |c| * l2Norm f := by
  simp only [l2Norm_def, Pi.smul_apply, smul_eq_mul, mul_pow, tsum_mul_left]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

@[simp]
theorem l2Norm_neg (f : ι → ℝ) : l2Norm (-f) = l2Norm f := by
  simp [l2Norm_def]

/-- A function with summable squares has `ℓ²` norm `0` only if it is `0`. -/
theorem l2Norm_eq_zero_iff {f : ι → ℝ} (hf : Summable fun x ↦ f x ^ 2) :
    l2Norm f = 0 ↔ f = 0 := by
  rw [l2Norm_def, Real.sqrt_eq_zero (tsum_nonneg fun _ ↦ sq_nonneg _), ← hf.hasSum_iff,
    hasSum_zero_iff_of_nonneg fun _ ↦ sq_nonneg _]
  simp [funext_iff]

/-- A function with summable squares has positive `ℓ²` norm if and only if it is nonzero. -/
theorem l2Norm_pos_iff {f : ι → ℝ} (hf : Summable fun x ↦ f x ^ 2) : 0 < l2Norm f ↔ f ≠ 0 := by
  rw [(l2Norm_nonneg f).lt_iff_ne', Ne, Ne, l2Norm_eq_zero_iff hf]

/-- A function with summable squares is an element of `ℓ²(ι, ℝ)`. -/
private theorem memℓp_two_of_summable_sq {u : ι → ℝ} (hu : Summable fun x ↦ u x ^ 2) :
    Memℓp u 2 :=
  memℓp_gen (by simpa using hu)

/-- The sum of two functions with summable squares has summable squares. -/
theorem summable_add_sq {f g : ι → ℝ} (hf : Summable fun x ↦ f x ^ 2)
    (hg : Summable fun x ↦ g x ^ 2) : Summable fun x ↦ (f x + g x) ^ 2 :=
  ((hf.add hg).mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun _ ↦ add_sq_le

/-- **The triangle inequality** for the `ℓ²` norm of functions with summable squares:
`‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂`. -/
theorem l2Norm_add_le {f g : ι → ℝ} (hf : Summable fun x ↦ f x ^ 2)
    (hg : Summable fun x ↦ g x ^ 2) : l2Norm (f + g) ≤ l2Norm f + l2Norm g := by
  -- This is the triangle inequality in the normed space `ℓ²(ι, ℝ)`.
  have h := norm_add_le (⟨f, memℓp_two_of_summable_sq hf⟩ : lp (fun _ : ι ↦ ℝ) 2)
    ⟨g, memℓp_two_of_summable_sq hg⟩
  rwa [← l2Norm_coe_lp, ← l2Norm_coe_lp, ← l2Norm_coe_lp, lp.coeFn_add] at h

/-- Reindexing a function by a bijection does not change its `ℓ²` norm. -/
theorem l2Norm_comp_equiv {κ : Type*} (f : ι → ℝ) (e : κ ≃ ι) : l2Norm (f ∘ e) = l2Norm f := by
  simp only [l2Norm_def, Function.comp_apply, e.tsum_eq fun x ↦ f x ^ 2]

/-- Each value of a function with summable squares is bounded by its `ℓ²` norm. -/
theorem abs_le_l2Norm {f : ι → ℝ} (hf : Summable fun x ↦ f x ^ 2) (x : ι) : |f x| ≤ l2Norm f := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hf.le_tsum x fun _ _ ↦ sq_nonneg _)

/-- **The Cauchy–Schwarz inequality** for real functions with summable squares:
`|∑' x, f x * g x| ≤ ‖f‖₂ ‖g‖₂`. -/
theorem abs_tsum_mul_le_l2Norm_mul_l2Norm {f g : ι → ℝ} (hf : Summable fun x ↦ f x ^ 2)
    (hg : Summable fun x ↦ g x ^ 2) : |∑' x, f x * g x| ≤ l2Norm f * l2Norm g := by
  -- This is the Cauchy–Schwarz inequality in the Hilbert space `ℓ²(ι, ℝ)`.
  have h := abs_real_inner_le_norm (⟨f, memℓp_two_of_summable_sq hf⟩ : lp (fun _ : ι ↦ ℝ) 2)
    ⟨g, memℓp_two_of_summable_sq hg⟩
  rw [lp.inner_eq_tsum, ← l2Norm_coe_lp, ← l2Norm_coe_lp] at h
  simpa [Real.inner_apply, mul_comm] using h

/-- **The Cauchy–Schwarz inequality** in squared form, for real functions with summable squares:
`(∑' x, f x * g x) ^ 2 ≤ (∑' x, f x ^ 2) * ∑' x, g x ^ 2`. -/
theorem sq_tsum_mul_le {f g : ι → ℝ} (hf : Summable fun x ↦ f x ^ 2)
    (hg : Summable fun x ↦ g x ^ 2) :
    (∑' x, f x * g x) ^ 2 ≤ (∑' x, f x ^ 2) * ∑' x, g x ^ 2 := by
  rw [← sq_l2Norm f, ← sq_l2Norm g, ← mul_pow]
  exact sq_le_sq' (neg_le_of_abs_le (abs_tsum_mul_le_l2Norm_mul_l2Norm hf hg))
    (le_of_abs_le (abs_tsum_mul_le_l2Norm_mul_l2Norm hf hg))

end TauCeti
