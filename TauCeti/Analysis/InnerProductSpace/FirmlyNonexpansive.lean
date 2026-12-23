/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Normed.Group.FirmlyNonexpansive

/-!
# Firm nonexpansiveness in inner product spaces

For use with resolvents, `FirmlyNonexpansiveOn.iff_norm_sub_sq_le_re_inner` bounds the squared
output distance, and `FirmlyNonexpansiveOn.iff_re_inner_sub_sub_nonneg` expresses monotonicity of
the relation with pairs `(T x, x - T x)` using the real part of the inner product.
`FirmlyNonexpansiveOn.iff_lipschitzOnWith_reflection` characterizes firm nonexpansiveness by
nonexpansiveness of the reflection. More generally, in a real inner product space,
`lipschitzOnWith_add_smul_sub` shows that the relaxation `x ↦ x + δ • (T x - x)` of an averaged
map `T` is nonexpansive; firm nonexpansiveness is the case `δ = 2`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Firm nonexpansiveness on `s` is equivalent to bounding the squared output
distance by the real part of the inner product of the input and output differences.
See Bauschke–Combettes, Proposition 4.4. -/
theorem FirmlyNonexpansiveOn.iff_norm_sub_sq_le_re_inner (T : E → E) (s : Set E) :
    FirmlyNonexpansiveOn T s ↔
      ∀ x ∈ s, ∀ y ∈ s, ‖T x - T y‖ ^ 2 ≤ RCLike.re ⟪x - y, T x - T y⟫_𝕜 := by
  rw [FirmlyNonexpansiveOn.iff_norm_sub_sq_add_le]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  rw [sub_sub_sub_comm x (T x) y (T y), norm_sub_sq (𝕜 := 𝕜) (x - y) (T x - T y)]
  constructor <;> intro h <;> linarith only [h]

/-- Firm nonexpansiveness on `s` is equivalent to monotonicity of the relation
`(T x, x - T x)` for `x ∈ s`: the real part of the inner product of output and residual
differences is nonnegative. See Bauschke–Combettes, Proposition 4.4. -/
theorem FirmlyNonexpansiveOn.iff_re_inner_sub_sub_nonneg (T : E → E) (s : Set E) :
    FirmlyNonexpansiveOn T s ↔
      ∀ x ∈ s, ∀ y ∈ s, 0 ≤ RCLike.re ⟪T x - T y, (x - T x) - (y - T y)⟫_𝕜 := by
  rw [FirmlyNonexpansiveOn.iff_norm_sub_sq_le_re_inner (𝕜 := 𝕜)]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  rw [sub_sub_sub_comm x (T x) y (T y), inner_sub_right (T x - T y) (x - y) (T x - T y)]
  rw [map_sub, inner_self_eq_norm_sq, inner_re_symm (𝕜 := 𝕜) (x - y) (T x - T y), sub_nonneg]

/-- Firm nonexpansiveness bounds the squared output distance for each pair in the set. -/
theorem FirmlyNonexpansiveOn.norm_sub_sq_le_re_inner {T : E → E} {s : Set E}
    (h : FirmlyNonexpansiveOn T s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖T x - T y‖ ^ 2 ≤ RCLike.re ⟪x - y, T x - T y⟫_𝕜 :=
  (FirmlyNonexpansiveOn.iff_norm_sub_sq_le_re_inner (𝕜 := 𝕜) T s).mp h x hx y hy

/-- Firm nonexpansiveness gives a nonnegative real pairing of output and residual differences. -/
theorem FirmlyNonexpansiveOn.re_inner_sub_sub_nonneg {T : E → E} {s : Set E}
    (h : FirmlyNonexpansiveOn T s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    0 ≤ RCLike.re ⟪T x - T y, (x - T x) - (y - T y)⟫_𝕜 :=
  (FirmlyNonexpansiveOn.iff_re_inner_sub_sub_nonneg (𝕜 := 𝕜) T s).mp h x hx y hy

/-- A map is firmly nonexpansive on a set exactly when its reflection is nonexpansive there.
See Bauschke–Combettes, Proposition 4.4. -/
theorem FirmlyNonexpansiveOn.iff_lipschitzOnWith_reflection (T : E → E) (s : Set E) :
    FirmlyNonexpansiveOn T s ↔ LipschitzOnWith 1 (fun x ↦ (2 : 𝕜) • T x - x) s := by
  rw [FirmlyNonexpansiveOn.iff_re_inner_sub_sub_nonneg (𝕜 := 𝕜), lipschitzOnWith_iff_dist_le_mul]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsum : (T x - T y) + ((x - T x) - (y - T y)) = x - y := by abel
  have hdiff : (2 : 𝕜) • T x - x - ((2 : 𝕜) • T y - y) =
      (T x - T y) - ((x - T x) - (y - T y)) := by
    simp only [two_smul]
    abel
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hdiff, ← hsum]
  rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := 𝕜), ← sq, ← sq]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), zero_mul, sub_nonneg]

section Real

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Relaxations of averaged maps are nonexpansive** (Bauschke–Combettes, Proposition 4.35). If
`‖T x - T y‖ ^ 2 + (δ - 1) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2` for all `x, y ∈ s` and
`0 ≤ δ`, then the relaxation `x ↦ x + δ • (T x - x)` is nonexpansive on `s`. For `δ = 2` the
hypothesis is firm nonexpansiveness and the relaxation is the reflection `2 • T - id`. -/
theorem lipschitzOnWith_add_smul_sub {T : F → F} {s : Set F} {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∀ x ∈ s, ∀ y ∈ s,
      ‖T x - T y‖ ^ 2 + (δ - 1) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    LipschitzOnWith 1 (fun x ↦ x + δ • (T x - x)) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h := hT x hx y hy
  set d := (x - T x) - (y - T y)
  have hb : T x - T y = (x - y) - d := by simp only [d]; abel
  have hR : x + δ • (T x - x) - (y + δ • (T y - y)) = (x - y) - δ • d := by
    simp only [d]; module
  rw [hb, norm_sub_sq_real] at h
  rw [hR, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  -- `h` says `δ * ‖d‖ ^ 2 ≤ 2 * ⟪x - y, d⟫`.
  nlinarith [mul_le_mul_of_nonneg_left (show δ * ‖d‖ ^ 2 ≤ 2 * ⟪x - y, d⟫_ℝ by linarith) hδ]

end Real

end TauCeti
