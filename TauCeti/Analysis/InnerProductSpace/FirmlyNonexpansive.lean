/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Normed.Group.FirmlyNonexpansive
import Mathlib.Tactic.TFAE

/-!
# Firm nonexpansiveness in inner product spaces

For use with resolvents, `FirmlyNonexpansiveOn.iff_norm_sub_sq_le_re_inner` bounds the squared
output distance, and `FirmlyNonexpansiveOn.iff_re_inner_sub_sub_nonneg` expresses monotonicity of
the relation with pairs `(T x, x - T x)` using the real part of the inner product.
`FirmlyNonexpansiveOn.iff_lipschitzOnWith_reflection` characterizes firm nonexpansiveness by
nonexpansiveness of the reflection. `TauCeti.firmlyNonexpansiveOn_tfae` collects these
characterizations, together with firm nonexpansiveness of the residual map, into one list of
equivalent conditions (Bauschke–Combettes, Proposition 4.4).

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Proposition 4.4, p. 70.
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

/-- The characterizations of firm nonexpansiveness on a set `s`: `T` is firmly nonexpansive on
`s`, iff its residual map `x ↦ x - T x` is, iff its reflection `x ↦ 2 T x - x` is nonexpansive
on `s`, iff `‖T x - T y‖² ≤ Re ⟪x - y, T x - T y⟫` on `s`, iff
`0 ≤ Re ⟪T x - T y, (x - T x) - (y - T y)⟫` on `s`. This is Bauschke–Combettes,
Proposition 4.4(i)–(v); over `ℝ` the real parts are the inner products themselves. -/
theorem firmlyNonexpansiveOn_tfae (T : E → E) (s : Set E) :
    List.TFAE [FirmlyNonexpansiveOn T s, FirmlyNonexpansiveOn (fun x ↦ x - T x) s,
      LipschitzOnWith 1 (fun x ↦ (2 : 𝕜) • T x - x) s,
      ∀ x ∈ s, ∀ y ∈ s, ‖T x - T y‖ ^ 2 ≤ RCLike.re ⟪x - y, T x - T y⟫_𝕜,
      ∀ x ∈ s, ∀ y ∈ s, 0 ≤ RCLike.re ⟪T x - T y, (x - T x) - (y - T y)⟫_𝕜] := by
  tfae_have 1 ↔ 2 := (FirmlyNonexpansiveOn_sub_iff T s).symm
  tfae_have 1 ↔ 3 := FirmlyNonexpansiveOn.iff_lipschitzOnWith_reflection T s
  tfae_have 1 ↔ 4 := FirmlyNonexpansiveOn.iff_norm_sub_sq_le_re_inner T s
  tfae_have 1 ↔ 5 := FirmlyNonexpansiveOn.iff_re_inner_sub_sub_nonneg T s
  tfae_finish

end TauCeti
