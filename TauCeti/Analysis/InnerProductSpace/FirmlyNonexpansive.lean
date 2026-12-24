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
nonexpansiveness of the reflection. More generally, for `0 < δ`,
`lipschitzOnWith_add_smul_sub_iff` characterizes nonexpansiveness of the relaxation
`x ↦ x + δ • (T x - x)` by an averagedness inequality for `T`; firm nonexpansiveness is the case
`δ = 2`. `TauCeti.firmlyNonexpansiveOn_tfae` collects the characterizations of firm
nonexpansiveness, together with firm nonexpansiveness of the residual map, into one list of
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

/-- **Relaxations of averaged maps are nonexpansive** (Bauschke–Combettes, Proposition 4.35).
For `0 < δ`, the relaxation `x ↦ x + δ • (T x - x)` is nonexpansive on `s` exactly when
`‖T x - T y‖ ^ 2 + (δ - 1) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2` for all `x, y ∈ s`.
For `δ = 2` the right side is firm nonexpansiveness and the relaxation is the reflection
`2 • T - id` (`FirmlyNonexpansiveOn.iff_lipschitzOnWith_reflection`). -/
theorem lipschitzOnWith_add_smul_sub_iff {T : E → E} {s : Set E} {δ : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith 1 (fun x ↦ x + (δ : 𝕜) • (T x - x)) s ↔
      ∀ x ∈ s, ∀ y ∈ s,
        ‖T x - T y‖ ^ 2 + (δ - 1) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  set d := (x - T x) - (y - T y)
  have hb : T x - T y = (x - y) - d := by simp only [d]; abel
  have hR : x + (δ : 𝕜) • (T x - x) - (y + (δ : 𝕜) • (T y - y)) = (x - y) - (δ : 𝕜) • d := by
    simp only [d]; module
  rw [hb, hR, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq (𝕜 := 𝕜) (x - y) d,
    norm_sub_sq (𝕜 := 𝕜) (x - y), inner_smul_right, RCLike.re_ofReal_mul, norm_smul,
    RCLike.norm_ofReal, mul_pow, sq_abs]
  -- Both sides say `δ * ‖d‖ ^ 2 ≤ 2 * re ⟪x - y, d⟫`; the left one is scaled by `δ > 0`.
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left h hδ.le]

/-- A map is firmly nonexpansive on a set exactly when its reflection is nonexpansive there.
See Bauschke–Combettes, Proposition 4.4. -/
theorem FirmlyNonexpansiveOn.iff_lipschitzOnWith_reflection (T : E → E) (s : Set E) :
    FirmlyNonexpansiveOn T s ↔ LipschitzOnWith 1 (fun x ↦ (2 : 𝕜) • T x - x) s := by
  have hrefl : (fun x ↦ (2 : 𝕜) • T x - x) = fun x ↦ x + ((2 : ℝ) : 𝕜) • (T x - x) := by
    funext x
    rw [RCLike.ofReal_ofNat]
    module
  rw [hrefl, lipschitzOnWith_add_smul_sub_iff two_pos, FirmlyNonexpansiveOn.iff_norm_sub_sq_add_le]
  norm_num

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
