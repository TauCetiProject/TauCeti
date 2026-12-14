/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Normed.Module.Normalize

/-!
# Unit normals to graphs with Lipschitz derivative

For the graph `(φ w, w)`, the unit normal pointing below the graph is the normalization
of `(-1, ∇φ w)`. A Lipschitz bound on the derivative controls both the variation of this
normal and the quadratic error in approximating the graph by its tangent plane.
-/

public section

open Set Metric InnerProductSpace NormedSpace TauCeti
open scoped RealInnerProductSpace Gradient NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Taylor's estimate on a graph**: on the graph of `φ` over a convex set `s` on which `Dφ` is
`K`-Lipschitz, the unit vector in the direction `(-1, ∇φ)` at `p` is orthogonal to the chord
`p - q` up to `K ‖p - q‖²`. -/
theorem Convex.abs_inner_normalize_toLp_neg_one_gradient_sub_le
    {φ : E → ℝ} {s : Set E} (hs : Convex ℝ s)
    (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w) {K : ℝ≥0} (hK : LipschitzOnWith K (fderiv ℝ φ) s)
    {p q : WithLp 2 (ℝ × E)} (hp : p.snd ∈ s) (hq : q.snd ∈ s) (hpφ : p.fst = φ p.snd)
    (hqφ : q.fst = φ q.snd) :
    |⟪normalize (WithLp.toLp 2 ((-1 : ℝ), ∇ φ p.snd)), p - q⟫| ≤ K * ‖p - q‖ ^ 2 := by
  set u := WithLp.toLp 2 ((-1 : ℝ), ∇ φ p.snd)
  set d := q.snd - p.snd
  have hu : 1 ≤ ‖u‖ := by simpa [u] using WithLp.norm_fst_le (x := u)
  have htaylor : |φ q.snd - φ p.snd - fderiv ℝ φ p.snd d| ≤ K * ‖d‖ * ‖d‖ := by
    have h := hK.holderOnWith.norm_image_sub_sub_le_of_hasFDerivWithinAt
      (fun w hw ↦ (hφ w hw).hasFDerivAt.hasFDerivWithinAt) (x := p.snd) (w := d)
      (hs.segment_subset hp (by simpa [d] using hq))
    -- `h` bounds by `K ‖d‖ ^ (1 + 1)` at `p.snd + d = q.snd`.
    simpa [d, Real.norm_eq_abs, one_add_one_eq_two, sq, mul_assoc] using h
  have hinner : ⟪u, p - q⟫ = φ q.snd - φ p.snd - fderiv ℝ φ p.snd d := by
    simp only [u, d, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst,
      WithLp.sub_snd]
    rw [hpφ, hqφ, inner_gradient_left, Real.inner_apply, ← neg_sub q.snd p.snd, map_neg]
    ring
  have hd : ‖d‖ ≤ ‖p - q‖ := by
    rw [norm_sub_rev, ← WithLp.sub_snd]
    exact WithLp.norm_snd_le (x := p - q)
  simp only [NormedSpace.normalize, real_inner_smul_left, hinner, abs_mul, abs_inv, abs_norm]
  calc ‖u‖⁻¹ * |φ q.snd - φ p.snd - fderiv ℝ φ p.snd d| ≤ 1 * (K * ‖d‖ * ‖d‖) :=
        mul_le_mul (inv_le_one_of_one_le₀ hu) htaylor (abs_nonneg _) zero_le_one
    _ ≤ K * ‖p - q‖ ^ 2 := by
        rw [one_mul, mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) K.coe_nonneg

/-- On a set where `Dφ` is `K`-Lipschitz, the unit vector in the direction `(-1, ∇φ)` is
`2 K`-Lipschitz. -/
theorem LipschitzOnWith.norm_normalize_toLp_neg_one_gradient_sub_le
    {φ : E → ℝ} {s : Set E} {K : ℝ≥0}
    (hK : LipschitzOnWith K (fderiv ℝ φ) s) {w w' : E} (hw : w ∈ s) (hw' : w' ∈ s) :
    ‖normalize (WithLp.toLp 2 ((-1 : ℝ), ∇ φ w)) - normalize (WithLp.toLp 2 ((-1 : ℝ), ∇ φ w'))‖
      ≤ 2 * K * ‖w - w'‖ := by
  set u := WithLp.toLp 2 ((-1 : ℝ), ∇ φ w)
  set v := WithLp.toLp 2 ((-1 : ℝ), ∇ φ w')
  have hu : 1 ≤ ‖u‖ := by simpa [u] using WithLp.norm_fst_le (x := u)
  have hv : 1 ≤ ‖v‖ := by simpa [v] using WithLp.norm_fst_le (x := v)
  have hu0 : u ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hu)
  have hv0 : v ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hv)
  have hvu : ‖v - u‖ = ‖fderiv ℝ φ w' - fderiv ℝ φ w‖ := by
    -- `∇ φ = (toDual ℝ E).symm ∘ fderiv ℝ φ` by definition, and `toDual` is an isometry.
    simp [u, v, WithLp.prod_norm_eq_of_L2, gradient, ← map_sub]
  have hd := norm_mul_dist_sphereDirection_le ⟨normalize u, mem_sphere_zero_iff_norm.2
    (norm_normalize hu0)⟩ v u
  rw [Subtype.dist_eq, dist_eq_norm, coe_sphereDirection_of_ne_zero _ hv0,
    coe_sphereDirection_of_ne_zero _ hu0, hvu] at hd
  calc ‖normalize u - normalize v‖ ≤ ‖u‖ * ‖normalize v - normalize u‖ := by
        rw [norm_sub_rev]
        exact le_mul_of_one_le_left (norm_nonneg _) hu
    _ ≤ 2 * ‖fderiv ℝ φ w' - fderiv ℝ φ w‖ := hd
    _ ≤ 2 * K * ‖w - w'‖ := by
        rw [mul_assoc, norm_sub_rev w w']
        exact mul_le_mul_of_nonneg_left (hK.norm_sub_le hw' hw) zero_le_two
