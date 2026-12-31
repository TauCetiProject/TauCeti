/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The factor between two proportional Riemannian metrics

Let `g` and `g'` be Riemannian metrics on a vector bundle whose quadratic forms on the fibre over
`b` satisfy `g' = c g` for a real number `c`. No sign of `c` is assumed. If the fibre is nonzero,
then `c` is positive (`Bundle.ContMDiffRiemannianMetric.pos_of_inner_eq_mul`), and in every case
`g = c⁻¹ g'` on that fibre (`Bundle.ContMDiffRiemannianMetric.inner_eq_inv_mul_of_inner_eq_mul`).

So metrics with `g' = c g` on a fibre for some `c ≤ 0` exist only when that fibre, and the model
fibre, are zero (`Bundle.ContMDiffRiemannianMetric.subsingleton_of_inner_eq_smul_of_nonpos`,
`Bundle.ContMDiffRiemannianMetric.finrank_eq_zero_of_inner_eq_smul_of_nonpos`).
-/

public section

open scoped Manifold ContDiff

namespace Bundle.ContMDiffRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n n' : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {g : ContMDiffRiemannianMetric IB n F E} {g' : ContMDiffRiemannianMetric IB n' F E}
  {b : B} {c : ℝ}

/-- If `g' = c g` on a nonzero fibre, then `c` is positive. -/
theorem pos_of_inner_eq_mul [Nontrivial (E b)]
    (h : ∀ v : E b, g'.inner b v v = c * g.inner b v v) : 0 < c := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E b)
  exact pos_of_mul_pos_left (h v ▸ g'.pos b v hv) (g.pos b v hv).le

/-- If `g' = c g` on a fibre, then `g = c⁻¹ g'` on that fibre. If `c = 0`, the fibre is zero. -/
theorem inner_eq_inv_mul_of_inner_eq_mul
    (h : ∀ v : E b, g'.inner b v v = c * g.inner b v v) (v : E b) :
    g.inner b v v = c⁻¹ * g'.inner b v v := by
  by_cases hv : v = 0
  · simp [hv]
  have : Nontrivial (E b) := nontrivial_of_ne v 0 hv
  rw [h, inv_mul_cancel_left₀ (pos_of_inner_eq_mul h).ne']

/-- If two bundle metrics satisfy `g' = c g` on the fibre over a point `b` for some `c ≤ 0`, then
that fibre is zero. -/
theorem subsingleton_of_inner_eq_smul_of_nonpos (h : g'.inner b = c • g.inner b) (hc : c ≤ 0) :
    Subsingleton (E b) := by
  by_contra hb
  have : Nontrivial (E b) := not_subsingleton_iff_nontrivial.mp hb
  exact (pos_of_inner_eq_mul (g := g) (g' := g') fun v : E b ↦ by simp [h]).not_ge hc

/-- If two bundle metrics satisfy `g' = c g` on the fibre over a point `b` for some `c ≤ 0`, then
the model fibre `F` is zero-dimensional. -/
theorem finrank_eq_zero_of_inner_eq_smul_of_nonpos (h : g'.inner b = c • g.inner b) (hc : c ≤ 0) :
    Module.finrank ℝ F = 0 := by
  have := subsingleton_of_inner_eq_smul_of_nonpos h hc
  rw [← ((trivializationAt F E b).linearEquivAt ℝ b
    (FiberBundle.mem_baseSet_trivializationAt' b)).finrank_eq]
  exact Module.finrank_zero_of_subsingleton

end Bundle.ContMDiffRiemannianMetric
