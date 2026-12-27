/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Riemannian

/-!
# Intrinsic distance comparison under diffeomorphisms

If the differential of a diffeomorphism expands every tangent vector by at least `a`, then
`Diffeomorph.mul_riemannianEDist_le` gives the same lower bound for intrinsic distances,
allowing `a = 0`. For the upper bound, see `TauCeti.Manifold.riemannianEDist_le_mul`.

Adapted from [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Manifold TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal TauCeti

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A uniform lower bound on the differential of a diffeomorphism gives the same lower bound
on intrinsic Riemannian distances, including infinite distances. -/
theorem Diffeomorph.mul_riemannianEDist_le
    (e : M ≃ₘ^1⟮I, J⟯ N) {a : ℝ≥0}
    (hl : ∀ x (v : TangentSpace I x), (a : ℝ) * ‖v‖ ≤ ‖mfderiv I J e x v‖)
    (x y : M) :
    (a : ℝ≥0∞) * riemannianEDist I x y ≤ riemannianEDist J (e x) (e y) := by
  by_cases ha : a = 0
  · simp [ha]
  have hinv (z : N) (v : TangentSpace J z) :
      ‖mfderiv J I e.symm z v‖ ≤ (↑a⁻¹ : ℝ) * ‖v‖ := by
    obtain ⟨w, hw⟩ := e.surjective z
    have hz : z = e w := hw.symm
    subst z
    have h := (e.toHomeomorph.toOpenPartialHomeomorph.norm_mfderiv_symm_le_iff
      (I := I) (J := J) (C := a⁻¹) (x := w) (Set.mem_univ w)
      (e.contMDiff.mdifferentiable one_ne_zero w)
      (e.symm.contMDiff.mdifferentiable one_ne_zero (e w))).2
    apply h _ v
    intro u
    rw [NNReal.coe_inv, le_inv_mul_iff₀ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
    exact hl w u
  have h := TauCeti.Manifold.riemannianEDist_le_mul e.symm.contMDiff (inv_ne_zero ha) hinv
    (e x) (e y)
  rw [e.symm_apply_apply, e.symm_apply_apply, ENNReal.coe_inv ha, ← ENNReal.div_eq_inv_mul] at h
  exact ENNReal.mul_le_of_le_div' h
