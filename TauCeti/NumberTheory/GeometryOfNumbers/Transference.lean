/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
import Mathlib.Algebra.Order.Round

/-!
# Short vectors in Euclidean transference

For a subgroup containing a short vector, approximation in the perpendicular hyperplane
suffices for approximation in the ambient space. The projected subgroup need not be discrete.
`Submodule.exists_mem_norm_sub_sq_le_of_mem_map_orthogonalProjectionOnto` lifts a prescribed
projected point, with an extra squared error at most a quarter of the squared vector length.
`Submodule.exists_mem_norm_sub_sq_mul_le_of_short_vector` combines this bound with
the dual of the projected subgroup to carry out one step of dimension induction.
-/

open Module Submodule
open scoped RealInnerProductSpace

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every point of the projected subgroup lifts to a point of the original subgroup whose
distance from `x` in the direction of `w` is at most half the length of `w`. -/
theorem Submodule.exists_mem_norm_sub_sq_le_of_mem_map_orthogonalProjectionOnto
    (L : Submodule ℤ E) {w : E} (hw : w ∈ L) (x : E)
    {y : (ℝ ∙ w)ᗮ} (hy : y ∈ L.map
      (((ℝ ∙ w)ᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] (ℝ ∙ w)ᗮ).restrictScalars ℤ)) :
    ∃ z ∈ L, (ℝ ∙ w)ᗮ.orthogonalProjectionOnto z = y ∧
      ‖x - z‖ ^ 2 ≤ ‖(ℝ ∙ w)ᗮ.orthogonalProjectionOnto x - y‖ ^ 2 + (‖w‖ / 2) ^ 2 := by
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy
  simp only [LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe]
  let S := ℝ ∙ w
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (S.orthogonalProjectionOnto (x - u)).property
  rw [coe_orthogonalProjectionOnto_apply] at ht
  let z := u + round t • w
  have hz : Sᗮ.orthogonalProjectionOnto z = Sᗮ.orthogonalProjectionOnto u := by
    simp [z, S, map_zsmul, orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
  refine ⟨z, L.add_mem hu (L.smul_mem _ hw), hz, ?_⟩
  have hline : S.starProjection (x - z) = (t - round t : ℝ) • w := by
    rw [sub_add_eq_sub_sub, map_sub, ← ht, map_zsmul,
      starProjection_eq_self_iff.mpr (mem_span_singleton_self w), sub_smul, Int.cast_smul_eq_zsmul]
  have hnorm : ‖S.orthogonalProjectionOnto (x - z)‖ ≤ ‖w‖ / 2 := by
    rw [← Submodule.norm_coe, coe_orthogonalProjectionOnto_apply, hline,
      norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_sub_round t) (norm_nonneg w)).trans_eq (by ring)
  rw [S.norm_sq_eq_add_norm_sq_projection (x - z), map_sub Sᗮ.orthogonalProjectionOnto, hz,
    add_comm]
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) _

/-- The short-vector step of transference. If the squared error estimate holds at scale
`h` for the projected point and subgroup with parameter `n`, then it holds with parameter
`n + 1` before projection. In the dimension induction one chooses a nonzero `w`, so that
the hyperplane has dimension one less. The tolerance `ε` of the dual tests is unchanged. -/
theorem Submodule.exists_mem_norm_sub_sq_mul_le_of_short_vector
    (L : Submodule ℤ E) {w : E} (hw : w ∈ L) (x : E) {n : ℕ} {h ε : ℝ} (hh : 0 ≤ h)
    (hshort : ‖w‖ * h ≤ 2 * (n + 1 : ℝ))
    (htest : ∀ y ∈ ZLattice.dual L, ‖y‖ ^ 2 ≤ (n + 1 : ℝ) * h ^ 2 →
      ∃ k : ℤ, |⟪y, x⟫ - k| ≤ ε)
    (ih : let K := (ℝ ∙ w)ᗮ
          let M := L.map ((K.orthogonalProjectionOnto : E →ₗ[ℝ] K).restrictScalars ℤ)
          (∀ y ∈ ZLattice.dual M, ‖y‖ ^ 2 ≤ n * h ^ 2 →
            ∃ k : ℤ, |⟪y, K.orthogonalProjectionOnto x⟫ - k| ≤ ε) →
          ∃ u ∈ M, ‖K.orthogonalProjectionOnto x - u‖ ^ 2 * h ^ 2 ≤ (n : ℝ) ^ 3) :
    ∃ z ∈ L, ‖x - z‖ ^ 2 * h ^ 2 ≤ (n + 1 : ℝ) ^ 3 := by
  obtain ⟨u, hu, hdist⟩ := ih fun y hy hnorm ↦ by
    rw [ZLattice.dual_map_orthogonalProjectionOnto, ZLattice.mem_comap,
      Submodule.coe_subtype] at hy
    simp only [inner_orthogonalProjectionOnto_eq_of_mem_left]
    apply htest y hy
    rw [Submodule.norm_coe]
    exact hnorm.trans (mul_le_mul_of_nonneg_right (by simp) (sq_nonneg h))
  obtain ⟨z, hz, _, hlift⟩ :=
    L.exists_mem_norm_sub_sq_le_of_mem_map_orthogonalProjectionOnto hw x hu
  refine ⟨z, hz, (mul_le_mul_of_nonneg_right hlift (sq_nonneg h)).trans ?_⟩
  have hcost : (‖w‖ / 2) ^ 2 * h ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [add_mul]
  exact (add_le_add hdist hcost).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
