/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual

/-!
# Transference to a subspace containing an additive subgroup

If all short dual vectors pair nearly integrally with a point, its component perpendicular
to any subspace containing the subgroup is small. This controls the cost of reducing an
approximation problem to the real span of a non-spanning subgroup.
-/

public section

open scoped RealInnerProductSpace
open Submodule

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Submodule ℤ E} {V : Submodule ℝ E} [V.HasOrthogonalProjection] {x : E} {H ε : ℝ}

/-- Dual tests of radius `H` and tolerance `ε < 1/2` bound the perpendicular component
of `x` by `ε / H` for every subspace containing the subgroup. -/
theorem norm_orthogonalProjectionOnto_orthogonal_le_of_forall_dual
    (hL : L ≤ V.restrictScalars ℤ) (hH : 0 < H) (hε : ε < 1 / 2)
    (h : ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ k : ℤ, |⟪y, x⟫ - k| ≤ ε) :
    ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ ε / H := by
  let p := Vᗮ.orthogonalProjectionOnto x
  obtain ⟨k, hk⟩ := h 0 (zero_mem _) (by simpa using hH.le)
  have he : 0 ≤ ε := (abs_nonneg _).trans hk
  by_cases hp : p = 0
  · exact (norm_eq_zero.mpr hp).le.trans (div_nonneg he hH.le)
  have hn := norm_pos_iff.mpr hp
  -- Probe along p, stopping before the pairing can pass the first half-integer.
  let a := min (‖p‖ * H) (1 / 2)
  have ha : 0 ≤ a := by unfold a; positivity
  let y : Vᗮ := (a / ‖p‖ ^ 2) • p
  have hy : (y : E) ∈ dual L :=
    mem_dual_of_mem_orthogonal_span (orthogonal_le (span_le.mpr hL) y.property)
  have hyH : ‖(y : E)‖ ≤ H := by
    rw [Submodule.norm_coe y]
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a / ‖p‖ ^ 2)]
    field_simp
    exact min_le_left _ _
  have hay : ⟪(y : E), x⟫ = a := by
    rw [← Vᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left y x]
    dsimp only [y, p]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨m, hm⟩ := h y hy hyH
  rw [hay, abs_le] at hm
  have hm0 : m = 0 := by
    have hu : a ≤ 1 / 2 := min_le_right _ _
    have hsmall : |(m : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hsmall)
  rw [hm0, Int.cast_zero, sub_zero] at hm
  exact (le_div_iff₀ hH).mpr ((min_le_iff.mp hm.2).resolve_right hε.not_ge)

/-- Reduce approximation by `L` to approximation inside any containing subspace `V`.
The dual tests pass to the projection with unchanged radius and tolerance, and the
squared error increases by at most `(ε / H)²`. -/
theorem exists_mem_norm_sub_sq_le_of_forall_dual_of_le
    (hL : L ≤ V.restrictScalars ℤ) (hH : 0 < H) (hε : ε < 1 / 2)
    (h : ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ k : ℤ, |⟪y, x⟫ - k| ≤ ε) {B : ℝ}
    (ih : (∀ y ∈ dual (ZLattice.comap ℝ L V.subtype), ‖y‖ ≤ H →
        ∃ k : ℤ, |⟪y, V.orthogonalProjectionOnto x⟫ - k| ≤ ε) →
      ∃ z ∈ ZLattice.comap ℝ L V.subtype, ‖V.orthogonalProjectionOnto x - z‖ ^ 2 ≤ B) :
    ∃ z ∈ L, ‖x - z‖ ^ 2 ≤ B + (ε / H) ^ 2 := by
  obtain ⟨z, hz, hzB⟩ := ih fun y hy hyH ↦ by
    rw [dual_comap_subtype_of_le V hL, ZLattice.mem_comap] at hy
    rw [V.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact h y hy hyH
  refine ⟨z, hz, ?_⟩
  rw [norm_sq_eq_add_norm_sq_projection (x - ↑z) V, map_sub, map_sub,
    V.orthogonalProjectionOnto_mem_subspace_eq_self,
    orthogonalProjectionOnto_orthogonal_apply_eq_zero z.property, sub_zero]
  exact add_le_add hzB (pow_le_pow_left₀ (norm_nonneg _)
    (norm_orthogonalProjectionOnto_orthogonal_le_of_forall_dual hL hH hε h) 2)

end ZLattice
