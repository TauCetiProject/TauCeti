/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual

/-!
# Dual tests on a hyperplane section

For transference by induction on dimension, one needs to test the projection of a point
against the dual of the subgroup cut out by a normal vector `w`. A vector in that dual
need not itself belong to the ambient dual. We lift it in both directions along `w`
and show that the two tests together preserve the original tolerance.
-/

public section

open Submodule
open scoped RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Submodule ℤ E} {w z x : E}

/-- If the normal pairs to one with a subgroup element, every vector dual to the section
has two ambient dual lifts bracketing it, separated by the normal. -/
theorem exists_add_smul_mem_dual_of_mem_dual_orthogonal
    (hw : w ∈ dual L) (hz : z ∈ L) (hwz : ⟪w, z⟫ = 1)
    {y : (ℝ ∙ w)ᗮ} (hy : y ∈ dual (ZLattice.comap ℝ L (ℝ ∙ w)ᗮ.subtype)) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, (y : E) + t • w ∈ dual L ∧
      (y : E) + (t - 1) • w ∈ dual L := by
  let a := ⟪(y : E), z⟫
  let t := (⌈a⌉ : ℝ) - a
  have ht : t ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.le_ceil a), sub_lt_iff_lt_add'.mpr (Int.ceil_lt_add_one a)⟩
  have hlift : (y : E) + t • w ∈ dual L := by
    refine mem_dual.mpr fun v hv ↦ ?_
    obtain ⟨n, hn⟩ := mem_dual.mp hw v hv
    have hperp : v - n • z ∈ (ℝ ∙ w)ᗮ := by
      rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ,
        real_inner_smul_right, hwz, hn, mul_one, sub_self]
    obtain ⟨m, hm⟩ := mem_dual.mp hy ⟨_, hperp⟩
      ((ZLattice.mem_comap ℝ L _).mpr (L.sub_mem hv (L.smul_mem n hz)))
    rw [Submodule.coe_inner, Submodule.coe_mk, inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ,
      real_inner_smul_right] at hm
    refine ⟨m + n * ⌈a⌉, ?_⟩
    rw [inner_add_left, real_inner_smul_left, hn, Int.cast_add, Int.cast_mul]
    dsimp [t, a]
    linarith
  refine ⟨t, ht, hlift, ?_⟩
  rw [sub_smul, one_smul, ← add_sub_assoc]
  exact (dual L).sub_mem hlift hw

/-- Dual tests descend to the hyperplane section without increasing the error `ε`.
The squared test radius must accommodate the squared length of the normal in addition
to that of the test vector. The separation condition keeps the two lifted pairings
within `ε` of the same integer. -/
theorem exists_abs_inner_orthogonalProjectionOnto_sub_int_le_of_mem_dual
    (hw : w ∈ dual L) (hz : z ∈ L) (hwz : ⟪w, z⟫ = 1)
    {ε R : ℝ} (hgap : |⟪w, x⟫| + 2 * ε < 1)
    (htest : ∀ v ∈ dual L, ‖v‖ ^ 2 ≤ R → ∃ m : ℤ, |⟪v, x⟫ - m| ≤ ε)
    {y : (ℝ ∙ w)ᗮ} (hy : y ∈ dual (ZLattice.comap ℝ L (ℝ ∙ w)ᗮ.subtype))
    (hsize : ‖y‖ ^ 2 + ‖w‖ ^ 2 ≤ R) :
    ∃ m : ℤ, |⟪y, (ℝ ∙ w)ᗮ.orthogonalProjectionOnto x⟫ - m| ≤ ε := by
  obtain ⟨t, ⟨ht, ht'⟩, hp, hn⟩ :=
    exists_add_smul_mem_dual_of_mem_dual_orthogonal hw hz hwz hy
  have test (u : ℝ) (hu : |u| ≤ 1) (hv : (y : E) + u • w ∈ dual L) :
      ∃ m : ℤ, |⟪(y : E), x⟫ + u * ⟪w, x⟫ - m| ≤ ε := by
    rw [← real_inner_smul_left, ← inner_add_left]
    apply htest _ hv
    rw [norm_add_sq_real, real_inner_smul_right,
      mem_orthogonal_singleton_iff_inner_left.mp y.property, norm_coe, norm_smul, Real.norm_eq_abs]
    have hle := mul_le_of_le_one_left (norm_nonneg w) hu
    nlinarith [sq_le_sq₀ (by positivity) (norm_nonneg w) |>.mpr hle]
  obtain ⟨m, hm⟩ := test t (by rw [abs_of_nonneg ht]; exact ht'.le) hp
  obtain ⟨n, hn'⟩ := test (t - 1) (by rw [abs_le]; constructor <;> linarith) hn
  rw [abs_le] at hm hn'
  have heq : m = n := by
    have h₁ : (m : ℝ) < n + 1 := by linarith [le_abs_self ⟪w, x⟫, neg_le_abs ⟪w, x⟫]
    have h₂ : (n : ℝ) < m + 1 := by linarith [le_abs_self ⟪w, x⟫, neg_le_abs ⟪w, x⟫]
    have : m < n + 1 := by exact_mod_cast h₁
    have : n < m + 1 := by exact_mod_cast h₂
    omega
  subst n
  refine ⟨m, ?_⟩
  rw [inner_orthogonalProjectionOnto_eq_of_mem_left, abs_le]
  rcases le_total 0 ⟪w, x⟫ with hs | hs <;> constructor <;> nlinarith

end ZLattice
