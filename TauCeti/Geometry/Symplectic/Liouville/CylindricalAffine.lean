/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import TauCeti.Geometry.Symplectic.Liouville.CylindricalSet
import TauCeti.Geometry.Symplectic.Liouville.Skeleton
import TauCeti.Geometry.Manifold.Flow.NormedSpace

/-!
# Cylindrical affine subspaces

For radial Liouville flow, every positive-dimensional affine subspace missing the origin
fails cylindricality, as in the example of the horizontal line at height one. A single
point behaves differently. Under expansion it can be hidden inside a compact exceptional
set, whereas under contraction a nonzero point is reached from arbitrarily far away.
-/

public section

open Set
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded real affine subspace contains at most one point. -/
theorem AffineSubspace.subsingleton_of_isBounded (A : AffineSubspace ℝ E)
    (h : Bornology.IsBounded (A : Set E)) : (A : Set E).Subsingleton := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp h
  intro x hx y hy
  by_contra hne
  have hd := norm_sub_pos_iff.mpr hne
  obtain ⟨r, hr⟩ := exists_gt (C / ‖x - y‖)
  have hb := hC (A.smul_vsub_vadd_mem r hx hy hy) hy
  rw [dist_eq_norm, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, norm_smul,
    Real.norm_eq_abs] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ hd).mp (hr.trans_le (le_abs_self r)))

namespace TauCeti

/-- For a nontrivial affine subspace, cylindricality under dilation is equivalent
to stationarity of the field or passage through the origin. -/
theorem isCylindricalAtInfinity_dilation_affineSubspace_iff {c : ℝ}
    {A : AffineSubspace ℝ E} (hA : (A : Set E).Nontrivial) :
    IsCylindricalAtInfinity (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) A ↔ c = 0 ∨ (0 : E) ∈ A := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨K, hK, hflow⟩ := isCylindricalAtInfinity_iff_exists_isCompact.mp h
    apply hA.not_subsingleton
    apply A.subsingleton_of_isBounded
    apply hK.isBounded.subset
    intro x hx
    by_contra hxK
    have hy := (hflow x hxK 1 zero_le_one).mpr hx
    rw [flowOf_dilation, mul_one] at hy
    have he : Real.exp c - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hn.1)
    have hz := A.smul_vsub_vadd_mem (-(Real.exp c - 1)⁻¹) hy hx hx
    rw [vsub_eq_sub, vadd_eq_add,
      show Real.exp c • x - x = (Real.exp c - 1) • x by simp [sub_smul], smul_smul,
      neg_mul, inv_mul_cancel₀ he, neg_one_smul, neg_add_cancel] at hz
    exact hn.2 hz
  · rintro (rfl | h)
    · exact IsCylindricalAtInfinity.of_forall fun x t _ ↦ by simp
    · refine IsCylindricalAtInfinity.of_forall fun x t _ ↦ ?_
      rw [flowOf_dilation]
      exact (Submodule.ofAffineSubspace A h).smul_mem_iff (Real.exp_ne_zero _)

/-- A singleton is cylindrical for a contracting dilation only at the origin.
For expansion the segment from zero to the point is a compact exceptional set,
even in infinite dimension. -/
theorem isCylindricalAtInfinity_dilation_singleton_iff {c : ℝ} (p : E) :
    IsCylindricalAtInfinity (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) {p} ↔ 0 ≤ c ∨ p = 0 := by
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hc ↦ ?_
    obtain ⟨K, hK, hflow⟩ := isCylindricalAtInfinity_iff_exists_isCompact.mp h
    change p ∈ ({0} : Set E)
    rw [← liouvilleSkeleton_dilation (neg_pos.mpr (lt_of_not_ge hc))]
    apply mem_liouvilleSkeleton.mpr
    refine ⟨K ∪ {p}, hK.union isCompact_singleton, fun t ht ↦ ?_⟩
    rw [flowOf_dilation]
    refine or_iff_not_imp_left.mpr fun hx ↦ (hflow _ hx t ht).mp ?_
    rw [flowOf_dilation, neg_mul, Real.exp_neg, smul_inv_smul₀ (Real.exp_ne_zero _)]
    exact mem_singleton p
  · rintro (hc | rfl)
    · apply isCylindricalAtInfinity_iff_exists_isCompact.mpr
      refine ⟨(fun r : ℝ ↦ r • p) '' Icc 0 1,
        isCompact_Icc.image (continuous_id.smul continuous_const), fun x hx t ht ↦ ?_⟩
      rw [flowOf_dilation, mem_singleton_iff, mem_singleton_iff]
      constructor
      · intro he
        refine (hx ?_).elim
        refine ⟨(Real.exp (c * t))⁻¹, ⟨by positivity, inv_le_one_of_one_le₀
          (Real.one_le_exp (mul_nonneg hc ht))⟩, ?_⟩
        rw [← he]
        exact inv_smul_smul₀ (Real.exp_ne_zero _) x
      · rintro rfl
        exact (hx ⟨1, right_mem_Icc.mpr zero_le_one, one_smul ℝ x⟩).elim
    · exact IsCylindricalAtInfinity.of_forall fun x t _ ↦ by simp [flowOf_dilation]

end TauCeti
