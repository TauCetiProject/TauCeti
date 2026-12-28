/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import TauCeti.Geometry.Symplectic.Liouville.CylindricalSet.Basic
import TauCeti.Analysis.Normed.Affine.Bounded

/-!
# Cylindrical affine subspaces

For radial Liouville flow, every positive-dimensional affine subspace missing the origin
fails cylindricality, as in the example of the horizontal line at height one.
-/

public section

open Set
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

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
    have hd : (Real.exp c - 1) • x ∈ A.direction := by
      simpa [sub_smul] using A.vsub_mem_direction hy hx
    have hx' := (A.direction.smul_mem_iff he).mp hd
    apply hn.2
    simpa using (A.vadd_mem_iff_mem_direction (-x) hx).mpr (A.direction.neg_mem hx')
  · rintro (rfl | h)
    · exact IsCylindricalAtInfinity.of_forall fun x t _ ↦ by simp
    · lift A to Submodule ℝ E using h
      refine IsCylindricalAtInfinity.of_forall fun x t _ ↦ ?_
      rw [flowOf_dilation]
      simpa using A.smul_mem_iff (Real.exp_ne_zero (c * t)) (x := x)

/-- Parallel slices of a product with nontrivial first factor are cylindrical under
a nonstationary dilation exactly when they pass through zero. For `E = F = ℝ` and
`c = 1 / 2` this excludes the affine line `y = 1` in the symplectic plane. -/
theorem isCylindricalAtInfinity_dilation_setOf_snd_eq_iff [Nontrivial E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ} (hc : c ≠ 0) (b : F) :
    IsCylindricalAtInfinity (I := 𝓘(ℝ, E × F)) (fun x : E × F ↦ c • x)
      {x | x.2 = b} ↔ b = 0 := by
  let A := AffineSubspace.mk' ((0 : E), b) (LinearMap.ker (LinearMap.snd ℝ E F))
  have hA (x : E × F) : x ∈ A ↔ x.2 = b := by
    simp [A, AffineSubspace.mem_mk', sub_eq_zero]
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hn : (A : Set (E × F)).Nontrivial :=
    ⟨(x, b), (hA _).mpr rfl, (0, b), (hA _).mpr rfl, by simp [hx]⟩
  rw [show {x : E × F | x.2 = b} = A from Set.ext fun x ↦ (hA x).symm,
    isCylindricalAtInfinity_dilation_affineSubspace_iff hn, hA]
  simp [hc, eq_comm]

end TauCeti
