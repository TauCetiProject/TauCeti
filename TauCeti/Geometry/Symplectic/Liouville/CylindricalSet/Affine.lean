/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.CylindricalSet.Basic
import TauCeti.Analysis.Normed.Affine.Bounded
import TauCeti.LinearAlgebra.AffineSpace.Transverse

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
    have hline := A.subsingleton_preimage_of_notMem
      (LinearMap.toSpanSingleton ℝ E x).toAffineMap (t₀ := 0) (by simpa using hn.2)
    have he : Real.exp c = 1 := hline hy (by simpa using hx)
    exact hn.1 (by simpa using he)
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
  let A : AffineSubspace ℝ (E × F) := ({b} : AffineSubspace ℝ F).comap AffineMap.snd
  have hA : {x : E × F | x.2 = b} = (A : Set (E × F)) := by
    ext
    simp [A]
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hn : (A : Set (E × F)).Nontrivial := by
    rw [← hA]
    exact ⟨(x, b), by simp, (0, b), by simp, by simp [hx]⟩
  rw [hA, isCylindricalAtInfinity_dilation_affineSubspace_iff hn, or_iff_right hc]
  simp [A, eq_comm]

end TauCeti
