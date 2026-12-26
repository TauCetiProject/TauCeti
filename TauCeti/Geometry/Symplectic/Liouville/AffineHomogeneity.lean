/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.CylindricalEnd
public import TauCeti.Geometry.Symplectic.Liouville.Homogeneous

/-!
# Homogeneity of affine radial Hamiltonians

On a Liouville completion, the Euler derivative of an affine radial Hamiltonian
`F = a r + b` is `a r` on the end. Thus homogeneity of degree `d` requires the
coefficients of `a r` and `d (a r + b)` to agree whenever the end is noncompact.
In particular a nonzero slope forces degree one and zero intercept.
-/

public section

open Filter Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {F : M → ℝ} {a b d : ℝ}

/-- The Liouville derivative of a function linear at infinity agrees with its radial
term outside a compact set, regardless of regularity on the compact part. -/
theorem IsLinearAtInfinity.eventually_mvfderiv_apply (hF : IsLinearAtInfinity Z W F a)
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) :
    ∀ᶠ x in cocompact M, mvfderiv I F x (Z x) = a * liouvilleRadialCoordinate Z W x := by
  obtain ⟨K, hK, b, hb⟩ := isLinearAtInfinity_def.mp hF
  filter_upwards [hK.compl_mem_cocompact, h.isCompact.compl_mem_cocompact] with x hx hxW
  let := h.finiteDimensional x
  have he : F =ᶠ[𝓝 x] fun y ↦ (a • liouvilleRadialCoordinate Z W) y + b :=
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ hb y hy
  rw [he.mvfderiv_eq, mvfderiv_add_const, mvfderiv_const_smul_field]
  simp [h.mvfderiv_liouvilleRadialCoordinate_apply hZ hxW]

/-- An affine radial function on a noncompact completion is homogeneous at infinity
exactly when multiplication by the degree fixes the slope and kills the intercept. -/
theorem IsLiouvilleCompletion.isHomogeneousAtInfinity_iff_of_eventually_affine
    [NoncompactSpace M] (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val)
    (hF : ∀ᶠ x in cocompact M, F x = a * liouvilleRadialCoordinate Z W x + b) :
    IsHomogeneousAtInfinity Z d F ↔ d * a = a ∧ d * b = 0 := by
  obtain ⟨K, hK, hb⟩ := hasBasis_cocompact.eventually_iff.mp hF
  have hl : IsLinearAtInfinity Z W F a :=
    isLinearAtInfinity_def.mpr ⟨K, hK, b, fun x hx ↦ hb hx⟩
  have hd := hl.eventually_mvfderiv_apply h hZ
  rw [isHomogeneousAtInfinity_def]
  constructor
  · intro hf
    have he : ∀ᶠ x in cocompact M, (d • F) x = a * liouvilleRadialCoordinate Z W x + 0 := by
      filter_upwards [hf, hd] with x hx hx'
      exact hx.symm.trans (hx'.trans (add_zero _).symm)
    obtain ⟨L, hL, hL'⟩ := hasBasis_cocompact.eventually_iff.mp he
    obtain ⟨x, hx, hx'⟩ := (he.and hF).exists
    let := h.finiteDimensional x
    have hs : d * a = a :=
      (hl.const_smul d).unique
        (isLinearAtInfinity_def.mpr ⟨L, hL, 0, fun x hx ↦ hL' hx⟩) h hZ h.isCompact.ne_univ
    rw [Pi.smul_apply, smul_eq_mul, hx', mul_add, ← mul_assoc, hs, add_zero] at hx
    exact ⟨hs, add_left_cancel (hx.trans (add_zero _).symm)⟩
  · rintro ⟨ha, hb'⟩
    filter_upwards [hd, hF] with x hx hx'
    rw [hx, hx', mul_add, ← mul_assoc, ha, hb', add_zero]

end TauCeti
