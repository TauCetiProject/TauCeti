/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Basic
import TauCeti.Algebra.Lie.CartanInvolution.Spectral
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula

/-!
# The adjoint kernel for a Cartan involution

If the Cartan differential negates `X` modulo the centre, then `ad X` has a basis
of real eigenvectors. Its exponential is the identity exactly when `ad X` vanishes.
In particular, this identifies the kernel of `Ad ∘ lieExp` on the negative eigenspace.
-/

public section

open scoped ContDiff Manifold
open LieAlgebra

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Lie.CartanInvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {C : CartanInvolution I G}

/-- If the Cartan differential negates `X` modulo the centre, the adjoint action of
`lieExp X` is trivial exactly when `X` is central. -/
theorem Ad_lieExp_eq_one_iff_of_differential_add_mem_center {X : LeftInvariantDerivation I G}
    (hX : C.differential X + X ∈ center ℝ (LeftInvariantDerivation I G)) :
    Ad (I := I) (lieExp X) = 1 ↔ X ∈ center ℝ (LeftInvariantDerivation I G) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro h
    have hker : ⊤ ≤ LinearMap.ker (ad ℝ (LeftInvariantDerivation I G) X) := by
      have hs := C.isReductiveCartanInvolution_differential.iSup_eigenspace_ad_eq_top hX
      rw [← hs]
      refine iSup_le fun μ Y hY ↦ ?_
      rw [Module.End.mem_eigenspace_iff] at hY
      rw [LinearMap.mem_ker, hY]
      by_cases h0 : Y = 0
      · simp [h0]
      rw [LeftInvariantDerivation.Ad_lieExp_eq_normedExp] at h
      have he : Real.exp μ • Y = Y := by
        rw [Real.exp_eq_exp_ℝ, ← LieDerivation.normedExp_apply_of_apply_eq_smul
          (LieDerivation.ad ℝ _ X) (x := Y) (μ := μ) (by simpa using hY), h]
        rfl
      have hμ := (Real.exp_eq_one_iff μ).mp
        (smul_left_injective ℝ h0 (he.trans (one_smul ℝ Y).symm))
      rw [hμ, zero_smul]
    intro Y
    rw [← lie_skew, ← ad_apply ℝ, LinearMap.mem_ker.mp (hker (Submodule.mem_top (x := Y))),
      neg_zero]
  · intro h
    refine LieEquiv.ext fun Y ↦ Ad_lieExp_apply_eq_self_of_lie_eq_zero ?_
    rw [← lie_skew, h, neg_zero]

/-- On the negative eigenspace of a Cartan involution, the kernel of the adjoint
action after exponentiation is exactly the split central part. -/
theorem Ad_lieExp_eq_one_iff_of_mem_cartanP {X : LeftInvariantDerivation I G}
    (hX : X ∈ C.differential.cartanP) :
    Ad (I := I) (lieExp X) = 1 ↔ X ∈ center ℝ (LeftInvariantDerivation I G) := by
  apply Ad_lieExp_eq_one_iff_of_differential_add_mem_center (C := C)
  rw [LieEquiv.mem_cartanP.mp hX, neg_add_cancel]
  exact zero_mem _

end TauCeti.Lie.CartanInvolution
