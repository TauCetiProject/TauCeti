/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Adjoint
import TauCeti.LinearAlgebra.Alternating.RowOperation

/-!
# Orthogonal projection of alternating forms

Precomposition in all slots with an orthogonal projection is self-adjoint for the Gram
inner product. For a unit vector `ν`, projection onto its normal hyperplane acts on forms
as `ι_ν (ν♭ ∧ ·)`. In particular the restriction to that hyperplane determines, and is
determined by, exterior multiplication by the normal covector. This converts the boundary
term in integration by parts into a condition on tangential values.
-/

public section

open Module TauCeti
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] {k : ℕ}

namespace ContinuousAlternatingMap

/-- Contracting with `ν` makes projection of the remaining arguments onto `νᗮ` redundant. -/
@[simp]
theorem curryLeft_comp_starProjection_orthogonal {𝕜 F : Type*} [RCLike 𝕜]
    [InnerProductSpace 𝕜 V] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (α : V [⋀^Fin (k + 1)]→L[𝕜] F) (ν : V) :
    (α.curryLeft ν).compContinuousLinearMap (𝕜 ∙ ν)ᗮ.starProjection = α.curryLeft ν := by
  ext v
  rw [compContinuousLinearMap_apply, curryLeft_apply_apply, curryLeft_apply_apply]
  refine α.toAlternatingMap.map_eq_of_forall_eq_add_smul
    (Fin.cons 0 fun i ↦ -(inner 𝕜 ν (v i) / ((‖ν‖ ^ 2 : ℝ) : 𝕜))) 0 (by simp) ?_
  intro i
  cases i using Fin.cases <;>
    simp [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
      sub_eq_add_neg]

end ContinuousAlternatingMap

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Precomposition by a symmetric operator in all slots is symmetric for the Gram inner
product of alternating forms. -/
theorem LinearMap.IsSymmetric.alternatingFormInner_compContinuousLinearMap {A : V →L[ℝ] V}
    (hA : A.toLinearMap.IsSymmetric)
    (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k (α.compContinuousLinearMap A) β =
      alternatingFormInner V k α (β.compContinuousLinearMap A) := by
  have hs := hA.exteriorPower_map k
  have h (γ : V [⋀^Fin k]→L[ℝ] ℝ) :
      (alternatingFormEquiv V k).symm (γ.compContinuousLinearMap A) =
        exteriorPower.map k A.toLinearMap ((alternatingFormEquiv V k).symm γ) := by
    apply (alternatingFormEquiv V k).injective
    ext v
    rw [LinearEquiv.apply_symm_apply, alternatingFormEquiv_apply, hs,
      exteriorPower.map_apply_ιMulti, inner_alternatingFormEquiv_symm_ιMulti]
    simp
  rw [alternatingFormInner_apply, alternatingFormInner_apply, h, h, hs]

namespace TauCeti

open ContinuousAlternatingMap

/-- Contracting `ν♭ ∧ α` with `ν` gives the tangential part of `α` scaled by `‖ν‖²`. -/
theorem curryLeft_wedgeCovector_self (ν : V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (wedgeCovector ν k α).curryLeft ν =
      ‖ν‖ ^ 2 • α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection := by
  rw [← curryLeft_comp_starProjection_orthogonal]
  ext v
  have hw (i : Fin k) : ⟪ν, (ℝ ∙ ν)ᗮ.starProjection (v i)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.starProjection_apply_mem _ _)
  rw [compContinuousLinearMap_apply, curryLeft_apply_apply, wedgeCovector_apply_eq_sum,
    Fin.sum_univ_succ]
  simp only [Matrix.cons_val_succ, Function.comp_apply, hw, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]
  simp [Fin.removeNth_zero]

/-- Wedging with the normal covector ignores all normal components of the form. -/
@[simp]
theorem wedgeCovector_comp_starProjection_orthogonal (ν : V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    wedgeCovector ν k (α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection) =
      wedgeCovector ν k α := by
  by_cases hν : ν = 0
  · simp [hν, wedgeCovector_zero]
  have h := curryLeftFlipL_wedgeCovector_add ν ν k (wedgeCovector ν k α)
  rw [wedgeCovector_wedgeCovector, _root_.map_zero, zero_add, curryLeftFlipL_apply_apply,
    curryLeft_wedgeCovector_self, _root_.map_smul, real_inner_self_eq_norm_sq] at h
  exact smul_right_injective _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν)) h

/-- For a nonzero normal, two forms have the same tangential part precisely when their
wedges with the normal covector agree. -/
theorem comp_starProjection_orthogonal_eq_iff_wedgeCovector_eq {ν : V} (hν : ν ≠ 0)
    {α β : V [⋀^Fin k]→L[ℝ] ℝ} :
    α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection =
      β.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection ↔
    wedgeCovector ν k α = wedgeCovector ν k β := by
  constructor
  · intro h
    simpa only [wedgeCovector_comp_starProjection_orthogonal] using congrArg (wedgeCovector ν k) h
  · intro h
    apply smul_right_injective _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν))
    dsimp only
    rw [← curryLeft_wedgeCovector_self, ← curryLeft_wedgeCovector_self, h]

end TauCeti
