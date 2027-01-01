/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# Tangential projection of alternating forms

Pullback by orthogonal projection onto the hyperplane perpendicular to `ν` retains exactly the
part of a form detected by wedging with `ν♭`. For unit `ν`, the pullback is exterior multiplication
by `ν♭` followed by contraction with `ν`. This describes the tangential part without choosing a
basis of the hyperplane, and relates its Gram norm to the boundary term in integration by parts.
-/

public section

open ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ}

/-- Wedging twice with the same covector gives zero. -/
@[simp]
theorem wedgeCovector_wedgeCovector (ν : V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    wedgeCovector ν (k + 1) (wedgeCovector ν k α) = 0 := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [wedgeCovector_alternatingFormEquiv, wedgeCovector_alternatingFormEquiv,
    ← LinearMap.comp_apply, ExteriorAlgebra.wedgeLeft_comp_wedgeLeft, LinearMap.zero_apply,
    _root_.map_zero]

/-- Wedging with the normal covector only sees the restriction to the hyperplane. -/
theorem wedgeCovector_compContinuousLinearMap_starProjection (ν : V)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    wedgeCovector ν k (α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection) =
      wedgeCovector ν k α := by
  cases k with
  | zero =>
    congr 1
    ext v
    exact congrArg α (Subsingleton.elim _ v)
  | succ k =>
    have hP : (ℝ ∙ ν)ᗮ.starProjection =
        ContinuousLinearMap.id ℝ V - (innerSL ℝ ν).smulRight ((‖ν‖ ^ 2)⁻¹ • ν) := by
      ext v
      simp [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
        div_eq_mul_inv, smul_smul]
    rw [eq_comm, ← sub_eq_zero, ← map_sub, hP,
      sub_compContinuousLinearMap_id_sub_smulRight, alternatizeUncurryFin_innerSL_smulRight,
      wedgeCovector_wedgeCovector]

/-- Contraction after exterior multiplication gives the tangential part scaled by `‖ν‖²`. -/
theorem curryLeft_wedgeCovector_self (ν : V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (wedgeCovector ν k α).curryLeft ν =
      ‖ν‖ ^ 2 • α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection := by
  rw [← wedgeCovector_compContinuousLinearMap_starProjection ν α]
  cases k with
  | zero =>
    rw [← curryLeftFlipL_apply_apply, curryLeftFlipL_wedgeCovector_zero, real_inner_self_eq_norm_sq]
  | succ k =>
    have h := curryLeftFlipL_wedgeCovector_add ν ν k
      (α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection)
    rw [curryLeftFlipL_apply_apply, curryLeftFlipL_apply_apply, curryLeft_compContinuousLinearMap,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero, _root_.map_zero] at h
    simpa only [← compContinuousLinearMapCLM_apply, _root_.map_zero, add_zero,
      real_inner_self_eq_norm_sq] using h

/-- Exterior multiplication and contraction are adjoint for the Gram inner product. -/
theorem alternatingFormInner_wedgeCovector (ν : V) (α : V [⋀^Fin k]→L[ℝ] ℝ)
    (β : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    alternatingFormInner V (k + 1) (wedgeCovector ν k α) β =
      alternatingFormInner V k α (β.curryLeft ν) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  obtain ⟨y, rfl⟩ := (alternatingFormEquiv V (k + 1)).surjective β
  rw [wedgeCovector_alternatingFormEquiv, ← alternatingFormEquiv_koszulDifferential,
    alternatingFormInner_alternatingFormEquiv, alternatingFormInner_alternatingFormEquiv,
    inner_wedgeLeft_eq_inner_koszulDifferential]

end TauCeti
