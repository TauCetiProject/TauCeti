/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Covector
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Covector

/-!
# Tangential projection of alternating forms

For nonzero `ν`, pullback by orthogonal projection onto `νᗮ` retains exactly the part of a form
detected by wedging with `ν♭`. For unit `ν`, the pullback is exterior multiplication by `ν♭`
followed by contraction with `ν`. For every `ν`, the pullback is an orthogonal projection for
the Gram inner product and hence does not increase the Gram norm.
-/

public section

open ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ}

/-- Wedging with the normal covector only sees the restriction to the hyperplane. -/
@[simp]
theorem wedgeCovector_compContinuousLinearMap_starProjection (ν : V)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    wedgeCovector ν k (α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection) =
      wedgeCovector ν k α := by
  have h : (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ ν)).wedge
      (α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection) =
      (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ ν)).wedge α := by
    rw [wedge_def, wedge_def]
    apply pairedWedge_congr_right_of_compContinuousLinearMap_subtypeL_eq (N := (ℝ ∙ ν)ᗮ)
    · intro u
      simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
    · ext v
      simp only [compContinuousLinearMap_apply]
      exact congrArg α (funext fun i ↦ Submodule.starProjection_eq_self_iff.mpr (v i).property)
  ext v
  simpa only [ofSubsingleton_innerSL_wedge_apply, Function.comp_def, Fin.cast_cast,
    Fin.cast_refl, id_eq] using DFunLike.congr_fun h (v ∘ Fin.cast (Nat.add_comm 1 k))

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

namespace Covector

/-- Pullback by projection onto a hyperplane discards a Gram-orthogonal component. -/
@[simp]
theorem inner_sub_compContinuousLinearMap_starProjection (α β : Covector V k) (ν : V) :
    ⟪α - toCovector (α.ofCovector.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection),
      toCovector (β.ofCovector.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection)⟫ = 0 := by
  by_cases hn : ν = 0
  · simp [hn, Submodule.span_zero_singleton, Submodule.starProjection_top]
  have hw := alternatingFormInner_wedgeCovector ν
    (α.ofCovector - α.ofCovector.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection)
    (wedgeCovector ν k β.ofCovector)
  rw [curryLeft_wedgeCovector_self, map_smul, smul_eq_mul] at hw
  rw [map_sub, wedgeCovector_compContinuousLinearMap_starProjection, sub_self,
    _root_.map_zero, LinearMap.zero_apply] at hw
  simp only [inner_eq_alternatingFormInner, ofCovector_sub]
  exact (mul_eq_zero.mp hw.symm).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))

/-- Pullback by projection onto a hyperplane is contractive in the Gram norm. -/
theorem norm_compContinuousLinearMap_starProjection_le (α : Covector V k) (ν : V) :
    ‖toCovector (α.ofCovector.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection)‖ ≤ ‖α‖ := by
  let p := toCovector (α.ofCovector.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection)
  have h := norm_sub_sq_real α p
  rw [inner_eq_norm_sq_right_iff.mpr (α.inner_sub_compContinuousLinearMap_starProjection α ν)] at h
  nlinarith [sq_nonneg ‖α - p‖, norm_nonneg α]

end Covector

end TauCeti
