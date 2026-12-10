/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Closure
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Holder.CompLinear
import TauCeti.Topology.MetricSpace.Holder

/-!
# Affine changes of variables for bounded Hölder functions

Precomposition with an affine equivalence between normed spaces transports bounded `C^{k,α}`
functions between corresponding open sets. In every derivative order this is a continuous
linear equivalence, and its values on the closures agree under the same change of variables.
-/

public noncomputable section

open Filter Function Set TopologicalSpace
open scoped NNReal Topology

namespace TauCeti.CkHolderSpaceOn

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {α : ℝ≥0} {Ω : Opens E} {Ω' : Opens E'} (e : E' ≃L[ℝ] E) (c : E)

private def pullbackJet (j : ℕ) : (E [×j]→L[ℝ] F) →L[ℝ] (E' [×j]→L[ℝ] F) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin j ↦ (e : E' →L[ℝ] E))

private theorem iteratedFDeriv_affine (j : ℕ) (g : E → F) (x : E') :
    _root_.iteratedFDeriv ℝ j (fun z ↦ g (c + e z)) x =
      pullbackJet e j (_root_.iteratedFDeriv ℝ j g (c + e x)) := by
  have h := e.iteratedFDerivWithin_comp_right (fun z ↦ g (c + z)) uniqueDiffOn_univ
    (mem_univ (e x)) j
  simp only [preimage_univ, iteratedFDerivWithin_univ, iteratedFDeriv_comp_add_left] at h
  exact h.trans (ContinuousMultilinearMap.compContinuousLinearMapL_apply _ _).symm

variable (hmap : MapsTo (fun x ↦ c + e x) Ω' Ω)

private def affineComp (f : CkHolderSpaceOn k α Ω F) : CkHolderSpaceOn k α Ω' F := by
  refine ofContDiffOn (fun x ↦ f.extend (c + e x))
    (f.contDiffOn_extend.comp (show ContDiff ℝ k (fun x ↦ c + e x) by fun_prop).contDiffOn hmap)
    (fun j hj ↦ ?_) ?_
  · refine ⟨‖pullbackJet (F := F) e j‖ * ‖f‖, fun x ↦ ?_⟩
    rw [iteratedFDeriv_affine]
    exact ((pullbackJet e j).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (f.norm_iteratedFDeriv_extend_le hj ⟨_, hmap x.property⟩) (norm_nonneg _))
  · have hl := (isometry_add_left c).lipschitzWith.comp (e : E' →L[ℝ] E).lipschitzWith
    have H := (pullbackJet (F := F) e k).lipschitzWith.comp_holderOnWith
      (f.holderOnWith_iteratedFDeriv_extend.comp_lipschitzOnWith hl.lipschitzOnWith hmap)
    exact (H.congr fun x _ ↦ (iteratedFDeriv_affine e c k f.extend x).symm).holderWith.memHolder

private theorem affineComp_apply (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    affineComp e c hmap f x = f ⟨c + e x, hmap x.property⟩ :=
  (ofContDiffOn_apply (Ω := Ω') (fun x ↦ f.extend (c + e x)) _ _ _ x).trans
    (f.extend_apply_of_mem (hmap x.property))

private def affineCompLinear : CkHolderSpaceOn k α Ω F →ₗ[ℝ] CkHolderSpaceOn k α Ω' F where
  toFun := affineComp e c hmap
  map_add' f g := ext fun x ↦ by simp [affineComp_apply, coe_add]
  map_smul' t f := ext fun x ↦ by simp [affineComp_apply, coe_smul]

variable [CompleteSpace F]

/-- Bounded linear pullback of a Hölder function by an affine map with invertible linear part.
Only containment of the image of the source open set in the target open set is needed. -/
def compAffineL : CkHolderSpaceOn k α Ω F →L[ℝ] CkHolderSpaceOn k α Ω' F :=
  { affineCompLinear e c hmap with
    cont := by
      refine (affineCompLinear e c hmap).continuous_of_seq_closed_graph fun v f g h₁ h₂ ↦ ?_
      apply ext
      intro x
      have hx := ((continuous_extend_apply (k := k) (α := α) (F := F) (Ω := Ω')
        x).tendsto g).comp h₂
      have hy := ((continuous_extend_apply (k := k) (α := α) (F := F) (Ω := Ω)
        (c + e x)).tendsto f).comp h₁
      simp only [Function.comp_def, extend_apply_of_mem _ x.property, affineCompLinear,
        LinearMap.coe_mk, AddHom.coe_mk, affineComp_apply] at hx ⊢
      simp only [Function.comp_def, extend_apply_of_mem _ (hmap x.property)] at hy
      exact tendsto_nhds_unique hx hy }

@[simp]
theorem compAffineL_apply (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    compAffineL e c hmap f x = f ⟨c + e x, hmap x.property⟩ := affineComp_apply e c hmap f x

/-- An invertible affine change of open domains induces a continuous linear equivalence of
bounded Hölder spaces. -/
def compAffineEquiv (hinv : MapsTo (fun y ↦ -e.symm c + e.symm y) Ω Ω') :
    CkHolderSpaceOn k α Ω F ≃L[ℝ] CkHolderSpaceOn k α Ω' F := by
  refine ContinuousLinearEquiv.ofContinuousLinearMap (compAffineL e c hmap)
    (compAffineL e.symm (-e.symm c) hinv) ?_ ?_ <;>
    apply ContinuousLinearMap.ext <;> intro f <;> apply ext <;> intro x <;>
    simp [ContinuousLinearMap.comp_apply]

@[simp]
theorem compAffineEquiv_apply (hinv : MapsTo (fun y ↦ -e.symm c + e.symm y) Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    compAffineEquiv e c hmap hinv f x = f ⟨c + e x, hmap x.property⟩ := compAffineL_apply _ _ _ _ _

/-- The extension to the closure of an affine pullback is the pullback of the boundary values. -/
theorem closureExtend_compAffineL (hΩ : Convex ℝ (Ω : Set E))
    (f : CkHolderSpaceOn (k + 1) α Ω F) {x : E'} (hx : x ∈ closure (Ω' : Set E')) :
    (compAffineL e c hmap f).closureExtend x = f.closureExtend (c + e x) := by
  have hcont : Continuous fun y ↦ c + e y := continuous_const.add e.continuous
  refine closureExtend_eq_of_continuousWithinAt _ (g := fun y ↦ f.closureExtend (c + e y))
    (fun y ↦ ?_) hx ?_
  · rw [compAffineL_apply, ← closureExtend_apply f ⟨_, hmap y.property⟩]
  · exact ((f.continuousOn_closureExtend hΩ).comp hcont.continuousOn (hmap.closure hcont)
      x hx).mono subset_closure

end TauCeti.CkHolderSpaceOn
