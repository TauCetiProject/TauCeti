/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Restriction of a differentiable coefficient to a bounded Hölder field

A coefficient on a convex open set with bounded first derivative acts on a bounded Hölder field
taking values there. For each fixed field the restriction is continuous linear in the coefficient.
If two derivatives are bounded, this family of operators varies locally Lipschitz continuously
under displacements for which the intermediate evaluations stay in the coordinate domain.
-/

public noncomputable section

open Metric Set TopologicalSpace
open scoped NNReal Topology

namespace TauCeti.CkHolderSpaceOn

variable {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α β : ℝ≥0} {Ω : Opens E}

private theorem differentiableAt_extend_of_pos (a : CkHolderSpaceOn k β Ω F) (hk : 1 ≤ k)
    {x : E} (hx : x ∈ Ω) : DifferentiableAt ℝ a.extend x :=
  (a.contDiffOn_extend.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt
    (by exact_mod_cast (show k ≠ 0 by omega))

private theorem norm_fderiv_extend_le_of_pos (a : CkHolderSpaceOn k β Ω F) (hk : 1 ≤ k)
    {x : E} (hx : x ∈ Ω) : ‖fderiv ℝ a.extend x‖ ≤ ‖a‖ := by
  simpa only [norm_iteratedFDeriv_one] using a.norm_iteratedFDeriv_extend_le hk ⟨x, hx⟩

/-- A coefficient with one bounded derivative on a convex domain is Lipschitz there, with
constant bounded by its full norm. -/
theorem lipschitzWith_of_one_le (hΩ : Convex ℝ (Ω : Set E)) (hk : 1 ≤ k)
    (a : CkHolderSpaceOn k β Ω F) : LipschitzWith ‖a‖₊ (a : Ω → F) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  simpa only [extend_apply, coe_nnNorm] using
    hΩ.norm_image_sub_le_of_norm_fderiv_le (fun _ hx ↦ differentiableAt_extend_of_pos a hk hx)
      (fun _ hx ↦ norm_fderiv_extend_le_of_pos a hk hx) y.property x.property

variable (hΩ : Convex ℝ (Ω : Set E)) (p : HolderSpace α X E) (hp : ∀ x, p x ∈ Ω)

private def compHolderField (hk : 1 ≤ k) (a : CkHolderSpaceOn k β Ω F) : HolderSpace α X F :=
  let v : X → Ω := fun x ↦ ⟨p x, hp x⟩
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ a (v x))
    (a.continuous.comp (p.continuous.subtype_mk _)) ‖a‖
    (fun x ↦ a.norm_apply_le (v x))
  let hv : HolderWith (‖a‖₊ * nnHolderNorm α (p : X → E)) α f := by
    simpa [f, Function.comp_def] using (lipschitzWith_of_one_le hΩ hk a).holderWith.comp
      (show HolderWith (nnHolderNorm α (p : X → E)) α v from p.holderWith)
  HolderSpace.ofBoundedContinuousFunction f hv.memHolder

private theorem compHolderField_apply (hk : 1 ≤ k) (a : CkHolderSpaceOn k β Ω F) (x : X) :
    compHolderField hΩ p hp hk a x = a ⟨p x, hp x⟩ := by
  simp [compHolderField, BoundedContinuousFunction.ofNormedAddCommGroup]

private theorem norm_compHolderField_le (hk : 1 ≤ k) (a : CkHolderSpaceOn k β Ω F) :
    ‖compHolderField hΩ p hp hk a‖ ≤ (1 + ‖p‖) * ‖a‖ := by
  have ha := lipschitzWith_of_one_le hΩ hk a
  have hdiff (x y : X) : ‖compHolderField hΩ p hp hk a x - compHolderField hΩ p hp hk a y‖ ≤
      (‖a‖ * ‖p‖) * dist x y ^ (α : ℝ) := by
    rw [compHolderField_apply, compHolderField_apply, ← dist_eq_norm, mul_assoc]
    exact (LipschitzWith.dist_le_mul ha ⟨p x, hp x⟩ ⟨p y, hp y⟩).trans
      (mul_le_mul_of_nonneg_left (p.holderWith_nnnorm.dist_le x y) (norm_nonneg _))
  exact (HolderSpace.norm_le_of_norm_le_of_norm_sub_le (norm_nonneg a) (by positivity)
    (fun x ↦ (compHolderField_apply hΩ p hp hk a x) ▸ a.norm_apply_le _) hdiff).trans_eq (by ring)

/-- Restriction to a bounded Hölder field taking values in a convex open domain as a continuous
linear map on coefficients of class at least `C¹`. -/
def compHolderFieldL (hk : 1 ≤ k) : CkHolderSpaceOn k β Ω F →L[ℝ] HolderSpace α X F :=
  LinearMap.mkContinuous
    { toFun := compHolderField hΩ p hp hk
      map_add' := fun a b ↦ by ext x; simp [compHolderField_apply]
      map_smul' := fun c a ↦ by ext x; simp [compHolderField_apply] }
    (1 + ‖p‖) (norm_compHolderField_le hΩ p hp hk)

/-- Restriction evaluates the original coefficient at the point of the field. -/
@[simp] theorem compHolderFieldL_apply (hk : 1 ≤ k) (a : CkHolderSpaceOn k β Ω F) (x : X) :
    compHolderFieldL hΩ p hp hk a x = a ⟨p x, hp x⟩ := compHolderField_apply hΩ p hp hk a x

/-- Operator norm bound for restriction to a bounded Hölder field. -/
theorem norm_compHolderFieldL_le (hk : 1 ≤ k) :
    ‖compHolderFieldL (β := β) (F := F) hΩ p hp hk‖ ≤ 1 + ‖p‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_compHolderField_le hΩ p hp hk)

include hΩ in
private theorem norm_fderiv_extend_sub_le (hk : 2 ≤ k) (a : CkHolderSpaceOn k β Ω F)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖fderiv ℝ a.extend x - fderiv ℝ a.extend y‖ ≤ ‖a‖ * ‖x - y‖ := by
  apply hΩ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hy hx
  · intro z hz
    exact ((a.contDiffOn_extend.contDiffAt (Ω.isOpen.mem_nhds hz)).fderiv_right
      (m := 1) (by exact_mod_cast hk)).differentiableAt one_ne_zero
  · intro z hz
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact a.norm_iteratedFDeriv_extend_le hk ⟨z, hz⟩

/-- Operator norm modulus for moving a restriction field. The mixed-domain hypothesis requires
only the translates that occur in the second-difference estimate. For a graph moving vertically
in a cylinder it places no lower bound on the distance to the horizontal boundary. -/
theorem norm_compHolderFieldL_add_sub_le (hk : 2 ≤ k) (v : HolderSpace α X E)
    (hdom : ∀ x y, p x + v y ∈ Ω) :
    ‖compHolderFieldL (β := β) (F := F) hΩ (p + v) (fun x ↦ by simpa using hdom x x)
        (by omega : 1 ≤ k) - compHolderFieldL hΩ p hp (by omega : 1 ≤ k)‖ ≤
      (2 + ‖p‖) * ‖v‖ := by
  have hk₁ : 1 ≤ k := by omega
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  let d : HolderSpace α X F := compHolderFieldL hΩ (p + v) (fun x ↦ by simpa using hdom x x)
    hk₁ a - compHolderFieldL hΩ p hp hk₁ a
  have hd (x : X) : d x = a.extend (p x + v x) - a.extend (p x) := by
    simp [d, a.extend_apply_of_mem (hdom x x), a.extend_apply_of_mem (hp x)]
  have hv (x : X) : ‖d x‖ ≤ ‖a‖ * ‖v‖ := by
    rw [hd]
    have h := hΩ.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ differentiableAt_extend_of_pos a hk₁ hz)
      (fun z hz ↦ norm_fderiv_extend_le_of_pos a hk₁ hz) (hp x) (hdom x x)
    simpa only [add_sub_cancel_left] using h.trans (by
      rw [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (v.norm_apply_le x) (norm_nonneg _))
  have hdif (x y : X) : ‖d x - d y‖ ≤
      (‖a‖ * ‖v‖ * (1 + ‖p‖)) * dist x y ^ (α : ℝ) := by
    rw [hd, hd]
    have h := hΩ.norm_image_sub_sub_sub_le_of_norm_fderiv_le
      (fun z hz ↦ differentiableAt_extend_of_pos a hk₁ hz)
      (fun z hz ↦ norm_fderiv_extend_le_of_pos a hk₁ hz)
      (fun _ hz _ hw ↦ norm_fderiv_extend_sub_le hΩ hk a hz hw)
      (hp x) (hp y) (hdom x x) (hdom x y) (hdom y y)
    have hfv : ‖v x - v y‖ ≤ ‖v‖ * dist x y ^ (α : ℝ) := by
      simpa only [dist_eq_norm, coe_nnNorm] using v.holderWith_nnnorm.dist_le x y
    have hfp : ‖p x - p y‖ ≤ ‖p‖ * dist x y ^ (α : ℝ) := by
      simpa only [dist_eq_norm, coe_nnNorm] using p.holderWith_nnnorm.dist_le x y
    calc _ ≤ _ := h
         _ ≤ ‖a‖ * (‖v‖ * dist x y ^ (α : ℝ)) +
             ‖a‖ * ‖v‖ * (‖p‖ * dist x y ^ (α : ℝ)) := by
               gcongr
               exact v.norm_apply_le y
         _ = _ := by ring
  exact (HolderSpace.norm_le_of_norm_le_of_norm_sub_le (by positivity) (by positivity)
    hv hdif).trans_eq (by ring)

end TauCeti.CkHolderSpaceOn
