/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Covector
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Adjoint
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Covector

/-!
# Tangential projection of alternating forms

For nonzero `ν`, pullback by orthogonal projection onto `νᗮ` retains exactly the part of a form
detected by wedging with `ν♭`. For unit `ν`, the pullback is exterior multiplication by `ν♭`
followed by contraction with `ν`. More generally, pullback by orthogonal projection onto any
subspace is an orthogonal projection for the Gram inner product and hence does not increase
the Gram norm.
-/

public section

open ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace ContinuousAlternatingMap

variable {𝕜 V F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] {K : Submodule 𝕜 V}
  [K.HasOrthogonalProjection]

/-- Pullback by orthogonal projection preserves values on tuples in the subspace. -/
theorem compContinuousLinearMap_starProjection_apply_of_mem (α : V [⋀^ι]→L[𝕜] F)
    {v : ι → V} (hv : ∀ i, v i ∈ K) : α.compContinuousLinearMap K.starProjection v = α v := by
  rw [compContinuousLinearMap_apply]
  exact congrArg α (funext fun i ↦ Submodule.starProjection_eq_self_iff.mpr (hv i))

/-- Pullbacks by orthogonal projection agree exactly when the maps agree on the subspace. -/
theorem compContinuousLinearMap_starProjection_eq_iff {α β : V [⋀^ι]→L[𝕜] F} :
    α.compContinuousLinearMap K.starProjection = β.compContinuousLinearMap K.starProjection ↔
      ∀ v : ι → V, (∀ i, v i ∈ K) → α v = β v := by
  constructor
  · intro h v hv
    rw [← α.compContinuousLinearMap_starProjection_apply_of_mem hv,
      ← β.compContinuousLinearMap_starProjection_apply_of_mem hv, h]
  · intro h
    ext v
    rw [compContinuousLinearMap_apply, compContinuousLinearMap_apply]
    exact h _ fun i ↦ Submodule.starProjection_apply_mem _ _

end ContinuousAlternatingMap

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
      rw [compContinuousLinearMap_apply, compContinuousLinearMap_apply]
      exact α.compContinuousLinearMap_starProjection_apply_of_mem fun i ↦ (v i).property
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

/-- For a nonzero normal, wedging with its dual detects equality of the projected forms. -/
theorem compContinuousLinearMap_starProjection_eq_iff_wedgeCovector_eq {ν : V} (hν : ν ≠ 0)
    {α β : V [⋀^Fin k]→L[ℝ] ℝ} :
    α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection =
      β.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection ↔
      wedgeCovector ν k α = wedgeCovector ν k β := by
  constructor
  · intro h
    rw [← wedgeCovector_compContinuousLinearMap_starProjection ν α,
      ← wedgeCovector_compContinuousLinearMap_starProjection ν β, h]
  · intro h
    have ha : ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ ν) ≠ 0 := by
      rw [Ne, ofSubsingleton_eq_zero_iff, ← norm_eq_zero, innerSL_apply_norm, norm_eq_zero]
      exact hν
    have hN : ∀ u, u ∈ (ℝ ∙ ν)ᗮ ↔
        ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ ν) ![u] = 0 := by
      intro u
      simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have he := (wedge_eq_iff_compContinuousLinearMap_subtypeL_eq ha hN
      (α := α) (β := β)).mp (by ext v; simp only [ofSubsingleton_innerSL_wedge_apply, h])
    rw [compContinuousLinearMap_starProjection_eq_iff]
    intro v hv
    simpa [Function.comp_def] using DFunLike.congr_fun he (fun i ↦ ⟨v i, hv i⟩)

namespace Covector

/-- Pullback by orthogonal projection onto a subspace discards a Gram-orthogonal component. -/
@[simp]
theorem inner_sub_compContinuousLinearMap_starProjection (α β : Covector V k) (K : Submodule ℝ V) :
    ⟪α - toCovector (α.ofCovector.compContinuousLinearMap K.starProjection),
      toCovector (β.ofCovector.compContinuousLinearMap K.starProjection)⟫ = 0 := by
  have hsymm := K.starProjection_isSymmetric.exteriorPower_map k
  rw [← (toExteriorPower V k).inner_map_map, map_sub, toExteriorPower_compContinuousLinearMap,
    toExteriorPower_compContinuousLinearMap, K.starProjection_isSymmetric.adjoint_eq,
    inner_sub_left]
  rw [hsymm _ _, ← LinearMap.comp_apply, ← exteriorPower.map_comp,
    ← ContinuousLinearMap.toLinearMap_comp,
    Submodule.starProjection_comp_starProjection_of_le le_rfl, sub_self]

/-- Pullback by orthogonal projection onto a subspace is contractive in the Gram norm. -/
theorem norm_compContinuousLinearMap_starProjection_le (α : Covector V k) (K : Submodule ℝ V) :
    ‖toCovector (α.ofCovector.compContinuousLinearMap K.starProjection)‖ ≤ ‖α‖ := by
  exact (α.norm_compContinuousLinearMap_le K.starProjection).trans
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) K.starProjection_norm_le))

end Covector

end TauCeti
