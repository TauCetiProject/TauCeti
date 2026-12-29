/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Basic
import TauCeti.Geometry.Manifold.Flow.NormedSpace

/-!
# Ideal contact boundary of a positive dilation

Normalization picks the unique unit representative of each escaping orbit. This identifies
the quotient with the unit sphere, including for norms whose spheres have corners.
-/

public section

open NormedSpace Set
open scoped Manifold

namespace TauCeti.IdealContactBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point escapes under positive dilation exactly when it is nonzero. -/
theorem mem_compl_liouvilleSkeleton_dilation {c : ℝ} (hc : 0 < c) {x : E} :
    x ∈ (liouvilleSkeleton (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y))ᶜ ↔ x ≠ 0 := by
  rw [mem_compl_iff, liouvilleSkeleton_dilation hc, mem_singleton_iff]

/-- Every unit vector escapes under positive dilation. -/
theorem mem_compl_liouvilleSkeleton_dilation_of_mem_sphere {c : ℝ} (hc : 0 < c)
    (x : Metric.sphere (0 : E) 1) :
    (x : E) ∈ (liouvilleSkeleton (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y))ᶜ :=
  (mem_compl_liouvilleSkeleton_dilation hc).mpr (ne_zero_of_mem_unit_sphere x)

/-- The unit sphere is a global section of the escaping dilation orbits. -/
noncomputable def sphereHomeomorph {c : ℝ} (hc : 0 < c) :
    Metric.sphere (0 : E) 1 ≃ₜ
      IdealContactBoundary (show (x : E) → TangentSpace 𝓘(ℝ, E) x from fun x ↦ c • x) := by
  let Z : (x : E) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ c • x
  have hn (x : ↥(liouvilleSkeleton Z)ᶜ) : (x : E) ≠ 0 :=
    (mem_compl_liouvilleSkeleton_dilation hc).mp x.property
  have hs := mem_compl_liouvilleSkeleton_dilation_of_mem_sphere (E := E) hc
  let σ : C(Metric.sphere (0 : E) 1, ↥(liouvilleSkeleton Z)ᶜ) :=
    ⟨fun x ↦ ⟨x, hs x⟩, continuous_subtypeVal.subtype_mk hs⟩
  refine homeomorphOfSection σ (normalizeToSphere Subtype.val continuous_subtypeVal hn) ?_ ?_ ?_
  · intro x y t h
    apply Subtype.ext
    rw [coe_normalizeToSphere_apply, coe_normalizeToSphere_apply, ← h]
    simp only [flowOf_dilation, normalize_smul_of_pos (Real.exp_pos _)]
  · intro x
    apply Subtype.ext
    rw [coe_normalizeToSphere_apply]
    exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)
  · intro x
    symm
    apply mk_eq_mk_of_flowOf_eq (t := -Real.log ‖(x : E)‖ / c)
    simp only [flowOf_dilation, mul_div_cancel₀ _ hc.ne', Real.exp_neg,
      Real.exp_log (norm_pos_iff.mpr (hn x)), σ, ContinuousMap.coe_mk,
      coe_normalizeToSphere_apply, NormedSpace.normalize]

/-- The unit direction represents its own dilation orbit on the ideal boundary. -/
@[simp] theorem sphereHomeomorph_apply {c : ℝ} (hc : 0 < c) (x : Metric.sphere (0 : E) 1) :
    sphereHomeomorph hc x = mk (Z := fun y : E ↦ c • y) (I := 𝓘(ℝ, E))
      ⟨x, mem_compl_liouvilleSkeleton_dilation_of_mem_sphere hc x⟩ := by
  rw [sphereHomeomorph, homeomorphOfSection_apply, ContinuousMap.coe_mk]

/-- The section representative of an escaping trajectory is its unit direction. -/
@[simp] theorem coe_sphereHomeomorph_symm_mk {c : ℝ} (hc : 0 < c)
    (x : ↥(liouvilleSkeleton (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x))ᶜ) :
    ((sphereHomeomorph (E := E) hc).symm (mk x) : E) = NormedSpace.normalize (x : E) := by
  rw [sphereHomeomorph, homeomorphOfSection_symm_mk, coe_normalizeToSphere_apply]

end TauCeti.IdealContactBoundary
