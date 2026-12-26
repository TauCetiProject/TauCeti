/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Product stops for radial Liouville spaces

For the radial Liouville field the flow scales vectors by positive scalars. Each escaping
orbit meets the unit sphere once, so a stop can be specified by its unit directions.
On a product we use the max norm section of the diagonal scaling action. Its corners do
not matter for this set-theoretic model of the ideal boundary.

We prove the relative skeleton product formula of Ganatra–Pardon–Shende, *Sectorial descent
for wrapped Fukaya categories*, §1.2, (1.5), in this model. Intersecting a linear subspace
with the sphere gives a stop whose contribution to the product skeleton is precisely that
subspace. This includes stabilization by the two ends of a real line in the plane.
-/

@[expose] public section

open NormedSpace Set Topology

namespace TauCeti.Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial relative skeleton, consisting of the origin and all rays with direction in
`s`. Only the unit vectors of `s` contribute. -/
def relativeSkeleton (s : Set E) : Set E := {x | x = 0 ∨ normalize x ∈ s}

/-- The product stop on the unit cross-section of simultaneous radial scaling. -/
def productStop (s : Set E) (t : Set F) : Set (E × F) :=
  Metric.sphere 0 1 ∩ (relativeSkeleton s ×ˢ relativeSkeleton t)

/-- The cone including its vertex is closed for a closed stop. -/
theorem isClosed_relativeSkeleton {s : Set E} (hs : IsClosed s) :
    IsClosed (relativeSkeleton s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  change ¬ (x = 0 ∨ normalize x ∈ s) at hx
  obtain ⟨hne, hout⟩ := not_or.mp hx
  have hc : ContinuousAt normalize x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul continuousAt_id
  filter_upwards [isOpen_ne.mem_nhds hne, hc (hs.isOpen_compl.mem_nhds hout)] with y hy h
  exact not_or.mpr ⟨hy, h⟩

/-- Two closed stops give a closed stop on the product. -/
theorem isClosed_productStop {s : Set E} {t : Set F} (hs : IsClosed s) (ht : IsClosed t) :
    IsClosed (productStop s t) :=
  Metric.isClosed_sphere.inter ((isClosed_relativeSkeleton hs).prod (isClosed_relativeSkeleton ht))

/-- Positive dilations preserve membership in the relative skeleton in both directions. -/
theorem smul_mem_relativeSkeleton_iff {r : ℝ} (hr : 0 < r) (x : E) (s : Set E) :
    r • x ∈ relativeSkeleton s ↔ x ∈ relativeSkeleton s := by
  simp [relativeSkeleton, normalize_smul_of_pos hr, hr.ne']

/-- Taking the cone on the product stop recovers the product of the two cones, including
the two strata where exactly one factor is zero. -/
theorem relativeSkeleton_productStop (s : Set E) (t : Set F) :
    relativeSkeleton (productStop s t) = relativeSkeleton s ×ˢ relativeSkeleton t := by
  ext p
  by_cases hp : p = 0
  · simp [hp, relativeSkeleton]
  have hr := inv_pos.mpr (norm_pos_iff.mpr hp)
  change (p = 0 ∨ normalize p ∈ productStop s t) ↔ _
  rw [or_iff_right hp, productStop, mem_inter_iff, Metric.mem_sphere, dist_zero_right,
    norm_normalize hp, and_iff_right rfl]
  change (‖p‖⁻¹ • p.1 ∈ relativeSkeleton s ∧ ‖p‖⁻¹ • p.2 ∈ relativeSkeleton t) ↔ _
  rw [smul_mem_relativeSkeleton_iff hr, smul_mem_relativeSkeleton_iff hr]
  rfl

/-- The unit directions of a real subspace generate exactly that subspace. -/
theorem relativeSkeleton_submodule (V : Submodule ℝ E) :
    relativeSkeleton (Metric.sphere 0 1 ∩ (V : Set E)) = V := by
  ext x
  by_cases hx : x = 0
  · simp [hx, relativeSkeleton]
  simp only [relativeSkeleton, mem_ofPred_eq, hx, false_or, mem_inter_iff, Metric.mem_sphere,
    dist_zero_right, norm_normalize hx, true_and, SetLike.mem_coe]
  exact ⟨fun h => by simpa using V.smul_mem ‖x‖ h, fun h => V.smul_mem ‖x‖⁻¹ h⟩

end TauCeti.Radial
