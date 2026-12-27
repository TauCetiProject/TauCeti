/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Normalize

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

public section

open NormedSpace Set

namespace TauCeti.Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial relative skeleton, consisting of the origin and all rays with direction in
`s`. Only the unit vectors of `s` contribute. -/
def relativeSkeleton (s : Set E) : Set E := {x | x = 0 ∨ normalize x ∈ s}

/-- The relative skeleton as a set of rays together with the origin. -/
theorem relativeSkeleton_def (s : Set E) :
    relativeSkeleton s = {x | x = 0 ∨ normalize x ∈ s} := by
  rw [relativeSkeleton]

/-- A nonzero vector belongs exactly when its direction lies in the stop. -/
theorem mem_relativeSkeleton {x : E} {s : Set E} :
    x ∈ relativeSkeleton s ↔ x = 0 ∨ normalize x ∈ s := Iff.rfl

/-- The origin belongs to every relative skeleton. -/
@[simp] theorem zero_mem_relativeSkeleton (s : Set E) : (0 : E) ∈ relativeSkeleton s :=
  mem_relativeSkeleton.mpr (Or.inl rfl)

/-- The product stop on the unit cross-section of simultaneous radial scaling. -/
def productStop (s : Set E) (t : Set F) : Set (E × F) :=
  Metric.sphere 0 1 ∩ (relativeSkeleton s ×ˢ relativeSkeleton t)

/-- The product stop is the unit section of the product of the cones. -/
theorem productStop_def (s : Set E) (t : Set F) :
    productStop s t = Metric.sphere 0 1 ∩ (relativeSkeleton s ×ˢ relativeSkeleton t) := by
  rw [productStop]

/-- Membership requires unit norm and membership of each component in its cone. -/
theorem mem_productStop {p : E × F} {s : Set E} {t : Set F} :
    p ∈ productStop s t ↔ ‖p‖ = 1 ∧ p.1 ∈ relativeSkeleton s ∧ p.2 ∈ relativeSkeleton t := by
  rw [productStop_def, mem_inter_iff, Metric.mem_sphere, dist_zero_right, mem_prod]

/-- Exchanging the factors exchanges the stops. -/
@[simp] theorem preimage_swap_productStop (s : Set E) (t : Set F) :
    Prod.swap ⁻¹' productStop t s = productStop s t := by
  ext p
  simp [mem_productStop, Prod.norm_def, max_comm, and_comm]

/-- Two closed stops give a closed stop on the product. -/
theorem isClosed_productStop {s : Set E} {t : Set F} (hs : IsClosed s) (ht : IsClosed t) :
    IsClosed (productStop s t) :=
  Metric.isClosed_sphere.inter
    ((isClosed_setOf_eq_zero_or_normalize_mem hs).prod
      (isClosed_setOf_eq_zero_or_normalize_mem ht))

/-- Positive dilations preserve membership in the relative skeleton in both directions. -/
@[simp] theorem smul_mem_relativeSkeleton_iff {r : ℝ} (hr : 0 < r) (x : E) (s : Set E) :
    r • x ∈ relativeSkeleton s ↔ x ∈ relativeSkeleton s := by
  simp [relativeSkeleton, normalize_smul_of_pos hr, hr.ne']

/-- Taking the cone on the product stop recovers the product of the two cones, including
the two strata where exactly one factor is zero. -/
@[simp] theorem relativeSkeleton_productStop (s : Set E) (t : Set F) :
    relativeSkeleton (productStop s t) = relativeSkeleton s ×ˢ relativeSkeleton t := by
  ext p
  by_cases hp : p = 0
  · simp [hp]
  have hr := inv_pos.mpr (norm_pos_iff.mpr hp)
  rw [mem_relativeSkeleton, or_iff_right hp, mem_productStop, norm_normalize hp,
    and_iff_right rfl, mem_prod]
  simp only [normalize, Prod.smul_fst, Prod.smul_snd, smul_mem_relativeSkeleton_iff hr]

/-- The unit directions of a real subspace generate exactly that subspace. -/
@[simp] theorem _root_.Submodule.relativeSkeleton_sphere_inter (V : Submodule ℝ E) :
    relativeSkeleton (Metric.sphere 0 1 ∩ (V : Set E)) = V := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  simp only [mem_relativeSkeleton, hx, false_or, mem_inter_iff, Metric.mem_sphere,
    dist_zero_right, norm_normalize hx, true_and, SetLike.mem_coe]
  exact V.smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr hx))

end TauCeti.Radial
