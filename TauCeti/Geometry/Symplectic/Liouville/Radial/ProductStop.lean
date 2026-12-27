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

/-- With no stopped directions only the origin remains. -/
@[simp] theorem relativeSkeleton_empty : relativeSkeleton (∅ : Set E) = {0} := by
  ext x
  simp [mem_relativeSkeleton]

/-- Enlarging a stop enlarges its cone. -/
@[gcongr] theorem relativeSkeleton_mono {s t : Set E} (h : s ⊆ t) :
    relativeSkeleton s ⊆ relativeSkeleton t :=
  fun _ hx ↦ mem_relativeSkeleton.mpr ((mem_relativeSkeleton.mp hx).imp_right (@h _))

/-- The unit section recovers exactly the unit directions of the stop. -/
@[simp] theorem sphere_inter_relativeSkeleton (s : Set E) :
    Metric.sphere 0 1 ∩ relativeSkeleton s = Metric.sphere 0 1 ∩ s := by
  ext x
  simp only [mem_inter_iff, Metric.mem_sphere, dist_zero_right]
  refine and_congr_right fun hx ↦ ?_
  have h : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
  rw [mem_relativeSkeleton, or_iff_right h, normalize_eq_self_of_norm_eq_one hx]

/-- Discarding directions off the unit sphere leaves the cone unchanged. -/
@[simp] theorem relativeSkeleton_sphere_inter (s : Set E) :
    relativeSkeleton (Metric.sphere 0 1 ∩ s) = relativeSkeleton s := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  simp [mem_relativeSkeleton, hx, norm_normalize hx]

/-- The cone on a closed set of directions is closed, including at the origin. -/
theorem isClosed_relativeSkeleton {s : Set E} (hs : IsClosed s) :
    IsClosed (relativeSkeleton s) := by
  rw [relativeSkeleton_def]
  exact isClosed_setOf_eq_zero_or_normalize_mem hs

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

/-- The product stop is monotone in each factor. -/
@[gcongr] theorem productStop_mono {s s' : Set E} {t t' : Set F} (hs : s ⊆ s') (ht : t ⊆ t') :
    productStop s t ⊆ productStop s' t' := by
  rw [productStop_def, productStop_def]
  exact inter_subset_inter_right _ (prod_mono (relativeSkeleton_mono hs) (relativeSkeleton_mono ht))

/-- An empty right stop leaves only directions along the first factor. -/
@[simp] theorem productStop_empty_right (s : Set E) :
    productStop s (∅ : Set F) = (Metric.sphere 0 1 ∩ s) ×ˢ {0} := by
  rw [productStop_def, relativeSkeleton_empty, ← sphere_inter_relativeSkeleton s]
  ext ⟨x, y⟩
  by_cases hy : y = 0
  · simp [hy, Prod.norm_def, -sphere_inter_relativeSkeleton]
  simp [hy]

/-- An empty left stop leaves only directions along the second factor. -/
@[simp] theorem productStop_empty_left (t : Set F) :
    productStop (∅ : Set E) t = {0} ×ˢ (Metric.sphere 0 1 ∩ t) := by
  rw [← preimage_swap_productStop, productStop_empty_right]
  ext p
  simp [and_comm]

/-- The product of two unstopped spaces is unstopped. -/
@[simp] theorem productStop_empty_empty :
    productStop (∅ : Set E) (∅ : Set F) = ∅ := by
  simp

/-- Two closed stops give a closed stop on the product. -/
theorem isClosed_productStop {s : Set E} {t : Set F} (hs : IsClosed s) (ht : IsClosed t) :
    IsClosed (productStop s t) := by
  rw [productStop_def]
  exact Metric.isClosed_sphere.inter ((isClosed_relativeSkeleton hs).prod
    (isClosed_relativeSkeleton ht))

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
@[simp] theorem _root_.Submodule.relativeSkeleton_coe (V : Submodule ℝ E) :
    relativeSkeleton (V : Set E) = V := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  simp only [mem_relativeSkeleton, hx, false_or, SetLike.mem_coe]
  rw [normalize, V.smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr hx))]

end TauCeti.Radial
