/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Symplectic.Liouville.RelativeSkeleton
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Basic
import TauCeti.Geometry.Manifold.Flow.NormedSpace

/-!
# Product stops for radial Liouville spaces

For the radial Liouville field the flow scales vectors by positive scalars. Each escaping
orbit meets the unit sphere once, so a stop can be specified by its unit directions.
On a product we use the max norm section of the diagonal scaling action. Its corners do
not affect the homeomorphism to the ideal contact boundary. The inverse takes an orbit
class to its normalized representative. We use the dilation flow description of the
relative Liouville skeleton to identify it with the cone on these representatives.

We prove the relative skeleton product formula of Ganatra–Pardon–Shende, *Sectorial descent
for wrapped Fukaya categories*, §1.2, (1.5), in this model. Intersecting a linear subspace
with the sphere gives a stop whose contribution to the product skeleton is precisely that
subspace. This includes stabilization by the two ends of a real line in the plane.
-/

public section

open NormedSpace Set
open scoped Manifold Pointwise

namespace TauCeti.Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial relative skeleton, consisting of the origin and all rays with direction in
`s`. Only the unit vectors of `s` contribute. -/
def relativeSkeleton (s : Set E) : Set E := {x | x = 0 ∨ NormedSpace.normalize x ∈ s}

/-- The relative skeleton as a set of rays together with the origin. -/
theorem relativeSkeleton_def (s : Set E) :
    relativeSkeleton s = {x | x = 0 ∨ NormedSpace.normalize x ∈ s} := by
  rw [relativeSkeleton]

/-- A nonzero vector belongs exactly when its direction lies in the stop. -/
@[simp, grind =] theorem mem_relativeSkeleton {x : E} {s : Set E} :
    x ∈ relativeSkeleton s ↔ x = 0 ∨ NormedSpace.normalize x ∈ s := Iff.rfl

/-- The origin belongs to every relative skeleton. -/
theorem zero_mem_relativeSkeleton (s : Set E) : (0 : E) ∈ relativeSkeleton s :=
  mem_relativeSkeleton.mpr (Or.inl rfl)

/-- With no stopped directions only the origin remains. -/
@[simp] theorem relativeSkeleton_empty : relativeSkeleton (∅ : Set E) = {0} := by
  ext x
  simp

/-- Enlarging a stop enlarges its cone. -/
@[gcongr] theorem relativeSkeleton_mono {s t : Set E} (h : s ⊆ t) :
    relativeSkeleton s ⊆ relativeSkeleton t :=
  fun _ hx ↦ mem_relativeSkeleton.mpr ((mem_relativeSkeleton.mp hx).imp_right (@h _))

/-- A unit vector is skeletal precisely when it is stopped. -/
theorem mem_relativeSkeleton_of_norm_eq_one {x : E} {s : Set E} (hx : ‖x‖ = 1) :
    x ∈ relativeSkeleton s ↔ x ∈ s := by
  have h : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
  rw [mem_relativeSkeleton, or_iff_right h, normalize_eq_self_of_norm_eq_one hx]

/-- The unit section recovers exactly the unit directions of the stop. -/
@[simp] theorem sphere_inter_relativeSkeleton (s : Set E) :
    Metric.sphere 0 1 ∩ relativeSkeleton s = Metric.sphere 0 1 ∩ s := by
  ext x
  simp only [mem_inter_iff, Metric.mem_sphere, dist_zero_right]
  exact and_congr_right fun hx ↦ mem_relativeSkeleton_of_norm_eq_one hx

/-- Discarding directions off the unit sphere leaves the cone unchanged. -/
@[simp] theorem relativeSkeleton_sphere_inter (s : Set E) :
    relativeSkeleton (Metric.sphere 0 1 ∩ s) = relativeSkeleton s := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  simp [hx, norm_normalize hx]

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
@[simp, grind =] theorem mem_productStop {p : E × F} {s : Set E} {t : Set F} :
    p ∈ productStop s t ↔ ‖p‖ = 1 ∧ p.1 ∈ relativeSkeleton s ∧ p.2 ∈ relativeSkeleton t := by
  rw [productStop_def, mem_inter_iff, Metric.mem_sphere, dist_zero_right, mem_prod]

/-- Exchanging the factors exchanges the stops. -/
@[simp] theorem preimage_swap_productStop (s : Set E) (t : Set F) :
    Prod.swap ⁻¹' productStop t s = productStop s t := by
  ext p
  simp [Prod.norm_def, max_comm, and_comm]

/-- The product stop is monotone in each factor. -/
@[gcongr] theorem productStop_mono {s s' : Set E} {t t' : Set F} (hs : s ⊆ s') (ht : t ⊆ t') :
    productStop s t ⊆ productStop s' t' := by
  rw [productStop_def, productStop_def]
  exact inter_subset_inter_right _ (prod_mono (relativeSkeleton_mono hs) (relativeSkeleton_mono ht))

/-- An empty right stop leaves only directions along the first factor. -/
@[simp] theorem productStop_empty_right (s : Set E) :
    productStop s (∅ : Set F) = (Metric.sphere 0 1 ∩ s) ×ˢ {0} := by
  rw [productStop_def, relativeSkeleton_empty]
  ext ⟨x, y⟩
  by_cases hy : y = 0
  · simp only [hy, mem_inter_iff, Metric.mem_sphere, dist_zero_right, Prod.norm_def,
      norm_zero, max_eq_left (norm_nonneg x), mem_prod, mem_singleton_iff, and_true]
    exact and_congr_right fun hx ↦ mem_relativeSkeleton_of_norm_eq_one hx
  simp [hy]

/-- An empty left stop leaves only directions along the second factor. -/
@[simp] theorem productStop_empty_left (t : Set F) :
    productStop (∅ : Set E) t = {0} ×ˢ (Metric.sphere 0 1 ∩ t) := by
  rw [← preimage_swap_productStop, productStop_empty_right]
  ext p
  simp [and_comm]

/-- Two closed stops give a closed stop on the product. -/
theorem isClosed_productStop {s : Set E} {t : Set F} (hs : IsClosed s) (ht : IsClosed t) :
    IsClosed (productStop s t) := by
  rw [productStop_def]
  exact Metric.isClosed_sphere.inter ((isClosed_relativeSkeleton hs).prod
    (isClosed_relativeSkeleton ht))

/-- Positive dilations preserve membership in the relative skeleton in both directions. -/
theorem smul_mem_relativeSkeleton_iff {r : ℝ} (hr : 0 < r) (x : E) (s : Set E) :
    r • x ∈ relativeSkeleton s ↔ x ∈ relativeSkeleton s := by
  simp [normalize_smul_of_pos hr, hr.ne']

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
  simp only [NormedSpace.normalize, Prod.smul_fst, Prod.smul_snd, smul_mem_relativeSkeleton_iff hr]

/-- The unit directions of a real subspace generate exactly that subspace. -/
@[simp] theorem _root_.Submodule.relativeSkeleton_coe (V : Submodule ℝ E) :
    relativeSkeleton (V : Set E) = V := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  simp only [mem_relativeSkeleton, hx, false_or, SetLike.mem_coe]
  rw [NormedSpace.normalize, V.smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr hx))]

/-- The cone on a sphere section is the relative Liouville skeleton for every positive
dilation rate, in particular for the radial Liouville field of rate one half. -/
theorem relativeLiouvilleSkeleton_sphere_inter {c : ℝ} (hc : 0 < c) (s : Set E) :
    relativeLiouvilleSkeleton (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) (Metric.sphere 0 1 ∩ s) =
      relativeSkeleton s := by
  rw [relativeLiouvilleSkeleton_dilation hc]
  ext x
  rw [mem_insert_iff, mem_relativeSkeleton]
  by_cases hx : x = 0
  · simp [hx]
  rw [or_iff_right hx, or_iff_right hx, Set.mem_smul]
  constructor
  · rintro ⟨r, hr, y, ⟨hy, hys⟩, rfl⟩
    rwa [normalize_smul_of_pos (mem_Ioi.mp hr),
      normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hy)]
  · exact fun h ↦ ⟨‖x‖, norm_pos_iff.mpr hx, NormedSpace.normalize x,
      ⟨mem_sphere_zero_iff_norm.mpr (norm_normalize hx), h⟩, norm_smul_normalize x⟩

/-- The diagonal dilation trajectory meets the product stop or stays skeletal exactly
when each component is in the corresponding relative Liouville skeleton. -/
theorem relativeLiouvilleSkeleton_productStop {c : ℝ} (hc : 0 < c) (s : Set E) (t : Set F) :
    relativeLiouvilleSkeleton (I := 𝓘(ℝ, E × F)) (fun p : E × F ↦ c • p) (productStop s t) =
      relativeLiouvilleSkeleton (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) (Metric.sphere 0 1 ∩ s) ×ˢ
      relativeLiouvilleSkeleton (I := 𝓘(ℝ, F)) (fun y : F ↦ c • y) (Metric.sphere 0 1 ∩ t) := by
  have h : Metric.sphere 0 1 ∩ productStop s t = productStop s t := by
    rw [productStop_def, ← inter_assoc, inter_self]
  rw [← h, relativeLiouvilleSkeleton_sphere_inter hc, relativeSkeleton_productStop,
    relativeLiouvilleSkeleton_sphere_inter hc, relativeLiouvilleSkeleton_sphere_inter hc]

open IdealContactBoundary

/-- Every unit vector escapes under positive dilation. -/
theorem sphere_mem_compl_liouvilleSkeleton {c : ℝ} (hc : 0 < c)
    (x : Metric.sphere (0 : E) 1) :
    (x : E) ∈ (liouvilleSkeleton (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y))ᶜ := by
  rw [mem_compl_iff, liouvilleSkeleton_dilation hc, mem_singleton_iff]
  exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp x.property).trans_ne one_ne_zero)

/-- The unit sphere is a global section of the escaping dilation orbits. -/
noncomputable def sphereHomeomorph {c : ℝ} (hc : 0 < c) :
    Metric.sphere (0 : E) 1 ≃ₜ
      IdealContactBoundary (show (x : E) → TangentSpace 𝓘(ℝ, E) x from fun x ↦ c • x) := by
  let Z : (x : E) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ c • x
  have hZ : liouvilleSkeleton Z = {0} := liouvilleSkeleton_dilation hc
  have hn (x : ↥(liouvilleSkeleton Z)ᶜ) : (x : E) ≠ 0 := by
    simpa only [mem_compl_iff, hZ, mem_singleton_iff] using x.property
  have hs := sphere_mem_compl_liouvilleSkeleton (E := E) hc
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
      ⟨x, sphere_mem_compl_liouvilleSkeleton hc x⟩ := by
  rw [sphereHomeomorph, homeomorphOfSection_apply, ContinuousMap.coe_mk]

/-- The section representative of an escaping trajectory is its unit direction. -/
@[simp] theorem coe_sphereHomeomorph_symm_mk {c : ℝ} (hc : 0 < c)
    (x : ↥(liouvilleSkeleton (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x))ᶜ) :
    ((sphereHomeomorph (E := E) hc).symm (mk x) : E) = NormedSpace.normalize (x : E) := by
  rw [sphereHomeomorph, homeomorphOfSection_symm_mk, coe_normalizeToSphere_apply]

/-- On the ideal contact boundary the product stop consists exactly of the classes
represented by escaping points of the product of the two relative skeleta. -/
theorem preimage_productStop_sphereHomeomorph_symm {c : ℝ} (hc : 0 < c)
    (s : Set E) (t : Set F) :
    (fun q ↦ ((sphereHomeomorph (E := E × F) hc).symm q : E × F)) ⁻¹' productStop s t =
      mk '' {p : ↥(liouvilleSkeleton (I := 𝓘(ℝ, E × F)) (fun p : E × F ↦ c • p))ᶜ |
        (p : E × F) ∈ relativeSkeleton s ×ˢ relativeSkeleton t} := by
  ext q
  obtain ⟨p, rfl⟩ := mk_surjective q
  have h (x : ↥(liouvilleSkeleton (I := 𝓘(ℝ, E × F)) (fun p : E × F ↦ c • p))ᶜ) :
      ((sphereHomeomorph (E := E × F) hc).symm (mk x) : E × F) ∈ productStop s t ↔
        (x : E × F) ∈ relativeSkeleton s ×ˢ relativeSkeleton t := by
    have hx : (x : E × F) ≠ 0 := by
      simpa only [mem_compl_iff, liouvilleSkeleton_dilation hc, mem_singleton_iff] using x.property
    rw [coe_sphereHomeomorph_symm_mk, ← relativeSkeleton_productStop, mem_relativeSkeleton,
      or_iff_right hx]
  rw [mem_preimage]
  exact ⟨fun hp ↦ ⟨p, (h p).mp hp, rfl⟩, by
    rintro ⟨x, hx, he⟩
    rw [← he]
    exact (h x).mpr hx⟩

end TauCeti.Radial
