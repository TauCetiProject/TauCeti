/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Cylindrical
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Product.Stop

/-!
# Boundary at infinity of a radial product

In sphere coordinates the boundary at infinity of a product is the product stop of
the two boundaries provided both sets contain the origin. This condition controls
the two axes, where one trajectory is stationary. No cylindricality is required.
Taking relative skeleta gives the radial case of Ganatra, Pardon and Shende,
*Sectorial descent for wrapped Fukaya categories*, §1.2, (1.5).
-/

public section

open Filter Set
open scoped Manifold

namespace TauCeti.Radial

open IdealContactBoundary

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ}

/-- The boundary at infinity for dilation of rate `c`, expressed as unit vectors. -/
noncomputable def boundaryDirections (hc : 0 < c) (s : Set E) : Set E :=
  (fun q ↦ ((sphereHomeomorph (E := E) hc).symm q : E)) ''
    liouvilleBoundaryAtInfinity (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) s

/-- The sphere coordinates of the image of the ideal boundary at infinity. -/
theorem boundaryDirections_def (hc : 0 < c) (s : Set E) :
    boundaryDirections hc s = (fun q ↦ ((sphereHomeomorph (E := E) hc).symm q : E)) ''
      liouvilleBoundaryAtInfinity (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) s := by
  rw [boundaryDirections]

/-- A unit vector belongs to the boundary precisely when its forward ray eventually
stays in the set. -/
@[simp, grind =] theorem mem_boundaryDirections_iff (hc : 0 < c) (s : Set E) (x : E) :
    x ∈ boundaryDirections hc s ↔ ‖x‖ = 1 ∧ ∀ᶠ t : ℝ in atTop, Real.exp (c * t) • x ∈ s := by
  rw [boundaryDirections_def, mem_image, (sphereHomeomorph (E := E) hc).surjective.exists]
  simp only [Homeomorph.symm_apply_apply]
  simp only [sphereHomeomorph_apply, mk_mem_liouvilleBoundaryAtInfinity_iff
    (contMDiff_dilation c 1) (isCompleteVectorField_dilation c), flowOf_dilation]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mem_sphere_zero_iff_norm.mp u.property, hu⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx⟩, h, rfl⟩

/-- The cone on the boundary detects the same tail condition even at zero if
the stationary trajectory lies in the set. -/
theorem mem_relativeSkeleton_boundaryDirections_iff (hc : 0 < c) {s : Set E}
    (hs : 0 ∈ s) (x : E) :
    x ∈ relativeSkeleton (boundaryDirections hc s) ↔
      ∀ᶠ t : ℝ in atTop, Real.exp (c * t) • x ∈ s := by
  by_cases hx : x = 0
  · simp [hx, hs]
  let p : ↥(liouvilleSkeleton (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x))ᶜ :=
    ⟨x, (mem_compl_liouvilleSkeleton_dilation hc).mpr hx⟩
  have h := coe_sphereHomeomorph_symm_mk hc p
  dsimp only [p] at h
  rw [mem_relativeSkeleton, or_iff_right hx, boundaryDirections_def, mem_image, ← h]
  simp only [Subtype.coe_inj, (sphereHomeomorph hc).symm.injective.eq_iff,
    exists_eq_right, mk_mem_liouvilleBoundaryAtInfinity_iff (contMDiff_dilation c 1)
      (isCompleteVectorField_dilation c), flowOf_dilation]

/-- The boundary of a product in sphere coordinates, including the axial directions. -/
theorem boundaryDirections_prod (hc : 0 < c) {s : Set E} {t : Set F}
    (hs : 0 ∈ s) (ht : 0 ∈ t) :
    boundaryDirections hc (s ×ˢ t) = productStop (boundaryDirections hc s)
      (boundaryDirections hc t) := by
  ext p
  simp only [mem_boundaryDirections_iff, mem_prod, Prod.smul_fst, Prod.smul_snd,
    eventually_and, mem_productStop, mem_relativeSkeleton_boundaryDirections_iff hc hs,
    mem_relativeSkeleton_boundaryDirections_iff hc ht]

/-- The boundary of a radial cone recovers precisely its unit directions. -/
@[simp] theorem boundaryDirections_relativeSkeleton (hc : 0 < c) (s : Set E) :
    boundaryDirections hc (relativeSkeleton s) = Metric.sphere 0 1 ∩ s := by
  ext x
  simp only [mem_boundaryDirections_iff, smul_mem_relativeSkeleton_iff (Real.exp_pos _),
    eventually_const, mem_inter_iff, mem_sphere_zero_iff_norm]
  exact and_congr_right fun hx ↦ mem_relativeSkeleton_iff_of_norm_eq_one hx

/-- The ideal boundary of the product of radial relative skeleta is the product stop. -/
@[simp] theorem boundaryDirections_prod_relativeSkeleton (hc : 0 < c) (s : Set E) (t : Set F) :
    boundaryDirections hc (relativeSkeleton s ×ˢ relativeSkeleton t) = productStop s t := by
  rw [← relativeSkeleton_productStop, boundaryDirections_relativeSkeleton, productStop_def,
    ← inter_assoc, inter_self]

end TauCeti.Radial
