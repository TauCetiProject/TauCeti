/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.MappingClassGroup.Annulus
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Boundary.Basic
import TauCeti.Geometry.Manifold.Boundary.Invariance.Homeomorph

/-!
# The boundary circles of the closed annulus

The boundary of the closed annulus `A = [0, 1] × ℝ/ℤ` (`TauCeti.Annulus`) consists of the two
circles `{0} × ℝ/ℤ` and `{1} × ℝ/ℤ`. A homeomorphism of `A` which maps the first circle into itself
also maps the second one into itself
(`TauCeti.fst_apply_annulus_one_of_forall_fst_apply_annulus_zero`), and every stage of a diffeotopy
of `A` maps each of them into itself (`TauCeti.Diffeotopy.fst_apply_annulus_zero`,
`TauCeti.Diffeotopy.fst_apply_annulus_one`).
-/

public section

open Set unitInterval
open scoped Manifold ContDiff

namespace TauCeti

/-- The radial coordinate is constant on preconnected subsets of the boundary of the annulus. -/
private theorem fst_eq_of_subset_boundary_annulus {s : Set Annulus} (hs : IsPreconnected s)
    (hsb : s ⊆ ((𝓡∂ 1).prod 𝓘(ℝ)).boundary Annulus) {p q : Annulus} (hp : p ∈ s) (hq : q ∈ s) :
    p.1 = q.1 :=
  hs.constant_of_mapsTo (toFinite {(0 : I), 1}).isDiscrete continuousOn_fst
    (fun _ hz ↦ mem_boundary_annulus_iff.1 (hsb hz)) hp hq

/-- A homeomorphism of the annulus maps boundary points to boundary points. -/
private theorem fst_apply_eq_zero_or_eq_one (f : Annulus ≃ₜ Annulus) {p : Annulus}
    (hp : p.1 = 0 ∨ p.1 = 1) : (f p).1 = 0 ∨ (f p).1 = 1 := by
  rw [← mem_boundary_annulus_iff] at hp ⊢
  rw [← f.image_boundary ((𝓡∂ 1).prod 𝓘(ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ))]
  exact mem_image_of_mem f hp

/-- A homeomorphism of the annulus mapping the boundary circle `{0} × ℝ/ℤ` into itself maps the
other boundary circle into itself. -/
theorem fst_apply_annulus_one_of_forall_fst_apply_annulus_zero {f : Annulus ≃ₜ Annulus}
    (h₀ : ∀ θ, (f (0, θ)).1 = 0) (θ : AddCircle (1 : ℝ)) : (f (1, θ)).1 = 1 := by
  refine (fst_apply_eq_zero_or_eq_one f (.inr rfl)).resolve_left fun hθ ↦ ?_
  -- Otherwise `f` maps the whole boundary into `{0} × ℝ/ℤ`, and `(1, 0)` has no preimage.
  have h₁ (θ' : AddCircle (1 : ℝ)) : (f (1, θ')).1 = 0 :=
    (fst_eq_of_subset_boundary_annulus
      (isPreconnected_range (f.continuous.comp (continuous_const.prodMk continuous_id)))
      (range_subset_iff.2 fun _ ↦
        mem_boundary_annulus_iff.2 (fst_apply_eq_zero_or_eq_one f (.inr rfl)))
      (mem_range_self θ') (mem_range_self θ)).trans hθ
  have hq := fst_apply_eq_zero_or_eq_one f.symm (p := (1, 0)) (.inr rfl)
  have hfq : f (f.symm (1, 0)) = (1, 0) := f.apply_symm_apply _
  generalize f.symm (1, 0) = q at hq hfq
  obtain ⟨y, θ'⟩ := q
  have h01 : (f (y, θ')).1 = 0 := by rcases hq with rfl | rfl <;> simp only [h₀, h₁]
  simp [hfq] at h01

namespace Diffeotopy

variable {n : ℕ∞ω} (Φ : Diffeotopy ((𝓡∂ 1).prod 𝓘(ℝ)) n Annulus) (t : I) (θ : AddCircle (1 : ℝ))

private theorem fst_apply_annulus {p : Annulus} (hp : p.1 = 0 ∨ p.1 = 1) : (Φ (t, p)).1 = p.1 := by
  have hp' := mem_boundary_annulus_iff.2 hp
  exact fst_eq_of_subset_boundary_annulus isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (Φ.apply_mem_connectedComponentIn_boundary t hp')
    (mem_connectedComponentIn hp')

/-- Every stage of a diffeotopy of the annulus maps the boundary circle `{0} × ℝ/ℤ` into itself. -/
@[simp]
theorem fst_apply_annulus_zero : (Φ (t, (0, θ))).1 = 0 :=
  Φ.fst_apply_annulus t (.inl rfl)

/-- Every stage of a diffeotopy of the annulus maps the boundary circle `{1} × ℝ/ℤ` into itself. -/
@[simp]
theorem fst_apply_annulus_one : (Φ (t, (1, θ))).1 = 1 :=
  Φ.fst_apply_annulus t (.inr rfl)

end Diffeotopy

end TauCeti
