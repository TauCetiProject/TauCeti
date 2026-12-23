/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.LowDimTopology.Handlebody.Basic

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# The homotopy type of a handlebody

The standard handlebody of genus `g`, `TauCeti.handlebody g`, is homotopy equivalent to the closed
disc with `g` holes, `TauCeti.planarSurface g`, and this is homotopy equivalent to the plane
punctured at the centres of its holes.

The handlebody is the product of the planar surface with an interval, so it is homotopy equivalent
to the planar surface by projection. The planar surface, a closed disc of radius `g + 1` with `g`
open discs of radius `1 / 2` removed about the real points `2k + 1 - g`, is a weak deformation
retract of the plane punctured at those `g` points: points inside a hole are pushed radially out
from its centre to its boundary circle, points outside the big disc are pushed radially in to its
boundary circle, and all other points stay put.

## Main definitions

* `TauCeti.planarSurfaceHomotopyEquiv`: the inclusion of the closed disc with `g` holes into the
  plane punctured at the centres of the holes, as a homotopy equivalence.
* `TauCeti.handlebodyHomotopyEquiv`: the projection of the handlebody onto the closed disc with
  `g` holes, as a homotopy equivalence.

## Main results

* The closed disc with `g` holes and the handlebody of genus `g` are path connected.

## References

* J. Hempel, *3-Manifolds*, Annals of Mathematics Studies 86, Princeton University Press (1976),
  Chapter 2.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0, Exercise 4 (weak
  deformation retractions).
-/

public section

noncomputable section

open Set Metric
open scoped ContinuousMap

namespace TauCeti

variable {g : ℕ}

/-! ### The centres of the holes -/

open planarSurface

private theorem mem_compl_range_iff {z : ℂ} :
    z ∈ (range fun k ↦ (holeCenter g k : ℂ))ᶜ ↔ ∀ k, z ≠ holeCenter g k := by
  simp [eq_comm]

private theorem planarSurface_subset_compl_range :
    planarSurface g ⊆ (range fun k ↦ (holeCenter g k : ℂ))ᶜ :=
  fun _ hz ↦ mem_compl_range_iff.2 (ne_holeCenter_of_mem_planarSurface hz)

/-! ### Pushing the punctured plane onto the planar surface -/

variable (g) in
/-- The radial displacement pushing the points inside each hole out to the boundary circle of the
hole: `z + holePush g z`, not `holePush g z`, lies on the circle. It vanishes outside the holes and
at the hole centres (where `2⁻¹ / 0 = 0`). -/
private def holePush (z : ℂ) : ℂ :=
  ∑ k : Fin g, (max (2⁻¹ / ‖z - holeCenter g k‖) 1 - 1) • (z - holeCenter g k)

variable (g) in
/-- The straight-line deformation from the identity to the radial retraction onto the closed disc
of radius `g + 1` plus `holePush`. -/
private def retract (p : unitInterval × ℂ) : ℂ :=
  p.2 + (p.1 : ℝ) • (radialRetraction ((g : ℝ) + 1) p.2 + holePush g p.2 - p.2)

private theorem holePush_eq_zero {z : ℂ} (hz : ∀ k, 2⁻¹ ≤ ‖z - holeCenter g k‖) :
    holePush g z = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [max_eq_right (div_le_one_of_le₀ (hz k) (norm_nonneg _)), sub_self, zero_smul]

private theorem holePush_eq {z : ℂ} {k : Fin g} (hk : ‖z - holeCenter g k‖ < 2⁻¹) :
    holePush g z = (2⁻¹ / ‖z - holeCenter g k‖ - 1) • (z - holeCenter g k) := by
  rw [holePush, Finset.sum_eq_single k]
  · rcases eq_or_ne z (holeCenter g k) with rfl | hzk
    · simp
    · have ha : 0 < ‖z - holeCenter g k‖ := norm_pos_iff.2 (sub_ne_zero.2 hzk)
      rw [max_eq_left ((one_lt_div ha).2 hk).le]
  · intro j _ hjk
    have h := two_le_norm_holeCenter_sub hjk
    have := norm_sub_le_norm_sub_add_norm_sub (holeCenter g j : ℂ) z (holeCenter g k)
    rw [norm_sub_rev (holeCenter g j : ℂ) z] at this
    rw [max_eq_right (div_le_one_of_le₀ (by linarith) (norm_nonneg _)), sub_self, zero_smul]
  · simp

/-- Inside the `k`-th hole the deformation moves radially away from its centre, reaching the
boundary circle at time `1`. -/
private theorem norm_retract_sub_holeCenter {z : ℂ} {k : Fin g}
    (hk : ‖z - holeCenter g k‖ < 2⁻¹) (hzk : z ≠ holeCenter g k) (t : unitInterval) :
    ‖retract g (t, z) - holeCenter g k‖ =
      ‖z - holeCenter g k‖ + t * (2⁻¹ - ‖z - holeCenter g k‖) := by
  have ha : 0 < ‖z - holeCenter g k‖ := norm_pos_iff.2 (sub_ne_zero.2 hzk)
  have hz : ‖z‖ ≤ g + 1 := by
    have := norm_le_norm_add_norm_sub' z (holeCenter g k : ℂ)
    linarith [norm_holeCenter_le k]
  have h : retract g (t, z) - holeCenter g k =
      (1 + (t : ℝ) * (2⁻¹ / ‖z - holeCenter g k‖ - 1)) • (z - holeCenter g k) := by
    rw [retract, radialRetraction_of_norm_le hz, holePush_eq hk, add_sub_cancel_left, add_smul,
      one_smul, smul_smul]
    abel
  have hc : 0 ≤ 1 + (t : ℝ) * (2⁻¹ / ‖z - holeCenter g k‖ - 1) := by
    have := (one_lt_div ha).2 hk
    nlinarith [t.property.1]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  field_simp

/-- Outside the closed disc of radius `g + 1` the deformation moves radially inwards, reaching
the boundary circle at time `1`. -/
private theorem norm_retract_of_lt {z : ℂ} (hz : g + 1 < ‖z‖) (t : unitInterval) :
    ‖retract g (t, z)‖ = (1 - (t : ℝ)) * ‖z‖ + t * ((g : ℝ) + 1) := by
  have hz₀ : 0 < ‖z‖ := lt_trans (by positivity) hz
  have hholes : ∀ k, 2⁻¹ ≤ ‖z - holeCenter g k‖ := fun k ↦ by
    have := norm_sub_norm_le z (holeCenter g k : ℂ)
    linarith [norm_holeCenter_le k]
  have h : retract g (t, z) = ((1 - (t : ℝ)) + t * (((g : ℝ) + 1) / ‖z‖)) • z := by
    rw [retract, holePush_eq_zero hholes, add_zero, radialRetraction_of_le_norm hz.le]
    module
  have hc : 0 ≤ (1 - (t : ℝ)) + t * (((g : ℝ) + 1) / ‖z‖) :=
    add_nonneg (sub_nonneg.2 t.property.2) (mul_nonneg t.property.1 (by positivity))
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  field_simp

/-- The deformation fixes the planar surface. -/
private theorem retract_of_mem {z : ℂ} (hz : z ∈ planarSurface g) (t : unitInterval) :
    retract g (t, z) = z := by
  rw [mem_planarSurface] at hz
  rw [retract, radialRetraction_of_norm_le hz.1, holePush_eq_zero hz.2]
  simp

/-- The deformation of a point that is in no hole and outside the big disc stays away from the
hole centres. -/
private theorem two_le_norm_retract_sub_of_lt {z : ℂ} (hz : g + 1 < ‖z‖) (t : unitInterval)
    (j : Fin g) : 2 ≤ ‖retract g (t, z) - holeCenter g j‖ := by
  have h := norm_retract_of_lt hz t
  have := norm_sub_norm_le (retract g (t, z)) (holeCenter g j : ℂ)
  have hj := norm_holeCenter_le j
  nlinarith [t.property.1, t.property.2]

/-- Within a hole, the deformation stays at distance at least `3 / 2` from the other centres. -/
private theorem norm_retract_sub_holeCenter_ne {z : ℂ} {k j : Fin g}
    (hk : ‖z - holeCenter g k‖ < 2⁻¹) (hzk : z ≠ holeCenter g k) (hjk : j ≠ k)
    (t : unitInterval) : 3 / 2 ≤ ‖retract g (t, z) - holeCenter g j‖ := by
  have h := norm_retract_sub_holeCenter hk hzk t
  have hjk' := two_le_norm_holeCenter_sub hjk
  have := norm_sub_le_norm_sub_add_norm_sub (holeCenter g j : ℂ) (retract g (t, z))
    (holeCenter g k)
  rw [norm_sub_rev (holeCenter g j : ℂ) (retract g (t, z))] at this
  nlinarith [t.property.1, t.property.2]

private theorem retract_mem_compl_range {z : ℂ}
    (hz : z ∈ (range fun k ↦ (holeCenter g k : ℂ))ᶜ) (t : unitInterval) :
    retract g (t, z) ∈ (range fun k ↦ (holeCenter g k : ℂ))ᶜ := by
  rw [mem_compl_range_iff] at hz ⊢
  intro j hj
  by_cases hhole : ∃ k, ‖z - holeCenter g k‖ < 2⁻¹
  · obtain ⟨k, hk⟩ := hhole
    rcases eq_or_ne j k with rfl | hjk
    · have h := norm_retract_sub_holeCenter hk (hz j) t
      rw [hj, sub_self, norm_zero] at h
      have ha : 0 < ‖z - holeCenter g j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hz j))
      nlinarith [t.property.1]
    · have h := norm_retract_sub_holeCenter_ne hk (hz k) hjk t
      rw [hj, sub_self, norm_zero] at h
      norm_num at h
  · simp only [not_exists, not_lt] at hhole
    by_cases hR : ‖z‖ ≤ g + 1
    · rw [retract, radialRetraction_of_norm_le hR, holePush_eq_zero hhole] at hj
      exact hz j (by simpa using hj)
    · have h := two_le_norm_retract_sub_of_lt (not_le.1 hR) t j
      rw [hj, sub_self, norm_zero] at h
      norm_num at h

private theorem retract_one_mem {z : ℂ} (hz : z ∈ (range fun k ↦ (holeCenter g k : ℂ))ᶜ) :
    retract g (1, z) ∈ planarSurface g := by
  rw [mem_compl_range_iff] at hz
  rw [mem_planarSurface]
  by_cases hhole : ∃ k, ‖z - holeCenter g k‖ < 2⁻¹
  · obtain ⟨k, hk⟩ := hhole
    have h := norm_retract_sub_holeCenter hk (hz k) 1
    simp only [Set.Icc.coe_one, one_mul, add_sub_cancel] at h
    refine ⟨?_, fun j ↦ ?_⟩
    · have := norm_le_norm_add_norm_sub' (retract g (1, z)) (holeCenter g k : ℂ)
      linarith [norm_holeCenter_le k]
    · rcases eq_or_ne j k with rfl | hjk
      · exact h.ge
      · linarith [norm_retract_sub_holeCenter_ne hk (hz k) hjk 1]
  · simp only [not_exists, not_lt] at hhole
    by_cases hR : ‖z‖ ≤ g + 1
    · rw [retract_of_mem (mem_planarSurface.2 ⟨hR, hhole⟩)]
      exact ⟨hR, hhole⟩
    · refine ⟨?_, fun j ↦ ?_⟩
      · rw [norm_retract_of_lt (not_le.1 hR)]
        simp
      · linarith [two_le_norm_retract_sub_of_lt (not_le.1 hR) 1 j]

private theorem continuous_retract :
    Continuous fun p : unitInterval × ↥(range fun k ↦ (holeCenter g k : ℂ))ᶜ ↦
      retract g (p.1, p.2) := by
  have hc : Continuous fun p : unitInterval × ↥(range fun k ↦ (holeCenter g k : ℂ))ᶜ ↦
      radialRetraction ((g : ℝ) + 1) (p.2 : ℂ) :=
    (lipschitzWith_radialRetraction (by positivity)).continuous.comp (by fun_prop)
  unfold retract holePush
  fun_prop (disch :=
    exact fun p ↦ norm_ne_zero_iff.2 (sub_ne_zero.2 (mem_compl_range_iff.1 p.2.property _)))

variable (g) in
/-- The closed disc with `g` holes is homotopy equivalent to the plane punctured at the centres of
its holes, by inclusion (`TauCeti.coe_planarSurfaceHomotopyEquiv_apply`). -/
def planarSurfaceHomotopyEquiv :
    planarSurface g ≃ₕ ↥(range fun k ↦ (holeCenter g k : ℂ))ᶜ :=
  .ofWeakDeformationRetraction planarSurface_subset_compl_range (fun p ↦ retract g (p.1, p.2))
    continuous_retract (fun p ↦ retract_mem_compl_range p.2.property p.1)
    (fun _ ↦ by simp [retract])
    (fun z ↦ retract_one_mem z.property)
    (fun t _ hz ↦ by rwa [retract_of_mem hz t])

/-- The homotopy equivalence `TauCeti.planarSurfaceHomotopyEquiv` is the inclusion. -/
@[simp]
theorem coe_planarSurfaceHomotopyEquiv_apply (z : planarSurface g) :
    (planarSurfaceHomotopyEquiv g z : ℂ) = z := by
  simp [planarSurfaceHomotopyEquiv]

/-! ### The handlebody -/

variable (g) in
/-- The standard handlebody of genus `g` is homotopy equivalent to the closed disc with `g` holes,
by projection (`TauCeti.coe_handlebodyHomotopyEquiv_apply`). -/
def handlebodyHomotopyEquiv : handlebody g ≃ₕ planarSurface g :=
  ((Homeomorph.setCongr (Set.ext fun _ ↦ mem_handlebody.trans mem_prod.symm)).trans
    (Homeomorph.Set.prod _ _)).toHomotopyEquiv.trans
      (ContinuousMap.HomotopyEquiv.prodIcc (⟨1, by norm_num, le_rfl⟩ : Icc (-1 : ℝ) 1)).symm

/-- The homotopy equivalence `TauCeti.handlebodyHomotopyEquiv` is the projection `(z, s) ↦ z`. -/
@[simp]
theorem coe_handlebodyHomotopyEquiv_apply (x : handlebody g) :
    (handlebodyHomotopyEquiv g x : ℂ) = (x : ℂ × ℝ).1 := by
  simp only [handlebodyHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans_apply,
    Homeomorph.coe_toHomotopyEquiv, ContinuousMap.HomotopyEquiv.prodIcc_symm_apply,
    Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  -- Mathlib's `simps` lemma `Homeomorph.Set.prod_apply` is stated for the unfolded subtype
  -- `{c // c.1 ∈ s ∧ c.2 ∈ t}` rather than `s ×ˢ t`, so neither `simp` nor `rw` can use it here.
  -- `Homeomorph.Set.prod` keeps the underlying point, so the goal closes by definition.
  rfl

/-- The homotopy inverse of `TauCeti.handlebodyHomotopyEquiv` is the slice `z ↦ (z, 1)`. -/
@[simp]
theorem coe_handlebodyHomotopyEquiv_symm_apply (z : planarSurface g) :
    ((handlebodyHomotopyEquiv g).symm z : ℂ × ℝ) = ((z : ℂ), 1) := by
  simp only [handlebodyHomotopyEquiv, ContinuousMap.HomotopyEquiv.symm_trans,
    ContinuousMap.HomotopyEquiv.trans_apply, ContinuousMap.HomotopyEquiv.symm_symm,
    ContinuousMap.HomotopyEquiv.prodIcc_apply, ← Homeomorph.symm_toHomotopyEquiv,
    Homeomorph.coe_toHomotopyEquiv, Homeomorph.symm_trans_apply, Homeomorph.setCongr_symm_apply,
    Homeomorph.Set.prod_symm_apply_coe]

/-! ### Path connectedness -/

instance : PathConnectedSpace (planarSurface g) :=
  have : PathConnectedSpace ↥(range fun k ↦ (holeCenter g k : ℂ))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 <|
      (countable_range _).isPathConnected_compl_of_one_lt_rank (by simp)
  (planarSurfaceHomotopyEquiv g).symm.pathConnectedSpace

instance : PathConnectedSpace (handlebody g) :=
  (handlebodyHomotopyEquiv g).symm.pathConnectedSpace

end TauCeti
