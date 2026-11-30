/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Cone
import TauCeti.Topology.Algebra.Support

/-!
# Ambient test functions in cone coordinates

An ambient test function can be pulled back along `(r,x) ↦ r • f x` through the vertex, using
the whole real radial coordinate. For a unit-length link on a compact source the pullback of
a compactly supported function is compactly supported on the full product.
-/

public section

open Metric Set

namespace TauCeti.Manifold.Cone

variable {M F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Zero A]

/-- An ambient test pulled back to the whole radial line has compact support for a compact
unit-length link. No continuity of the link is needed for this support bound. -/
theorem hasCompactSupport_ambientTest [TopologicalSpace M] [R1Space M] [CompactSpace M]
    {f : M → F} (hf : ∀ x, ‖f x‖ = 1)
    {ζ : F → A} (hζ : HasCompactSupport ζ) :
    HasCompactSupport fun p : ℝ × M ↦ ζ (p.1 • f p.2) := by
  obtain ⟨R, hR⟩ := hζ.isCompact.isBounded.subset_closedBall (0 : F)
  refine HasCompactSupport.comp_of_forall_mem_imp_mem
    (T := tsupport ζ) (K := closedBall (0 : ℝ) R ×ˢ univ)
    ((isCompact_closedBall _ _).prod isCompact_univ) (fun p hp ↦ ⟨?_, mem_univ _⟩)
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz)
  have hb := hR hp
  rw [mem_closedBall, dist_zero_right, norm_smul, hf p.2, mul_one] at hb
  rwa [mem_closedBall, dist_zero_right]

/-- A compactly supported regular cone profile which is zero at nonpositive radii has
compactly supported radial slices in the full real line. -/
theorem hasCompactSupport_radialSlice_of_zero_nonpos {M : Type*} [TopologicalSpace M]
    {u : ℝ × M → ℝ} (hc : HasCompactSupport (fun p : radiusDomain × M ↦ u (p.1, p.2)))
    (hzero : ∀ (r : ℝ), r ≤ 0 → ∀ x : M, u (r, x) = 0) (x : M) :
    HasCompactSupport (fun r ↦ u (r, x)) := by
  let v : radiusDomain × M → ℝ := fun p ↦ u (p.1, p.2)
  let proj : radiusDomain × M → ℝ := fun p ↦ p.1
  have h_compact : IsCompact (proj '' tsupport v) :=
    hc.image (continuous_subtypeVal.comp continuous_fst)
  apply h_compact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ h_compact.isClosed
  intro r hr
  have hr_pos : 0 < r := lt_of_not_ge fun h ↦ hr (hzero r h x)
  have hr_mem : r ∈ radiusDomain := by
    -- Read membership in the open radial domain as membership in its underlying set.
    change r ∈ (radiusDomain : Set ℝ)
    rw [coe_radiusDomain]
    exact hr_pos
  exact ⟨(⟨r, hr_mem⟩, x), subset_tsupport _ hr, rfl⟩

/-- A product of a radially supported cutoff away from zero and a compactly supported link
profile has compact support on the regular cone domain. -/
theorem hasCompactSupport_radial_mul_link {M : Type*} [TopologicalSpace M]
    {a : ℝ → ℝ} (ha : HasCompactSupport a) {ε : ℝ} (hε : 0 < ε)
    (h0 : EqOn a 0 (Iio ε)) {φ : M → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun p : radiusDomain × M ↦ a p.1 * φ p.2) := by
  have hsub : tsupport a ⊆ (radiusDomain : Set ℝ) := by
    rw [coe_radiusDomain]
    refine (closure_minimal ?_ isClosed_Ici).trans (fun r hr ↦ hε.trans_le hr)
    intro r hr
    exact le_of_not_gt fun hlt ↦ hr (h0 hlt)
  have ha' : HasCompactSupport (fun r : radiusDomain ↦ a r) := ha.comp_subtypeVal hsub
  refine (ha'.prod hφ).of_isClosed_subset (isClosed_tsupport _) ?_
  have h_mul : (fun p : radiusDomain × M ↦ a p.1 * φ p.2) =
      fun p ↦ φ p.2 • a (p.1 : ℝ) := funext fun p ↦ mul_comm _ _
  rw [h_mul]
  exact tsupport_snd_smul_fst_subset φ (fun r : radiusDomain ↦ a r)

end TauCeti.Manifold.Cone
