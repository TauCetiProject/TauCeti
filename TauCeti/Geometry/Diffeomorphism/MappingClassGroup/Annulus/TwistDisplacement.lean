/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.MappingClassGroup.Annulus.Homotopy
public import TauCeti.Topology.Instances.AddCircle.PathDisplacement

import Mathlib.Topology.Homotopy.Product
import TauCeti.Topology.Instances.AddCircle.Lift
import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Arclength displacement across an annulus

A path from the left boundary circle to the right boundary circle determines a real
displacement by taking the final minus the initial angle in the covering strip. Multiplying
by the cuff length converts turns to arclength. With fixed endpoints and positive cuff
length, the displacement determines the relative homotopy class of the path.

Evaluating `TauCeti.exists_annulus_displacementLift` along the path shows that a boundary-fixing
diffeomorphism adds its integer twist number in turns. Applying the inverse diffeomorphism, as in
the left action on a marking, reverses that increment. For a profile that starts at zero and ends
at one, the inverse action subtracts one cuff length.
-/

public section

open unitInterval
open scoped Manifold ContDiff

namespace TauCeti.Annulus

variable {a b : Annulus} {θ₀ θ₁ : AddCircle (1 : ℝ)}

/-- The lifted angular displacement of an annulus path, in arclength units for a cuff of
length `L`. The real angular coordinate is measured in turns in the product collar. -/
noncomputable def twistDisplacement (L : ℝ) (γ : Path a b) : ℝ :=
  L * Path.addCircleDisplacement (γ.map continuous_snd)

/-- The arclength displacement is the cuff length times the displacement of the angular path. -/
theorem twistDisplacement_def (L : ℝ) (γ : Path a b) :
    twistDisplacement L γ = L * Path.addCircleDisplacement (γ.map continuous_snd) := (rfl)

/-- A real lift of the angular coordinate computes arclength displacement. -/
theorem twistDisplacement_eq_sub (L : ℝ) (γ : Path a b) (u : C(I, ℝ))
    (hu : ∀ t, (u t : AddCircle (1 : ℝ)) = (γ t).2) :
    twistDisplacement L γ = L * (u 1 - u 0) := by
  rw [twistDisplacement_def, Path.addCircleDisplacement_eq_sub _ u]
  simpa only [Path.map_coe, Function.comp_apply] using hu

/-- At fixed endpoints, arclength displacement determines the relative homotopy class,
provided the cuff length is nonzero. -/
theorem twistDisplacement_eq_iff_homotopic {L : ℝ} (hL : L ≠ 0) (γ δ : Path a b) :
    twistDisplacement L γ = twistDisplacement L δ ↔ γ.Homotopic δ := by
  simp only [twistDisplacement_def, mul_right_inj' hL, Path.addCircleDisplacement_eq_iff_homotopic]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map ⟨Prod.snd, continuous_snd⟩⟩
  rw [← Path.Homotopic.Quotient.eq]
  let γq := Path.Homotopic.Quotient.mk γ
  let δq := Path.Homotopic.Quotient.mk δ
  have hfst : Path.Homotopic.projLeft γq = Path.Homotopic.projLeft δq := Subsingleton.elim _ _
  have hsnd : Path.Homotopic.projRight γq = Path.Homotopic.projRight δq := by
    simpa only [Path.Homotopic.projRight, γq, δq, ← Path.Homotopic.Quotient.mk_map] using
      Path.Homotopic.Quotient.eq.mpr h
  calc
    γq = Path.Homotopic.prod (Path.Homotopic.projLeft γq) (Path.Homotopic.projRight γq) :=
      (Path.Homotopic.prod_projLeft_projRight γq).symm
    _ = _ := by rw [hfst, hsnd, Path.Homotopic.prod_projLeft_projRight]

variable (f : RelativeDiff ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus ∞
  (((𝓡∂ 1).prod 𝓘(ℝ)).boundary Annulus))

/-- The image of a left-to-right annulus path under a boundary-fixing diffeomorphism,
with the original endpoints. -/
def mapCrossing (γ : Path ((0, θ₀) : Annulus) (1, θ₁)) : Path ((0, θ₀) : Annulus) (1, θ₁) :=
  (γ.map f.val.continuous).cast (RelativeDiff.apply_eq f (by simp)).symm
    (RelativeDiff.apply_eq f (by simp)).symm

/-- Mapping a crossing path acts pointwise by the boundary-fixing diffeomorphism. -/
@[simp] theorem mapCrossing_apply (γ : Path ((0, θ₀) : Annulus) (1, θ₁)) (t : I) :
    mapCrossing f γ t = f.val (γ t) := by
  simp only [mapCrossing, Path.cast_coe, Path.map_coe, Function.comp_apply]

/-- Postcomposing a crossing with a boundary-fixing diffeomorphism adds its twist number,
multiplied by the cuff length. -/
theorem twistDisplacement_mapCrossing (L : ℝ) (γ : Path ((0, θ₀) : Annulus) (1, θ₁)) :
    twistDisplacement L (mapCrossing f γ) =
      twistDisplacement L γ + L * ((annulusTwistNumber f).toAdd : ℝ) := by
  obtain ⟨u, hu⟩ := AddCircle.exists_continuousMap_lift (γ.map continuous_snd).toContinuousMap
  simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply] at hu
  obtain ⟨w, hw, h₀, h₁⟩ := exists_annulus_displacementLift f
  let v : C(I, ℝ) := ⟨fun t ↦ u t + w (γ t), by fun_prop⟩
  have hv (t : I) : (v t : AddCircle (1 : ℝ)) = (mapCrossing f γ t).2 := by
    simp [v, hu, hw]
  rw [twistDisplacement_eq_sub L (mapCrossing f γ) v hv, twistDisplacement_eq_sub L γ u hu]
  simp only [v, ContinuousMap.coe_mk, γ.source, γ.target, h₀, h₁, add_zero]
  ring

/-- Inverse powers implement the change of a crossing under a left marking action. -/
theorem twistDisplacement_mapCrossing_zpow_neg (L : ℝ) (γ : Path ((0, θ₀) : Annulus) (1, θ₁))
    (n : ℤ) :
    twistDisplacement L (mapCrossing (f ^ (-n)) γ) =
      twistDisplacement L γ - (n : ℝ) * (L * ((annulusTwistNumber f).toAdd : ℝ)) := by
  rw [twistDisplacement_mapCrossing, map_zpow]
  simp [sub_eq_add_neg, mul_left_comm]

/-- A twist profile going from zero to one subtracts one cuff length per application of the
left marking action. The formula holds for all integer powers. -/
theorem twistDisplacement_mapCrossing_annulusTwist_zpow_neg {κ : I → ℝ}
    (hκ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ κ)
    (h₀ : κ 0 = 0) (h₁ : κ 1 = 1) (L : ℝ) (γ : Path ((0, θ₀) : Annulus) (1, θ₁)) (n : ℤ) :
    twistDisplacement L (mapCrossing ((⟨annulusTwist κ hκ,
      (annulusTwist_mem_fixingSubgroup_iff hκ).mpr ⟨by rw [h₀, AddCircle.coe_zero],
        by rw [h₁, AddCircle.coe_period]⟩⟩ : RelativeDiff _ _ _ _) ^ (-n)) γ) =
      twistDisplacement L γ - (n : ℝ) * L := by
  rw [twistDisplacement_mapCrossing_zpow_neg, annulusTwistNumber_annulusTwist hκ _
    (m := 0) (n := 1) (by simpa using h₀) (by simpa using h₁)]
  simp

end TauCeti.Annulus
