/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Topology.Homeomorph.CompactQuotient

/-!
# Polar parametrizations of the complex unit discs

The map `(z, t) ↦ t • z` sends the unit circle times the unit interval onto the closed unit disc.
It is a quotient map that collapses the zero slice to the origin and is injective away from that
slice. Restricting to radii less than one parametrizes the open unit disc.

## Main declarations

* `TauCeti.polarClosedBall` and `TauCeti.polarBall`: the closed and open unit disc parametrizations.
* `TauCeti.polarClosedBall_eq_iff`: the fibre criterion for the closed disc parametrization.
* `TauCeti.isQuotientMap_polarClosedBall`: the closed disc carries the quotient topology.
* `TauCeti.exists_isEmbedding_polarClosedBall_lift`: a continuous map with the same fibres descends
  to an embedding of the closed disc.
-/

public section

open Function Metric Set Topology

namespace TauCeti

/-- Polar parametrization of the closed complex unit disc by the circle and a radial parameter. -/
noncomputable def polarClosedBall : C(Circle × unitInterval, closedBall (0 : ℂ) 1) where
  toFun p := ⟨(p.2 : ℝ) • (p.1 : ℂ), mem_closedBall_zero_iff.2
    ((norm_smul_of_mem_sphere p.2.property.1 p.1).trans_le p.2.property.2)⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_polarClosedBall_apply (p : Circle × unitInterval) :
    (polarClosedBall p : ℂ) = (p.2 : ℝ) • (p.1 : ℂ) := by
  simp only [polarClosedBall, ContinuousMap.coe_mk]

/-- The norm recovers the radius. Simplify it before unfolding the ambient coercion. -/
@[simp↓]
theorem norm_polarClosedBall (p : Circle × unitInterval) :
    ‖(polarClosedBall p : ℂ)‖ = p.2 := by
  rw [coe_polarClosedBall_apply]
  exact norm_smul_of_mem_sphere p.2.property.1 p.1

theorem polarClosedBall_surjective : Surjective polarClosedBall := by
  intro z
  by_cases hz : (z : ℂ) = 0
  · exact ⟨(1, 0), Subtype.ext (by simp [hz])⟩
  · let u : Circle := ⟨NormedSpace.normalize (z : ℂ),
      mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hz)⟩
    refine ⟨(u, ⟨‖(z : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.property⟩),
      Subtype.ext ?_⟩
    rw [coe_polarClosedBall_apply]
    exact NormedSpace.norm_smul_normalize (z : ℂ)

theorem isQuotientMap_polarClosedBall : IsQuotientMap polarClosedBall :=
  .of_surjective_continuous polarClosedBall_surjective polarClosedBall.continuous

/-- The polar parametrization identifies exactly the points on its zero-radius slice. -/
theorem polarClosedBall_eq_iff (p q : Circle × unitInterval) :
    polarClosedBall p = polarClosedBall q ↔ p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0) := by
  constructor
  · intro h
    have ht : (p.2 : ℝ) = q.2 := by
      simpa only [norm_polarClosedBall] using congrArg (fun z : closedBall (0 : ℂ) 1 ↦ ‖(z : ℂ)‖) h
    by_cases hp : (p.2 : ℝ) = 0
    · exact Or.inr ⟨hp, ht.symm.trans hp⟩
    · have hsmul : (p.2 : ℝ) • (p.1 : ℂ) = (p.2 : ℝ) • (q.1 : ℂ) := by
        simpa only [coe_polarClosedBall_apply, ← ht] using congrArg Subtype.val h
      exact Or.inl (Prod.ext (Circle.ext (smul_right_injective ℂ hp hsmul)) (Subtype.ext ht))
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · exact Subtype.ext (by simp [hp, hq])

/-- A continuous map with the same fibres as the polar parametrization descends to an embedding
of the closed unit disc into its Hausdorff codomain. -/
theorem exists_isEmbedding_polarClosedBall_lift {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : C(Circle × unitInterval, Y))
    (hker : ∀ p q, f p = f q ↔ polarClosedBall p = polarClosedBall q) :
    ∃ e : closedBall (0 : ℂ) 1 → Y, IsEmbedding e ∧ ∀ p, e (polarClosedBall p) = f p := by
  obtain ⟨h, hfac⟩ := exists_homeomorph_image_of_forall_eq_iff (π := f) (S := univ)
    f.continuous.continuousOn isCompact_univ (polarClosedBall ∘ Subtype.val)
    (polarClosedBall.continuous.comp continuous_subtypeVal)
    (polarClosedBall_surjective.comp (Homeomorph.Set.univ _).surjective)
    (fun p q ↦ (hker p q).symm)
  refine ⟨Subtype.val ∘ h.symm, IsEmbedding.subtypeVal.comp h.symm.isEmbedding, ?_⟩
  intro p
  have hp : h ⟨f p, mem_image_of_mem f (mem_univ p)⟩ = polarClosedBall p :=
    hfac ⟨p, mem_univ p⟩
  simp only [Function.comp_apply, ← hp, Homeomorph.symm_apply_apply]

/-- Polar parametrization of the open complex unit disc by radii in `[0, 1)`. -/
noncomputable def polarBall : C(Circle × Ico (0 : ℝ) 1, ball (0 : ℂ) 1) where
  toFun p := ⟨polarClosedBall (p.1, inclusion Ico_subset_Icc_self p.2),
    mem_ball_zero_iff.2 (by rw [norm_polarClosedBall]; exact p.2.property.2)⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_polarBall_apply (p : Circle × Ico (0 : ℝ) 1) :
    (polarBall p : ℂ) = (p.2 : ℝ) • (p.1 : ℂ) := by
  simp only [polarBall, ContinuousMap.coe_mk, coe_polarClosedBall_apply]

/-- Including the open disc in the closed disc preserves its polar coordinates. -/
theorem inclusion_polarBall (p : Circle × Ico (0 : ℝ) 1) :
    inclusion ball_subset_closedBall (polarBall p) =
      polarClosedBall (p.1, inclusion Ico_subset_Icc_self p.2) := by
  apply Subtype.ext
  simp only [coe_polarBall_apply, coe_polarClosedBall_apply]

theorem polarBall_surjective : Surjective polarBall := by
  intro z
  obtain ⟨p, hp⟩ := polarClosedBall_surjective (inclusion ball_subset_closedBall z)
  have ht : (p.2 : ℝ) < 1 := by
    rw [← norm_polarClosedBall, hp, coe_inclusion]
    exact mem_ball_zero_iff.1 z.property
  refine ⟨(p.1, ⟨p.2, p.2.property.1, ht⟩), Subtype.ext ?_⟩
  simpa only [coe_polarBall_apply, coe_polarClosedBall_apply, coe_inclusion]
    using congrArg Subtype.val hp

end TauCeti
