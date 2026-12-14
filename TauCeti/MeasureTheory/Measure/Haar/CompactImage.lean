/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Images of invariant probability measures on compact groups

On a compact group there is exactly one right-invariant probability measure. Hence a measurable
surjective homomorphism `f : G → H` from a monoid with measurable multiplication onto a compact
group carries every right-invariant probability measure `μ` of `G` to the right-invariant
probability measure `ν` of `H` (`MeasureTheory.Measure.map_eq_of_isMulRightInvariant`), and means
over `H` can be computed on `G`: `∫ F (f x) dμ(x) = ∫ F dν`
(`MeasureTheory.Measure.integral_comp_eq_of_isMulRightInvariant`). This computes means over
compact quotients in stages or along a change of variables.

## Main results

* `MeasureTheory.Measure.map_eq_of_isMulRightInvariant`,
  `MeasureTheory.Measure.map_eq_of_isAddRightInvariant`: `f` carries `μ` to `ν`.
* `MeasureTheory.Measure.integral_comp_eq_of_isMulRightInvariant`,
  `MeasureTheory.Measure.integral_comp_eq_of_isAddRightInvariant`: `∫ F (f x) dμ(x) = ∫ F dν`.

## Provenance

Generalises the stage and transport lemmas `New.quotMean_quotMean` and `New.quotMean_comp` for
means over quotients of the adeles in the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Set

namespace MeasureTheory.Measure

variable {G H : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure G) (ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]

/-- A measurable surjective homomorphism `f : G → H` onto a compact group carries a
right-invariant probability measure `μ` of `G` to the right-invariant probability measure `ν` of
`H`. -/
@[to_additive /-- A measurable surjective additive homomorphism `f : G → H` onto a compact
additive group carries a right-invariant probability measure `μ` of `G` to the right-invariant
probability measure `ν` of `H`. -/]
theorem map_eq_of_isMulRightInvariant (f : G →* H) (hf : Measurable f)
    (hsurj : Function.Surjective f) : μ.map f = ν := by
  -- `f (x g) = f x * f g`, so right invariance of `μ` gives right invariance of its image.
  have : (μ.map f).IsMulRightInvariant := ⟨fun h ↦ by
    obtain ⟨g, rfl⟩ := hsurj h
    have hcomp : (· * f g) ∘ f = f ∘ (· * g) := funext fun x ↦ by simp
    rw [map_map (measurable_mul_const _) hf, hcomp,
      ← map_map hf (measurable_mul_const g), map_mul_right_eq_self]⟩
  -- After inversion both measures are left invariant probability measures, and the inverse of
  -- `ν` is a Haar measure since `H` is compact.
  have : ν.inv.IsHaarMeasure := isHaarMeasure_of_isCompact_nonempty_interior ν.inv univ
    isCompact_univ (by simp) (by simp [inv_apply]) (by simp [inv_apply])
  have : IsFiniteMeasure ν.inv := ⟨by simp [inv_apply]⟩
  rw [← (μ.map f).inv_inv, ← ν.inv_inv,
    isMulLeftInvariant_eq_of_measure_univ_eq (μ.map f).inv ν.inv
      (by simp [inv_apply, map_apply hf .univ])]

/-- **Means along a measurable surjective homomorphism**: for right-invariant probability measures
`μ` on `G` and `ν` on a compact group `H` and a measurable surjective homomorphism `f : G → H`,
`∫ F (f x) dμ(x) = ∫ F dν` for every `F` that is a.e. strongly measurable for `ν`. -/
@[to_additive /-- **Means along a measurable surjective additive homomorphism**: for right-invariant
probability measures `μ` on `G` and `ν` on a compact additive group `H` and a measurable
surjective additive homomorphism `f : G → H`, `∫ F (f x) dμ(x) = ∫ F dν` for every `F` that is a.e.
strongly measurable for `ν`. -/]
theorem integral_comp_eq_of_isMulRightInvariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : G →* H) (hf : Measurable f) (hsurj : Function.Surjective f) {F : H → E}
    (hF : AEStronglyMeasurable F ν) : ∫ x, F (f x) ∂μ = ∫ y, F y ∂ν := by
  rw [← map_eq_of_isMulRightInvariant μ ν f hf hsurj] at hF ⊢
  exact (integral_map hf.aemeasurable hF).symm

end MeasureTheory.Measure
