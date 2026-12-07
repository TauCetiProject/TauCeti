/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic
import TauCeti.MeasureTheory.Group.Measure

/-!
# Push-forward measures on a quotient group

Let `N` be a normal subgroup of a group `G` and give `G ⧸ N` the quotient σ-algebra. The
projection `G → G ⧸ N` is a group homomorphism, so it carries left invariant and right invariant
measures on `G` to measures on `G ⧸ N` with the same invariance. This gives the invariance of the
Haar measure of a quotient such as `PSL(2, ℝ) = SL(2, ℝ) ⧸ {±1}`. For any subgroup `s`, the
function on `G ⧸ s` induced by a measurable function invariant under `s` is measurable, and it is
strongly measurable when the function is.

## Main results

* `QuotientGroup.instMeasurableMul`, `QuotientGroup.instMeasurableInv`: multiplication by a
  constant on either side and inversion are measurable on `G ⧸ N`.
* `QuotientGroup.isMulLeftInvariant_map_mk`, `QuotientGroup.isMulRightInvariant_map_mk`: the
  push-forward of an invariant measure is invariant.
* `QuotientGroup.measurable_liftPeriodic`, `QuotientGroup.stronglyMeasurable_liftPeriodic`: the
  function induced on `G ⧸ s` by a (strongly) measurable function invariant under right
  multiplication by `s` is (strongly) measurable.
-/

public section

open MeasureTheory Measure Set

variable {G : Type*} [Group G] [MeasurableSpace G]

namespace QuotientGroup

/-- On the quotient of a group by a normal subgroup, with the quotient σ-algebra, multiplication
by a constant on either side is measurable: it lifts to multiplication by a constant on `G`. -/
@[to_additive /-- On the quotient of an additive group by a normal subgroup, with the quotient
σ-algebra, addition of a constant on either side is measurable. -/]
instance instMeasurableMul [MeasurableMul G] (N : Subgroup G) [N.Normal] :
    MeasurableMul (G ⧸ N) where
  measurable_const_mul c := by
    obtain ⟨g, rfl⟩ := mk_surjective c
    refine measurable_from_quotient.mpr ?_
    simpa only [Function.comp_def, mk_mul] using
      (measurable_coe (S := N)).comp (measurable_const_mul g)
  measurable_mul_const c := by
    obtain ⟨g, rfl⟩ := mk_surjective c
    refine measurable_from_quotient.mpr ?_
    simpa only [Function.comp_def, mk_mul] using
      (measurable_coe (S := N)).comp (measurable_mul_const g)

/-- On the quotient of a group by a normal subgroup, with the quotient σ-algebra, inversion is
measurable: it lifts to inversion on `G`. -/
@[to_additive /-- On the quotient of an additive group by a normal subgroup, with the quotient
σ-algebra, negation is measurable. -/]
instance instMeasurableInv [MeasurableInv G] (N : Subgroup G) [N.Normal] :
    MeasurableInv (G ⧸ N) where
  measurable_inv := by
    refine measurable_from_quotient.mpr ?_
    simpa only [Function.comp_def, mk_inv] using
      (measurable_coe (S := N)).comp (measurable_inv (G := G))

/-- The function on `G ⧸ s` induced by a measurable function invariant under right multiplication
by `s` is measurable. -/
@[to_additive /-- The function on `G ⧸ s` induced by a measurable `s`-periodic function is
measurable. -/]
theorem measurable_liftPeriodic {α : Type*} [MeasurableSpace α] (s : Subgroup G) {g : G → α}
    (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) (hm : Measurable g) :
    Measurable (liftPeriodic s g hg) :=
  measurable_from_quotient.2 <| by rwa [liftPeriodic_comp_mk]

/-- The function on `G ⧸ s` induced by a strongly measurable function invariant under right
multiplication by `s` is strongly measurable. -/
@[to_additive /-- The function on `G ⧸ s` induced by a strongly measurable `s`-periodic function
is strongly measurable. -/]
theorem stronglyMeasurable_liftPeriodic {F : Type*} [TopologicalSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F]
    (s : Subgroup G) {g : G → F} (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a)
    (hm : StronglyMeasurable g) : StronglyMeasurable (liftPeriodic s g hg) := by
  borelize F
  refine stronglyMeasurable_iff_measurable_separable.2
    ⟨measurable_liftPeriodic s hg hm.measurable, ?_⟩
  rw [← mk_surjective.range_comp, liftPeriodic_comp_mk]
  exact hm.isSeparable_range

variable (N : Subgroup G) [N.Normal] (μ : Measure G)

/-- The push-forward to `G ⧸ N` of a left invariant measure is left invariant. -/
@[to_additive /-- The push-forward to `G ⧸ N` of an additive left invariant measure is additive
left invariant. -/]
theorem isMulLeftInvariant_map_mk [MeasurableMul G] [μ.IsMulLeftInvariant] :
    (μ.map (mk : G → G ⧸ N)).IsMulLeftInvariant :=
  isMulLeftInvariant_map (mk' N).toMulHom measurable_coe mk_surjective

/-- The push-forward to `G ⧸ N` of a right invariant measure is right invariant. -/
@[to_additive /-- The push-forward to `G ⧸ N` of an additive right invariant measure is additive
right invariant. -/]
theorem isMulRightInvariant_map_mk [MeasurableMul G] [μ.IsMulRightInvariant] :
    (μ.map (mk : G → G ⧸ N)).IsMulRightInvariant :=
  isMulRightInvariant_map (mk' N).toMulHom measurable_coe mk_surjective

end QuotientGroup
