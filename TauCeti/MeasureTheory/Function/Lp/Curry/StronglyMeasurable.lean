/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.MeasureTheory.Function.Lp.Kernel

/-!
# Strong measurability of the section map into `Lᵖ`

For a function `f` on a product `α × β`, `MeasureTheory.curryLp p ν f` sends `x` to the class of the
section `f (x, ·)` in `Lᵖ(ν; E)`, or to `0` if that section is not in `Lᵖ(ν; E)`. If `f` is in
`Lᵖ(μ ⊗ ν)`, this map is almost everywhere strongly measurable for `μ`
(`MeasureTheory.MemLp.aestronglyMeasurable_curryLp`). Here there is no measure on `α`, and nothing
is assumed about the size of the sections: if `f` is strongly measurable and `Lᵖ(ν; E)` is
separable, the map is strongly measurable.

The proof tests distances: for `g ∈ Lᵖ(ν; E)`, the norm of `f (x, ·) - g` is a measurable function
of `x`, and in a separable space the distances to the points determine the Borel sets.

## Main results

* `MeasureTheory.StronglyMeasurable.measurableSet_setOf_memLp_prodMk`: the set of `x` for which
  `f (x, ·)` is in `Lᵖ(ν; E)` is measurable.
* `MeasureTheory.StronglyMeasurable.stronglyMeasurable_curryLp`: the section map into `Lᵖ(ν; E)` is
  strongly measurable.
-/

public section

open ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace MeasureTheory.StronglyMeasurable

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure β} [SFinite ν]
  [NormedAddCommGroup E] {p : ℝ≥0∞} {f : α × β → E}

variable (ν) in
/-- The kernel that sends `x` to the image of `ν` under `y ↦ (x, y)`. -/
private noncomputable def sectionKernel : Kernel α (α × β) :=
  ⟨fun x ↦ ν.map (Prod.mk x), .map_prodMk_left⟩

private theorem eLpNorm_sectionKernel (hf : StronglyMeasurable f) (x : α) :
    eLpNorm f p (sectionKernel ν x) = eLpNorm (fun y ↦ f (x, y)) p ν :=
  eLpNorm_map_measure hf.aestronglyMeasurable measurable_prodMk_left.aemeasurable

/-- For a strongly measurable function `f` of two variables and an s-finite measure `ν`, the set of
`x` for which the section `f (x, ·)` is in `Lᵖ(ν; E)` is measurable. -/
theorem measurableSet_setOf_memLp_prodMk (hf : StronglyMeasurable f) :
    MeasurableSet {x | MemLp (fun y ↦ f (x, y)) p ν} := by
  convert hf.measurableSet_setOf_memLp_kernel (p := p) (sectionKernel ν) using 3 with x
  exact (memLp_map_measure_iff hf.aestronglyMeasurable measurable_prodMk_left.aemeasurable).symm

/-- **Strong measurability of the section map into `Lᵖ`.** Let `f` be a strongly measurable
function of two variables and `ν` an s-finite measure such that `Lᵖ(ν; E)` is separable, `1 ≤ p`.
Then the class of the section `f (x, ·)` in `Lᵖ(ν; E)` is a strongly measurable function of `x`.
Nothing is assumed about the size of the sections, because `curryLp` has the value `0` when the
section is not in `Lᵖ(ν; E)`. -/
theorem stronglyMeasurable_curryLp [Fact (1 ≤ p)] [SeparableSpace (Lp E p ν)]
    (hf : StronglyMeasurable f) : StronglyMeasurable (curryLp p ν f) := by
  classical
  have : SecondCountableTopology (Lp E p ν) := UniformSpace.secondCountable_of_separable _
  borelize ↥(Lp E p ν)
  refine (TauCeti.measurable_of_measurable_dist fun g ↦ ?_).stronglyMeasurable
  have hsub : StronglyMeasurable fun z : α × β ↦ f z - g z.2 :=
    hf.sub ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)
  have hdist (x : α) : edist (curryLp p ν f x) g =
      if MemLp (fun y ↦ f (x, y)) p ν then
        eLpNorm (fun z : α × β ↦ f z - g z.2) p (sectionKernel ν x)
      else edist 0 g := by
    split_ifs with hx
    · rw [eLpNorm_sectionKernel hsub, Lp.edist_def]
      exact eLpNorm_congr_ae ((coeFn_curryLp hx).sub .rfl)
    · rw [curryLp_of_not_memLp hx]
  simp only [dist_edist, hdist]
  exact (Measurable.ite hf.measurableSet_setOf_memLp_prodMk
    (TauCeti.measurable_eLpNorm_kernel _ hsub) measurable_const).ennreal_toReal

end MeasureTheory.StronglyMeasurable
