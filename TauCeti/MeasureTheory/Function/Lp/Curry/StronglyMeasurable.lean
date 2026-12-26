/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Kernel

/-!
# Strong measurability of the section map into `Lᵖ`

For a function `f` on a product `α × β`, `MeasureTheory.curryLp p ν f` sends `x` to the class of the
section `f (x, ·)` in `Lᵖ(ν; E)`, or to `0` if that section is not in `Lᵖ(ν; E)`. If `p` is finite,
`ν` is σ-finite and `f` is in `Lᵖ(μ ⊗ ν)`, this map is almost everywhere strongly measurable for `μ`
(`MeasureTheory.MemLp.aestronglyMeasurable_curryLp`). Here there is no measure on `α`, and nothing
is assumed about the size of the sections: if `ν` is s-finite, `f` is strongly measurable and
`Lᵖ(ν; E)` is separable, the map is strongly measurable.

The proof tests distances: for `g ∈ Lᵖ(ν; E)`, the norm of `f (x, ·) - g` is a measurable function
of `x`, and in a separable space the distances to the points determine the Borel sets.

## Main results

* `MeasureTheory.StronglyMeasurable.measurableSet_setOf_memLp_prodMk`: the set of `x` for which
  `f (x, ·)` is in `Lᵖ(ν)` is measurable.
* `MeasureTheory.StronglyMeasurable.stronglyMeasurable_curryLp`: the section map into `Lᵖ(ν; E)` is
  strongly measurable.
-/

public section

open ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace MeasureTheory.StronglyMeasurable

variable {α β ε E : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure β} [SFinite ν]
  [TopologicalSpace ε] [ContinuousENorm ε] [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- For a strongly measurable function `f` of two variables and an s-finite measure `ν`, the set of
`x` for which the section `f (x, ·)` is in `Lᵖ(ν)` is measurable. -/
theorem measurableSet_setOf_memLp_prodMk {f : α × β → ε} (hf : StronglyMeasurable f) :
    MeasurableSet {x | MemLp (fun y ↦ f (x, y)) p ν} := by
  -- Apply the version for kernels to the images of `ν` under `y ↦ (x, y)`.
  let κ : Kernel α (α × β) := ⟨fun x ↦ ν.map (Prod.mk x), .map_prodMk_left⟩
  convert hf.measurableSet_setOf_memLp_kernel (p := p) κ using 3 with x
  exact (memLp_map_measure_iff hf.aestronglyMeasurable measurable_prodMk_left.aemeasurable).symm

/-- **Strong measurability of the section map into `Lᵖ`.** Let `f` be a strongly measurable
function of two variables and `ν` an s-finite measure such that `Lᵖ(ν; E)` is separable, `1 ≤ p`.
Then the class of the section `f (x, ·)` in `Lᵖ(ν; E)` is a strongly measurable function of `x`.
Nothing is assumed about the size of the sections, because `curryLp` has the value `0` when the
section is not in `Lᵖ(ν; E)`. -/
theorem stronglyMeasurable_curryLp [Fact (1 ≤ p)] [SeparableSpace (Lp E p ν)]
    {f : α × β → E} (hf : StronglyMeasurable f) : StronglyMeasurable (curryLp p ν f) := by
  classical
  have : SecondCountableTopology (Lp E p ν) := UniformSpace.secondCountable_of_separable _
  borelize ↥(Lp E p ν)
  refine (TauCeti.measurable_of_measurable_dist fun g ↦ ?_).stronglyMeasurable
  have hsub : StronglyMeasurable fun z : α × β ↦ f z - g z.2 :=
    hf.sub ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)
  have hdist (x : α) : edist (curryLp p ν f x) g =
      if MemLp (fun y ↦ f (x, y)) p ν then
        eLpNorm (fun y ↦ ‖f (x, y) - g y‖ₑ) p ν
      else edist 0 g := by
    split_ifs with hx
    · have hx' : AEStronglyMeasurable (fun y ↦ f (x, y) - g y) ν :=
        (hsub.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      rw [eLpNorm_eNorm _ hx', Lp.edist_def]
      exact eLpNorm_congr_ae ((coeFn_curryLp hx).sub .rfl)
    · rw [curryLp_of_not_memLp hx]
  simp only [dist_edist, hdist]
  exact (Measurable.ite hf.measurableSet_setOf_memLp_prodMk
    hsub.eNorm.eLpNorm_prod_right measurable_const).ennreal_toReal

end MeasureTheory.StronglyMeasurable
