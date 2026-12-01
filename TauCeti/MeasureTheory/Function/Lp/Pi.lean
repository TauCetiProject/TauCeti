/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Partial integrals over finite product measures in `Lᵖ`

For a function `T` on a finite product of probability spaces, integrating out every coordinate but
the `i`-th gives the function `a ↦ ∫ y, T (Function.update y i a)`. For integrable `T` it is,
almost everywhere, a version of the conditional expectation of `T` given the `i`-th coordinate.
This file shows that for `1 ≤ p` it is in `Lᵖ` when `T` is, for finite factors: it is the family
of component integrals of the mixture of the refreshed product laws, which is a finite multiple
of the product measure (`TauCeti.map_update_prod_pi`).

## Main results

* `TauCeti.memLp_comp_eval`: a function of one coordinate is in `Lᵖ` of a product of σ-finite
  measures, finite off that coordinate, when it is in `Lᵖ` of that coordinate's factor.
* `TauCeti.memLp_integral_update`: for `1 ≤ p`, the partial integral of a function in `Lᵖ`, as a
  function of the remaining coordinate, is in `Lᵖ`.
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

omit [DecidableEq ι] in
/-- A function of one coordinate, `x ↦ f (xᵢ)`, is in `Lᵖ` of a product of σ-finite measures
whose factors other than the `i`-th are finite when `f` is in `Lᵖ` of the `i`-th factor; this is
the `Lᵖ` form of `MeasureTheory.integrable_comp_eval`. -/
theorem memLp_comp_eval (P : ∀ i, Measure (α i)) [∀ i, SigmaFinite (P i)] {i : ι}
    (hfin : ∀ j, j ≠ i → IsFiniteMeasure (P j)) {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {p : ℝ≥0∞} {f : α i → ε} (hf : MemLp f p (P i)) :
    MemLp (fun x ↦ f (x i)) p (Measure.pi P) := by
  classical
  refine MemLp.comp_of_map ?_ (measurable_pi_apply i).aemeasurable
  rw [Measure.pi_map_eval]
  exact hf.smul_measure (ENNReal.prod_ne_top fun j hj ↦
    (hfin j (Finset.ne_of_mem_erase hj)).measure_univ_lt_top.ne)

/-- For `1 ≤ p`, the partial integral `a ↦ ∫ y, T (update y i a)` of a function `T` in `Lᵖ` of a
product of finite measures is in `Lᵖ` of the `i`-th factor. When every factor is a probability
measure, so that the coordinates are independent, it is almost everywhere a version of
`a ↦ E(T | Xᵢ = a)`. -/
theorem memLp_integral_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (P i)] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {T : (∀ i, α i) → E} (hT : MemLp T p (Measure.pi P)) (i : ι) :
    MemLp (fun a ↦ ∫ y, T (update y i a) ∂(Measure.pi P)) p (P i) := by
  -- The refreshed product laws `a ↦ (Measure.pi P).map (update · i a)`, as a kernel.
  have hg : Measurable fun q : α i × (∀ j, α j) ↦ update q.2 i q.1 :=
    measurable_update'.comp measurable_swap
  have hga (a : α i) : Measurable fun y : ∀ j, α j ↦ update y i a :=
    hg.comp measurable_prodMk_left
  let κ : Kernel (α i) (∀ j, α j) :=
    (Kernel.id ×ₖ Kernel.const (α i) (Measure.pi P)).map fun q ↦ update q.2 i q.1
  have hκ (a : α i) : κ a = (Measure.pi P).map fun y ↦ update y i a := by
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left]
    rfl
  -- Their mixture is a finite multiple of the product measure.
  have hbind : (P i).bind κ = P i Set.univ • Measure.pi P := by
    rw [← Measure.map_comp _ _ hg, ← Measure.compProd_eq_comp_prod, Measure.compProd_const,
      ← Measure.prod_swap, Measure.map_map hg measurable_swap]
    exact map_update_prod_pi P i
  have hTb : MemLp T p ((P i).bind κ) := hbind ▸ hT.smul_measure (measure_ne_top _ _)
  have hmass : ∀ᵐ a ∂(P i), κ a Set.univ ≤ (Measure.pi P Set.univ).toNNReal :=
    ae_of_all _ fun a ↦ by
      rw [hκ, Measure.map_apply (hga a) MeasurableSet.univ,
        Set.preimage_univ, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  refine (Measure.memLp_integral_bind hp κ.measurable.aemeasurable hmass hTb).ae_eq ?_
  filter_upwards [Measure.ae_aestronglyMeasurable_bind κ.measurable.aemeasurable
    hTb.aestronglyMeasurable] with a ha
  rw [hκ] at ha ⊢
  exact integral_map (hga a).aemeasurable ha

end TauCeti
