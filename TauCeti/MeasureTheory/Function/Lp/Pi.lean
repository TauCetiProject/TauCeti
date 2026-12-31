/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.Prod
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.Prod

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
* `TauCeti.memLp_of_memLp_comp_eval`: the converse, when the factors off that coordinate are
  not `0`; they may be infinite.
* `TauCeti.memLp_integral_update`: for `1 ≤ p`, the partial integral of a function in `Lᵖ`, as a
  function of the remaining coordinate, is in `Lᵖ`; `TauCeti.memLp_integral_finCons` is the form
  for the zeroth coordinate written with `Fin.cons`, adapted from B. Braams, `lean-CKSD`
  (<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Asymptotics/UStatistics/Projection.lean`.
-/

public section

open MeasureTheory Function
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

omit [DecidableEq ι] in
/-- If a function of one coordinate, `x ↦ f (xᵢ)`, is in `Lᵖ` of a product of σ-finite measures
whose factors other than the `i`-th are not `0`, then `f` is in `Lᵖ` of the `i`-th factor. This is
the converse of `TauCeti.memLp_comp_eval`. -/
theorem memLp_of_memLp_comp_eval (P : ∀ i, Measure (α i)) [∀ i, SigmaFinite (P i)] {i : ι}
    (h0 : ∀ j, j ≠ i → P j ≠ 0) {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {p : ℝ≥0∞}
    {f : α i → ε} (hf : MemLp (fun x ↦ f (x i)) p (Measure.pi P)) : MemLp f p (P i) := by
  classical
  have hu := AEStronglyMeasurable.of_pi_comp_embedding (μ := P)
    (e := ⟨fun _ : Unit ↦ i, Function.injective_of_subsingleton _⟩) (H := fun y ↦ f (y ()))
    hf.aestronglyMeasurable fun j hj ↦ h0 j fun h ↦ hj ⟨(), h.symm⟩
  have hm : AEStronglyMeasurable f (P i) := by
    simpa only [Function.comp_def, MeasurableEquiv.piUnique_symm_apply, uniqueElim_const] using
      hu.comp_measurePreserving (measurePreserving_piUnique fun _ : Unit ↦ P i).symm
  refine .of_smul_measure (c := ∏ j ∈ Finset.univ.erase i, P j Set.univ)
    (Finset.prod_ne_zero_iff.2 fun j hj ↦
      Measure.measure_univ_ne_zero.2 (h0 j (Finset.ne_of_mem_erase hj))) ?_
  rw [← Measure.pi_map_eval]
  refine (memLp_map_measure_iff ?_ (measurable_pi_apply i).aemeasurable).2 hf
  rw [Measure.pi_map_eval]
  exact hm.smul_measure _

/-- For `1 ≤ p`, the partial integral `a ↦ ∫ y, T (update y i a)` of a function `T` in `Lᵖ` of a
product of finite measures is in `Lᵖ` of the `i`-th factor. When every factor is a probability
measure, so that the coordinates are independent, it is almost everywhere a version of
`a ↦ E(T | Xᵢ = a)`. -/
theorem memLp_integral_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (P i)] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {T : (∀ i, α i) → E} (hT : MemLp T p (Measure.pi P)) (i : ι) :
    MemLp (fun a ↦ ∫ y, T (update y i a) ∂(Measure.pi P)) p (P i) := by
  -- The refreshed product laws `a ↦ (Measure.pi P).map (update · i a)` and their mixture, which
  -- is a finite multiple of the product measure.
  let K : α i → Measure (∀ j, α j) := fun a ↦ (Measure.pi P).map fun y ↦ update y i a
  have hg : Measurable (uncurry fun (a : α i) (y : ∀ j, α j) ↦ update y i a) :=
    measurable_update'.comp measurable_swap
  have hga (a : α i) : Measurable fun y : ∀ j, α j ↦ update y i a :=
    hg.comp measurable_prodMk_left
  have hK : Measurable K := MeasureTheory.measurable_map_of_measurable_uncurry hg
  have hbind : (P i).bind K = P i Set.univ • Measure.pi P := by
    rw [← Measure.map_uncurry_prod_eq_bind_map _ _ hg.aemeasurable, ← Measure.prod_swap,
      Measure.map_map hg measurable_swap]
    exact map_update_prod_pi P i
  have hTb : MemLp T p ((P i).bind K) := hbind ▸ hT.smul_measure (measure_ne_top _ _)
  have hmass : ∀ᵐ a ∂(P i), K a Set.univ ≤ (Measure.pi P Set.univ).toNNReal :=
    ae_of_all _ fun a ↦ by
      rw [Measure.map_apply (hga a) MeasurableSet.univ,
        Set.preimage_univ, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  refine (Measure.memLp_integral_bind hp hK.aemeasurable hmass hTb).ae_eq ?_
  filter_upwards [Measure.ae_aestronglyMeasurable_bind hK.aemeasurable
    hTb.aestronglyMeasurable] with a ha
  exact integral_map (hga a).aemeasurable ha

/-- For `1 ≤ p`, the partial integral `a ↦ ∫ w, T (Fin.cons a w)` over all coordinates but the
zeroth of a function `T` in `Lᵖ` of a product of finite measures is in `Lᵖ` of the zeroth
factor. -/
theorem memLp_integral_finCons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)] (P : ∀ i, Measure (α i))
    [∀ i, IsFiniteMeasure (P i)] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {T : (∀ i, α i) → E} (hT : MemLp T p (Measure.pi P)) :
    MemLp (fun a ↦ ∫ w, T (Fin.cons a w) ∂(Measure.pi fun i : Fin n ↦ P i.succ)) p (P 0) := by
  rcases eq_zero_or_neZero (P 0) with h0 | _
  · simp [h0]
  have hc : (P 0).real Set.univ ≠ 0 := measureReal_univ_ne_zero
  have h := (memLp_integral_update P hp hT 0).const_smul ((P 0).real Set.univ)⁻¹
  simp_rw [integral_update_zero_eq_smul_integral_finCons P T] at h
  simpa [Pi.smul_def, inv_smul_smul₀ hc] using h

end TauCeti
