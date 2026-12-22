/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.MeasureTheory.VectorMeasure.Measurability

/-!
# Random vector measures

A random vector measure is a family `μ : Ω → VectorMeasure X F` such that `ω ↦ μ ω s` is strongly
measurable for every measurable set `s`. The typical example is the family of the Stieltjes measures
of the paths of a stochastic process with paths of finite variation. This file gives the two basic
operations on such a family.

* *Integration in `x`.* For a jointly strongly measurable `W : X × Ω → E` whose sections are
  integrable, the integral `ω ↦ ∫ᵛ x, W (x, ω) ∂[B; μ ω]` is strongly measurable.
* *Averaging in `ω`.* For a measure `P` on `Ω`, the set function `S ↦ ∫ ω, μ ω {x | (x, ω) ∈ S} ∂P`
  is countably additive under a domination assumption, and defines a vector measure on `X × Ω`.
  Since the total mass of `μ ω` need not be integrable in `ω`, the averaged measure is constructed
  after restriction to a measurable set `R ⊆ X × Ω` on whose sections the masses are integrable.

In contrast with Mathlib's product of vector measures, where `μ ω` does not depend on `ω`, and with
its composition-products of kernels, where the measures are nonnegative, the variation of `μ ω` is
not assumed to depend measurably on `ω`: the domination is by a kernel, or by an integrable
function.

## Main statements

* `MeasureTheory.StronglyMeasurable.integral_randomVectorMeasure_prod_left`: measurability of
  parametric integrals against a random vector measure.
* `MeasureTheory.VectorMeasure.hasSum_integral_preimage_prodMk_right`: countable additivity of the
  averaged measure, under a bound by an integrable function.
* `MeasureTheory.VectorMeasure.hasSum_integral_preimage_prodMk_right_inter`: the same, on the
  measurable subsets of a set `R`, for a random vector measure dominated by an s-finite kernel.
* `MeasureTheory.VectorMeasure.exists_eq_integral_preimage_prodMk_right_inter`: the averaged vector
  measure, and its domination.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §15.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/FiniteVariation/Integral.lean` by Rémy Degenne, declaration
`StronglyMeasurable.integral_vectorMeasure_prod_left`, and file
`BrownianMotion/Compensator/Banach.lean` by Rémy Degenne, declarations
`hasSum_integral_preimage_prodMk_right_inter` and `exists_eq_integral_preimage_prodMk_right_inter`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X Ω E F G : Type*} {mX : MeasurableSpace X} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Ω → VectorMeasure X F}

/-- **Parametric integrals against a random vector measure.** Let `μ : Ω → VectorMeasure X F` be
such that `ω ↦ μ ω s` is strongly measurable for every measurable set `s`, and let `W : X × Ω → E`
be strongly measurable with `W (·, ω)` integrable against `μ ω` for every `ω`. Then
`ω ↦ ∫ᵛ x, W (x, ω) ∂[B; μ ω]` is strongly measurable. The space `E` need not be separable.

For a constant family `μ`, see Mathlib's
`MeasureTheory.StronglyMeasurable.integral_vectorMeasure_prod_left'`. -/
theorem StronglyMeasurable.integral_randomVectorMeasure_prod_left
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s)
    {W : X × Ω → E} (hW : StronglyMeasurable W)
    (hW_int : ∀ ω, (μ ω).Integrable fun x ↦ W (x, ω)) (B : E →L[ℝ] F →L[ℝ] G) :
    StronglyMeasurable fun ω ↦ ∫ᵛ x, W (x, ω) ∂[B; μ ω] := by
  classical
  by_cases hG : CompleteSpace G; swap
  · simp [VectorMeasure.integral_of_not_completeSpace hG, stronglyMeasurable_const]
  borelize E
  have : TopologicalSpace.SeparableSpace (range W ∪ {0} : Set E) :=
    hW.separableSpace_range_union_singleton
  -- approximate `W` by simple functions `s n` on the product, with sections `s' n ω`
  let s : ℕ → SimpleFunc (X × Ω) E :=
    SimpleFunc.approxOn W hW.measurable (range W ∪ {0}) 0 (by simp)
  let s' (n : ℕ) (ω : Ω) : SimpleFunc X E := (s n).comp (fun x ↦ (x, ω)) measurable_prodMk_right
  have hs'_le (n : ℕ) (ω : Ω) (x : X) : ‖s' n ω x‖ ≤ ‖W (x, ω)‖ + ‖W (x, ω)‖ :=
    SimpleFunc.norm_approxOn_zero_le hW.measurable (by simp) (x, ω) n
  have hs'_int (n : ℕ) (ω : Ω) : (μ ω).Integrable (s' n ω) :=
    ((hW_int ω).norm.add (hW_int ω).norm).mono' (s' n ω).aestronglyMeasurable
      (ae_of_all _ (hs'_le n ω))
  refine stronglyMeasurable_of_tendsto (f := fun n ω ↦ ∫ᵛ x, s' n ω x ∂[B; μ ω]) atTop
    (fun n ↦ ?_) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  · have hsub (ω : Ω) : {y ∈ (s' n ω).range | y ≠ 0} ⊆ (s n).range :=
      (Finset.filter_subset _ _).trans (SimpleFunc.range_comp_subset_range _ _)
    simp_rw [fun ω ↦ VectorMeasure.integral_simpleFunc_eq_sum_of_subset (B := B) (hs'_int n ω)
      (hsub ω)]
    exact Finset.stronglyMeasurable_fun_sum _ fun y _ ↦ (B y).continuous.comp_stronglyMeasurable
      (VectorMeasure.stronglyMeasurable_vectorMeasure_preimage_prodMk_right hμ
        ((s n).measurableSet_fiber y))
  · exact VectorMeasure.tendsto_integral_of_dominated_convergence _
      (fun n ↦ (s' n ω).aestronglyMeasurable) ((hW_int ω).norm.add (hW_int ω).norm)
      (fun n ↦ ae_of_all _ (hs'_le n ω)) (ae_of_all _ fun x ↦
        SimpleFunc.tendsto_approxOn hW.measurable (by simp) (subset_closure (by simp)))

namespace VectorMeasure

variable {P : Measure Ω} {κ : Kernel Ω X} [IsSFiniteKernel κ] {R : Set (X × Ω)}

/-- **Countable additivity of the average of a random vector measure.** Let `S i` be countably many
disjoint measurable subsets of `X × Ω`, and suppose that there is an integrable function `g` such
that, for almost every `ω`, `‖μ ω s‖ ≤ g ω` for every measurable subset `s` of the section at `ω` of
`⋃ i, S i`. Then `∫ ω, μ ω {x | (x, ω) ∈ ⋃ i, S i} ∂P` is the sum of the
`∫ ω, μ ω {x | (x, ω) ∈ S i} ∂P`. -/
theorem hasSum_integral_preimage_prodMk_right {ι : Type*} [Countable ι]
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s) {S : ι → Set (X × Ω)}
    (hS : ∀ i, MeasurableSet (S i)) (hS_disj : Pairwise (Disjoint on S)) {g : Ω → ℝ}
    (hg : Integrable g P)
    (hμg : ∀ᵐ ω ∂P, ∀ s, MeasurableSet s → s ⊆ (fun x ↦ (x, ω)) ⁻¹' (⋃ i, S i) → ‖μ ω s‖ ≤ g ω) :
    HasSum (fun i ↦ ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' S i) ∂P)
      (∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' ⋃ i, S i) ∂P) := by
  have hmeas {C : Set (X × Ω)} (hC : MeasurableSet C) :
      AEStronglyMeasurable (fun ω ↦ μ ω ((fun x ↦ (x, ω)) ⁻¹' C)) P :=
    (stronglyMeasurable_vectorMeasure_preimage_prodMk_right hμ hC).aestronglyMeasurable
  have hsec (ω : Ω) (i : ι) : MeasurableSet ((fun x ↦ (x, ω)) ⁻¹' S i) :=
    measurable_prodMk_right (hS i)
  have hsec_disj (ω : Ω) : Pairwise (Disjoint on fun i ↦ (fun x ↦ (x, ω)) ⁻¹' S i) :=
    fun i j hij ↦ (hS_disj hij).preimage _
  have hint (i : ι) : Integrable (fun ω ↦ μ ω ((fun x ↦ (x, ω)) ⁻¹' S i)) P := by
    refine hg.mono' (hmeas (hS i)) ?_
    filter_upwards [hμg] with ω hω
    exact hω _ (hsec ω i) (preimage_mono (subset_iUnion S i))
  -- the partial sums are integrals of masses of partial unions, which are bounded by `g`
  simp only [HasSum, SummationFilter.unconditional_filter,
    ← MeasureTheory.integral_finsetSum _ fun i _ ↦ hint i]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence g
    (.of_forall fun a ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hmeas (hS i))
    (.of_forall fun a ↦ ?_) hg (ae_of_all _ fun ω ↦ ?_)
  · filter_upwards [hμg] with ω hω
    rw [← of_biUnion_finset (fun i _ j _ hij ↦ hsec_disj ω hij) fun i _ ↦ hsec ω i]
    refine hω _ (a.measurableSet_biUnion fun i _ ↦ hsec ω i) ?_
    exact iUnion₂_subset fun i _ ↦ preimage_mono (subset_iUnion S i)
  · rw [preimage_iUnion]
    exact hasSum_of_disjoint_iUnion (hsec ω) (hsec_disj ω)

/-- Countable additivity of `S ↦ ∫ ω, μ ω {x | (x, ω) ∈ S ∩ R} ∂P`, for a random vector measure `μ`
dominated, for `P`-almost every `ω`, by an s-finite kernel `κ` such that the `κ`-measures of the
sections of `R` are integrable. -/
theorem hasSum_integral_preimage_prodMk_right_inter {ι : Type*} [Countable ι]
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s)
    (hμκ : ∀ᵐ ω ∂P, ∀ s, MeasurableSet s → ‖μ ω s‖ₑ ≤ κ ω s) (hR : MeasurableSet R)
    (hκR : ∫⁻ ω, κ ω ((fun x ↦ (x, ω)) ⁻¹' R) ∂P ≠ ∞) {S : ι → Set (X × Ω)}
    (hS : ∀ i, MeasurableSet (S i)) (hS_disj : Pairwise (Disjoint on S)) :
    HasSum (fun i ↦ ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' (S i ∩ R)) ∂P)
      (∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' ((⋃ i, S i) ∩ R)) ∂P) := by
  have hκ_meas : Measurable fun ω ↦ κ ω ((fun x ↦ (x, ω)) ⁻¹' R) :=
    Kernel.measurable_kernel_prodMk_right hR
  rw [iUnion_inter]
  refine hasSum_integral_preimage_prodMk_right hμ (fun i ↦ (hS i).inter hR)
    (fun i j hij ↦ (hS_disj hij).mono inter_subset_left inter_subset_left)
    (integrable_toReal_of_lintegral_ne_top hκ_meas.aemeasurable hκR) ?_
  filter_upwards [ae_lt_top hκ_meas hκR, hμκ] with ω hω hle s hs hsR
  rw [← toReal_eNorm]
  refine ENNReal.toReal_mono hω.ne ((hle s hs).trans (measure_mono (hsR.trans ?_)))
  exact preimage_mono (iUnion_subset fun i ↦ inter_subset_right)

/-- **The average of a random vector measure.** Let `μ` be a random vector measure on `X`
dominated, for `P`-almost every `ω`, by an s-finite kernel `κ`, and let `R ⊆ X × Ω` be a measurable
set such that the `κ`-measures of the sections of `R` are integrable. Then
`S ↦ ∫ ω, μ ω {x | (x, ω) ∈ S ∩ R} ∂P` is a vector measure on `X × Ω`, dominated by
`S ↦ ∫⁻ ω, κ ω {x | (x, ω) ∈ S ∩ R} ∂P`. -/
theorem exists_eq_integral_preimage_prodMk_right_inter
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s)
    (hμκ : ∀ᵐ ω ∂P, ∀ s, MeasurableSet s → ‖μ ω s‖ₑ ≤ κ ω s) (hR : MeasurableSet R)
    (hκR : ∫⁻ ω, κ ω ((fun x ↦ (x, ω)) ⁻¹' R) ∂P ≠ ∞) :
    ∃ ν : VectorMeasure (X × Ω) F,
      (∀ S, MeasurableSet S → ν S = ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' (S ∩ R)) ∂P) ∧
      ∀ S, MeasurableSet S → ‖ν S‖ₑ ≤ ∫⁻ ω, κ ω ((fun x ↦ (x, ω)) ⁻¹' (S ∩ R)) ∂P := by
  classical
  let ν : VectorMeasure (X × Ω) F :=
    { measureOf' S := if MeasurableSet S then ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' (S ∩ R)) ∂P else 0
      empty' := by simp
      not_measurable' S hS := ite_eq_right hS
      m_iUnion' S hS hS_disj := by
        simpa only [hS, MeasurableSet.iUnion hS, ite_true] using
          hasSum_integral_preimage_prodMk_right_inter hμ hμκ hR hκR hS hS_disj }
  have hν (S : Set (X × Ω)) (hS : MeasurableSet S) :
      ν S = ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' (S ∩ R)) ∂P := ite_eq_left hS
  refine ⟨ν, hν, fun S hS ↦ ?_⟩
  rw [hν S hS]
  refine (MeasureTheory.eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [hμκ] with ω hω
  exact hω _ (measurable_prodMk_right (hS.inter hR))

end VectorMeasure

end MeasureTheory
