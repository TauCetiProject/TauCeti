/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Integral.DominatedConvergence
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
* `MeasureTheory.StronglyMeasurable.integrable_integral_randomVectorMeasure_prod_left`: the integral
  of a bounded `W` is integrable in `ω`, if the total variation of `μ ω` is dominated by an
  integrable function.
* `MeasureTheory.VectorMeasure.integral_preimage_prodMk_right_eq_zero_of_isPiSystem`: if the
  averaged measure vanishes on a π-system and on the whole space, then it vanishes on the generated
  σ-algebra.
* `MeasureTheory.VectorMeasure.integral_integral_prodMk_right_eq_zero`: if the averaged measure
  vanishes on a sub-σ-algebra `m`, then the averaged integral of every bounded `m`-measurable `W`
  is zero.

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
  -- the partial sums are masses of partial unions, which are bounded by `g`
  refine TauCeti.hasSum_integral_of_dominated_partialSums (fun i ↦ hmeas (hS i)) hg
    (fun a ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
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

/-! ### Integrability and vanishing of averaged integrals -/

section Averaged

variable {P : Measure Ω} {g : Ω → ℝ}

namespace VectorMeasure

omit [NormedSpace ℝ F] in
/-- The masses which a random vector measure `μ` gives to the sections of a measurable subset of
`X × Ω` are integrable, if the masses of `μ ω` are almost surely bounded in norm by an integrable
function of `ω`. -/
theorem integrable_preimage_prodMk_right
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s) (hg : Integrable g P)
    (hμg : ∀ᵐ ω ∂P, ∀ s, MeasurableSet s → ‖μ ω s‖ ≤ g ω) {S : Set (X × Ω)}
    (hS : MeasurableSet S) : Integrable (fun ω ↦ μ ω ((fun x ↦ (x, ω)) ⁻¹' S)) P :=
  hg.mono' (stronglyMeasurable_vectorMeasure_preimage_prodMk_right hμ hS).aestronglyMeasurable
    (hμg.mono fun _ hω ↦ hω _ (measurable_prodMk_right hS))

/-- Let `𝒞` be a π-system of measurable subsets of `X × Ω`, and let `μ` be a random vector measure
whose masses are almost surely bounded in norm by an integrable function of `ω`. If the average
`S ↦ ∫ ω, μ ω {x | (x, ω) ∈ S} ∂P` vanishes on `𝒞` and on the whole space, then it vanishes on the
σ-algebra generated by `𝒞`. -/
theorem integral_preimage_prodMk_right_eq_zero_of_isPiSystem
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s) (hg : Integrable g P)
    (hμg : ∀ᵐ ω ∂P, ∀ s, MeasurableSet s → ‖μ ω s‖ ≤ g ω) {𝒞 : Set (Set (X × Ω))}
    (hpi : IsPiSystem 𝒞) (h𝒞_meas : ∀ S ∈ 𝒞, MeasurableSet S)
    (h𝒞 : ∀ S ∈ 𝒞, ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' S) ∂P = 0) (huniv : ∫ ω, μ ω univ ∂P = 0)
    {S : Set (X × Ω)} (hS : MeasurableSet[MeasurableSpace.generateFrom 𝒞] S) :
    ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' S) ∂P = 0 := by
  have hm {S : Set (X × Ω)} (hS : MeasurableSet[MeasurableSpace.generateFrom 𝒞] S) :
      MeasurableSet S := MeasurableSpace.generateFrom_le h𝒞_meas S hS
  induction S, hS using MeasurableSpace.induction_on_inter rfl hpi with
  | empty => simp
  | basic S hS => exact h𝒞 S hS
  | compl S hS ih =>
    have hint := integrable_preimage_prodMk_right hμ hg hμg (hm hS)
    have hcompl (ω : Ω) : μ ω ((fun x ↦ (x, ω)) ⁻¹' Sᶜ) =
        μ ω univ - μ ω ((fun x ↦ (x, ω)) ⁻¹' S) := of_compl (measurable_prodMk_right (hm hS))
    simp_rw [hcompl]
    have hint_univ : Integrable (fun ω ↦ μ ω univ) P := by
      simpa only [preimage_univ] using integrable_preimage_prodMk_right hμ hg hμg .univ
    rw [MeasureTheory.integral_sub hint_univ hint, huniv, ih, sub_zero]
  | iUnion S hS_disj hS ih =>
    exact (hasSum_integral_preimage_prodMk_right hμ (fun i ↦ hm (hS i)) hS_disj hg
      (hμg.mono fun ω hω s hs _ ↦ hω s hs)).unique
      (by simpa only [ih] using hasSum_zero)

end VectorMeasure

variable [∀ ω, IsFiniteMeasure (μ ω).variation] {W : X × Ω → E} {C : ℝ}

/-- Let `μ` be a random vector measure whose total variation is almost surely at most an integrable
function `g`, and let `W : X × Ω → E` be bounded and strongly measurable. Then
`ω ↦ ∫ᵛ x, W (x, ω) ∂[B; μ ω]` is integrable. -/
theorem StronglyMeasurable.integrable_integral_randomVectorMeasure_prod_left
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s) (hg : Integrable g P)
    (hμg : ∀ᵐ ω ∂P, (μ ω).variation.real univ ≤ g ω) (hW : StronglyMeasurable W)
    (hWC : ∀ p, ‖W p‖ ≤ C) (B : E →L[ℝ] F →L[ℝ] G) :
    Integrable (fun ω ↦ ∫ᵛ x, W (x, ω) ∂[B; μ ω]) P := by
  refine (hg.const_mul (|C| * ‖B‖)).mono' (hW.integral_randomVectorMeasure_prod_left hμ (fun ω ↦
    .of_bound (hW.comp_measurable measurable_prodMk_right).aestronglyMeasurable C
      (ae_of_all _ fun x ↦ hWC (x, ω))) B).aestronglyMeasurable ?_
  filter_upwards [hμg] with ω hω
  refine (VectorMeasure.norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x ↦ (hWC (x, ω)).trans (le_abs_self C))).trans ?_
  gcongr

namespace VectorMeasure

/-- Let `m` be a sub-σ-algebra of the product σ-algebra of `X × Ω`. If the average
`S ↦ ∫ ω, μ ω {x | (x, ω) ∈ S} ∂P` of a random vector measure `μ` of integrable total variation
vanishes on `m`, then `∫ ω, ∫ᵛ x, W (x, ω) ∂[B; μ ω] ∂P = 0` for every bounded `W` which is strongly
measurable for `m`. -/
theorem integral_integral_prodMk_right_eq_zero [CompleteSpace F]
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s) (hg : Integrable g P)
    (hμg : ∀ᵐ ω ∂P, (μ ω).variation.real univ ≤ g ω) {m : MeasurableSpace (X × Ω)}
    (hm : m ≤ Prod.instMeasurableSpace)
    (hzero : ∀ S, MeasurableSet[m] S → ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' S) ∂P = 0)
    (hW : StronglyMeasurable[m] W) (hWC : ∀ p, ‖W p‖ ≤ C) (B : E →L[ℝ] F →L[ℝ] G) :
    ∫ ω, ∫ᵛ x, W (x, ω) ∂[B; μ ω] ∂P = 0 := by
  classical
  by_cases hG : CompleteSpace G; swap
  · simp [integral_of_not_completeSpace hG]
  -- approximate `W` by simple functions `s n` for `m`, bounded by `|C|`
  obtain ⟨s, hs_le, hs_zero, hs_lim⟩ : ∃ s : ℕ → @SimpleFunc (X × Ω) Prod.instMeasurableSpace E,
      (∀ n p, ‖s n p‖ ≤ |C|) ∧
      (∀ n y, ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' (s n ⁻¹' {y})) ∂P = 0) ∧
      ∀ p, Tendsto (fun n ↦ s n p) atTop (𝓝 (W p)) :=
    ⟨fun n ↦ (hW.approxBounded |C| n).toLargerSpace hm,
      hW.norm_approxBounded_le (abs_nonneg C),
      fun n y ↦ hzero _ ((hW.approxBounded |C| n).measurableSet_fiber y),
      fun p ↦ hW.tendsto_approxBounded_of_norm_le ((hWC p).trans (le_abs_self C))⟩
  clear hW hzero hm m
  have hs_int (n : ℕ) : ∫ ω, ∫ᵛ x, s n (x, ω) ∂[B; μ ω] ∂P = 0 := by
    let s' (ω : Ω) : SimpleFunc X E := (s n).comp (fun x ↦ (x, ω)) measurable_prodMk_right
    have hs' (ω : Ω) : ∫ᵛ x, s n (x, ω) ∂[B; μ ω] =
        ∑ y ∈ (s n).range, B y (μ ω ((fun x ↦ (x, ω)) ⁻¹' (s n ⁻¹' {y}))) :=
      integral_simpleFunc_eq_sum_of_subset (f := s' ω)
        (.of_bound (s' ω).aestronglyMeasurable |C| (ae_of_all _ fun x ↦ hs_le n (x, ω)))
        ((Finset.filter_subset _ _).trans (SimpleFunc.range_comp_subset_range _ _))
    have hint (y : E) := integrable_preimage_prodMk_right hμ hg (hμg.mono fun ω hω t _ ↦
      ((norm_measure_le_variation (measure_ne_top _ _)).trans
        (measureReal_mono (subset_univ t))).trans hω)
      ((s n).measurableSet_fiber y)
    simp_rw [hs']
    rw [MeasureTheory.integral_finsetSum _ fun y _ ↦ (B y).integrable_comp (hint y)]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [(B y).integral_comp_comm (hint y), hs_zero, _root_.map_zero]
  have hlim : Tendsto (fun n ↦ ∫ ω, ∫ᵛ x, s n (x, ω) ∂[B; μ ω] ∂P) atTop
      (𝓝 (∫ ω, ∫ᵛ x, W (x, ω) ∂[B; μ ω] ∂P)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω ↦ |C| * ‖B‖ * g ω)
      (fun n ↦ ((s n).stronglyMeasurable.integrable_integral_randomVectorMeasure_prod_left hμ hg
        hμg (hs_le n) B).aestronglyMeasurable) (hg.const_mul _) (fun n ↦ ?_)
      (ae_of_all _ fun ω ↦ ?_)
    · filter_upwards [hμg] with ω hω
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ hs_le n (x, ω))).trans ?_
      gcongr
    · exact tendsto_integral_of_dominated_convergence (fun _ ↦ |C|)
        (fun n ↦ ((s n).comp (fun x ↦ (x, ω)) measurable_prodMk_right).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ hs_le n (x, ω))
        (ae_of_all _ fun x ↦ hs_lim (x, ω))
  exact tendsto_nhds_unique hlim (by simp only [hs_int, tendsto_const_nhds])

end VectorMeasure

end Averaged

end MeasureTheory
