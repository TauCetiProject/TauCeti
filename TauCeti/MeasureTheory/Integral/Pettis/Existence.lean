/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Normed.Module.WeaklyUnconditionallyCauchy
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests
import TauCeti.MeasureTheory.Integral.IntegrableOn

/-!
# Existence of Pettis integrals

Let `f : S → X` be weakly integrable: `s ↦ x' (f s)` is integrable for every continuous linear
functional `x'` on the real or complex normed space `X`. Then `x' ↦ ∫ x' ∘ f` is a bounded
functional on the dual, an element of the bidual (bounded by the closed graph theorem, through
`TauCeti.scalarEvalLp`). The function is Pettis integrable over a set `A` when there is a vector
`x ∈ X` with `x' x = ∫_A x' ∘ f` for every `x'`, that is, when this element of the bidual lies in
the canonical copy of `X`. In a reflexive space every element of the bidual comes from `X`, so
weak integrability alone suffices; this criterion is in
`TauCeti.MeasureTheory.Integral.Pettis.Reflexive`
(`TauCeti.exists_forall_strongDual_apply_eq_setIntegral_of_surjective_inclusionInDoubleDual`).

This file gives the criterion for spaces without `c₀`. Suppose every series in `X` whose finite
subsums are uniformly bounded is summable. By the Bessaga–Pełczyński theorem this holds exactly
for the Banach spaces containing no closed subspace isomorphic to `c₀`. Then an almost everywhere
strongly measurable weakly integrable function is Pettis integrable over every set
(`TauCeti.exists_forall_strongDual_apply_eq_setIntegral_of_forall_summable_of_bounded_subsums`).
For a Banach space the hypothesis can be stated directly as the absence of `c₀`: no bounded-below
continuous linear map `C₀(ℕ, 𝕜) →L[𝕜] X`
(`TauCeti.exists_forall_strongDual_apply_eq_setIntegral_of_forall_not_antilipschitzWith`).

For this criterion, the scalar tests give `f` a measurable support on which the measure is
σ-finite. Cutting this support into countably many disjoint pieces of finite measure on which `f`
is bounded, `f` is Bochner integrable on each piece. The Bochner integrals `yₙ` over the pieces
have finite subsums bounded by the norm of the scalar-evaluation operator `x' ↦ [x' ∘ f]` into
`L¹`, so `∑ yₙ` converges, and by countable additivity of the scalar integrals its sum is the
Pettis integral. The criterion does not assume completeness of `X`: a space in which every
absolutely summable series is summable is complete.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §1.2.c, pp. 34–36.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter II, §3.
* C. Bessaga and A. Pełczyński, On bases and unconditional convergence of series in Banach
  spaces, *Studia Math.* 17 (1958), 151–164.
-/

public section

open MeasureTheory NormedSpace Function
open scoped NNReal ZeroAtInfty

namespace TauCeti

variable {S 𝕜 X : Type*} [MeasurableSpace S] {μ : Measure S} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {f : S → X}

section Series

/-- **A criterion of Pettis for spaces without `c₀`.** Suppose every series in `X` whose finite
subsums are uniformly bounded is summable; by the Bessaga–Pełczyński theorem these are the Banach
spaces with no closed subspace isomorphic to `c₀`. Then for an almost everywhere strongly
measurable `f` with every `s ↦ x' (f s)` integrable, some `x ∈ X` satisfies `x' x = ∫ x' ∘ f`
for every continuous linear functional `x'`. -/
theorem exists_forall_strongDual_apply_eq_integral_of_forall_summable_of_bounded_subsums
    (hX : ∀ x : ℕ → X, (∃ C, ∀ s : Finset ℕ, ‖∑ n ∈ s, x n‖ ≤ C) → Summable x)
    (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, x' (f s) ∂μ := by
  -- Absolutely summable series have bounded subsums, so `X` is complete.
  have : CompleteSpace X := NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
    fun u hu ↦ ⟨_, (hX u ⟨∑' n, ‖u n‖, fun s ↦ (norm_sum_le s u).trans
      (hu.sum_le_tsum s fun n _ ↦ norm_nonneg (u n))⟩).hasSum.tendsto_sum_nat⟩
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  -- The scalar tests make `f` almost everywhere finitely strongly measurable, so it is
  -- integrable on each of countably many disjoint pieces, and vanishes a.e. off their union.
  have hfin : AEFinStronglyMeasurable f μ := aefinStronglyMeasurable_iff_scalar_tests.2
    ⟨(aestronglyMeasurable_iff_scalar_tests.1 hfm).1, fun x' ↦ (hf x').aefinStronglyMeasurable⟩
  obtain ⟨D, hDm, hDd, hfD, hDi⟩ := hfin.exists_pairwise_disjoint_integrableOn
  -- The Bochner integrals over unions of pieces are bounded by the norm of `x' ↦ [x' ∘ f]`.
  set T := scalarEvalLp f (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X))
    (p := 1) fun x' ↦ memLp_one_iff_integrable.2 (hf x')
  have hbound : ∀ s : Finset ℕ, ‖∑ n ∈ s, ∫ a in D n, f a ∂μ‖ ≤ ‖T‖ := by
    intro s
    rw [← integral_biUnion_finset s (fun n _ ↦ hDm n) (hDd.set_pairwise _) fun n _ ↦ hDi n]
    have hint : IntegrableOn f (⋃ n ∈ s, D n) μ := integrableOn_finset_iUnion.2 fun n _ ↦ hDi n
    refine norm_le_dual_bound 𝕜 _ (norm_nonneg T) fun x' ↦ ?_
    rw [← x'.integral_comp_comm hint]
    calc ‖∫ a in ⋃ n ∈ s, D n, x' (f a) ∂μ‖ ≤ ∫ a in ⋃ n ∈ s, D n, ‖x' (f a)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ a, ‖x' (f a)‖ ∂μ :=
          setIntegral_le_integral (hf x').norm (.of_forall fun _ ↦ norm_nonneg _)
      _ = ‖T x'‖ := by
          have hT : T x' =ᵐ[μ] fun a ↦ x' (f a) := coeFn_scalarEvalLp x'
          rw [L1.norm_eq_integral_norm]
          exact integral_congr_ae (hT.fun_comp norm).symm
      _ ≤ ‖T‖ * ‖x'‖ := T.le_opNorm x'
  -- So the integrals over the pieces form a summable series, whose sum is the Pettis integral.
  obtain ⟨x, hx⟩ := hX _ ⟨‖T‖, hbound⟩
  refine ⟨x, fun x' ↦ ?_⟩
  have hsum : HasSum (fun n ↦ ∫ a in D n, x' (f a) ∂μ) (x' x) := by
    simpa only [x'.integral_comp_comm (hDi _)] using hx.mapL x'
  rw [hsum.unique (hasSum_integral_iUnion hDm hDd (hf x').integrableOn)]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [(ae_restrict_iff' (MeasurableSet.iUnion hDm).compl).1 hfD] with a ha haD
  rw [ha haD, Pi.zero_apply, map_zero]

/-- **A criterion of Pettis for spaces without `c₀`, over every set.** Suppose every series in `X`
whose finite subsums are uniformly bounded is summable. Then for an almost everywhere strongly
measurable `f` with every `s ↦ x' (f s)` integrable and every set `A`, some `x ∈ X` satisfies
`x' x = ∫_A x' ∘ f` for every continuous linear functional `x'`. -/
theorem exists_forall_strongDual_apply_eq_setIntegral_of_forall_summable_of_bounded_subsums
    (hX : ∀ x : ℕ → X, (∃ C, ∀ s : Finset ℕ, ‖∑ n ∈ s, x n‖ ≤ C) → Summable x)
    (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ) (A : Set S) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ :=
  exists_forall_strongDual_apply_eq_integral_of_forall_summable_of_bounded_subsums hX hfm.restrict
    fun x' ↦ (hf x').restrict

/-- **Pettis integrability in Banach spaces without `c₀`.** If a real or complex Banach space `X`
contains no copy of `c₀`, that is admits no bounded-below continuous linear map from `C₀(ℕ, 𝕜)`,
then for an almost everywhere strongly measurable `f` with every `s ↦ x' (f s)` integrable, some
`x ∈ X` satisfies `x' x = ∫ x' ∘ f` for every continuous linear functional `x'`. -/
theorem exists_forall_strongDual_apply_eq_integral_of_forall_not_antilipschitzWith
    [CompleteSpace X] (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T)
    (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, x' (f s) ∂μ :=
  exists_forall_strongDual_apply_eq_integral_of_forall_summable_of_bounded_subsums
    (fun _ ↦ summable_of_forall_not_antilipschitzWith hX) hfm hf

/-- **Pettis integrability in Banach spaces without `c₀`, over every set.** If a real or complex
Banach space `X` contains no copy of `c₀`, that is admits no bounded-below continuous linear map
from `C₀(ℕ, 𝕜)`, then for an almost everywhere strongly measurable `f` with every `s ↦ x' (f s)`
integrable and every set `A`, some `x ∈ X` satisfies `x' x = ∫_A x' ∘ f` for every continuous
linear functional `x'`. -/
theorem exists_forall_strongDual_apply_eq_setIntegral_of_forall_not_antilipschitzWith
    [CompleteSpace X] (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T)
    (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ) (A : Set S) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ :=
  exists_forall_strongDual_apply_eq_setIntegral_of_forall_summable_of_bounded_subsums
    (fun _ ↦ summable_of_forall_not_antilipschitzWith hX) hfm hf A

end Series

end TauCeti
