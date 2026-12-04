/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
public import TauCeti.MeasureTheory.Integral.Pettis.Linfty
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Normed.Module.OrliczPettis
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Weak set integrals over σ-finite sets determine all weak set integrals

Let `f : S → X` be a function into a real or complex normed space whose scalar evaluations
`s ↦ ℓ (f s)`, for continuous linear functionals `ℓ`, are integrable. A *weak set integral* of `f`
over a measurable set `A` is a vector `x ∈ X` with `ℓ x = ∫ s in A, ℓ (f s) ∂μ` for every `ℓ`;
`f` is Pettis integrable when it has one over every measurable set.

On an arbitrary measure space it suffices to find weak set integrals over the measurable sets on
which `μ` is σ-finite (`TauCeti.exists_forall_strongDual_apply_eq_setIntegral_of_sigmaFinite`).
Neither measurability of `f` nor completeness of `X` is needed. Consequently, `f` is Pettis
integrable as soon as, for every scalar `g` in the support-restricted space
`TauCeti.linftySigma 𝕜 𝕜 μ`, the functional `ℓ ↦ ∫ s, g s * ℓ (f s) ∂μ` on the dual is evaluation
at a vector of `X` (`TauCeti.exists_forall_strongDual_apply_eq_setIntegral_of_linftySigma`): the
indicators of the measurable sets on which `μ` is σ-finite belong to that space. For a Banach space
`X` the converse holds as well, since a Pettis integrable `f` has such a vector for every `g` in
the native `L∞(μ)`: `f` is Pettis integrable exactly when it is weakly integrable and passes these
tests (`TauCeti.pettisIntegrable_iff_forall_linftySigma`). In the adjoint form of the Pettis
condition, the support-restricted and native tests agree for every normed space `X`: the
functionals `ℓ ↦ ∫ s, g s * ℓ (f s) ∂μ` with `g` in the support-restricted space lie in the
canonical image of `X` in its bidual exactly when those with `g` in the native `L∞(μ)` do
(`TauCeti.range_dunfordLinftyCLM_subset_iff_forall_linftySigma`). Indeed, under the
support-restricted tests, all scalar evaluations of `f` vanish almost everywhere off one set on
which `μ` is σ-finite. Testing with indicators of sets of finite measure alone is not enough: for
the counting measure on `ℕ` and `f n = eₙ` in `c₀`, every scalar evaluation is summable and every
finite set has a weak set integral, but `ℕ` itself does not.

The proof shows that the weak set integrals of `f` over subsets of a measurable set `A` all live on
one σ-finite piece of `A`
(`TauCeti.exists_sigmaFinite_forall_ae_restrict_strongDual_apply_eq_zero`). If `x_D` denotes the
weak set integral over a set `D`, then for each `ε > 0` there is a set `C` of finite measure such
that `‖x_B‖ < ε` for every set `B ⊆ A \ C` of finite measure. Otherwise there would be pairwise
disjoint sets `Dₙ ⊆ A` of finite measure with `‖x_{Dₙ}‖ ≥ ε`. Every union of some of the `Dₙ` is a
set on which `μ` is σ-finite, and countable additivity of the scalar integrals makes its weak set
integral the weak sum of the corresponding `x_{Dₙ}`. So `∑ x_{Dₙ}` is weakly subseries summable, and
by the Orlicz–Pettis theorem (`TauCeti.summable_of_forall_hasSum_strongDual_indicator`) its terms
tend to zero in norm, a contradiction. The union of these sets `C` over `ε = 1 / (k + 1)` is a
σ-finite set off which all the weak set integrals vanish.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Definition 1.2.35 and Proposition 1.2.36.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter II, §3.
-/

public section

open MeasureTheory Set Filter Function Topology NormedSpace
open scoped ENNReal

namespace TauCeti

variable {S 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace S]
  {μ : Measure S} {f : S → X}

/-- The weak set integrals of `f` over a pairwise disjoint sequence of measurable sets of finite
measure tend to zero in norm, when `f` has weak set integrals over every measurable set on which
`μ` is σ-finite: they form a weakly subseries summable series, so the Orlicz–Pettis theorem
applies. -/
private theorem tendsto_zero_of_pairwise_disjoint
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun s ↦ ℓ (f s)) μ)
    (hP : ∀ A, MeasurableSet A → SigmaFinite (μ.restrict A) →
      ∃ x : X, ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ s in A, ℓ (f s) ∂μ)
    {D : ℕ → Set S} (hDm : ∀ n, MeasurableSet (D n)) (hDμ : ∀ n, μ (D n) < ∞)
    (hD : Pairwise (Disjoint on D)) {x : ℕ → X}
    (hx : ∀ n (ℓ : StrongDual 𝕜 X), ℓ (x n) = ∫ s in D n, ℓ (f s) ∂μ) :
    Tendsto x atTop (𝓝 0) := by
  refine (summable_of_forall_hasSum_strongDual_indicator (𝕜 := 𝕜) fun N ↦ ?_).tendsto_atTop_zero
  -- the subseries indexed by `N` sums weakly to the weak set integral over `⋃ n ∈ N, D n`
  obtain ⟨y, hy⟩ := hP (⋃ n : N, D n) (.iUnion fun n ↦ hDm n)
    (μ.sigmaFinite_restrict_iUnion _ fun n ↦ hDμ n)
  refine ⟨y, fun ℓ ↦ ?_⟩
  rw [show (fun n ↦ ℓ (N.indicator x n)) = N.indicator (fun n ↦ ℓ (x n)) from
    (indicator_comp_of_zero (map_zero ℓ)).symm, ← hasSum_subtype_iff_indicator, hy]
  simp only [Function.comp_def, hx]
  exact hasSum_integral_iUnion (fun n ↦ hDm n)
    (fun m n hmn ↦ hD (Subtype.coe_injective.ne hmn)) (hf ℓ).integrableOn

/-- For every `ε > 0` there is a measurable set `C` of finite measure such that the weak set
integrals of `f` over the measurable sets of finite measure contained in `A \ C` have norm less
than `ε`. -/
private theorem exists_forall_norm_lt
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun s ↦ ℓ (f s)) μ)
    (hP : ∀ A, MeasurableSet A → SigmaFinite (μ.restrict A) →
      ∃ x : X, ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ s in A, ℓ (f s) ∂μ)
    (A : Set S) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, MeasurableSet C ∧ μ C < ∞ ∧ ∀ B, MeasurableSet B → μ B < ∞ → B ⊆ A \ C →
      ∀ x : X, (∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ s in B, ℓ (f s) ∂μ) → ‖x‖ < ε := by
  by_contra! h
  choose! B hBm hBμ hBA x hx hxε using h
  -- add the chosen sets one at a time, starting from `∅`
  set E : ℕ → Set S := fun n ↦ Nat.rec (motive := fun _ ↦ Set S) ∅ (fun _ C ↦ C ∪ B C) n
  have hE_succ (n : ℕ) : E (n + 1) = E n ∪ B (E n) := rfl
  have hE (n : ℕ) : MeasurableSet (E n) ∧ μ (E n) < ∞ := by
    induction n with
    | zero => exact ⟨MeasurableSet.empty, by simp [E]⟩
    | succ n ih =>
      rw [hE_succ]
      exact ⟨ih.1.union (hBm _ ih.1 ih.2), measure_union_lt_top ih.2 (hBμ _ ih.1 ih.2)⟩
  have hE_mono : Monotone E := monotone_nat_of_le_succ fun n ↦ by
    rw [hE_succ]
    exact subset_union_left
  -- the chosen sets `B (E n)` are pairwise disjoint, since `B (E n)` avoids `E n ⊇ B (E m)`
  have hD : Pairwise (Disjoint on fun n ↦ B (E n)) := (pairwise_disjoint_on _).2 fun m n hmn ↦
    disjoint_sdiff_right.mono
      ((subset_union_right.trans (hE_succ m).symm.subset).trans (hE_mono hmn))
      (hBA _ (hE n).1 (hE n).2)
  have h0 := tendsto_zero_of_pairwise_disjoint hf hP (fun n ↦ hBm _ (hE n).1 (hE n).2)
    (fun n ↦ hBμ _ (hE n).1 (hE n).2) hD fun n ↦ hx _ (hE n).1 (hE n).2
  obtain ⟨n, hn⟩ := (h0.eventually (Metric.ball_mem_nhds 0 hε)).exists
  exact (hxε _ (hE n).1 (hE n).2).not_gt (mem_ball_zero_iff.1 hn)

/-- **σ-finite carrier of the weak set integrals.** Let `f` have integrable scalar evaluations and
weak set integrals over every measurable set on which `μ` is σ-finite. Then every measurable set
`A` contains a measurable set `C` on which `μ` is σ-finite such that, for every continuous linear
functional `ℓ`, the scalar evaluation `ℓ ∘ f` vanishes almost everywhere on `A \ C`. -/
theorem exists_sigmaFinite_forall_ae_restrict_strongDual_apply_eq_zero
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun s ↦ ℓ (f s)) μ)
    (hP : ∀ A, MeasurableSet A → SigmaFinite (μ.restrict A) →
      ∃ x : X, ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ s in A, ℓ (f s) ∂μ)
    {A : Set S} (hA : MeasurableSet A) :
    ∃ C ⊆ A, MeasurableSet C ∧ SigmaFinite (μ.restrict C) ∧
      ∀ ℓ : StrongDual 𝕜 X, ∀ᵐ s ∂μ.restrict (A \ C), ℓ (f s) = 0 := by
  choose C hCm hCμ hC using fun k : ℕ ↦
    exists_forall_norm_lt hf hP A (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  have := μ.sigmaFinite_restrict_iUnion _ hCμ
  refine ⟨A ∩ ⋃ k, C k, inter_subset_left, hA.inter (.iUnion hCm), inferInstance, fun ℓ ↦ ?_⟩
  rw [sdiff_self_inter]
  -- every set integral of `ℓ ∘ f` over a set of finite measure in `A \ ⋃ k, C k` vanishes
  refine (hf ℓ).restrict.ae_eq_zero_of_forall_setIntegral_eq_zero fun t ht htμ ↦ ?_
  rw [Measure.restrict_apply ht] at htμ
  rw [Measure.restrict_restrict ht]
  have hBm : MeasurableSet (t ∩ (A \ ⋃ k, C k)) := ht.inter (hA.diff (.iUnion hCm))
  have : IsFiniteMeasure (μ.restrict (t ∩ (A \ ⋃ k, C k))) := isFiniteMeasure_restrict.2 htμ.ne
  obtain ⟨x, hx⟩ := hP _ hBm inferInstance
  -- the weak set integral over this set has norm less than `1 / (k + 1)` for every `k`
  have hx0 : x = 0 := by
    refine norm_le_zero_iff.1 <| ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k ↦
      (hC k _ hBm htμ (fun s hs ↦ ⟨hs.2.1, fun hsC ↦ hs.2.2 (mem_iUnion_of_mem k hsC)⟩) x hx).le
  rw [← hx ℓ, hx0, map_zero]

/-- **Pettis integrability from σ-finite sets.** If `f` has integrable scalar evaluations and weak
set integrals over every measurable set on which `μ` is σ-finite, then it has a weak set integral
over every measurable set: there is `x ∈ X` with `ℓ x = ∫ s in A, ℓ (f s) ∂μ` for every continuous
linear functional `ℓ`. Neither measurability of `f` nor completeness of `X` is assumed. -/
theorem exists_forall_strongDual_apply_eq_setIntegral_of_sigmaFinite
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun s ↦ ℓ (f s)) μ)
    (hP : ∀ A, MeasurableSet A → SigmaFinite (μ.restrict A) →
      ∃ x : X, ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ s in A, ℓ (f s) ∂μ)
    {A : Set S} (hA : MeasurableSet A) :
    ∃ x : X, ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ s in A, ℓ (f s) ∂μ := by
  obtain ⟨C, hCA, hCm, hCσ, hC⟩ :=
    exists_sigmaFinite_forall_ae_restrict_strongDual_apply_eq_zero hf hP hA
  -- the weak set integral over `C` is one over `A`, as `ℓ ∘ f` vanishes a.e. on `A \ C`
  obtain ⟨x, hx⟩ := hP C hCm hCσ
  refine ⟨x, fun ℓ ↦ ?_⟩
  rw [hx, ← integral_inter_add_sdiff (s := A) hCm (hf ℓ).integrableOn, inter_eq_right.2 hCA,
    integral_eq_zero_of_ae (hC ℓ), add_zero]

/-- **Pettis integrability from `L∞_σ` tests.** If `f` has integrable scalar evaluations and, for
every scalar `g` in the support-restricted space `TauCeti.linftySigma 𝕜 𝕜 μ`, the functional
`ℓ ↦ ∫ s, g s * ℓ (f s) ∂μ` is evaluation at a vector of `X`, then `f` has a weak set integral
over every measurable set. -/
theorem exists_forall_strongDual_apply_eq_setIntegral_of_linftySigma
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun s ↦ ℓ (f s)) μ)
    (hg : ∀ g ∈ linftySigma 𝕜 𝕜 μ,
      ∃ x : X, ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ s, g s * ℓ (f s) ∂μ)
    {A : Set S} (hA : MeasurableSet A) :
    ∃ x : X, ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ s in A, ℓ (f s) ∂μ := by
  refine exists_forall_strongDual_apply_eq_setIntegral_of_sigmaFinite hf (fun B hB hBσ ↦ ?_) hA
  -- test with the indicator of `B`, which lies in `L∞_σ` since `μ` is σ-finite on `B`
  have h1 : MemLp (B.indicator fun _ ↦ (1 : 𝕜)) ∞ μ :=
    (memLp_top_const (1 : 𝕜)).indicator hB.nullMeasurableSet
  obtain ⟨x, hx⟩ := hg (h1.toLp _) <| mem_linftySigma_iff_exists_sigmaFinite.2
    ⟨B, hB, hBσ, by filter_upwards [h1.coeFn_toLp] with s hs hsB; simp [hs, hsB]⟩
  refine ⟨x, fun ℓ ↦ ?_⟩
  rw [hx, ← integral_indicator hB]
  refine integral_congr_ae ?_
  filter_upwards [h1.coeFn_toLp] with s hs
  by_cases hsB : s ∈ B <;> simp [hs, hsB]

/-- **Pettis integrability through `L∞_σ` tests.** A function `f` into a Banach space is Pettis
integrable exactly when it is weakly integrable and, for every scalar `g` in the support-restricted
space `TauCeti.linftySigma 𝕜 𝕜 μ`, the functional `ℓ ↦ ∫ s, g s * ℓ (f s) ∂μ` on the dual is
evaluation at a vector of `X`. The measure is arbitrary. -/
theorem pettisIntegrable_iff_forall_linftySigma [CompleteSpace X] :
    PettisIntegrable 𝕜 f μ ↔ WeaklyIntegrable 𝕜 f μ ∧ ∀ g ∈ linftySigma 𝕜 𝕜 μ,
      ∃ x : X, ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ s, g s * ℓ (f s) ∂μ := by
  refine ⟨fun h ↦ ⟨h.weaklyIntegrable, fun g _ ↦ ?_⟩, fun ⟨hw, hg⟩ ↦
    .of_forall_integrable hw.integrable_apply fun A hA ↦
      exists_forall_strongDual_apply_eq_setIntegral_of_linftySigma hw.integrable_apply hg hA⟩
  -- a Pettis integrable function has a Pettis integral against every `g ∈ L∞(μ)`
  exact ⟨pettisLinftyCLM f h.weaklyIntegrable.integrable_apply
    (fun A hA ↦ h.exists_strongDual_apply_eq_setIntegral hA) g,
    strongDual_apply_pettisLinftyCLM g⟩

/-- **The support-restricted adjoint test.** Let `f` have integrable scalar evaluations. The
bidual functionals `ℓ ↦ ∫ s, g s * ℓ (f s) ∂μ` all lie in the canonical image of `X` for `g` in
the native `L∞(μ)` exactly when they do for `g` in the support-restricted space
`TauCeti.linftySigma 𝕜 𝕜 μ`. The measure is arbitrary and `X` need not be complete. -/
theorem range_dunfordLinftyCLM_subset_iff_forall_linftySigma
    {hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun s ↦ ℓ (f s)) μ} :
    range (dunfordLinftyCLM f hf) ⊆ range (inclusionInDoubleDual 𝕜 X) ↔
      ∀ g ∈ linftySigma 𝕜 𝕜 μ, dunfordLinftyCLM f hf g ∈ range (inclusionInDoubleDual 𝕜 X) := by
  refine ⟨fun h g _ ↦ h (mem_range_self g), fun h ↦ range_subset_iff.2 fun g ↦ ?_⟩
  have hg (g) (hg : g ∈ linftySigma 𝕜 𝕜 μ) :
      ∃ x : X, ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ s, g s * ℓ (f s) ∂μ := by
    obtain ⟨x, hx⟩ := h g hg
    exact ⟨x, fun ℓ ↦ by rw [← dual_def 𝕜 X x ℓ, hx, dunfordLinftyCLM_apply]⟩
  -- every scalar evaluation of `f` vanishes almost everywhere off one set `C` on which `μ` is
  -- σ-finite, so the functional of `g` is that of `𝟙_C g`, which lies in `L∞_σ`
  obtain ⟨C, -, hCm, hCσ, hC⟩ := exists_sigmaFinite_forall_ae_restrict_strongDual_apply_eq_zero hf
    (fun A hA _ ↦ exists_forall_strongDual_apply_eq_setIntegral_of_linftySigma hf hg hA)
    MeasurableSet.univ
  have hgC : MemLp (C.indicator g) ∞ μ := (Lp.memLp g).indicator hCm.nullMeasurableSet
  have heq : dunfordLinftyCLM f hf g = dunfordLinftyCLM f hf (hgC.toLp _) := by
    ext ℓ
    rw [dunfordLinftyCLM_apply, dunfordLinftyCLM_toLp]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' (MeasurableSet.univ.diff hCm)).1 (hC ℓ)] with s hs
    by_cases hsC : s ∈ C
    · simp [hsC]
    · simp [hsC, hs ⟨mem_univ s, hsC⟩]
  rw [heq]
  exact h _ <| mem_linftySigma_iff_exists_sigmaFinite.2 ⟨C, hCm, hCσ, by
    filter_upwards [hgC.coeFn_toLp] with s hs hsC
    simp [hs, hsC]⟩

end TauCeti
