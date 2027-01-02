/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests

/-!
# Weak integrals in closed convex sets

Let `f : α → X` be a function into a real or complex locally convex space whose scalar evaluations
`a ↦ ℓ (f a)`, for continuous linear functionals `ℓ`, are integrable. A vector `x ∈ X` is a *weak
integral* of `f` when `ℓ x = ∫ a, ℓ (f a) ∂μ` for every `ℓ`. This file proves the two convexity
statements about weak integrals that need only scalar tests, so that the Bochner integral
(`TauCeti.MeasureTheory.Integral.Bochner.ConvexDetection`), the Pettis integral
(`TauCeti.MeasureTheory.Integral.Pettis.Convex`) and the weak integral of curves
(`TauCeti.Analysis.LocallyConvex.WeakIntegral.Convex`) can build on them.

* If `μ` is a probability measure and `f` takes values almost everywhere in a closed convex set
  `C`, every weak integral of `f` lies in `C`
  (`Convex.mem_of_forall_strongDual_apply_eq_integral`), and similarly for weak averages over a
  finite nonzero measure or over a set of finite positive measure. Neither measurability of `f`
  nor completeness of `X` is needed.
* **Convex detection:** if `X` is a normed space, then on a semifinite measure space an a.e.
  strongly measurable, weakly integrable `f` takes values almost everywhere in a closed convex set
  `C` as soon as, on every measurable set of finite positive measure, `f` has a weak average in `C`
  (`TauCeti.ae_mem_of_weak_set_averages`). On an arbitrary measure space the same holds when
  `0 ∈ C` (`TauCeti.ae_mem_of_weak_set_averages_of_zero_mem`): the scalar tests make `f` vanish
  almost everywhere off a set on which the measure is σ-finite, hence semifinite.

Convexity is over `ℝ`. Over `ℂ` the separation theorems test with real parts of complex
functionals.

The convex-detection proof adapts the Bochner proof of HvNVW Proposition 1.2.13 originally
written for `TauCeti.ae_mem_of_set_averages` in
`TauCeti.MeasureTheory.Integral.Bochner.ConvexDetection`, which is deduced from the weak version:
countably many half-spaces cut out `C` on the closed separable span of a strongly measurable
representative, and scalar set-integral inequalities give a single exceptional null set. The weak
average on each set lies in that span by the membership theorem.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Propositions 1.2.42–1.2.45, and Propositions 1.2.11–1.2.13 for the Bochner
  integral.
-/

public section

open MeasureTheory Set RCLike TopologicalSpace
open scoped ENNReal

/-! ### Membership in closed convex sets -/

section LocallyConvexSpace

variable {𝕜 α X : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} [AddCommGroup X] [Module 𝕜 X]
  [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X]
  {μ : Measure α} {f : α → X} {C : Set X} {x : X}

/-- A weak integral, against a probability measure, of a function with values almost everywhere
in a closed convex set `C` lies in `C`. Here `X` is any locally convex space, and neither
measurability of `f` nor completeness of `X` is needed. -/
theorem Convex.mem_of_forall_strongDual_apply_eq_integral [IsProbabilityMeasure μ]
    (hC : Convex ℝ C) (hCc : IsClosed C) (hfC : ∀ᵐ a ∂μ, f a ∈ C)
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ a, ℓ (f a) ∂μ) : x ∈ C := by
  by_contra hxC
  obtain ⟨ℓ, u, hℓx, hℓC⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := 𝕜) hC hCc hxC
  have hle : ∫ _ : α, u ∂μ ≤ ∫ a, re (ℓ (f a)) ∂μ :=
    integral_mono_ae (integrable_const u) (hf ℓ).re (hfC.mono fun a ha ↦ (hℓC _ ha).le)
  rw [integral_const, integral_re (hf ℓ), ← hx ℓ] at hle
  simp only [probReal_univ, one_smul] at hle
  linarith

/-- A weak average, over a finite nonzero measure, of a function with values almost everywhere in
a closed convex set `C` lies in `C`. -/
theorem Convex.mem_of_forall_strongDual_apply_eq_average [IsFiniteMeasure μ] [NeZero μ]
    (hC : Convex ℝ C) (hCc : IsClosed C) (hfC : ∀ᵐ a ∂μ, f a ∈ C)
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ⨍ a, ℓ (f a) ∂μ) : x ∈ C :=
  hC.mem_of_forall_strongDual_apply_eq_integral hCc
    (Measure.ae_mono' Measure.smul_absolutelyContinuous hfC) (fun ℓ ↦ (hf ℓ).to_average)
    fun ℓ ↦ (hx ℓ).trans (average_eq' _ _)

/-- A weak average, over a set `t` of finite positive measure, of a function with values almost
everywhere on `t` in a closed convex set `C` lies in `C`. -/
theorem Convex.mem_of_forall_strongDual_apply_eq_setAverage {t : Set α} (hC : Convex ℝ C)
    (hCc : IsClosed C) (h0 : μ t ≠ 0) (ht : μ t ≠ ∞) (hfC : ∀ᵐ a ∂μ.restrict t, f a ∈ C)
    (hf : ∀ ℓ : StrongDual 𝕜 X, IntegrableOn (fun a ↦ ℓ (f a)) t μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ⨍ a in t, ℓ (f a) ∂μ) : x ∈ C :=
  have := Fact.mk ht.lt_top
  have := NeZero.mk h0
  hC.mem_of_forall_strongDual_apply_eq_average hCc hfC hf hx

end LocallyConvexSpace

/-! ### Detecting convex constraints by weak set averages -/

namespace TauCeti

variable {𝕜 α X : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
  {μ : Measure α} {f : α → X} {C : Set X}

/-- Convex detection by weak set averages on a finite measure space. -/
private theorem ae_mem_of_weak_set_averages_finite [IsFiniteMeasure μ]
    (hfm : AEStronglyMeasurable f μ) (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hC : Convex ℝ C) (hCc : IsClosed C)
    (hav : ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ y ∈ C,
      ∀ ℓ : StrongDual 𝕜 X, ℓ y = ⨍ a in s, ℓ (f a) ∂μ) :
    ∀ᵐ a ∂μ, f a ∈ C := by
  -- Work on the closed separable span `S` of the range of a strongly measurable representative.
  let g := hfm.mk f
  have hgm := hfm.stronglyMeasurable_mk
  have hfg := hfm.ae_eq_mk
  let S := (Submodule.span 𝕜 (range g)).topologicalClosure
  have hSc : IsClosed (S : Set X) := Submodule.isClosed_topologicalClosure _
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : SeparableSpace S := (hgm.isSeparable_range.span (R := 𝕜)).closure.separableSpace
  have hgS (a : α) : g a ∈ S :=
    (Submodule.span 𝕜 (range g)).le_topologicalClosure (Submodule.subset_span (mem_range_self a))
  -- Countably many half-spaces of `S` cut out `C ∩ S`; extend their functionals to `X`.
  obtain ⟨l, c, hrep⟩ := RCLike.iInter_countable_halfSpaces_eq (𝕜 := 𝕜)
    (hC.linear_preimage (S.subtype.restrictScalars ℝ)) (hCc.preimage continuous_subtypeVal)
  choose L hL using fun n ↦ exists_extension_norm_eq S (l n)
  have htest (n : ℕ) : ∀ᵐ a ∂μ, re (L n (f a)) ≤ c n := by
    refine ae_le_of_forall_setIntegral_le (hf (L n)).re (integrable_const _)
      fun s hs hfin ↦ ?_
    by_cases h0 : μ s = 0
    · simp [Measure.restrict_eq_zero.mpr h0]
    obtain ⟨y, hyC, hy⟩ := hav s hs h0
    -- The weak average `y` lies in `S`, since `f` does almost everywhere.
    have hyS : y ∈ S := (S.restrictScalars ℝ).convex.mem_of_forall_strongDual_apply_eq_setAverage
      hSc h0 hfin.ne (ae_restrict_of_ae (hfg.mono fun a ha ↦ ha ▸ hgS a))
      (fun ℓ ↦ (hf ℓ).integrableOn) hy
    have hyl : re (L n y) ≤ c n := by
      have hmem : (⟨y, hyS⟩ : S) ∈ ⋂ n, {z | re (l n z) ≤ c n} := by rw [hrep]; exact hyC
      exact (congrArg re ((hL n).1 ⟨y, hyS⟩)).trans_le (mem_iInter.1 hmem n)
    -- The set integral of `re ∘ L n ∘ f` is `μ.real s` times the value at the weak average `y`.
    calc ∫ a in s, re (L n (f a)) ∂μ = μ.real s * re (L n y) := by
          rw [integral_re (hf (L n)).integrableOn, ← measure_smul_setAverage _ hfin.ne, smul_re,
            hy]
      _ ≤ μ.real s * c n := by gcongr
      _ = ∫ _ in s, c n ∂μ := by rw [setIntegral_const, smul_eq_mul]
  filter_upwards [ae_all_iff.2 htest, hfg] with a ha hfa
  rw [hfa] at ha ⊢
  have hmem : (⟨g a, hgS a⟩ : S) ∈ ⋂ n, {z | re (l n z) ≤ c n} :=
    mem_iInter.2 fun n ↦ by simpa [← (hL n).1] using ha n
  rw [hrep] at hmem
  exact hmem

/-- **Convex detection by weak set averages.** On a semifinite measure space, let `f` be a.e.
strongly measurable with integrable scalar evaluations. If on every measurable set of finite
positive measure `f` has a weak average lying in a closed convex set `C`, then `f` takes values
almost everywhere in `C`. Semifiniteness is stated explicitly as the existence of a measurable
subset of finite positive measure in every measurable nonnull set. -/
theorem ae_mem_of_weak_set_averages
    (hμ : ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    (hfm : AEStronglyMeasurable f μ) (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hC : Convex ℝ C) (hCc : IsClosed C)
    (hav : ∀ s, MeasurableSet s → μ s ≠ 0 → μ s < ∞ → ∃ y ∈ C,
      ∀ ℓ : StrongDual 𝕜 X, ℓ y = ⨍ a in s, ℓ (f a) ∂μ) :
    ∀ᵐ a ∂μ, f a ∈ C := by
  borelize X
  let g := hfm.mk f
  have hgm := hfm.stronglyMeasurable_mk
  have hfg := hfm.ae_eq_mk
  suffices hg : ∀ᵐ a ∂μ, g a ∈ C by
    filter_upwards [hg, hfg] with a ha hfa using by rwa [hfa]
  rw [ae_iff]
  by_contra hbad
  have hB : MeasurableSet {a | g a ∉ C} := hCc.measurableSet.compl.preimage hgm.measurable
  obtain ⟨t, htB, ht, ht0, htfin⟩ := hμ _ hB hbad
  have : IsFiniteMeasure (μ.restrict t) := ⟨by simpa using htfin⟩
  -- On `t`, the finite-measure case applies to the restricted measure.
  have hgood : ∀ᵐ a ∂μ.restrict t, f a ∈ C := by
    refine ae_mem_of_weak_set_averages_finite hfm.restrict (fun ℓ ↦ (hf ℓ).restrict) hC hCc
      fun s hs h0 ↦ ?_
    rw [Measure.restrict_apply hs] at h0
    have hfin : μ (s ∩ t) < ∞ := (measure_mono inter_subset_right).trans_lt htfin
    simpa only [Measure.restrict_restrict hs] using hav _ (hs.inter ht) h0 hfin
  have hfalse : ∀ᵐ _ ∂μ.restrict t, False := by
    filter_upwards [hgood, ae_restrict_of_ae hfg, ae_restrict_mem ht] with a ha hfa hat
    exact htB hat (by rwa [hfa] at ha)
  exact ht0 (by simpa using hfalse)

/-- **Convex detection by weak set averages on an arbitrary measure space.** Let `f` be a.e.
strongly measurable with integrable scalar evaluations, and let `C` be a closed convex set
containing `0`. If on every measurable set of finite positive measure `f` has a weak average lying
in `C`, then `f` takes values almost everywhere in `C`. The condition `0 ∈ C` cannot be dropped:
for the measure giving a single point infinite mass there are no sets of finite positive measure,
so `f = 0` satisfies the hypotheses for every closed convex set `C`. -/
theorem ae_mem_of_weak_set_averages_of_zero_mem
    (hfm : AEStronglyMeasurable f μ) (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hC : Convex ℝ C) (hCc : IsClosed C) (hzero : (0 : X) ∈ C)
    (hav : ∀ s, MeasurableSet s → μ s ≠ 0 → μ s < ∞ → ∃ y ∈ C,
      ∀ ℓ : StrongDual 𝕜 X, ℓ y = ⨍ a in s, ℓ (f a) ∂μ) :
    ∀ᵐ a ∂μ, f a ∈ C := by
  -- The scalar tests make `f` vanish almost everywhere off a set `t` on which `μ` is σ-finite.
  have hσ : AEFinStronglyMeasurable f μ := aefinStronglyMeasurable_iff_scalar_tests.2
    ⟨(aestronglyMeasurable_iff_scalar_tests.1 hfm).1, fun ℓ ↦ (hf ℓ).aefinStronglyMeasurable⟩
  have ht := hσ.measurableSet
  refine ae_of_ae_restrict_of_ae_restrict_compl hσ.sigmaFiniteSet ?_ ?_
  · -- On `t` the restricted measure is σ-finite, hence semifinite.
    refine ae_mem_of_weak_set_averages (fun s hs h0 ↦ ?_) hfm.restrict
      (fun ℓ ↦ (hf ℓ).restrict) hC hCc fun s hs h0 hfin ↦ ?_
    · obtain ⟨u, hu, hus, hu0, hufin⟩ :=
        Measure.exists_subset_measure_lt_top hs (pos_iff_ne_zero.2 h0)
      exact ⟨u, hus, hu, hu0.ne', hufin⟩
    · rw [Measure.restrict_apply hs] at h0 hfin
      simpa only [Measure.restrict_restrict hs] using hav _ (hs.inter ht) h0 hfin
  · filter_upwards [hσ.ae_eq_zero_compl] with a ha
    simpa only [ha, Pi.zero_apply] using hzero

end TauCeti
