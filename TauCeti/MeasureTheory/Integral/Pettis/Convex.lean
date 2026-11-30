/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Convexity of weak integrals

Let `f : α → X` be a function into a real or complex normed space whose scalar evaluations
`a ↦ ℓ (f a)`, for continuous linear functionals `ℓ`, are integrable. A vector `x ∈ X` is a *weak
integral* of `f` when `ℓ x = ∫ a, ℓ (f a) ∂μ` for every `ℓ`; for instance the Pettis integral of a
Pettis integrable function. This file extends the convexity properties of the Bochner integral in
`Mathlib/Analysis/Convex/Integral.lean` and `TauCeti.Analysis.Convex.Integral` to weak integrals.
The membership and Jensen statements need neither measurability of `f` nor completeness of `X`.

* If `μ` is a probability measure and `f` takes values almost everywhere in a closed convex set
  `C`, every weak integral of `f` lies in `C`
  (`Convex.mem_of_forall_strongDual_apply_eq_integral`), and similarly for weak averages over a
  finite nonzero measure or over a set of finite positive measure. In particular a weak integral
  lies in the closed convex hull of the values of `f` on any set of full measure
  (`TauCeti.mem_closedConvexHull_image_of_forall_strongDual_apply_eq_integral`).
* **Jensen's inequality:** if `g` is convex and lower semicontinuous on `C` and `g ∘ f` is
  integrable, then `g x ≤ ∫ a, g (f a) ∂μ` for a weak integral `x`
  (`ConvexOn.map_le_integral_of_forall_strongDual_apply_eq_integral`).
* **Convex detection:** on a semifinite measure space, an a.e. strongly measurable, weakly
  integrable `f` takes values almost everywhere in a closed convex set `C` as soon as, on every
  measurable set of finite positive measure, `f` has a weak average in `C`
  (`TauCeti.ae_mem_of_weak_set_averages`).

Convexity is over `ℝ`. Over `ℂ` the separation theorems test with real parts of complex
functionals; a weak integral for the complex dual is also one for the real dual
(`TauCeti.strongDual_real_apply_eq_integral`). Jensen's inequality reduces to the membership
statement in the real space `X × ℝ`: the pair `(x, ∫ a, g (f a) ∂μ)` is a weak integral of
`a ↦ (f a, g (f a))` (`TauCeti.strongDual_apply_prodMk_eq_integral`), and the values of this
function lie in the closed convex epigraph of `g` over `C`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Propositions 1.2.42–1.2.45, and Propositions 1.2.11–1.2.13 for the Bochner
  integral.
-/

public section

open MeasureTheory Set RCLike TopologicalSpace
open scoped ENNReal

variable {𝕜 α X : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
  {μ : Measure α} {f : α → X} {C : Set X} {x : X}

/-! ### Weak integrals for the real dual -/

namespace TauCeti

/-- If every scalar evaluation of `f` by a `𝕜`-linear functional is integrable, so is every
evaluation by an `ℝ`-linear functional: the latter is the real part of a `𝕜`-linear one. -/
theorem integrable_strongDual_real_apply
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ) (ℓ : StrongDual ℝ X) :
    Integrable (fun a ↦ ℓ (f a)) μ := by
  simpa using (hf (StrongDual.extendRCLike (𝕜 := 𝕜) ℓ)).re

/-- A weak integral of `f` for the `𝕜`-dual is also a weak integral for the real dual. -/
theorem strongDual_real_apply_eq_integral
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ a, ℓ (f a) ∂μ) (ℓ : StrongDual ℝ X) :
    ℓ x = ∫ a, ℓ (f a) ∂μ := by
  have h := congrArg re (hx (StrongDual.extendRCLike (𝕜 := 𝕜) ℓ))
  rw [← integral_re (hf _)] at h
  simpa using h

end TauCeti

/-! ### Membership in closed convex sets -/

/-- A weak integral, against a probability measure, of a function with values almost everywhere
in a closed convex set `C` lies in `C`. Neither measurability of `f` nor completeness of `X` is
needed. -/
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

namespace TauCeti

/-- A weak integral of `f` against a probability measure lies in the closed convex hull of the
values of `f` on any set of full measure. -/
theorem mem_closedConvexHull_image_of_forall_strongDual_apply_eq_integral
    [IsProbabilityMeasure μ] {t : Set α} (ht : ∀ᵐ a ∂μ, a ∈ t)
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ a, ℓ (f a) ∂μ) : x ∈ closedConvexHull ℝ (f '' t) :=
  convex_closedConvexHull.mem_of_forall_strongDual_apply_eq_integral isClosed_closedConvexHull
    (ht.mono fun _ ha ↦ subset_closedConvexHull (mem_image_of_mem f ha)) hf hx

/-- A weak average of `f` over a finite nonzero measure lies in the closed convex hull of the
values of `f` on any set of full measure. -/
theorem mem_closedConvexHull_image_of_forall_strongDual_apply_eq_average [IsFiniteMeasure μ]
    [NeZero μ] {t : Set α} (ht : ∀ᵐ a ∂μ, a ∈ t)
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ⨍ a, ℓ (f a) ∂μ) : x ∈ closedConvexHull ℝ (f '' t) :=
  convex_closedConvexHull.mem_of_forall_strongDual_apply_eq_average isClosed_closedConvexHull
    (ht.mono fun _ ha ↦ subset_closedConvexHull (mem_image_of_mem f ha)) hf hx

/-! ### Jensen's inequality -/

/-- A continuous real-linear functional on `X × ℝ` is a functional on `X` plus a multiple of the
second coordinate. -/
private theorem strongDual_prod_apply (L : StrongDual ℝ (X × ℝ)) (y : X) (r : ℝ) :
    L (y, r) = L.comp (ContinuousLinearMap.inl ℝ X ℝ) y + r * L (0, 1) := by
  rw [← L.comp_inl_add_comp_inr]
  congr 1
  simpa using (L.comp (ContinuousLinearMap.inr ℝ X ℝ)).map_smul r 1

/-- If `f` has integrable scalar evaluations and `φ` is integrable, then `a ↦ (f a, φ a)` has
integrable evaluations by the real functionals on `X × ℝ`. -/
theorem integrable_strongDual_apply_prodMk {φ : α → ℝ}
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ) (hφ : Integrable φ μ)
    (L : StrongDual ℝ (X × ℝ)) : Integrable (fun a ↦ L (f a, φ a)) μ := by
  rw [funext fun a ↦ strongDual_prod_apply L (f a) (φ a)]
  exact (integrable_strongDual_real_apply hf _).add (hφ.mul_const _)

/-- If `x` is a weak integral of `f` and `φ` is integrable, then `(x, ∫ a, φ a ∂μ)` is a weak
integral of `a ↦ (f a, φ a)` for the real dual of `X × ℝ`. -/
theorem strongDual_apply_prodMk_eq_integral {φ : α → ℝ}
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ a, ℓ (f a) ∂μ) (hφ : Integrable φ μ)
    (L : StrongDual ℝ (X × ℝ)) : L (x, ∫ a, φ a ∂μ) = ∫ a, L (f a, φ a) ∂μ := by
  rw [funext fun a ↦ strongDual_prod_apply L (f a) (φ a), strongDual_prod_apply,
    integral_add (integrable_strongDual_real_apply hf _) (hφ.mul_const _), integral_mul_const,
    strongDual_real_apply_eq_integral hf hx]

end TauCeti

open TauCeti in
/-- **Jensen's inequality for weak integrals.** Let `g` be convex and lower semicontinuous on a
closed convex set `C`, `μ` a probability measure, and `f` a function with values almost
everywhere in `C` such that `g ∘ f` is integrable. Then `g x ≤ ∫ a, g (f a) ∂μ` for every weak
integral `x` of `f`. -/
theorem ConvexOn.map_le_integral_of_forall_strongDual_apply_eq_integral [IsProbabilityMeasure μ]
    {g : X → ℝ} (hg : ConvexOn ℝ C g) (hgc : LowerSemicontinuousOn g C) (hCc : IsClosed C)
    (hfC : ∀ᵐ a ∂μ, f a ∈ C) (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hgi : Integrable (g ∘ f) μ) (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ a, ℓ (f a) ∂μ) :
    g x ≤ ∫ a, g (f a) ∂μ :=
  (hg.convex_epigraph.mem_of_forall_strongDual_apply_eq_integral (𝕜 := ℝ)
    ((lowerSemicontinuousOn_iff_isClosed_epigraph hCc).1 hgc)
    (hfC.mono fun _ ha ↦ ⟨ha, le_rfl⟩) (integrable_strongDual_apply_prodMk hf hgi)
    (strongDual_apply_prodMk_eq_integral hf hx hgi)).2

/-- **Jensen's inequality for weak averages** over a finite nonzero measure: if `g` is convex and
lower semicontinuous on a closed convex set `C`, `f` takes values almost everywhere in `C` and
`g ∘ f` is integrable, then `g x ≤ ⨍ a, g (f a) ∂μ` for every weak average `x` of `f`. -/
theorem ConvexOn.map_le_average_of_forall_strongDual_apply_eq_average [IsFiniteMeasure μ]
    [NeZero μ] {g : X → ℝ} (hg : ConvexOn ℝ C g) (hgc : LowerSemicontinuousOn g C)
    (hCc : IsClosed C) (hfC : ∀ᵐ a ∂μ, f a ∈ C)
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ) (hgi : Integrable (g ∘ f) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ⨍ a, ℓ (f a) ∂μ) : g x ≤ ⨍ a, g (f a) ∂μ :=
  hg.map_le_integral_of_forall_strongDual_apply_eq_integral hgc hCc
    (Measure.ae_mono' Measure.smul_absolutelyContinuous hfC) (fun ℓ ↦ (hf ℓ).to_average)
    hgi.to_average fun ℓ ↦ (hx ℓ).trans (average_eq' _ _)

/-- **Jensen's inequality for weak set averages**: if `g` is convex and lower semicontinuous on a
closed convex set `C`, `f` sends almost every point of a set `t` of finite positive measure to `C`
and `g ∘ f` is integrable on `t`, then `g x ≤ ⨍ a in t, g (f a) ∂μ` for every weak average `x`
of `f` over `t`. -/
theorem ConvexOn.map_le_setAverage_of_forall_strongDual_apply_eq_setAverage {t : Set α}
    {g : X → ℝ} (hg : ConvexOn ℝ C g) (hgc : LowerSemicontinuousOn g C) (hCc : IsClosed C)
    (h0 : μ t ≠ 0) (ht : μ t ≠ ∞) (hfC : ∀ᵐ a ∂μ.restrict t, f a ∈ C)
    (hf : ∀ ℓ : StrongDual 𝕜 X, IntegrableOn (fun a ↦ ℓ (f a)) t μ)
    (hgi : IntegrableOn (g ∘ f) t μ) (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ⨍ a in t, ℓ (f a) ∂μ) :
    g x ≤ ⨍ a in t, g (f a) ∂μ :=
  have := Fact.mk ht.lt_top
  have := NeZero.mk h0
  hg.map_le_average_of_forall_strongDual_apply_eq_average hgc hCc hfC hf hgi hx

/-! ### Detecting convex constraints by weak set averages -/

namespace TauCeti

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
    have hyl : re (l n ⟨y, hyS⟩) ≤ c n := by
      have hmem : (⟨y, hyS⟩ : S) ∈ ⋂ n, {z | re (l n z) ≤ c n} := by rw [hrep]; exact hyC
      exact mem_iInter.1 hmem n
    have hpos : 0 < μ.real s := ENNReal.toReal_pos h0 hfin.ne
    rw [← (hL n).1, hy, setAverage_eq, smul_re, ← integral_re (hf (L n)).integrableOn,
      inv_mul_le_iff₀ hpos] at hyl
    simpa [setIntegral_const, mul_comm] using hyl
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

end TauCeti
