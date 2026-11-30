/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.Probability.Martingale.Convergence

/-!
# The Radon–Nikodým property from countably generated sub-σ-algebras

Let `μ` be a finite measure on a measurable space `(S, 𝒜)`. This file shows that a real normed
space `X` has the Radon–Nikodým property with respect to `μ` as soon as it has it with respect to
the trimmed measure `μ.trim hm` on every countably generated sub-σ-algebra `m ≤ 𝒜`
(`TauCeti.hasRNPWith_of_forall_countablyGenerated_trim`). No separability of `X` and no countable
generation of `𝒜` is assumed. For a σ-finite measure, the Radon–Nikodým property is that of the
equivalent finite measure `μ.toFinite` (`TauCeti.hasRNPWith_congr_ac`), to which the theorem
applies.

On a countably generated measurable space every vector measure has separable range, so there the
Radon–Nikodým property only concerns separable subspaces of `X`. On a general measurable space a
vector measure of finite variation can have nonseparable range. This theorem is the limit argument
that glues the densities obtained on the countably generated sub-σ-algebras, so the Radon–Nikodým
property with respect to an arbitrary finite measure is determined by the countably generated
measure spaces `(S, m, μ.trim hm)`.

## The argument

Let `v` be an `X`-valued vector measure of finite variation with `|v| ≪ μ`. For a countably
generated `m ≤ 𝒜` the trimmed vector measure `v.trim hm` has variation at most `|v|.trim hm`, so the
hypothesis gives an `m`-measurable density `G m` of `v` on `m`: `∫_A G m dμ = v A` for every
`m`-measurable `A`. These densities are a martingale: if `m₁ ≤ m₂` then
`G m₁ = μ[G m₂ | m₁]` almost everywhere, since both sides are `m₁`-measurable with the same
integrals over `m₁`-measurable sets.

The densities stabilize in `L¹(μ; X)`. If they did not, there would be `ε > 0` and an increasing
sequence `m₀ ≤ m₁ ≤ ⋯` of countably generated sub-σ-algebras with `‖G mₙ₊₁ - G mₙ‖₁ > ε`. The
σ-algebra `m∞ = ⨆ₙ mₙ` is countably generated too, and `G mₙ = μ[G m∞ | mₙ]` converges to `G m∞`
in `L¹` by Lévy's upward theorem for Banach-valued functions
(`MeasureTheory.tendsto_eLpNorm_one_condExp_of_tendsto`), a contradiction. Taking the supremum
`M` of countably many σ-algebras beyond which the densities move by less than `1 / k`, the density
`G m` agrees with `G M` almost everywhere for every countably generated `m ≥ M`. For a measurable
set `A`, the σ-algebra `M ⊔ σ(A)` is countably generated and contains `A`, so
`v A = ∫_A G (M ⊔ σ(A)) dμ = ∫_A G M dμ`: the function `G M` is a density of `v`.

## Main results

* `TauCeti.hasRNPWith_of_forall_countablyGenerated_trim`: for a finite measure `μ`, the
  Radon–Nikodým property with respect to the trims of `μ` to all countably generated
  sub-σ-algebras gives the Radon–Nikodým property with respect to `μ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §1.3: Lemma 1.3.17, Theorem 1.3.18 and the proof of Theorem 1.3.26.
-/

public section

open MeasureTheory Filter Set MeasurableSpace
open scoped ENNReal Topology

namespace TauCeti

variable {S X : Type*} {m0 : MeasurableSpace S} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure S} {v : VectorMeasure S X}

/-- A density of the vector measure `v` on the sub-σ-algebra `m`: an `m`-strongly measurable
`μ`-integrable function whose integrals over `m`-measurable sets are the values of `v`. -/
private def IsTrimDensity (μ : Measure S) (v : VectorMeasure S X) (m : MeasurableSpace S)
    (g : S → X) : Prop :=
  StronglyMeasurable[m] g ∧ Integrable g μ ∧ ∀ A, MeasurableSet[m] A → ∫ x in A, g x ∂μ = v A

/-- The Radon–Nikodým property with respect to `μ.trim hm` gives a density of a vector measure on
the sub-σ-algebra `m`. The trimmed vector measure has variation at most the trimmed variation. -/
private theorem exists_isTrimDensity {m : MeasurableSpace S} (hm : m ≤ m0)
    (h : @HasRNPWith S m X _ _ (μ.trim hm)) [IsFiniteMeasure v.variation]
    (hac : v.variation ≪ μ) : ∃ g, IsTrimDensity μ v m g := by
  have hle : (v.trim hm).variation ≤ v.variation.trim hm :=
    VectorMeasure.variation_le_of_forall_eNorm_le fun A hA => by
      rw [VectorMeasure.trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA]
      exact VectorMeasure.eNorm_measure_le_variation v A
  have hfin : IsFiniteMeasure (v.trim hm).variation := isFiniteMeasure_of_le _ hle
  have hac' : (v.trim hm).variation ≪ μ.trim hm := Measure.AbsolutelyContinuous.mk
    fun A hA hμA => le_antisymm ((Measure.le_iff'.1 hle A).trans_eq <| by
      rw [trim_measurableSet_eq hm hA]
      exact hac (by rwa [trim_measurableSet_eq hm hA] at hμA)) bot_le
  obtain ⟨f, hf, hvf⟩ := @HasRNPWith.exists_density S m X _ _ _ h (v.trim hm) hfin hac'
  have hmk := hf.aestronglyMeasurable.ae_eq_mk
  refine ⟨hf.aestronglyMeasurable.mk f, hf.aestronglyMeasurable.stronglyMeasurable_mk,
    integrable_of_integrable_trim hm (hf.congr hmk), fun A hA => ?_⟩
  rw [setIntegral_trim hm hf.aestronglyMeasurable.stronglyMeasurable_mk hA,
    integral_congr_ae (ae_restrict_of_ae hmk.symm), ← VectorMeasure.trim_measurableSet_eq hm hA,
    hvf, withDensityᵥ_apply hf hA]

section Complete

variable [CompleteSpace X] [IsFiniteMeasure μ]

/-- Densities on nested sub-σ-algebras form a martingale: the density on the smaller σ-algebra is
the conditional expectation of the density on the larger one. -/
private theorem IsTrimDensity.ae_eq_condExp {m₁ m₂ : MeasurableSpace S} (h₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m0) {g₁ g₂ : S → X} (hg₁ : IsTrimDensity μ v m₁ g₁)
    (hg₂ : IsTrimDensity μ v m₂ g₂) : g₁ =ᵐ[μ] μ[g₂ | m₁] :=
  ae_eq_condExp_of_forall_setIntegral_eq (h₁₂.trans hm₂) hg₂.2.1
    (fun _ _ _ => hg₁.2.1.integrableOn)
    (fun s hs _ => by rw [hg₁.2.2 s hs, hg₂.2.2 s (h₁₂ s hs)]) hg₁.1.aestronglyMeasurable

/-- Along an increasing sequence of sub-σ-algebras, the densities converge in `L¹` to the density
on their supremum, by Lévy's upward theorem. -/
private theorem tendsto_eLpNorm_sub_of_isTrimDensity {T : ℕ → MeasurableSpace S}
    (hT : Monotone T) (hT0 : ∀ n, T n ≤ m0) {G : ℕ → S → X} {G' : S → X}
    (hG : ∀ n, IsTrimDensity μ v (T n) (G n)) (hG' : IsTrimDensity μ v (⨆ n, T n) G') :
    Tendsto (fun n => eLpNorm (G n - G') 1 μ) atTop (𝓝 0) := by
  have hsup : (⨆ n, T n) ≤ m0 := iSup_le hT0
  let ℱ : Filtration ℕ m0 := ⟨T, hT, hT0⟩
  have hlim := tendsto_eLpNorm_one_condExp_of_tendsto (μ := μ) (𝔽 := T) (m := ⨆ n, T n)
    (fun g => tendsto_eLpNorm_condExp (ℱ := ℱ) g) G'
  rw [condExp_of_stronglyMeasurable hsup hG'.1 hG'.2.1] at hlim
  refine hlim.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [(hG n).ae_eq_condExp (le_iSup T n) hsup hG'] with x hx
  simp [hx]

/-- **Stabilization of the densities.** For every `ε > 0` there is a countably generated
sub-σ-algebra `m₁` such that on every countably generated `m ≥ m₁` the density is within `ε` of
the density on `m₁` in `L¹`. Otherwise an increasing sequence of countably generated
sub-σ-algebras would have densities moving by more than `ε` at each step, although they converge
to the density on the supremum. -/
private theorem exists_forall_eLpNorm_sub_le {D : MeasurableSpace S → S → X}
    (hD : ∀ m, m ≤ m0 → @CountablyGenerated S m → IsTrimDensity μ v m (D m))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ m₁, m₁ ≤ m0 ∧ @CountablyGenerated S m₁ ∧ ∀ m, m₁ ≤ m → m ≤ m0 →
      @CountablyGenerated S m → eLpNorm (D m - D m₁) 1 μ ≤ ε := by
  by_contra! hcon
  have hnext : ∀ m₁ : MeasurableSpace S, ∃ m, m₁ ≤ m0 ∧ @CountablyGenerated S m₁ →
      m₁ ≤ m ∧ m ≤ m0 ∧ @CountablyGenerated S m ∧ ε < eLpNorm (D m - D m₁) 1 μ := fun m₁ => by
    by_cases h : m₁ ≤ m0 ∧ @CountablyGenerated S m₁
    · obtain ⟨m, hm⟩ := hcon m₁ h.1 h.2
      exact ⟨m, fun _ => hm⟩
    · exact ⟨m₁, fun h' => (h h').elim⟩
  choose next hnext using hnext
  set T : ℕ → MeasurableSpace S := fun n => next^[n] ⊥
  have hTsucc (n : ℕ) : T (n + 1) = next (T n) := Function.iterate_succ_apply' next n ⊥
  have hT (n : ℕ) : T n ≤ m0 ∧ @CountablyGenerated S (T n) := by
    induction n with
    | zero => exact ⟨bot_le,
        @CountablyGenerated.mk S ⊥ ⟨∅, countable_empty, generateFrom_empty.symm⟩⟩
    | succ n ih =>
      rw [hTsucc]
      exact ⟨(hnext _ ih).2.1, (hnext _ ih).2.2.1⟩
  have hTmono : Monotone T := monotone_nat_of_le_succ fun n => hTsucc n ▸ (hnext _ (hT n)).1
  have hsup0 : (⨆ n, T n) ≤ m0 := iSup_le fun n => (hT n).1
  have hlim := tendsto_eLpNorm_sub_of_isTrimDensity hTmono (fun n => (hT n).1)
    (fun n => hD _ (hT n).1 (hT n).2) (hD _ hsup0 (CountablyGenerated.iSup fun n => (hT n).2))
  -- The steps `D (T (n + 1)) - D (T n)` therefore tend to zero in `L¹`.
  have hstep : Tendsto (fun n => eLpNorm (D (T (n + 1)) - D (T n)) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hlim.comp (tendsto_add_atTop_nat 1)).add hlim) (fun _ => zero_le)
      fun n => ?_
    rw [← sub_sub_sub_cancel_right (D (T (n + 1))) (D (T n)) (D (⨆ n, T n))]
    exact eLpNorm_sub_le le_rfl
  obtain ⟨n, hn⟩ := (hstep.eventually (gt_mem_nhds hε)).exists
  exact (hn.trans (hTsucc n ▸ (hnext _ (hT n)).2.2.2)).false

/-- Beyond the supremum `M` of countably many stabilizing σ-algebras, with tolerances `1 / n`, the
density no longer changes: it agrees almost everywhere with the density on `M`. -/
private theorem exists_forall_ae_eq {D : MeasurableSpace S → S → X}
    (hD : ∀ m, m ≤ m0 → @CountablyGenerated S m → IsTrimDensity μ v m (D m)) :
    ∃ M, M ≤ m0 ∧ @CountablyGenerated S M ∧ ∀ m, M ≤ m → m ≤ m0 →
      @CountablyGenerated S m → D m =ᵐ[μ] D M := by
  choose M hM0 hMcg hM using fun n : ℕ =>
    exists_forall_eLpNorm_sub_le hD (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have hsup0 : (⨆ n, M n) ≤ m0 := iSup_le hM0
  have hsupcg : @CountablyGenerated S (⨆ n, M n) := CountablyGenerated.iSup hMcg
  refine ⟨⨆ n, M n, hsup0, hsupcg, fun m hMm hm hmcg => ?_⟩
  have hle (n : ℕ) : eLpNorm (D m - D (⨆ n, M n)) 1 μ ≤ (n : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞)⁻¹ := by
    rw [← sub_sub_sub_cancel_right (D m) (D (⨆ n, M n)) (D (M n))]
    exact (eLpNorm_sub_le le_rfl).trans (add_le_add (hM n m ((le_iSup M n).trans hMm) hm hmcg)
      (hM n _ (le_iSup M n) hsup0 hsupcg))
  have h0 : eLpNorm (D m - D (⨆ n, M n)) 1 μ = 0 := le_antisymm (ge_of_tendsto'
    (by simpa using ENNReal.tendsto_inv_nat_nhds_zero.add ENNReal.tendsto_inv_nat_nhds_zero)
    hle) bot_le
  rw [eLpNorm_eq_zero_iff one_ne_zero] at h0
  filter_upwards [h0] with x hx
  exact sub_eq_zero.1 hx

end Complete

/-- **The Radon–Nikodým property from countably generated sub-σ-algebras.** Let `μ` be a finite
measure. If a real normed space `X` has the Radon–Nikodým property with respect to the trimmed
measure `μ.trim hm` for every countably generated sub-σ-algebra `m`, then it has the Radon–Nikodým
property with respect to `μ`. Neither `X` nor the σ-algebra of `S` needs to be separable or
countably generated, and `X` need not be complete. -/
theorem hasRNPWith_of_forall_countablyGenerated_trim [IsFiniteMeasure μ]
    (h : ∀ (m : MeasurableSpace S) (hm : m ≤ m0), @CountablyGenerated S m →
      @HasRNPWith S m X _ _ (μ.trim hm)) :
    HasRNPWith X μ := by
  refine hasRNPWith_def.2 fun v _ hac => ?_
  -- A density on each countably generated sub-σ-algebra, and junk elsewhere.
  have hD : ∀ m : MeasurableSpace S, ∃ g, m ≤ m0 ∧ @CountablyGenerated S m →
      IsTrimDensity μ v m g := fun m => by
    by_cases hm : m ≤ m0 ∧ @CountablyGenerated S m
    · obtain ⟨g, hg⟩ := exists_isTrimDensity hm.1 (h m hm.1 hm.2) hac
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => (hm h').elim⟩
  choose D hD using hD
  -- A measurable set is measurable for a countably generated sub-σ-algebra containing any given
  -- countably generated one.
  have hσ (m : MeasurableSpace S) (hm : m ≤ m0) (hmcg : @CountablyGenerated S m) {A : Set S}
      (hA : MeasurableSet[m0] A) : (m ⊔ generateFrom {A}) ≤ m0 ∧
        @CountablyGenerated S (m ⊔ generateFrom {A}) ∧ MeasurableSet[m ⊔ generateFrom {A}] A :=
    ⟨sup_le hm (generateFrom_le fun _ hs => hs ▸ hA),
      hmcg.sup (@CountablyGenerated.mk S (generateFrom {A}) ⟨{A}, countable_singleton A, rfl⟩),
      (le_sup_right : generateFrom {A} ≤ _) A (measurableSet_generateFrom rfl)⟩
  have hbot : @CountablyGenerated S ⊥ :=
    @CountablyGenerated.mk S ⊥ ⟨∅, countable_empty, generateFrom_empty.symm⟩
  by_cases hX : CompleteSpace X
  swap
  · -- Every Bochner integral in an incomplete space vanishes, and so does `v`.
    refine ⟨0, integrable_zero _ _ _, VectorMeasure.ext fun A hA => ?_⟩
    obtain ⟨h0, hcg, hAm⟩ := hσ ⊥ bot_le hbot hA
    rw [withDensityᵥ_zero, zero_apply, ← (hD _ ⟨h0, hcg⟩).2.2 A hAm,
      integral_of_not_completeSpace hX]
  obtain ⟨M, hM0, hMcg, hM⟩ := exists_forall_ae_eq (μ := μ) (v := v)
    fun m hm hmcg => hD m ⟨hm, hmcg⟩
  have hint := (hD M ⟨hM0, hMcg⟩).2.1
  refine ⟨D M, hint, VectorMeasure.ext fun A hA => ?_⟩
  obtain ⟨hA0, hAcg, hAm⟩ := hσ M hM0 hMcg hA
  rw [withDensityᵥ_apply hint hA, ← (hD _ ⟨hA0, hAcg⟩).2.2 A hAm]
  exact integral_congr_ae (ae_restrict_of_ae (hM _ le_sup_left hA0 hAcg))

end TauCeti
