/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Probability.Ergodic.Decomposition
public import TauCeti.Probability.Kernel.ProbabilityMeasure
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.Dynamics.Ergodic.RadonNikodym
import TauCeti.Data.ENNReal.Weights
import TauCeti.Dynamics.Ergodic.Factor.KernelProduct
import TauCeti.Dynamics.Ergodic.InvariantProbabilities.Extreme
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Mixture
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Kernel
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.Kernel.UniqueComponent

/-!
# The convex structure of the set of equilibrium states

Let `T` be a continuous map of a compact metric space and `φ` a continuous potential. The free
energy `h_ν(T) + ∫ φ dν` is affine on the invariant probabilities and bounded by the pressure, so
the equilibrium states form a convex set (`TauCeti.convex_setOf_isEquilibriumState`), as a subset
of `Measure X` over `ℝ≥0∞`. Suppose from now on that the topological entropy is finite. Then the
equilibrium states are a face of the invariant probabilities
(`TauCeti.isExtreme_setOf_isEquilibriumState`): the normalization of an invariant summand of an
equilibrium state is an equilibrium state (`TauCeti.IsEquilibriumState.of_eq_add`). The extreme
points of the set of equilibrium states are its ergodic members
(`TauCeti.mem_extremePoints_setOf_isEquilibriumState_iff`).

When an equilibrium state is not absolutely continuous with respect to a σ-finite invariant
measure `μ`, its normalized singular part is an equilibrium state singular to `μ`
(`TauCeti.IsEquilibriumState.exists_mutuallySingular_of_not_absolutelyContinuous`). So if every
invariant probability singular to `μ` has free energy below the pressure, the equilibrium states
are absolutely continuous with respect to `μ`
(`TauCeti.IsEquilibriumState.absolutelyContinuous_of_mutuallySingular_lt`). If they are and `μ` is
ergodic, then `μ` is the only equilibrium state as soon as there is one
(`TauCeti.isEquilibriumState_iff_eq_of_ergodic`).

An average of invariant probabilities over a probability kernel is an equilibrium state exactly when
almost every one of them is (`TauCeti.isEquilibriumState_iff_ae_of_comp_eq`). In particular a
probability is an equilibrium state exactly when almost every ergodic component is
(`TauCeti.isEquilibriumState_iff_ae_ambientErgodicComponentKernel`). So there is an equilibrium
state exactly when there is an ergodic one, and a unique one exactly when there is a unique ergodic
one (`TauCeti.existsUnique_isEquilibriumState_iff`). The case `φ = 0` concerns measures of maximal
entropy (`TauCeti.existsUnique_isMeasureOfMaximalEntropy_iff`).

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, Theorems 8.7 and 9.13.
-/

public section

open Dynamics Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

/-- **Uniqueness from absolute continuity.** If there is an equilibrium state and every equilibrium
state is absolutely continuous with respect to the ergodic probability `μ`, then `μ` is the only
equilibrium state. -/
theorem isEquilibriumState_iff_eq_of_ergodic {X : Type*} [UniformSpace X] [MeasurableSpace X]
    {T : X → X} {φ : X → ℝ} {μ : ProbabilityMeasure X} (hμ : Ergodic T (μ : Measure X))
    (hex : ∃ η, IsEquilibriumState T φ η)
    (hac : ∀ η : ProbabilityMeasure X, IsEquilibriumState T φ η → (η : Measure X) ≪ μ)
    {ν : ProbabilityMeasure X} : IsEquilibriumState T φ ν ↔ ν = μ := by
  have heq {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν) : ν = μ :=
    ProbabilityMeasure.toMeasure_injective (hμ.eq_of_absolutelyContinuous
      (mem_invariantProbabilities.1 hν.mem_invariantProbabilities) (hac ν hν))
  refine ⟨heq, fun hνμ ↦ ?_⟩
  obtain ⟨η, hη⟩ := hex
  rw [hνμ, ← heq hη]
  exact hη

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : X → X}

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- The entropy is affine on the invariant probabilities. -/
private theorem measureEntropy_of_eq_add {μ₁ μ₂ ν : ProbabilityMeasure X}
    (h₁ : μ₁ ∈ invariantProbabilities T) (h₂ : μ₂ ∈ invariantProbabilities T)
    {a b : ℝ≥0∞} (hab : a + b = 1) (hν : a • (μ₁ : Measure X) + b • (μ₂ : Measure X) = ν) :
    measureEntropy (ν : Measure X) T =
      a * measureEntropy (μ₁ : Measure X) T + b * measureEntropy (μ₂ : Measure X) T := by
  have ha : a ≤ 1 := hab ▸ le_self_add
  have hb : b = 1 - a := by
    rw [← hab, ENNReal.add_sub_cancel_left (ENNReal.add_ne_top.1 (hab ▸ ENNReal.one_ne_top)).1]
  subst hb
  rw [← hν, measureEntropy_smul_add_smul ha (mem_invariantProbabilities.1 h₁)
    (mem_invariantProbabilities.1 h₂)]

/-- With finite topological entropy, the real free energy is affine on the invariant
probabilities. -/
private theorem toReal_measureEntropy_add_integral_of_eq_add (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) {μ₁ μ₂ ν : ProbabilityMeasure X}
    (h₁ : μ₁ ∈ invariantProbabilities T) (h₂ : μ₂ ∈ invariantProbabilities T)
    {a b : ℝ≥0∞} (hab : a + b = 1) (hν : a • (μ₁ : Measure X) + b • (μ₂ : Measure X) = ν) :
    (measureEntropy (ν : Measure X) T).toReal + ∫ x, φ x ∂(ν : Measure X) =
      a.toReal * ((measureEntropy (μ₁ : Measure X) T).toReal + ∫ x, φ x ∂(μ₁ : Measure X)) +
      b.toReal * ((measureEntropy (μ₂ : Measure X) T).toReal + ∫ x, φ x ∂(μ₂ : Measure X)) := by
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.1 (hab ▸ ENNReal.one_ne_top)
  have e₁ := measureEntropy_ne_top_of_coverEntropy_lt_top (mem_invariantProbabilities.1 h₁) hfin
  have e₂ := measureEntropy_ne_top_of_coverEntropy_lt_top (mem_invariantProbabilities.1 h₂) hfin
  have hint : ∫ x, φ x ∂(ν : Measure X) =
      a.toReal * ∫ x, φ x ∂(μ₁ : Measure X) + b.toReal * ∫ x, φ x ∂(μ₂ : Measure X) := by
    rw [← hν, integral_add_measure ((φ.integrable _).smul_measure ha)
      ((φ.integrable _).smul_measure hb), integral_smul_measure, integral_smul_measure,
      smul_eq_mul, smul_eq_mul]
  rw [hint, measureEntropy_of_eq_add h₁ h₂ hab hν,
    ENNReal.toReal_add (ENNReal.mul_ne_top ha e₁) (ENNReal.mul_ne_top hb e₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  ring

/-- **The set of equilibrium states is convex**, as a set of measures over `ℝ≥0∞`. The topological
entropy may be infinite. -/
theorem convex_setOf_isEquilibriumState (φ : C(X, ℝ)) :
    Convex ℝ≥0∞ (((↑) : ProbabilityMeasure X → Measure X) '' {ν | IsEquilibriumState T φ ν}) := by
  rintro _ ⟨μ₁, h₁, rfl⟩ _ ⟨μ₂, h₂, rfl⟩ a b ha hb hab
  have hi₁ := h₁.mem_invariantProbabilities
  have hi₂ := h₂.mem_invariantProbabilities
  let ν := ProbabilityMeasure.convexComb hab μ₁ μ₂
  have hνe : a • (μ₁ : Measure X) + b • (μ₂ : Measure X) = ν :=
    (ProbabilityMeasure.toMeasure_convexComb hab μ₁ μ₂).symm
  have hν : ν ∈ invariantProbabilities T := by
    rw [mem_invariantProbabilities, ← hνe]
    exact (convex_setOf_measurePreserving ⟨mem_invariantProbabilities.1 hi₁, inferInstance⟩
      ⟨mem_invariantProbabilities.1 hi₂, inferInstance⟩ ha hb hab).1
  refine ⟨ν, ?_, hνe.symm⟩
  rcases (le_top (a := coverEntropy T univ)).eq_or_lt with htop | hfin
  · refine (isEquilibriumState_iff_measureEntropy_eq_top φ htop).2 ⟨hν, ?_⟩
    rw [measureEntropy_of_eq_add hi₁ hi₂ hab hνe,
      ((isEquilibriumState_iff_measureEntropy_eq_top φ htop).1 h₁).2,
      ((isEquilibriumState_iff_measureEntropy_eq_top φ htop).1 h₂).2, ← add_mul, hab, one_mul]
  · refine (isEquilibriumState_iff_toReal φ hfin).2 ⟨hν, ?_⟩
    rw [toReal_measureEntropy_add_integral_of_eq_add φ hfin hi₁ hi₂ hab hνe,
      ((isEquilibriumState_iff_toReal φ hfin).1 h₁).2,
      ((isEquilibriumState_iff_toReal φ hfin).1 h₂).2, ← add_mul,
      ENNReal.toReal_add_toReal_eq_one hab, one_mul]

/-- **The equilibrium states are a face of the invariant probabilities** when the topological
entropy is finite: if a proper mixture of two invariant probabilities is an equilibrium state,
both of them are. -/
theorem isExtreme_setOf_isEquilibriumState (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) :
    IsExtreme ℝ≥0∞ (((↑) : ProbabilityMeasure X → Measure X) '' invariantProbabilities T)
      (((↑) : ProbabilityMeasure X → Measure X) '' {ν | IsEquilibriumState T φ ν}) := by
  refine ⟨image_mono fun ν h ↦ h.mem_invariantProbabilities, ?_⟩
  rintro _ ⟨μ₁, h₁, rfl⟩ _ ⟨μ₂, h₂, rfl⟩ _ ⟨ν, hν, rfl⟩ ⟨a, b, ha, _, hab, hνe⟩
  refine mem_image_of_mem _ ((isEquilibriumState_iff_toReal φ hfin).2 ⟨h₁, ?_⟩)
  have hJ := toReal_measureEntropy_add_integral_of_eq_add φ hfin h₁ h₂ hab hνe
  rw [((isEquilibriumState_iff_toReal φ hfin).1 hν).2] at hJ
  have hl₁ := toReal_measureEntropy_add_integral_le_toReal_topologicalPressure
    (mem_invariantProbabilities.1 h₁) hT hfin φ
  have hl₂ := toReal_measureEntropy_add_integral_le_toReal_topologicalPressure
    (mem_invariantProbabilities.1 h₂) hT hfin φ
  have ha₀ : 0 < a.toReal :=
    ENNReal.toReal_pos ha.ne' (ENNReal.add_ne_top.1 (hab ▸ ENNReal.one_ne_top)).1
  have hb₀ : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  refine le_antisymm hl₁ (le_of_mul_le_mul_left ?_ ha₀)
  have hb₂ := mul_le_mul_of_nonneg_left hl₂ hb₀
  have hp := congrArg (· * (topologicalPressure T φ).toReal)
    (ENNReal.toReal_add_toReal_eq_one hab)
  simp only [add_mul, one_mul] at hp
  linarith

/-- **Normalized invariant summands of equilibrium states.** When the topological entropy is
finite, let an equilibrium state `ν` be the sum `ν₁ + ν₂` of an invariant measure `ν₁` and another
measure. Then the probability `ρ = (ν₁ univ)⁻¹ • ν₁` is an equilibrium state, since the equilibrium
states are a face of the invariant probabilities. -/
theorem IsEquilibriumState.of_eq_add (hT : Continuous T) {φ : C(X, ℝ)}
    (hfin : coverEntropy T univ < ⊤) {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν)
    {ν₁ ν₂ : Measure X} (h₁T : MeasurePreserving T ν₁ ν₁) (hdec : (ν : Measure X) = ν₁ + ν₂)
    {ρ : ProbabilityMeasure X} (hρ : (ρ : Measure X) = (ν₁ univ)⁻¹ • ν₁) :
    IsEquilibriumState T φ ρ := by
  have hνT := TauCeti.mem_invariantProbabilities.1 hν.mem_invariantProbabilities
  have : IsFiniteMeasure ν₁ :=
    isFiniteMeasure_of_le (ν : Measure X) (hdec ▸ Measure.le_add_right le_rfl)
  have : IsFiniteMeasure ν₂ :=
    isFiniteMeasure_of_le (ν : Measure X) (hdec ▸ Measure.le_add_left le_rfl)
  have h₁0 : ν₁ univ ≠ 0 := fun h0 ↦ by
    simpa [h0] using congrArg (· univ) hρ
  -- The second summand is invariant too, as the difference of two invariant finite measures.
  have h₂T : MeasurePreserving T ν₂ ν₂ := by
    refine ⟨hT.measurable, Measure.ext fun s hs ↦ ?_⟩
    have h := congrArg (· s) hνT.map_eq
    have h₁s := congrArg (· s) h₁T.map_eq
    simp only [hdec, Measure.map_apply hT.measurable hs, add_apply] at h h₁s ⊢
    rw [h₁s] at h
    exact (ENNReal.add_right_inj (measure_ne_top ν₁ s)).1 h
  have hρT : ρ ∈ invariantProbabilities T :=
    TauCeti.mem_invariantProbabilities.2 (hρ ▸ h₁T.smul_measure _)
  have hcν : ν₁ univ + ν₂ univ = 1 := by rw [← add_apply, ← hdec, measure_univ]
  rcases eq_or_ne (ν₂ univ) 0 with h₂0 | h₂0
  · -- No second summand: `ρ = ν`.
    have hρν : ρ = ν := by
      refine ProbabilityMeasure.toMeasure_injective ?_
      rw [h₂0, add_zero] at hcν
      rw [hρ, hcν, inv_one, one_smul, hdec, Measure.measure_univ_eq_zero.1 h₂0, add_zero]
    exact hρν ▸ hν
  · -- Otherwise `ν` is a proper mixture of `ρ` and the normalized second summand `ρ₂`.
    have : NeZero ν₂ := ⟨Measure.measure_univ_ne_zero.1 h₂0⟩
    obtain ⟨ρ₂, hρ₂⟩ : ∃ ρ₂ : ProbabilityMeasure X, (ρ₂ : Measure X) = (ν₂ univ)⁻¹ • ν₂ :=
      ⟨⟨_, inferInstance⟩, rfl⟩
    have hρ₂T : ρ₂ ∈ invariantProbabilities T :=
      TauCeti.mem_invariantProbabilities.2 (hρ₂ ▸ h₂T.smul_measure _)
    have hmix : ν₁ univ • (ρ : Measure X) + ν₂ univ • (ρ₂ : Measure X) = ν := by
      rw [hρ, hρ₂, smul_smul, smul_smul, ENNReal.mul_inv_cancel h₁0 (measure_ne_top _ _),
        ENNReal.mul_inv_cancel h₂0 (measure_ne_top _ _), one_smul, one_smul, hdec]
    obtain ⟨ρ', hρ', hρ'ρ⟩ :=
      (isExtreme_setOf_isEquilibriumState hT φ hfin).left_mem_of_mem_openSegment
        (mem_image_of_mem _ hρT) (mem_image_of_mem _ hρ₂T) (mem_image_of_mem _ hν)
        ⟨_, _, pos_iff_ne_zero.2 h₁0, pos_iff_ne_zero.2 h₂0, hcν, hmix⟩
    exact ProbabilityMeasure.toMeasure_injective hρ'ρ ▸ hρ'

/-- **The normalized singular part of an equilibrium state.** When the topological entropy is
finite, let `μ` be a σ-finite invariant measure. If an equilibrium state `ν` is not absolutely
continuous with respect to `μ`, then its normalized singular part `ρ = (νₛ univ)⁻¹ • νₛ`, where
`νₛ = ν.singularPart μ`, is an equilibrium state singular to `μ`. -/
theorem IsEquilibriumState.exists_mutuallySingular_of_not_absolutelyContinuous (hT : Continuous T)
    {φ : C(X, ℝ)} (hfin : coverEntropy T univ < ⊤) {μ : Measure X} [SigmaFinite μ]
    (hμT : MeasurePreserving T μ μ) {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν)
    (hνμ : ¬(ν : Measure X) ≪ μ) :
    ∃ ρ : ProbabilityMeasure X, IsEquilibriumState T φ ρ ∧ (ρ : Measure X) ⟂ₘ μ ∧
      (ρ : Measure X) =
        ((ν : Measure X).singularPart μ univ)⁻¹ • (ν : Measure X).singularPart μ := by
  have hνT := TauCeti.mem_invariantProbabilities.1 hν.mem_invariantProbabilities
  set νs := (ν : Measure X).singularPart μ
  have hdec : (ν : Measure X) = νs + μ.withDensity ((ν : Measure X).rnDeriv μ) :=
    Measure.haveLebesgueDecomposition_add _ _
  -- The singular part `νs` does not vanish.
  have : NeZero νs := ⟨fun hs0 ↦ hνμ (by
    rw [hdec, hs0, zero_add]
    exact withDensity_absolutelyContinuous _ _)⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ProbabilityMeasure X, (ρ : Measure X) = (νs univ)⁻¹ • νs :=
    ⟨⟨_, inferInstance⟩, rfl⟩
  exact ⟨ρ, hν.of_eq_add hT hfin (hνT.singularPart hμT) hdec hρ,
    hρ ▸ (Measure.mutuallySingular_singularPart _ _).smul _, hρ⟩

/-- **Absolute continuity of equilibrium states.** When the topological entropy is finite, let `μ`
be a σ-finite invariant measure such that every invariant probability singular to `μ` has free
energy below the pressure. Then every equilibrium state is absolutely continuous with respect to
`μ`, since its normalized singular part would be an equilibrium state. -/
theorem IsEquilibriumState.absolutelyContinuous_of_mutuallySingular_lt (hT : Continuous T)
    {φ : C(X, ℝ)} (hfin : coverEntropy T univ < ⊤) {μ : Measure X} [SigmaFinite μ]
    (hμT : MeasurePreserving T μ μ)
    (hlt : ∀ ρ : ProbabilityMeasure X, MeasurePreserving T (ρ : Measure X) ρ →
      (ρ : Measure X) ⟂ₘ μ →
        (measureEntropy (ρ : Measure X) T : EReal) + ∫ x, φ x ∂(ρ : Measure X) <
          topologicalPressure T φ)
    {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν) : (ν : Measure X) ≪ μ := by
  by_contra hνμ
  obtain ⟨ρ, hρe, hsing, -⟩ :=
    hν.exists_mutuallySingular_of_not_absolutelyContinuous hT hfin hμT hνμ
  exact (hlt ρ (TauCeti.mem_invariantProbabilities.1 hρe.mem_invariantProbabilities) hsing).ne
    hρe.pressure_eq.symm

/-- **The extreme equilibrium states are the ergodic ones** when the topological entropy is
finite. -/
theorem mem_extremePoints_setOf_isEquilibriumState_iff (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) {ν : ProbabilityMeasure X} :
    (ν : Measure X) ∈ extremePoints ℝ≥0∞
        (((↑) : ProbabilityMeasure X → Measure X) '' {ν | IsEquilibriumState T φ ν}) ↔
      IsEquilibriumState T φ ν ∧ Ergodic T (ν : Measure X) := by
  rw [(isExtreme_setOf_isEquilibriumState hT φ hfin).extremePoints_eq, mem_inter_iff,
    ergodic_iff_mem_extremePoints_invariantProbabilities,
    ProbabilityMeasure.toMeasure_injective.mem_set_image, mem_ofPred_eq]

/-- **Averages and equilibrium states.** Let the topological entropy be finite, and let `ν` be the
average of the probabilities `κ s` with respect to `ρ`, almost all of which are invariant. Then `ν`
is an equilibrium state exactly when almost every `κ s` is. -/
theorem isEquilibriumState_iff_ae_of_comp_eq (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) {S : Type*} [MeasurableSpace S] {ρ : Measure S}
    [IsProbabilityMeasure ρ] {κ : Kernel S X} [IsMarkovKernel κ]
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) {ν : ProbabilityMeasure X}
    (hν : κ ∘ₘ ρ = ν) :
    IsEquilibriumState T φ ν ↔
      ∀ᵐ s ∂ρ, IsEquilibriumState T φ (κ.probabilityMeasure s) := by
  have hinv : ν ∈ invariantProbabilities T := by
    rw [mem_invariantProbabilities, ← hν]
    exact measurePreserving_kernel_comp_of_ae hT.measurable hκ
  have hint := integrable_toReal_measureEntropy_add_integral_kernel hT φ hfin hκ
  have hmean := toReal_measureEntropy_add_integral_kernel_comp hT φ hfin hκ
  rw [hν] at hmean
  have hle : ∀ᵐ s ∂ρ, (measureEntropy (κ s) T).toReal + ∫ x, φ x ∂κ s ≤
      (topologicalPressure T φ).toReal := hκ.mono fun s h ↦
    toReal_measureEntropy_add_integral_le_toReal_topologicalPressure h hT hfin φ
  have hiff := integral_eq_iff_of_ae_le hint (integrable_const _) hle
  rw [integral_const, probReal_univ, one_smul] at hiff
  rw [isEquilibriumState_iff_toReal φ hfin, and_iff_right hinv, hmean, hiff]
  refine Filter.eventually_congr (hκ.mono fun s hs ↦ ?_)
  rw [isEquilibriumState_iff_toReal φ hfin, mem_invariantProbabilities,
    Kernel.probabilityMeasure_toMeasure, and_iff_right hs]

/-- **Ergodic components of equilibrium states.** With finite topological entropy, a probability is
an equilibrium state exactly when almost every one of its ergodic components is. -/
theorem isEquilibriumState_iff_ae_ambientErgodicComponentKernel (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) {ν : ProbabilityMeasure X} :
    IsEquilibriumState T φ ν ↔ ∀ᵐ x ∂(ν : Measure X), IsEquilibriumState T φ
      ((ambientErgodicComponentKernel (ν : Measure X) T).probabilityMeasure x) := by
  have hiff (hκ : ∀ᵐ x ∂(ν : Measure X), MeasurePreserving T
      (ambientErgodicComponentKernel (ν : Measure X) T x)
      (ambientErgodicComponentKernel (ν : Measure X) T x)) :=
    isEquilibriumState_iff_ae_of_comp_eq hT φ hfin hκ (ambientErgodicComponentKernel_comp _ T)
  refine ⟨fun h ↦ (hiff ?_).1 h, fun h ↦ (hiff (h.mono fun x hx ↦ ?_)).2 h⟩
  · simpa only [ambientErgodicComponentKernel_apply] using (mem_invariantProbabilities.1
      h.mem_invariantProbabilities).ae_measurePreserving_ergodicComponentKernel
  · simpa only [mem_invariantProbabilities, Kernel.probabilityMeasure_toMeasure] using
      hx.mem_invariantProbabilities

/-- With finite topological entropy, almost every ergodic component of an equilibrium state is an
ergodic equilibrium state. -/
theorem IsEquilibriumState.ae_ambientErgodicComponentKernel (hT : Continuous T) {φ : C(X, ℝ)}
    (hfin : coverEntropy T univ < ⊤) {ν : ProbabilityMeasure X} (h : IsEquilibriumState T φ ν) :
    ∀ᵐ x ∂(ν : Measure X), IsEquilibriumState T φ
        ((ambientErgodicComponentKernel (ν : Measure X) T).probabilityMeasure x) ∧
      Ergodic T (ergodicComponentKernel (ν : Measure X) T x) :=
  ((isEquilibriumState_iff_ae_ambientErgodicComponentKernel hT φ hfin).1 h).and
    (TauCeti.mem_invariantProbabilities.1
      h.mem_invariantProbabilities).ae_ergodic_ergodicComponentKernel

/-- With finite topological entropy, a potential with an equilibrium state has an ergodic one. -/
theorem IsEquilibriumState.exists_ergodic (hT : Continuous T) {φ : C(X, ℝ)}
    (hfin : coverEntropy T univ < ⊤) {ν : ProbabilityMeasure X} (h : IsEquilibriumState T φ ν) :
    ∃ η, IsEquilibriumState T φ η ∧ Ergodic T (η : Measure X) :=
  let ⟨_, hx, herg⟩ := (h.ae_ambientErgodicComponentKernel hT hfin).exists
  ⟨_, hx, by rwa [Kernel.probabilityMeasure_toMeasure, ambientErgodicComponentKernel_apply]⟩

/-- **Uniqueness of equilibrium states.** With finite topological entropy, a potential has a
unique equilibrium state exactly when it has a unique ergodic one. -/
theorem existsUnique_isEquilibriumState_iff (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) :
    (∃! ν, IsEquilibriumState T φ ν) ↔
      ∃! ν : ProbabilityMeasure X, IsEquilibriumState T φ ν ∧ Ergodic T (ν : Measure X) := by
  refine Probability.existsUnique_iff_existsUnique_and fun ν hν ↦
    ⟨ambientErgodicComponentKernel (ν : Measure X) T, inferInstance,
      ambientErgodicComponentKernel_comp _ T, ?_⟩
  simpa only [Kernel.probabilityMeasure_toMeasure, ambientErgodicComponentKernel_apply] using
    hν.ae_ambientErgodicComponentKernel hT hfin

/-- **Uniqueness of measures of maximal entropy.** A continuous map of finite topological entropy
has a unique measure of maximal entropy exactly when it has a unique ergodic one. -/
theorem existsUnique_isMeasureOfMaximalEntropy_iff (hT : Continuous T)
    (hfin : coverEntropy T univ < ⊤) :
    (∃! ν, IsMeasureOfMaximalEntropy T ν) ↔
      ∃! ν : ProbabilityMeasure X, IsMeasureOfMaximalEntropy T ν ∧ Ergodic T (ν : Measure X) := by
  simpa only [isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero, FunLike.coe_zero] using
    existsUnique_isEquilibriumState_iff hT 0 hfin

end TauCeti
