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
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Ergodic.InvariantProbabilities.Extreme
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Ergodic.MeasureEntropy.KernelMixture
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Mixture
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The convex structure of the set of equilibrium states

Let `T` be a continuous map of a compact metric space and `φ` a continuous potential. The free
energy `h_ν(T) + ∫ φ dν` is affine on the invariant probabilities and bounded by the pressure, so
the equilibrium states form a convex set (`TauCeti.convex_setOf_isEquilibriumState`), as a subset
of `Measure X` over `ℝ≥0∞`. Suppose from now on that the topological entropy is finite. Then the
equilibrium states are a face of the invariant probabilities
(`TauCeti.isExtreme_setOf_isEquilibriumState`), and the extreme points of the set of equilibrium
states are its ergodic members (`TauCeti.mem_extremePoints_setOf_isEquilibriumState_iff`).

An average of invariant probabilities over a probability kernel is an equilibrium state exactly when
almost every one of them is (`TauCeti.isEquilibriumState_iff_ae_of_comp_eq`). In particular an
invariant probability is an equilibrium state exactly when almost every ergodic component is
(`TauCeti.isEquilibriumState_iff_ae_ergodicComponentKernel`). So there is an equilibrium state
exactly when there is an ergodic one, and a unique one exactly when there is a unique ergodic one
(`TauCeti.existsUnique_isEquilibriumState_iff`). The case `φ = 0` concerns measures of maximal
entropy (`TauCeti.existsUnique_isMeasureOfMaximalEntropy_iff`).
-/

public section

open Dynamics Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : X → X}

/-- The free energy is affine on the invariant probabilities. -/
private theorem toReal_measureEntropy_add_integral_of_eq_add (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) {μ₁ μ₂ ν : ProbabilityMeasure X}
    (h₁ : μ₁ ∈ invariantProbabilities T) (h₂ : μ₂ ∈ invariantProbabilities T)
    {a b : ℝ≥0∞} (hab : a + b = 1) (hν : a • (μ₁ : Measure X) + b • (μ₂ : Measure X) = ν) :
    (measureEntropy (ν : Measure X) T).toReal + ∫ x, φ x ∂(ν : Measure X) =
      a.toReal * ((measureEntropy (μ₁ : Measure X) T).toReal + ∫ x, φ x ∂(μ₁ : Measure X)) +
      b.toReal * ((measureEntropy (μ₂ : Measure X) T).toReal + ∫ x, φ x ∂(μ₂ : Measure X)) := by
  have ha : a ≤ 1 := hab ▸ le_self_add
  have hb : b ≤ 1 := hab ▸ le_add_self
  have ha' := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have hb' := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have e₁ := measureEntropy_ne_top_of_coverEntropy_lt_top (mem_invariantProbabilities.1 h₁) hfin
  have e₂ := measureEntropy_ne_top_of_coverEntropy_lt_top (mem_invariantProbabilities.1 h₂) hfin
  have hb₁ : 1 - a = b := by rw [← hab, ENNReal.add_sub_cancel_left ha']
  have hent := measureEntropy_smul_add_smul ha (mem_invariantProbabilities.1 h₁)
    (mem_invariantProbabilities.1 h₂)
  rw [hb₁, hν] at hent
  rw [hent, ENNReal.toReal_add (ENNReal.mul_ne_top ha' e₁) (ENNReal.mul_ne_top hb' e₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← hν,
    integral_add_measure ((φ.integrable _).smul_measure ha') ((φ.integrable _).smul_measure hb'),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
  ring

/-- With finite topological entropy, real free energies are at most the real pressure. -/
private theorem toReal_measureEntropy_add_integral_le (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) {ν : ProbabilityMeasure X}
    (hν : ν ∈ invariantProbabilities T) :
    (measureEntropy (ν : Measure X) T).toReal + ∫ x, φ x ∂(ν : Measure X) ≤
      (topologicalPressure T φ).toReal := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (ν : Measure X)
  have h := measureEntropy_add_integral_le_topologicalPressure
    (mem_invariantProbabilities.1 hν) hT φ.continuous
  have hp : topologicalPressure T φ ≠ ⊤ := fun h ↦
    hfin.ne ((topologicalPressure_continuousMap_eq_top_iff T φ).1 h)
  rwa [← EReal.coe_ennreal_toReal (measureEntropy_ne_top_of_coverEntropy_lt_top
    (mem_invariantProbabilities.1 hν) hfin), ← EReal.coe_add,
    ← EReal.coe_toReal hp (topologicalPressure_ne_bot_of_nonempty T φ),
    EReal.coe_le_coe_iff] at h

/-- **The set of equilibrium states is convex**, as a set of measures over `ℝ≥0∞`. The topological
entropy may be infinite. -/
theorem convex_setOf_isEquilibriumState (φ : C(X, ℝ)) :
    Convex ℝ≥0∞ (((↑) : ProbabilityMeasure X → Measure X) '' {ν | IsEquilibriumState T φ ν}) := by
  rintro _ ⟨μ₁, h₁, rfl⟩ _ ⟨μ₂, h₂, rfl⟩ a b ha hb hab
  have hi₁ := h₁.mem_invariantProbabilities
  have hi₂ := h₂.mem_invariantProbabilities
  obtain ⟨ν, hν, hνe⟩ : ∃ ν ∈ invariantProbabilities T,
      (ν : Measure X) = a • (μ₁ : Measure X) + b • (μ₂ : Measure X) := by
    have h := convex_setOf_measurePreserving (T := T)
      (x := (μ₁ : Measure X)) ⟨mem_invariantProbabilities.1 hi₁, inferInstance⟩
      (y := (μ₂ : Measure X)) ⟨mem_invariantProbabilities.1 hi₂, inferInstance⟩ ha hb hab
    exact ⟨⟨_, h.2⟩, mem_invariantProbabilities.2 h.1, rfl⟩
  refine ⟨ν, ?_, hνe⟩
  rcases (le_top (a := coverEntropy T univ)).eq_or_lt with htop | hfin
  · refine (isEquilibriumState_iff_measureEntropy_eq_top φ htop).2 ⟨hν, ?_⟩
    have ha₁ : a ≤ 1 := hab ▸ le_self_add
    have hb₁ : 1 - a = b := by
      rw [← hab, ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top ha₁)]
    have hent := measureEntropy_smul_add_smul ha₁ (mem_invariantProbabilities.1 hi₁)
      (mem_invariantProbabilities.1 hi₂)
    rw [hb₁, ← hνe, ((isEquilibriumState_iff_measureEntropy_eq_top φ htop).1 h₁).2,
      ((isEquilibriumState_iff_measureEntropy_eq_top φ htop).1 h₂).2, ← add_mul, hab,
      one_mul] at hent
    exact hent
  · refine (isEquilibriumState_iff_toReal φ hfin).2 ⟨hν, ?_⟩
    rw [toReal_measureEntropy_add_integral_of_eq_add φ hfin hi₁ hi₂ hab hνe.symm,
      ((isEquilibriumState_iff_toReal φ hfin).1 h₁).2,
      ((isEquilibriumState_iff_toReal φ hfin).1 h₂).2, ← add_mul,
      ← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)), hab,
      ENNReal.toReal_one, one_mul]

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
  have ha' := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add : a ≤ 1)
  have hb' := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self : b ≤ 1)
  have hab' : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha' hb', hab, ENNReal.toReal_one]
  have hl₁ := toReal_measureEntropy_add_integral_le hT φ hfin h₁
  have hl₂ := toReal_measureEntropy_add_integral_le hT φ hfin h₂
  have ha₀ : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha'
  have hb₀ : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  refine le_antisymm hl₁ (le_of_mul_le_mul_left ?_ ha₀)
  have hb₂ := mul_le_mul_of_nonneg_left hl₂ hb₀
  have hp := congrArg (· * (topologicalPressure T φ).toReal) hab'
  simp only [add_mul, one_mul] at hp
  linarith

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

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- The average of a kernel of invariant probabilities is invariant. -/
private theorem measurePreserving_comp_of_ae {S : Type*} [MeasurableSpace S] {ρ : Measure S}
    {κ : Kernel S X} (hT : Measurable T) (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    MeasurePreserving T (κ ∘ₘ ρ) (κ ∘ₘ ρ) := by
  refine ⟨hT, ?_⟩
  ext s hs
  rw [Measure.map_apply hT hs, Measure.bind_apply (hT hs) κ.aemeasurable,
    Measure.bind_apply hs κ.aemeasurable]
  exact lintegral_congr_ae (hκ.mono fun s h ↦ h.measure_preimage hs.nullMeasurableSet)

/-- With finite topological entropy, the real free energy of an average of invariant
probabilities is the average of their real free energies. -/
private theorem toReal_measureEntropy_add_integral_comp (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) {S : Type*} [MeasurableSpace S] {ρ : Measure S}
    [IsProbabilityMeasure ρ] {κ : Kernel S X} [IsMarkovKernel κ]
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    Integrable (fun s ↦ (measureEntropy (κ s) T).toReal + ∫ x, φ x ∂κ s) ρ ∧
      (measureEntropy (κ ∘ₘ ρ) T).toReal + ∫ x, φ x ∂(κ ∘ₘ ρ) =
        ∫ s, ((measureEntropy (κ s) T).toReal + ∫ x, φ x ∂κ s) ∂ρ := by
  have hmeas := aemeasurable_measureEntropy_kernel hT.measurable hκ
  have : Nonempty X := nonempty_of_isProbabilityMeasure (κ ∘ₘ ρ)
  have hent := measureEntropy_kernel_comp hT.measurable hκ
  have hne := measureEntropy_ne_top_of_coverEntropy_lt_top
    (measurePreserving_comp_of_ae hT.measurable hκ) hfin
  have hi₁ : Integrable (fun s ↦ (measureEntropy (κ s) T).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top hmeas (by rwa [← hent])
  have hφ : Integrable φ ((κ ∘ₖ Kernel.const Unit ρ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact φ.integrable _
  have hi₂ : Integrable (fun s ↦ ∫ x, φ x ∂κ s) ρ := by
    simpa only [Kernel.const_apply] using hφ.integral_comp
  have hφc : ∫ x, φ x ∂(κ ∘ₘ ρ) = ∫ s, ∫ x, φ x ∂κ s ∂ρ := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hφ, Kernel.const_apply]
  refine ⟨hi₁.fun_add hi₂, ?_⟩
  rw [integral_add hi₁ hi₂, integral_toReal hmeas, ← hent, hφc]
  filter_upwards [hκ] with s h
  exact (measureEntropy_ne_top_of_coverEntropy_lt_top h hfin).lt_top

/-- **Averages and equilibrium states.** Let the topological entropy be finite, and let `ν` be the
average of the probabilities `κ s` with respect to `ρ`, almost all of which are invariant. Then `ν`
is an equilibrium state exactly when almost every `κ s` is. -/
theorem isEquilibriumState_iff_ae_of_comp_eq (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) {S : Type*} [MeasurableSpace S] {ρ : Measure S}
    [IsProbabilityMeasure ρ] {κ : Kernel S X} [IsMarkovKernel κ]
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) {ν : ProbabilityMeasure X}
    (hν : κ ∘ₘ ρ = ν) :
    IsEquilibriumState T φ ν ↔
      ∀ᵐ s ∂ρ, IsEquilibriumState T φ (⟨κ s, inferInstance⟩ : ProbabilityMeasure X) := by
  have hinv : ν ∈ invariantProbabilities T := by
    rw [mem_invariantProbabilities, ← hν]
    exact measurePreserving_comp_of_ae hT.measurable hκ
  obtain ⟨hint, hmean⟩ := toReal_measureEntropy_add_integral_comp hT φ hfin hκ
  rw [hν] at hmean
  have hle : ∀ᵐ s ∂ρ, (measureEntropy (κ s) T).toReal + ∫ x, φ x ∂κ s ≤
      (topologicalPressure T φ).toReal := hκ.mono fun s h ↦
    toReal_measureEntropy_add_integral_le hT φ hfin (ν := ⟨κ s, inferInstance⟩)
      (mem_invariantProbabilities.2 h)
  have hiff := integral_eq_iff_of_ae_le hint (integrable_const _) hle
  rw [integral_const, probReal_univ, one_smul] at hiff
  rw [isEquilibriumState_iff_toReal φ hfin, and_iff_right hinv, hmean, hiff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hκ] with s hs hi
    exact (isEquilibriumState_iff_toReal φ hfin).2 ⟨mem_invariantProbabilities.2 hi, hs⟩
  · filter_upwards [h] with s hs
    exact ((isEquilibriumState_iff_toReal φ hfin).1 hs).2

/-- **Ergodic components of equilibrium states.** With finite topological entropy, an invariant
probability is an equilibrium state exactly when almost every one of its ergodic components is. -/
theorem isEquilibriumState_iff_ae_ergodicComponentKernel (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) {ν : ProbabilityMeasure X}
    (hν : ν ∈ invariantProbabilities T) :
    IsEquilibriumState T φ ν ↔ ∀ᵐ x ∂(ν : Measure X), IsEquilibriumState T φ
      (⟨ergodicComponentKernel (ν : Measure X) T x, inferInstance⟩ : ProbabilityMeasure X) := by
  have hle : invariants T ≤ ‹MeasurableSpace X› := invariants_le T
  let κ : Kernel X X :=
    (ergodicComponentKernel (ν : Measure X) T).comap id (measurable_id'' hle)
  have hκ : ∀ᵐ x ∂(ν : Measure X), MeasurePreserving T (κ x) (κ x) :=
    (mem_invariantProbabilities.1 hν).ae_measurePreserving_ergodicComponentKernel
  have hcomp : κ ∘ₘ (ν : Measure X) = ν := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable,
      measure_eq_lintegral_ergodicComponentKernel (T := T) hs]
    simp only [κ, Kernel.comap_apply, id_eq]
  exact isEquilibriumState_iff_ae_of_comp_eq hT φ hfin hκ hcomp

/-- With finite topological entropy, almost every ergodic component of an equilibrium state is an
ergodic equilibrium state. -/
theorem IsEquilibriumState.ae_ergodicComponentKernel (hT : Continuous T) {φ : C(X, ℝ)}
    (hfin : coverEntropy T univ < ⊤) {ν : ProbabilityMeasure X} (h : IsEquilibriumState T φ ν) :
    ∀ᵐ x ∂(ν : Measure X), IsEquilibriumState T φ
        (⟨ergodicComponentKernel (ν : Measure X) T x, inferInstance⟩ : ProbabilityMeasure X) ∧
      Ergodic T (ergodicComponentKernel (ν : Measure X) T x) :=
  ((isEquilibriumState_iff_ae_ergodicComponentKernel hT φ hfin h.mem_invariantProbabilities).1
    h).and (TauCeti.mem_invariantProbabilities.1
    h.mem_invariantProbabilities).ae_ergodic_ergodicComponentKernel

/-- With finite topological entropy, a potential with an equilibrium state has an ergodic one. -/
theorem IsEquilibriumState.exists_ergodic (hT : Continuous T) {φ : C(X, ℝ)}
    (hfin : coverEntropy T univ < ⊤) {ν : ProbabilityMeasure X} (h : IsEquilibriumState T φ ν) :
    ∃ η, IsEquilibriumState T φ η ∧ Ergodic T (η : Measure X) :=
  let ⟨_, hx⟩ := (h.ae_ergodicComponentKernel hT hfin).exists
  ⟨_, hx⟩

/-- **Uniqueness of equilibrium states.** With finite topological entropy, a potential has a
unique equilibrium state exactly when it has a unique ergodic one. -/
theorem existsUnique_isEquilibriumState_iff (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) :
    (∃! ν, IsEquilibriumState T φ ν) ↔
      ∃! ν : ProbabilityMeasure X, IsEquilibriumState T φ ν ∧ Ergodic T (ν : Measure X) := by
  constructor
  · rintro ⟨ν, hν, huniq⟩
    obtain ⟨η, hη, he⟩ := hν.exists_ergodic hT hfin
    exact ⟨η, ⟨hη, he⟩, fun η' h ↦ (huniq η' h.1).trans (huniq η hη).symm⟩
  · rintro ⟨ν, hν, huniq⟩
    refine ⟨ν, hν.1, fun η hη ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
    ext s hs
    rw [measure_eq_lintegral_ergodicComponentKernel (T := T) hs]
    have h : ∀ᵐ x ∂(η : Measure X), ergodicComponentKernel (η : Measure X) T x s =
        (ν : Measure X) s := by
      filter_upwards [hη.ae_ergodicComponentKernel hT hfin] with x hx
      exact congrArg (fun ξ : ProbabilityMeasure X ↦ (ξ : Measure X) s) (huniq _ hx)
    rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]

/-- **Uniqueness of measures of maximal entropy.** A continuous map of finite topological entropy
has a unique measure of maximal entropy exactly when it has a unique ergodic one. -/
theorem existsUnique_isMeasureOfMaximalEntropy_iff (hT : Continuous T)
    (hfin : coverEntropy T univ < ⊤) :
    (∃! ν, IsMeasureOfMaximalEntropy T ν) ↔
      ∃! ν : ProbabilityMeasure X, IsMeasureOfMaximalEntropy T ν ∧ Ergodic T (ν : Measure X) := by
  simpa only [isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero, FunLike.coe_zero] using
    existsUnique_isEquilibriumState_iff hT 0 hfin

end TauCeti
