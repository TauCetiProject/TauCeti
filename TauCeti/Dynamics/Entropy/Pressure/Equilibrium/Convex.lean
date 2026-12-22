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
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Dynamics.Ergodic.Factor.KernelProduct
import TauCeti.Dynamics.Ergodic.InvariantProbabilities.Extreme
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Ergodic.MeasureEntropy.KernelMixture
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Mixture
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.Kernel.ConditionalExpectation
import TauCeti.Probability.Kernel.UniqueComponent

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
almost every one of them is (`TauCeti.isEquilibriumState_iff_ae_of_comp_eq`). In particular a
probability is an equilibrium state exactly when almost every ergodic component is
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

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- The entropy is affine on the invariant probabilities. -/
private theorem measureEntropy_of_eq_add {μ₁ μ₂ ν : ProbabilityMeasure X}
    (h₁ : μ₁ ∈ invariantProbabilities T) (h₂ : μ₂ ∈ invariantProbabilities T)
    {a b : ℝ≥0∞} (hab : a + b = 1) (hν : a • (μ₁ : Measure X) + b • (μ₂ : Measure X) = ν) :
    measureEntropy (ν : Measure X) T =
      a * measureEntropy (μ₁ : Measure X) T + b * measureEntropy (μ₂ : Measure X) T := by
  have ha : a ≤ 1 := hab ▸ le_self_add
  have hb : b = 1 - a := by
    rw [← hab, ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top ha)]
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
  have ha : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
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
  have hl₁ := toReal_measureEntropy_add_integral_le_toReal_topologicalPressure
    (mem_invariantProbabilities.1 h₁) hT hfin φ
  have hl₂ := toReal_measureEntropy_add_integral_le_toReal_topologicalPressure
    (mem_invariantProbabilities.1 h₂) hT hfin φ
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
    (measurePreserving_kernel_comp_of_ae hT.measurable hκ) hfin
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
      ∀ᵐ s ∂ρ, IsEquilibriumState T φ (κ.probabilityMeasure s) := by
  have hinv : ν ∈ invariantProbabilities T := by
    rw [mem_invariantProbabilities, ← hν]
    exact measurePreserving_kernel_comp_of_ae hT.measurable hκ
  obtain ⟨hint, hmean⟩ := toReal_measureEntropy_add_integral_comp hT φ hfin hκ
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

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- The ergodic component at `x`, regarded as a fibre of a kernel on the ambient σ-algebra. -/
private theorem probabilityMeasure_comap_ergodicComponentKernel [StandardBorelSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (x : X) :
    ((ergodicComponentKernel ν T).comap id
        (measurable_id'' (invariants_le T)) : Kernel X X).probabilityMeasure x =
      ⟨ergodicComponentKernel ν T x, inferInstance⟩ :=
  ProbabilityMeasure.toMeasure_injective <| by
    rw [Kernel.probabilityMeasure_toMeasure, ProbabilityMeasure.coe_mk, Kernel.comap_apply, id_eq]

/-- **Ergodic components of equilibrium states.** With finite topological entropy, a probability is
an equilibrium state exactly when almost every one of its ergodic components is. -/
theorem isEquilibriumState_iff_ae_ergodicComponentKernel (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) {ν : ProbabilityMeasure X} :
    IsEquilibriumState T φ ν ↔ ∀ᵐ x ∂(ν : Measure X), IsEquilibriumState T φ
      (⟨ergodicComponentKernel (ν : Measure X) T x, inferInstance⟩ : ProbabilityMeasure X) := by
  let κ : Kernel X X :=
    (ergodicComponentKernel (ν : Measure X) T).comap id (measurable_id'' (invariants_le T))
  have hcomp : κ ∘ₘ (ν : Measure X) = ν := Probability.comap_condExpKernel_comp (invariants_le T)
  have hiff (hκ : ∀ᵐ x ∂(ν : Measure X), MeasurePreserving T (κ x) (κ x)) :=
    isEquilibriumState_iff_ae_of_comp_eq hT φ hfin hκ hcomp
  simp only [κ, probabilityMeasure_comap_ergodicComponentKernel, Kernel.comap_apply, id_eq] at hiff
  exact ⟨fun h ↦ (hiff (mem_invariantProbabilities.1
      h.mem_invariantProbabilities).ae_measurePreserving_ergodicComponentKernel).1 h,
    fun h ↦ (hiff (h.mono fun _ hx ↦
      mem_invariantProbabilities.1 hx.mem_invariantProbabilities)).2 h⟩

/-- With finite topological entropy, almost every ergodic component of an equilibrium state is an
ergodic equilibrium state. -/
theorem IsEquilibriumState.ae_ergodicComponentKernel (hT : Continuous T) {φ : C(X, ℝ)}
    (hfin : coverEntropy T univ < ⊤) {ν : ProbabilityMeasure X} (h : IsEquilibriumState T φ ν) :
    ∀ᵐ x ∂(ν : Measure X), IsEquilibriumState T φ
        (⟨ergodicComponentKernel (ν : Measure X) T x, inferInstance⟩ : ProbabilityMeasure X) ∧
      Ergodic T (ergodicComponentKernel (ν : Measure X) T x) :=
  ((isEquilibriumState_iff_ae_ergodicComponentKernel hT φ hfin).1 h).and
    (TauCeti.mem_invariantProbabilities.1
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
  refine Probability.existsUnique_iff_existsUnique_and fun ν hν ↦
    ⟨(ergodicComponentKernel (ν : Measure X) T).comap id (measurable_id'' (invariants_le T)),
      inferInstance, Probability.comap_condExpKernel_comp (invariants_le T), ?_⟩
  filter_upwards [hν.ae_ergodicComponentKernel hT hfin] with x hx
  rwa [probabilityMeasure_comap_ergodicComponentKernel]

/-- **Uniqueness of measures of maximal entropy.** A continuous map of finite topological entropy
has a unique measure of maximal entropy exactly when it has a unique ergodic one. -/
theorem existsUnique_isMeasureOfMaximalEntropy_iff (hT : Continuous T)
    (hfin : coverEntropy T univ < ⊤) :
    (∃! ν, IsMeasureOfMaximalEntropy T ν) ↔
      ∃! ν : ProbabilityMeasure X, IsMeasureOfMaximalEntropy T ν ∧ Ergodic T (ν : Measure X) := by
  simpa only [isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero, FunLike.coe_zero] using
    existsUnique_isEquilibriumState_iff hT 0 hfin

end TauCeti
