/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Cutoffs nested between cutoffs in a chart

Localizing an operator in a chart `e` of a manifold `M` repeatedly needs a cutoff squeezed between
two given ones. This file provides two such constructions on the target of `e`.

* `OpenPartialHomeomorph.exists_complexCutoffPullback_mul_eq_and_disjoint`: if `ψ = 1` near the
  support of `φ`, some cutoff `χ` is `1` near the support of `φ` while, read on `M` through the
  chart, `χ ψ = χ` and `1 - ψ` and `χ` have disjoint supports. A pseudodifferential operator `P`
  then splits as `(1 - ψ) P = (1 - ψ) P χ + (1 - ψ) P (1 - χ)`, where `(1 - ψ) P χ` is smoothing.
* `OpenPartialHomeomorph.exists_disjoint_tsupport_schwartzMap`: if `χ = 1` near the support of `φ`,
  the compactly supported Schwartz functions `(1 - χ) θ` and `χ₂`, for some `χ₂` equal to `1` on
  the support of `φ`, have disjoint supports. An operator `(1 - χ) θ Op(a) φ` is then a
  composition between separated cutoffs.
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold Distributions SchwartzMap

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  {e : OpenPartialHomeomorph M E}

/-- **A cutoff between two cutoffs.** If `ψ = 1` near the support of `φ`, some cutoff `χ` equals `1`
near the support of `φ` while, read on `M` through the chart, `ψ = 1` on the support of `χ`
(`χ ψ = χ`) and `1 - ψ` and `χ` have disjoint supports. -/
theorem exists_complexCutoffPullback_mul_eq_and_disjoint
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) :
    ∃ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ), (∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1) ∧
      e.complexCutoffPullback he χ 1 * e.complexCutoffPullback he ψ 1 =
        e.complexCutoffPullback he χ 1 ∧
      Disjoint (tsupport ⇑(1 - e.complexCutoffPullback he ψ 1))
        (tsupport (e.complexCutoffPullback he χ 1)) := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · refine ⟨φ, by simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE], ?_,
      (disjoint_tsupport_complexCutoffPullback_one_sub he hφψ).symm⟩
    exact complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he
      fun y hy ↦ hφψ.self_of_nhdsSet y hy
  obtain ⟨U, hU, hφU, hUψ⟩ := mem_nhdsSet_iff_exists.1 hφψ
  obtain ⟨χ, -, hχφ, hχU⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) φ.hasCompactSupport.isCompact
    (hU.mem_nhdsSet.2 hφU) φ.tsupport_subset
  exact ⟨χ, hχφ,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he
      fun y hy ↦ hUψ (hχU hy),
    (disjoint_tsupport_complexCutoffPullback_one_sub he
      (mem_nhdsSet_iff_exists.2 ⟨U, hU, hχU, hUψ⟩)).symm⟩

omit [ChartedSpace E M] [T2Space M] in
/-- **Separated Schwartz cutoffs on a chart target.** If `χ = 1` near the support of `φ`, then for
every cutoff `θ` the compactly supported Schwartz function `κ = (1 - χ) θ` and some compactly
supported Schwartz cutoff `χ₂` equal to `1` on the support of `φ` have disjoint supports. -/
theorem exists_disjoint_tsupport_schwartzMap {φ χ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1) :
    ∃ κ χ₂ : 𝓢(E, ℂ), HasCompactSupport κ ∧ HasCompactSupport χ₂ ∧
      Disjoint (tsupport κ) (tsupport χ₂) ∧ (∀ y, κ y = ((1 - χ y) * θ y : ℝ)) ∧
      ∀ y ∈ tsupport φ, χ₂ y = 1 := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · refine ⟨0, 0, ?_⟩
    simp [HasCompactSupport, TestFunction.eq_zero_of_not_finiteDimensional φ hE,
      TestFunction.eq_zero_of_not_finiteDimensional θ hE]
  obtain ⟨V, hV, hφV, hVχ⟩ := mem_nhdsSet_iff_exists.1 hχφ
  obtain ⟨χ₂, -, hχ₂φ, hχ₂V⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) φ.hasCompactSupport.isCompact
    (hV.mem_nhdsSet.2 hφV) φ.tsupport_subset
  have hκc : HasCompactSupport (Complex.ofReal ∘ fun y ↦ (1 - χ y) * θ y) :=
    (θ.hasCompactSupport.mono fun y hy h ↦ hy (by simp [h])).comp_left Complex.ofReal_zero
  have hχ₂c : HasCompactSupport (Complex.ofReal ∘ χ₂) :=
    χ₂.hasCompactSupport.comp_left Complex.ofReal_zero
  set κs : 𝓢(E, ℂ) := hκc.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub χ.contDiff).mul θ.contDiff))
  set χ₂s : 𝓢(E, ℂ) := hχ₂c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp χ₂.contDiff)
  have hκs : (κs : E → ℂ) = Complex.ofReal ∘ fun y ↦ (1 - χ y) * θ y :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hχ₂s : (χ₂s : E → ℂ) = Complex.ofReal ∘ χ₂ :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  -- `1 - χ` vanishes on `V`, which contains the support of `χ₂`.
  have h₁ : tsupport κs ⊆ Vᶜ := closure_minimal
    (fun y hy hyV ↦ hy (by simp [hκs, show χ y = 1 from hVχ hyV])) hV.isClosed_compl
  have h₂ : tsupport χ₂s ⊆ V := by
    rw [hχ₂s]
    exact (tsupport_comp_subset Complex.ofReal_zero _).trans hχ₂V
  refine ⟨κs, χ₂s, hκs ▸ hκc, hχ₂s ▸ hχ₂c, Disjoint.mono h₁ h₂ disjoint_compl_left,
    fun y ↦ by simp [hκs], fun y hy ↦ by simp [hχ₂s, hχ₂φ.self_of_nhdsSet y hy]⟩

end OpenPartialHomeomorph
