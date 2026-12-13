/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Topology.Algebra.Support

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
  obtain ⟨χ, -, hχφ, hψχ⟩ := φ.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤)
    (W := {y | ψ y = 1}) hφψ
  exact ⟨χ, hχφ,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he
      fun _ hy ↦ Set.mem_ofPred.1 (subset_of_mem_nhdsSet hψχ hy),
    (disjoint_tsupport_complexCutoffPullback_one_sub he hψχ).symm⟩

omit [ChartedSpace E M] [T2Space M] in
/-- **Separated Schwartz cutoffs on a chart target.** If `χ = 1` near the support of `φ`, then for
every cutoff `θ` the compactly supported Schwartz function `κ = (1 - χ) θ` and some compactly
supported Schwartz cutoff `χ₂` equal to `1` on the support of `φ` have disjoint supports. -/
theorem exists_disjoint_tsupport_schwartzMap {φ χ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1) :
    ∃ κ χ₂ : 𝓢(E, ℂ), HasCompactSupport κ ∧ HasCompactSupport χ₂ ∧
      Disjoint (tsupport κ) (tsupport χ₂) ∧ (∀ y, κ y = ((1 - χ y) * θ y : ℝ)) ∧
      ∀ y ∈ tsupport φ, χ₂ y = 1 := by
  obtain ⟨χ₂, -, hχ₂φ, hχχ₂⟩ := φ.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤)
    (W := {y | χ y = 1}) hχφ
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
  refine ⟨κs, χ₂s, hκs ▸ hκc, hχ₂s ▸ hχ₂c, ?_,
    fun y ↦ by simp [hκs], fun y hy ↦ by simp [hχ₂s, hχ₂φ.self_of_nhdsSet y hy]⟩
  -- The factor `1 - χ` vanishes near the support of the inner cutoff.
  rw [hχ₂s, disjoint_comm]
  refine Disjoint.mono_left (tsupport_comp_subset Complex.ofReal_zero _)
    (TauCeti.disjoint_tsupport_iff_eventuallyEq.2 ?_)
  filter_upwards [hχχ₂] with y hy
  simp [hκs, Set.mem_ofPred.1 hy]

end OpenPartialHomeomorph
