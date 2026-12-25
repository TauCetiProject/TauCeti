/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.DenseSpan

/-!
# Approximation in `Lᵖ` by functions from a given space

Let `1 ≤ p < ∞`, and let `𝒞` be a π-system that generates the σ-algebra and contains countably many
sets of finite measure covering the space. A vector space `V` of honest functions, not of classes
modulo null sets, approximates every `Lᵖ` function in the `Lᵖ` seminorm as soon as it contains, up
to null sets, the functions `𝟙_s c` for `s ∈ 𝒞` and for `c` in a set of constants with dense span.

This is the density of the span of these indicator classes in `Lᵖ`, in a form that keeps track of
representatives. It serves spaces whose elements carry more structure than their class, such as the
elementary integrands of a stochastic integral.

## Main results

* `MeasureTheory.MemLp.exists_mem_eLpNorm_sub_lt_of_isPiSystem`: the approximation theorem.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- Let `1 ≤ p < ∞`, let `𝒞` be a generating π-system with countably many sets of finite measure
that cover the space, and let `D` have dense span. A vector space `V` of functions that contains
each `𝟙_s c`, for `s ∈ 𝒞` and `c ∈ D`, up to a null set, approximates every `Lᵖ` function. -/
theorem MemLp.exists_mem_eLpNorm_sub_lt_of_isPiSystem {α 𝕜 E : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] {𝒞 : Set (Set α)} (h𝒞 : IsPiSystem 𝒞)
    (hgen : m = MeasurableSpace.generateFrom 𝒞) (S : μ.FiniteSpanningSetsIn 𝒞) (hp : p ≠ ∞)
    {D : Set E} (hD : (Submodule.span 𝕜 D).topologicalClosure = ⊤) {V : Submodule 𝕜 (α → E)}
    (hV : ∀ s ∈ 𝒞, ∀ c ∈ D, ∃ f ∈ V, f =ᵐ[μ] s.indicator fun _ ↦ c) {g : α → E}
    (hg : MemLp g p μ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ f ∈ V, eLpNorm (f - g) p μ < ε := by
  have hmem : hg.toLp g ∈ (Submodule.span 𝕜 {f : Lp E p μ | ∃ s ∈ 𝒞, ∃ (hs : MeasurableSet s)
      (hμs : μ s ≠ ∞), ∃ c ∈ D, indicatorConstLp p hs hμs c = f}).topologicalClosure := by
    rw [h𝒞.topologicalClosure_span_indicatorConstLp_eq_top hgen S hp hD]
    exact Submodule.mem_top
  obtain ⟨y, hy, hgy⟩ := EMetric.mem_closure_iff.1 hmem ε hε
  -- every element of the span has a representative in `V`
  suffices h : ∃ f ∈ V, f =ᵐ[μ] y by
    obtain ⟨f, hf, hfy⟩ := h
    refine ⟨f, hf, ?_⟩
    rw [edist_comm, Lp.edist_def] at hgy
    exact (eLpNorm_congr_ae (hfy.sub hg.coeFn_toLp.symm)).trans_lt hgy
  clear hgy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, hsm, hμs, c, hc, rfl⟩ := hy
    obtain ⟨f, hf, hfs⟩ := hV s hs c hc
    exact ⟨f, hf, hfs.trans indicatorConstLp_coeFn.symm⟩
  | zero => exact ⟨0, zero_mem V, (Lp.coeFn_zero E p μ).symm⟩
  | add y y' _ _ h h' =>
    obtain ⟨f, hf, hfy⟩ := h
    obtain ⟨f', hf', hfy'⟩ := h'
    exact ⟨f + f', add_mem hf hf', (hfy.add hfy').trans (Lp.coeFn_add y y').symm⟩
  | smul c y _ h =>
    obtain ⟨f, hf, hfy⟩ := h
    exact ⟨c • f, V.smul_mem c hf, (hfy.const_smul c).trans (Lp.coeFn_smul c y).symm⟩

end MeasureTheory
