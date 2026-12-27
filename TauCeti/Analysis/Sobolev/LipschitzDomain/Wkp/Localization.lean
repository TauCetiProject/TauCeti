/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Convergence
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-!
# Reduction of local Sobolev statements to bounded Lipschitz domains

Many facts about Sobolev functions, such as the Sobolev embeddings, hold up to the boundary on
bounded Lipschitz domains. Every point of an open set `Ω` has a neighbourhood that is a bounded
Lipschitz domain with compact closure in `Ω`, namely a ball. Therefore membership in `W^{k,p}` on
the open sets with compact closure in `Ω`, and convergence in `W^{k,p}_loc(Ω)`, need to be checked
on such domains only.

The tangential model of a Lipschitz domain is a hyperplane of the ambient space `E`, so `E` is
assumed to have positive dimension.

## Main results

* `TauCeti.memWkp_of_forall_isLipschitzDomain`: membership in `W^{k,p}(W)` for an open `W` with
  compact closure in `Ω`.
* `TauCeti.tendstoWkpLoc_of_forall_isLipschitzDomain`: convergence in `W^{k,p}_loc(Ω)`.
-/

public section

open Bornology Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] {k : ℕ} {p : ℝ≥0∞} {Ω W : Opens E} {l : Filter ι} {μ : Measure E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every point of an open set of a space of positive dimension lies in a bounded Lipschitz domain
with compact closure in the open set. -/
private theorem exists_isLipschitzDomain_of_finrank_pos (hE : 0 < finrank ℝ E) {x : E}
    (hx : x ∈ Ω) : ∃ (ν : E) (V : Opens E), x ∈ V ∧ (V : Set E).IsLipschitzDomain (ℝ ∙ ν)ᗮ ∧
      IsBounded (V : Set E) ∧ IsCompact (closure (V : Set E)) ∧ closure (V : Set E) ⊆ Ω := by
  have := Module.nontrivial_of_finrank_pos hE
  obtain ⟨ν, hν⟩ := exists_norm_eq E zero_le_one
  exact ⟨ν, exists_isLipschitzDomain_isCompact_closure_subset hν hx⟩

/-- **Local membership in `W^{k,p}` can be checked on bounded Lipschitz domains.** Let `E` have
positive dimension. If `u ∈ W^{k,p}(V; X)` for every bounded Lipschitz domain `V` with compact
closure in `Ω`, then `u ∈ W^{k,p}(W; X)` for every open `W` with compact closure in `Ω`. -/
theorem memWkp_of_forall_isLipschitzDomain (hE : 0 < finrank ℝ E) {u : E → X}
    (h : ∀ (ν : E) (V : Opens E), (V : Set E).IsLipschitzDomain (ℝ ∙ ν)ᗮ →
      IsBounded (V : Set E) → IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
        MemWkp k p V u μ)
    (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    MemWkp k p W u μ :=
  memWkp_of_forall_mem_closure hW fun _ hx =>
    let ⟨ν, V, hxV, hVL, hVb, hV, hVΩ⟩ := exists_isLipschitzDomain_of_finrank_pos hE (hWΩ hx)
    ⟨V, hxV, h ν V hVL hVb hV hVΩ⟩

/-- **Convergence in `W^{k,p}_loc` can be checked on bounded Lipschitz domains.** Let `E` have
positive dimension and let `1 ≤ p`. If `u i → u₀` in `W^{k,p}(V; X)` for every bounded Lipschitz
domain `V` with compact closure in `Ω`, then `u i → u₀` in `W^{k,p}_loc(Ω; X)`. -/
theorem tendstoWkpLoc_of_forall_isLipschitzDomain (hE : 0 < finrank ℝ E)
    (hp : 1 ≤ p) {u : ι → E → X} {u₀ : E → X}
    (h : ∀ (ν : E) (V : Opens E), (V : Set E).IsLipschitzDomain (ℝ ∙ ν)ᗮ →
      IsBounded (V : Set E) → IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
        TendstoWkp k p V u u₀ l μ) :
    TendstoWkpLoc k p Ω u u₀ l μ :=
  tendstoWkpLoc_of_forall_mem hp fun _ hx =>
    let ⟨ν, V, hxV, hVL, hVb, hV, hVΩ⟩ := exists_isLipschitzDomain_of_finrank_pos hE hx
    ⟨V, hxV, h ν V hVL hVb hV hVΩ⟩

end TauCeti
