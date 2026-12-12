/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Local

/-!
# Local Sobolev membership through global weak derivatives

A function into a real normed space belongs to `W^{k,p}` on every relatively compact open
subdomain of `Ω` if and only if it and all its weak directional derivatives through order `k`
are locally `Lᵖ` on `Ω`. No completeness assumption on the codomain is needed: either side
forces it, even when `Ω` is empty. The derivatives on the right are single functions defined
on all of `E` that are weak derivatives on `Ω`. Thus the criterion glues independently chosen
derivatives from subdomains; it does not assume their compatibility in advance. It applies to
every order, every exponent, and arbitrary Borel measures on finite-dimensional real normed
spaces.

The Sobolev criterion applies the single-derivative locality criterion from
`TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Local` separately to every required order and tuple
of directions.

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.1 (local weak derivatives).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §2.5.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure E} {Ω : Opens E} {u : E → X} {p : ℝ≥0∞}

/-- Sobolev membership of order `k` on every relatively compact open subdomain is equivalent
to local `Lᵖ` membership of the function on `Ω` together with, for each order through `k` and
each tuple of directions, a single representative defined on `E` that is a weak derivative on `Ω`
and is locally `Lᵖ` on `Ω`. The equivalence includes order zero, empty domains and the exponent
infinity. -/
theorem forall_isCompact_closure_memWkp_iff {k : ℕ} :
    (∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
      MemWkp k p V u μ) ↔
    MemLpLoc p Ω u μ ∧ ∀ n ≤ k, ∀ v : Fin n → E,
      ∃ g : E → X, MemLpLoc p Ω g μ ∧ HasWeakIteratedLineDerivOn μ Ω u g v := by
  constructor
  · intro h
    refine ⟨memLpLoc_of_forall_opens (fun V hVc hVΩ ↦
      ⟨u, (h V hVc hVΩ).memLp, Filter.EventuallyEq.rfl⟩), fun n hn v ↦ ?_⟩
    exact (exists_memLpLoc_hasWeakIteratedLineDerivOn_iff v).2 fun V hVc hVΩ ↦
      (h V hVc hVΩ).exists_hasWeakIteratedLineDerivOn hn v
  · rintro ⟨hu, hD⟩ V hVc hVΩ
    refine memWkp_iff.2 ⟨hu.memLp_restrict_of_isCompact_closure hVc hVΩ, fun n hn v ↦ ?_⟩
    obtain ⟨g, hg, hgv⟩ := hD n hn v
    exact ⟨g, hg.memLp_restrict_of_isCompact_closure hVc hVΩ,
      hgv.mono (subset_closure.trans hVΩ)⟩

end TauCeti
