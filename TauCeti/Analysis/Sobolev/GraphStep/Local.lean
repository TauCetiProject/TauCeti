/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Topology.Sets.Opens

/-!
# Global and local first-order Bochner Sobolev classes

For Banach-valued functions on a finite-dimensional real domain, the order-one condition
`TauCeti.MemWkp 1 p Ω u μ` is equivalent to having a weak Fréchet derivative in `Lᵖ(Ω)`.
The directional derivatives are assembled using a finite basis of the domain; no finite
dimension assumption is made on the fibre.

Consequently, a function belongs to `TauCeti.MemW1pLoc p Ω` exactly when it belongs to
`TauCeti.MemWkp 1 p W` on every open subdomain `W` whose closure is compact and contained in
`Ω`. This compares the global iterated weak-derivative description with the local first-order
class, including the exponent infinity and arbitrary Borel measures.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.5 (weak derivatives of Bochner functions).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure E} {p : ℝ≥0∞}
  {Ω : Opens E} {u : E → X}

/-- A global Sobolev function of positive order is locally first-order Sobolev on its domain. -/
theorem MemWkp.memW1pLoc [FiniteDimensional ℝ E] [OpensMeasurableSpace E] {k : ℕ}
    (hu : MemWkp k p Ω u μ) (hk : 1 ≤ k) :
    MemW1pLoc p Ω u μ := by
  obtain ⟨hup, D, hD, hDp⟩ := memWkp_one_iff_exists_hasWeakFDerivOn.1 (hu.of_le hk)
  exact memW1pLoc_iff.2 ⟨hup.memLpLoc, D, hD, hDp.memLpLoc⟩

/-- A local first-order Sobolev function is globally first-order Sobolev on each relatively
compact open subdomain. -/
theorem MemW1pLoc.memWkp_one (hu : MemW1pLoc p Ω u μ) {W : Opens E}
    (hWc : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    MemWkp 1 p W u μ := by
  obtain ⟨D, hD, hDp⟩ := hu.exists_hasWeakFDerivOn
  exact (hD.mono (subset_closure.trans hWΩ)).memWkp_one
    (hu.memLpLoc.memLp_restrict_of_isCompact_closure hWc hWΩ)
    (hDp.memLp_restrict_of_isCompact_closure hWc hWΩ)

/-- Local first-order Sobolev membership is equivalent to global first-order membership on
every relatively compact open subdomain. This holds for arbitrary Banach fibres and includes
`p = ∞`. -/
theorem memW1pLoc_iff_forall_memWkp_one [FiniteDimensional ℝ E] [BorelSpace E] :
    MemW1pLoc p Ω u μ ↔ ∀ W : Opens E, IsCompact (closure (W : Set E)) →
      closure (W : Set E) ⊆ Ω → MemWkp 1 p W u μ := by
  refine ⟨fun hu W hWc hWΩ => hu.memWkp_one hWc hWΩ, fun h => ?_⟩
  -- The empty subdomain retains the completeness requirement even when `Ω` is empty.
  have hbot : MemWkp 1 p ⊥ u μ := h ⊥ (by simp) (by simp)
  obtain ⟨_, _, hzero⟩ := hbot.exists_hasWeakIteratedLineDerivOn (n := 0) (by omega) Fin.elim0
  have := hzero.completeSpace
  refine memW1pLoc_iff_locally.2 fun x hx => ?_
  obtain ⟨W, hxW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure
    isCompact_singleton (singleton_subset_iff.2 hx)
  exact ⟨W, hxW rfl, subset_closure.trans hWΩ, (h W hWc hWΩ).memW1pLoc le_rfl⟩

end TauCeti
