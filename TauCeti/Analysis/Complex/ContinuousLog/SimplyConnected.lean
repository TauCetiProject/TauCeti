/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Analysis.Complex.ContinuousLog.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Continuous logarithms on embedded simply connected spaces

A zero-free continuous complex-valued function on the range of an embedding of a simply connected,
locally path-connected space has a continuous logarithm there
(`TauCeti.hasContinuousLogOn_range_of_isEmbedding`): Mathlib's
`Complex.exists_continuousOn_eqOn_exp_comp` gives a logarithm on the source, which descends to the
range because the embedding is a homeomorphism onto it.

The case of a simple arc is in `TauCeti.Analysis.Complex.ContinuousLog.Path`.
-/

public section

open Function Set Topology

namespace TauCeti

/-- **A zero-free continuous function on an embedded simply connected space has a continuous
logarithm.** Let `f` be an embedding of a simply connected, locally path-connected space. If `g` is
continuous and nonzero on `range f`, then there is a function continuous on `range f` whose
exponential is `g` there. -/
theorem hasContinuousLogOn_range_of_isEmbedding {X Z : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [TopologicalSpace Z] {f : X → Z}
    {g : Z → ℂ} (hf : IsEmbedding f) (hg : ContinuousOn g (range f))
    (hzero : ∀ z ∈ range f, g z ≠ 0) : HasContinuousLogOn g (range f) := by
  obtain ⟨h, hh, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := univ)
    (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace isOpen_univ
    (hg.comp_continuous hf.continuous mem_range_self).continuousOn
    (by rintro ⟨x, -, hx⟩; exact hzero _ (mem_range_self x) hx)
  have hinv {z : Z} (hz : z ∈ range f) : f (invFun f z) = z := invFun_eq hz
  refine hasContinuousLogOn_iff.2 ⟨h ∘ invFun f, ?_, fun z hz ↦ ?_⟩
  · exact (continuousOn_univ.1 hh).comp_continuousOn
      (hf.isInducing.continuousOn_iff.2 (continuousOn_id.congr fun z hz ↦ hinv hz))
  · have := hexp (mem_univ (invFun f z))
    simpa [hinv hz] using this

end TauCeti
