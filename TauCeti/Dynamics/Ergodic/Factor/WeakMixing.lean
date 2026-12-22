/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.Action.Mixing

/-!
# Weak mixing of maps passes to factors

A map `T` is weakly mixing when the action of its iterates `IterateMulAct T` is weakly mixing,
that is, when the diagonal action on `(X × X, μ × μ)` is ergodic. For measurable `T` this is
ergodicity of the single map `Prod.map T T` (`TauCeti.weakMixingSMul_iterateMulAct_iff`). A
factor map `π` from `T` to `S` gives the factor map `Prod.map π π` from `Prod.map T T` to
`Prod.map S S` (`TauCeti.IsFactorMap.prodMap`), so weak mixing passes to factors whose map is
measurable (`TauCeti.IsFactorMap.weakMixingSMul_iterateMulAct`) and is invariant under isomorphism
mod 0 (`TauCeti.IsIsomorphicModNull.weakMixingSMul_iterateMulAct_iff`).
-/

public section

open MeasureTheory

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {π : X → Y} {T : X → X} {S : Y → Y}

/-- **Weak mixing passes to factors.** A factor of a weakly mixing measurable map, whose map is
measurable, is weakly mixing. -/
theorem IsFactorMap.weakMixingSMul_iterateMulAct [SFinite μ] (h : IsFactorMap π T S μ ν)
    (hT : Measurable T) (hS : Measurable S) (hw : WeakMixingSMul (IterateMulAct T) X μ) :
    WeakMixingSMul (IterateMulAct S) Y ν := by
  rw [weakMixingSMul_iterateMulAct_iff hT] at hw
  rw [weakMixingSMul_iterateMulAct_iff hS]
  exact (h.prodMap h).ergodic hw (hS.prodMap hS)

/-- **Weak mixing is invariant under isomorphism mod 0** of measurable systems. -/
theorem IsIsomorphicModNull.weakMixingSMul_iterateMulAct_iff [SFinite μ] [SFinite ν]
    (h : IsIsomorphicModNull T μ S ν) (hTm : Measurable T) (hSm : Measurable S) :
    WeakMixingSMul (IterateMulAct T) X μ ↔ WeakMixingSMul (IterateMulAct S) Y ν := by
  obtain ⟨e⟩ := isIsomorphicModNull_iff_nonempty.1 h
  exact ⟨e.isFactorMap.weakMixingSMul_iterateMulAct hTm hSm,
    e.isFactorMap_invFun.weakMixingSMul_iterateMulAct hSm hTm⟩

end TauCeti
