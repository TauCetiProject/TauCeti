/-
Copyright (c) 2026 Jin-Cheng Guu, Leonardo Rastelli and Fedor K. Popov.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu, Leonardo Rastelli, Fedor K. Popov
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
public import TauCeti.LinearAlgebra.Eigenspace.BoundedSpectrum

/-!
# Ordinary complex modules as a lower-bounded spectral decomposition

For a weak module `B` over a complex vertex operator algebra, a lower-bounded spectral
decomposition of `B.L 0` at exponent `1` is the same thing as `B` being ordinary together with
a real-part lower bound on its weights. Ordinariness alone truncates the weights below in each
coset `α + ℤ`, which is weaker: the global bound is extra information, and it is retained here.

## Main results

* `TauCeti.HasLowerBoundedSpectralDecomposition.isOrdinary`: an exponent-`1` lower-bounded
  spectral decomposition of `B.L 0` makes `B` ordinary.
* `TauCeti.hasLowerBoundedSpectralDecomposition_one_iff`: it holds exactly when `B` is ordinary
  and the real parts of its weights are bounded below.

## References

The exponent-`1` class is `OrdVModule` of Fedor Popov and Leonardo Rastelli, *Vertex Operator
Algebras in Lean*, v1.1, Definition 12.5, printed page 574, formalized Apache-2.0 in
[WeakModule.lean](https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Modules/Modules/WeakModule.lean)
of [jcguu95/Lean_VOA](https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1),
a maintained fork of [Fedor-Popov/Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA). The
original book credits Claude (Anthropic). We deeply thank the original authors for their work.
Tau Ceti integration aided by Muse Spark, Codex, and Claude.
-/

public section

noncomputable section

namespace TauCeti

open scoped VertexOperator

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

namespace HasLowerBoundedSpectralDecomposition

/-- A weak module whose `L(0)` has a lower-bounded spectral decomposition at exponent `1` is
ordinary, with the same weight spaces. -/
theorem isOrdinary {A : VertexOperatorAlgebraAxioms ℂ V} {B : A.WeakModule M}
    (h : HasLowerBoundedSpectralDecomposition (B.L 0) 1) : B.IsOrdinary := by
  have hweight : B.weightSpace = fun α ↦ (B.L 0).genEigenspace α 1 :=
    funext B.weightSpace_def
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hweight] using h.isInternal.submodule_iSup_eq_top
  · intro α
    rw [FormalVertexAxioms.WeakModule.weightSpace_def]
    exact h.finiteDimensional α
  · exact exists_add_eq_bot_of_bddBelow B.weightSpace
      (by simpa only [hweight] using h.bddBelow)

end HasLowerBoundedSpectralDecomposition

/-- `B.L 0` has a lower-bounded spectral decomposition at exponent `1` exactly when `B` is
ordinary and the real parts of its weights are bounded below. -/
theorem hasLowerBoundedSpectralDecomposition_one_iff {A : VertexOperatorAlgebraAxioms ℂ V}
    (B : A.WeakModule M) :
    HasLowerBoundedSpectralDecomposition (B.L 0) 1 ↔
      B.IsOrdinary ∧ BddBelow (Complex.re '' {α : ℂ | B.weightSpace α ≠ ⊥}) := by
  classical
  have hweight : B.weightSpace = fun α ↦ (B.L 0).genEigenspace α 1 :=
    funext B.weightSpace_def
  constructor
  · intro h
    refine ⟨h.isOrdinary, ?_⟩
    simpa only [hweight] using h.bddBelow
  · rintro ⟨hB, hbound⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hweight] using hB.isInternal
    · intro α
      have hfin := hB.finiteDimensional_weightSpace α
      rw [FormalVertexAxioms.WeakModule.weightSpace_def] at hfin
      exact hfin
    · simpa only [hweight] using hbound

end TauCeti
