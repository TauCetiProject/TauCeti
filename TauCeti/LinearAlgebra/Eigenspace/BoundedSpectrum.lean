/-
Copyright (c) 2026 Jin-Cheng Guu, Leonardo Rastelli and Fedor K. Popov.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu, Leonardo Rastelli, Fedor K. Popov
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Eigenspace.Separation

/-!
# Lower-bounded spectral decompositions of a complex endomorphism

An endomorphism `T` of a complex vector space `M` has a *lower-bounded spectral decomposition*
of exponent `k : ℕ∞` when `M` is the internal direct sum of the generalized eigenspaces
`T.genEigenspace α k`, each of these is finite-dimensional, and the real parts of the scalars
whose piece is nonzero are bounded below. Exponent `1` gives actual eigenspaces and exponent
`⊤` gives maximal generalized eigenspaces; neither finiteness nor boundedness above is asserted,
so the set of eigenvalues may be infinite and unbounded above.

Such a decomposition is detected by any witnessing family: if some internal family `W` lies
piecewise inside the generalized eigenspaces and has finite-dimensional pieces with real parts
bounded below, then `W` is already the full family of generalized eigenspaces.

A real-part lower bound also truncates the family in every coset `α + ℤ`, which is the form in
which lower boundedness is used for modules over a vertex operator algebra.

## Main definitions

* `TauCeti.HasLowerBoundedSpectralDecomposition`: the condition above.

## Main results

* `TauCeti.hasLowerBoundedSpectralDecomposition_iff_exists_isInternal`: a witnessing internal
  family inside the generalized eigenspaces suffices.
* `TauCeti.exists_add_eq_bot_of_bddBelow`: a real-part lower bound truncates the family below
  in each coset `α + ℤ`.

## References

The conditions are those of Fedor Popov and Leonardo Rastelli, *Vertex Operator Algebras in
Lean*, v1.1, Definitions 12.5 and 12.8, printed pages 574 and 577–579. The original book credits
Claude (Anthropic). Their Apache-2.0 formalization is
[jcguu95/Lean_VOA](https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1),
a maintained fork of [Fedor-Popov/Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA); the
internal finite-dimensional pieces and the single global real-part bound are the fields of
`OrdVModule` in
[WeakModule.lean](https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Modules/Modules/WeakModule.lean)
and of `LogVModule` in
[LogVModule.lean](https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Modules/Modules/LogVModule.lean).
We deeply thank the original authors for their work. Tau Ceti integration aided by Muse Spark,
Codex, and Claude.
-/

public section

namespace TauCeti

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- `M` is the internal direct sum of the generalized eigenspaces of `T` of exponent `k`, each
of them is finite-dimensional, and the real parts of the scalars that occur are bounded below.
Exponent `1` gives actual eigenspaces and exponent `⊤` gives maximal generalized eigenspaces. -/
structure HasLowerBoundedSpectralDecomposition (T : Module.End ℂ M) (k : ℕ∞) : Prop where
  /-- Every vector has a unique finite-support decomposition in the generalized eigenspaces. -/
  isInternal : DirectSum.IsInternal (fun α ↦ T.genEigenspace α k)
  /-- Every generalized eigenspace of exponent `k` is finite-dimensional. -/
  finiteDimensional (α : ℂ) : FiniteDimensional ℂ (T.genEigenspace α k)
  /-- The real parts of the scalars with a nonzero piece are bounded below. -/
  bddBelow : BddBelow (Complex.re '' {α : ℂ | T.genEigenspace α k ≠ ⊥})

/-- Equivalently, some internal family `W` with `W α ≤ T.genEigenspace α k` has
finite-dimensional pieces and real parts bounded below. -/
theorem hasLowerBoundedSpectralDecomposition_iff_exists_isInternal (T : Module.End ℂ M)
    (k : ℕ∞) :
    HasLowerBoundedSpectralDecomposition T k ↔
      ∃ W : ℂ → Submodule ℂ M, DirectSum.IsInternal W ∧
        (∀ α, W α ≤ T.genEigenspace α k) ∧
        (∀ α, FiniteDimensional ℂ (W α)) ∧ BddBelow (Complex.re '' {α : ℂ | W α ≠ ⊥}) := by
  constructor
  · intro h
    exact ⟨_, h.isInternal, fun _ ↦ le_rfl, h.finiteDimensional, h.bddBelow⟩
  · rintro ⟨W, hI, hW, hfin, hbound⟩
    have hEq : W = fun α ↦ T.genEigenspace α k := by
      funext α
      exact (T.genEigenspace_eq_of_iSup_eq_top hW hI.submodule_iSup_eq_top
        Function.injective_id α).symm
    rw [hEq] at hI hfin hbound
    exact ⟨hI, hfin, hbound⟩

/-- A real-part lower bound on the scalars with a nonzero piece truncates the family below in
every coset `α + ℤ`. -/
theorem exists_add_eq_bot_of_bddBelow (W : ℂ → Submodule ℂ M)
    (h : BddBelow (Complex.re '' {α : ℂ | W α ≠ ⊥})) (α : ℂ) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → W (α + n) = ⊥ := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨n₀, hn₀⟩ := exists_int_lt (b - α.re)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  by_contra hne
  have hbound := hb ⟨α + n, hne, rfl⟩
  have hn' : (n : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn
  have hre : (α + (n : ℂ)).re = α.re + (n : ℝ) := by simp
  rw [hre] at hbound
  linarith

end TauCeti
