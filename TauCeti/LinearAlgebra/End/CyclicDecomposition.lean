/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic

import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.Polynomial.QuotientSpan

/-!
# Endomorphisms with prescribed cyclic factors

An endomorphism `g` of an `R`-module `V` makes `V` an `R[X]`-module `Module.AEval' g`, on which `X`
acts by `g`. Over a nontrivial commutative ring, every finite product of cyclic modules
`R[X] ⧸ (p i)` with `p i` monic arises in this way from an endomorphism of any free module of finite
rank equal to the sum of the degrees of the `p i`.

## Main results

* `TauCeti.exists_end_linearEquiv_pi_quotient_iff`: for finitely many monic polynomials `p i`, the
  product of the modules `R[X] ⧸ (p i)` is the module of an endomorphism of a free module `V` of
  finite rank exactly when the degrees of the `p i` add up to the rank of `V`.

## References

* C. Defant, Axiom's formalization of Stanley's *Enumerative Combinatorics* in Lean 4,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the construction of the endomorphism follows
  `exists_orbitType_eq` in `FiniteFieldMatrix/OrbitType.lean`.
-/

public section

open Module Polynomial

namespace TauCeti

/-- **Endomorphisms with prescribed cyclic factors.** Let `V` be a free module of finite rank over a
nontrivial commutative ring `R`, and let `p i` be finitely many monic polynomials. The product of
the modules `R[X] ⧸ (p i)` is isomorphic to `V`, with `X` acting by some endomorphism, exactly when
the degrees of the `p i` add up to the rank of `V`. -/
theorem exists_end_linearEquiv_pi_quotient_iff {R V ι : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V] [Fintype ι] {p : ι → R[X]}
    (hp : ∀ i, (p i).Monic) :
    (∃ g : Module.End R V, Nonempty (AEval' g ≃ₗ[R[X]] ∀ i, R[X] ⧸ Ideal.span {p i})) ↔
      ∑ i, (p i).natDegree = finrank R V := by
  have (i : ι) : Module.Finite R (R[X] ⧸ Ideal.span {p i}) := (hp i).finite_quotient
  have (i : ι) : Module.Free R (R[X] ⧸ Ideal.span {p i}) := (hp i).free_quotient
  rw [← finrank_pi_quotient_span_eq_sum_natDegree hp]
  constructor
  · rintro ⟨g, ⟨e⟩⟩
    exact ((AEval'.of g).trans (e.restrictScalars R)).finrank_eq.symm
  · intro h
    -- Transport the multiplication by `X` along an `R`-linear isomorphism.
    let e : V ≃ₗ[R] ∀ i, R[X] ⧸ Ideal.span {p i} := LinearEquiv.ofFinrankEq _ _ h.symm
    exact ⟨e.symm.conj (Algebra.lsmul R R _ (X : R[X])), ⟨LinearEquiv.ofAEval _ e fun v ↦ by
      simp [LinearEquiv.conj_apply]⟩⟩

end TauCeti
