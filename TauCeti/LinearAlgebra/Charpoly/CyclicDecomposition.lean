/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.LinearAlgebra.Charpoly.Pi
import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.AdjoinRoot.Charpoly
import TauCeti.RingTheory.Polynomial.QuotientSpan

/-!
# Endomorphisms with a decomposition into cyclic modules

An endomorphism `g` of a finite free `R`-module `M` makes `M` an `R[X]`-module `Module.AEval' g`, on
which `X` acts by `g`. If this module is a finite product of cyclic modules `R[X] ⧸ (q j)` with
`q j` monic, then the characteristic polynomial of `g` is the product of the `q j`. This holds over
every commutative ring `R`: on the factor `R[X] ⧸ (q j)`, which is `AdjoinRoot (q j)`, the variable
`X` acts by multiplication by the adjoined root, with characteristic polynomial `q j`
(`AdjoinRoot.charpoly_lmul_root`).

Conversely, over a nontrivial commutative ring, every finite product of modules `R[X] ⧸ (p i)` with
`p i` monic arises in this way from an endomorphism of any free module whose rank is the sum of the
degrees of the `p i`.

## Main results

* `Module.AEval'.charpoly_eq_prod_of_linearEquiv`: if `Module.AEval' g` is a finite product
  of modules `R[X] ⧸ (q j)` with `q j` monic, then the characteristic polynomial of `g` is
  `∏ j, q j`.
* `TauCeti.exists_end_linearEquiv_pi_quotient_iff`: for finitely many monic polynomials `p i`, the
  product of the modules `R[X] ⧸ (p i)` is the module of an endomorphism of a free module `V` of
  finite rank exactly when the degrees of the `p i` add up to the rank of `V`.

## References

* C. Defant, Axiom's formalization of Stanley's *Enumerative Combinatorics* in Lean 4,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `FiniteFieldMatrix/OrbitType.lean` also proves,
  for matrices over a field, the formula from such a decomposition
  (`charpoly_eq_prod_of_linearEquiv`). The construction of an endomorphism with prescribed cyclic
  factors follows `exists_orbitType_eq` in the same file.
-/

public section

open Module Polynomial

namespace Module.AEval'

/-- Let `g` be an endomorphism of a finite free `R`-module `M`. If `M`, as an `R[X]`-module through
`g`, is a finite product of modules `R[X] ⧸ (q j)` with `q j` monic, then the characteristic
polynomial of `g` is the product of the `q j`. -/
theorem charpoly_eq_prod_of_linearEquiv {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [Fintype ι] {g : Module.End R M} {q : ι → R[X]}
    (hq : ∀ j, (q j).Monic) (φ : AEval' g ≃ₗ[R[X]] ∀ j, R[X] ⧸ Ideal.span {q j}) :
    g.charpoly = ∏ j, q j := by
  have (j : ι) : Module.Free R (R[X] ⧸ Ideal.span {q j}) := (hq j).free_quotient
  have (j : ι) : Module.Finite R (R[X] ⧸ Ideal.span {q j}) := (hq j).finite_quotient
  have : Module.Free R (AEval' g) := .of_equiv (AEval'.of g)
  have : Module.Finite R (AEval' g) := .equiv (AEval'.of g)
  have hs : Algebra.lsmul R R M g = g := LinearMap.ext fun x ↦ by
    rw [Algebra.lsmul_apply, Module.End.smul_def]
  -- Conjugating by `AEval'.of g` turns `g` into the action of `X`, which `φ` makes coordinatewise.
  have hg : (AEval'.of g).conj g = Algebra.lsmul R R (AEval' g) (X : R[X]) := by
    rw [← AEval.conj_aeval_eq_lsmul g X, aeval_X, hs]
  rw [← LinearEquiv.charpoly_conj (AEval'.of g), hg,
    ← LinearEquiv.charpoly_conj (φ.restrictScalars R), φ.conj_lsmul_eq_piMap,
    LinearMap.charpoly_piMap]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have := (hq j).free_adjoinRoot
  have := (hq j).finite_adjoinRoot
  -- The action of `X` on `R[X] ⧸ (q j)` is multiplication by the class of `X`, which is by
  -- definition the root of `AdjoinRoot (q j)`.
  have hX : Algebra.lsmul R R (R[X] ⧸ Ideal.span {q j}) (X : R[X]) =
      Algebra.lmul R (AdjoinRoot (q j)) (AdjoinRoot.root (q j)) :=
    LinearMap.ext fun x ↦ Algebra.smul_def (X : R[X]) x
  exact (congrArg LinearMap.charpoly hX).trans (AdjoinRoot.charpoly_lmul_root (hq j))

end Module.AEval'

/-- **Endomorphisms with prescribed cyclic factors.** Let `V` be a free module of finite rank over a
nontrivial commutative ring `R`, and let `p i` be finitely many monic polynomials. The product of
the modules `R[X] ⧸ (p i)` is isomorphic to `V`, with `X` acting by some endomorphism, exactly when
the degrees of the `p i` add up to the rank of `V`. -/
theorem TauCeti.exists_end_linearEquiv_pi_quotient_iff {R V ι : Type*} [CommRing R] [Nontrivial R]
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
