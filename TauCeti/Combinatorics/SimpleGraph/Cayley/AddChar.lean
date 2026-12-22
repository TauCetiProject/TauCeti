/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Combinatorics.SimpleGraph.Cayley.Basic
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# Characters are eigenvectors of Cayley graphs

Let `A` be a finite group and `S` a finite symmetric subset avoiding `0`, so that in
`SimpleGraph.addCayley S` the neighbours of `x` are the elements `x + s`, `s ∈ S`. For every
character `ψ` of `A` with values in a commutative semiring,
`(A ψ)(x) = ∑_{s ∈ S} ψ(x + s) = (∑_{s ∈ S} ψ(s)) ψ(x)`: this is the eigenvector equation for
the adjacency matrix with eigenvalue `∑_{s ∈ S} ψ(s)`, and `ψ` is an eigenvector when the
semiring is nontrivial (as `ψ 0 = 1`). For a finite commutative group the complex characters
form a basis of `A → ℂ` (`AddChar.complexBasis`), in which the adjacency matrix is diagonal;
hence its characteristic polynomial is the product of the factors `X - ∑_{s ∈ S} ψ(s)` over all
complex characters `ψ`.

## Main results

* `TauCeti.adjMatrix_addCayley_mulVec_addChar_eq`: every character `ψ : AddChar A R` satisfies
  the eigenvector equation for the adjacency matrix of `addCayley S` over `R`, with eigenvalue
  `∑_{s ∈ S} ψ(s)`; when `R` is nontrivial, `ψ` is an eigenvector.
* `TauCeti.adjMatrix_addCayley_mulVec_addChar`: over `ℂ`, the eigenvector statement together
  with the characteristic polynomial `∏_ψ (X - ∑_{s ∈ S} ψ(s))`.

The eigenvector computation is adapted from `ASGT/GraphSpectra/Families.lean`
(`adjMatrix_circulantGraph_mulVec_addChar`, for the circulant graph) of the project
`lean-ASGT` (https://github.com/bjbraams/lean-ASGT); the characteristic polynomial is new.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.9,
  p. 11.
* M. Krebs and A. Shaheen, *Expander Families and Cayley Graphs*, Oxford University Press (2011),
  Corollary 7.14, p. 193.
-/

public section

open Finset Matrix Polynomial SimpleGraph
open scoped Pointwise

namespace TauCeti

/-- **Characters are eigenvectors of Cayley graphs.** For a finite group, a symmetric `S`
avoiding `0` and a character `ψ` with values in a commutative semiring `R`, the vector `ψ`
satisfies the eigenvector equation for the adjacency matrix of `addCayley S` over `R`, with
eigenvalue `∑_{s ∈ S} ψ(s)`; when `R` is nontrivial, `ψ` is nonzero and so an eigenvector. -/
theorem adjMatrix_addCayley_mulVec_addChar_eq {A R : Type*} [AddGroup A] [Fintype A]
    [DecidableEq A] [CommSemiring R] {S : Finset A} (hS : -S = S)
    (h0 : (0 : A) ∉ S) (ψ : AddChar A R) :
    (addCayley (S : Set A)).adjMatrix R *ᵥ ⇑ψ = (∑ s ∈ S, ψ s) • ⇑ψ := by
  have hS' : -(S : Set A) = S := by rw [← Finset.coe_neg, hS]
  ext x
  simp only [mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul,
    addCayley_adj_iff_of_neg_eq hS' h0, Finset.mem_coe, Pi.smul_apply,
    smul_eq_mul]
  rw [← Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_nbij' (fun y ↦ -x + y) (fun s ↦ x + s) (fun y hy ↦ ?_) (fun s hs ↦ ?_)
    (fun y _ ↦ add_neg_cancel_left x y) (fun s _ ↦ neg_add_cancel_left x s) fun y _ ↦ ?_
  · simpa using hy
  · simpa using hs
  · rw [mul_comm, ← AddChar.map_add_eq_mul, add_neg_cancel_left]

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] {S : Finset A}

/-- **The spectrum of a Cayley graph of a commutative group.** For a finite commutative group, a
symmetric `S` avoiding `0` and a character `ψ`, the vector `ψ` is an eigenvector of the
adjacency matrix of `addCayley S` with eigenvalue `∑_{s ∈ S} ψ(s)`; the characteristic polynomial
is the product of the factors `X - ∑_{s ∈ S} ψ(s)` over all characters. -/
theorem adjMatrix_addCayley_mulVec_addChar (hS : -S = S) (h0 : (0 : A) ∉ S) :
    (∀ ψ : AddChar A ℂ,
        (addCayley (S : Set A)).adjMatrix ℂ *ᵥ ⇑ψ = (∑ s ∈ S, ψ s) • ⇑ψ) ∧
      ((addCayley (S : Set A)).adjMatrix ℂ).charpoly =
        ∏ ψ : AddChar A ℂ, (X - C (∑ s ∈ S, ψ s)) := by
  refine ⟨adjMatrix_addCayley_mulVec_addChar_eq hS h0, ?_⟩
  -- The characters form a basis of eigenvectors of the adjacency matrix.
  rw [← charpoly_mulVecLin]
  exact LinearMap.charpoly_eq_prod_of_apply_eq_smul (AddChar.complexBasis A) fun ψ ↦ by
    rw [AddChar.complexBasis_apply, mulVecLin_apply, adjMatrix_addCayley_mulVec_addChar_eq hS h0]

end TauCeti
