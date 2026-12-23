/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.CyclicTrace

/-!
# Twisted traces of Kronecker products of iterates

Let `ω` be an endomorphism of a monoid `H`, let `G v` for `v : J` be finitely many matrix
representations of `H`, and let `I` be a finite set in bijection with `Fin k × J`. The Kronecker
product over `I` of the matrices `G v (ω^[t] δ)` at `(t, v)` is the tensor product of the `k` twists
by `ω^[t]` of the representation `⊗ G v`. If `ω^[k] = 1`, the cyclic shift of the factors
intertwines it with its composite with `ω`, and the trace of the shift times this matrix is the
character of `⊗ G v` at the twisted norm of `δ`.

For an extension of number fields of degree `k` with cyclic Galois group, unramified at the infinite
places, `J` and `I` are the infinite places of the two fields, and this computes the twisted
character of the base change of a weight.

## Main results

* `Matrix.exists_mul_kroneckerPi_iterate`: the intertwining matrix and its twisted trace.

## Provenance

Adapted from `New.exists_trace_mul_weightRep_eq_of_twistedNorm_eq` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), generalized from
the weights of unitary groups to families of matrix representations of a monoid.
-/

public section

open Function

namespace Matrix

variable {R H I J : Type*} [CommSemiring R] {X : J → Type*}

/-- Families indexed by `I` are `k`-tuples of families indexed by `J`, if `u ↦ (i u, p u)` is a
bijection from `I` to `Fin k × J`. -/
private noncomputable def piEquivTuple {k : ℕ} (p : I → J) (i : I → Fin k)
    (h : Bijective fun u ↦ (i u, p u)) : (∀ u, X (p u)) ≃ (Fin k → ∀ v, X v) :=
  (Equiv.piCongrLeft (fun q : Fin k × J ↦ X q.2) (Equiv.ofBijective _ h)).trans
    { toFun f t v := f (t, v)
      invFun g q := g q.1 q.2 }

private theorem piEquivTuple_apply {k : ℕ} (p : I → J) (i : I → Fin k)
    (h : Bijective fun u ↦ (i u, p u)) (x : ∀ u, X (p u)) (u : I) :
    piEquivTuple p i h x (i u) (p u) = x u :=
  Equiv.piCongrLeft_apply_apply (fun q : Fin k × J ↦ X q.2) (Equiv.ofBijective _ h) x u

/-- The Kronecker product over `I`, reindexed as a Kronecker product over `Fin k` of Kronecker
products over `J`. -/
private theorem kroneckerPi_eq_submatrix [Fintype I] [Fintype J] {k : ℕ} (p : I → J) (i : I → Fin k)
    (h : Bijective fun u ↦ (i u, p u)) (B : Fin k → ∀ v, Matrix (X v) (X v) R) :
    kroneckerPi (fun u ↦ B (i u) (p u)) =
      (kroneckerPi fun t ↦ kroneckerPi (B t)).submatrix (piEquivTuple p i h)
        (piEquivTuple p i h) := by
  ext x y
  simp only [submatrix_apply, kroneckerPi_apply]
  rw [← Fintype.prod_prod_type', ← (Equiv.ofBijective _ h).prod_comp]
  simp only [Equiv.ofBijective_apply, piEquivTuple_apply]

variable [Monoid H] [Fintype J] [DecidableEq J] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- The Kronecker product of finitely many matrix representations of a monoid. -/
private def kroneckerPiHom (G : ∀ v, H →* Matrix (X v) (X v) R) :
    H →* Matrix (∀ v, X v) (∀ v, X v) R where
  toFun δ := kroneckerPi fun v ↦ G v δ
  map_one' := by simp [kroneckerPi_one]
  map_mul' δ ε := by simp only [map_mul, kroneckerPi_mul]

/-- **The twisted trace of a Kronecker product of iterates.** Let `G v` be matrix representations of
a monoid `H` and `ω` an endomorphism of `H`, and let `u ↦ (i u, p u)` be a bijection from `I` to
`Fin k × J`. Let `ρ δ` be the Kronecker product over `u : I` of the matrices
`G (p u) (ω^[i u] δ)`. There is a matrix `S` with `S * ρ δ = ρ (ω δ) * S` if `ω^[k] δ = δ`, such
that the trace of `S * ρ δ` is that of the Kronecker product over `v : J` of the matrices
`G v (δ * ω δ * ⋯ * ω^[k - 1] δ)`. -/
theorem exists_mul_kroneckerPi_iterate [Fintype I] [DecidableEq I] {k : ℕ} [NeZero k] (p : I → J)
    (i : I → Fin k) (h : Bijective fun u ↦ (i u, p u)) (G : ∀ v, H →* Matrix (X v) (X v) R)
    (ω : H →* H) :
    ∃ S : Matrix (∀ u, X (p u)) (∀ u, X (p u)) R,
      (∀ δ, ω^[k] δ = δ →
        S * kroneckerPi (fun u ↦ G (p u) (ω^[i u] δ)) =
          kroneckerPi (fun u ↦ G (p u) (ω^[i u] (ω δ))) * S) ∧
      ∀ δ, (S * kroneckerPi (fun u ↦ G (p u) (ω^[i u] δ))).trace =
        (kroneckerPi fun v ↦ G v (ω.twistedNorm k δ)).trace := by
  -- After reindexing, `S` is the cyclic shift of the `k` factors `⊗ G v`.
  let A := piEquivTuple (X := X) p i h
  have hρ (δ : H) : kroneckerPi (fun u ↦ G (p u) (ω^[i u] δ)) =
      (kroneckerPi fun t : Fin k ↦ kroneckerPiHom G (ω^[t] δ)).submatrix A A :=
    kroneckerPi_eq_submatrix p i h fun t v ↦ G v (ω^[t] δ)
  refine ⟨(permMatrixHom (Equiv.piCongrLeft' (fun _ ↦ ∀ v, X v) (finRotate k).symm)).submatrix A A,
    fun δ hδ ↦ ?_, fun δ ↦ ?_⟩
  · rw [hρ, hρ, submatrix_mul_equiv, submatrix_mul_equiv,
      permMatrixHom_finRotate_mul_kroneckerPi_iterate ω (kroneckerPiHom G) hδ]
  · -- Reindexing does not change the trace, and `kroneckerPiHom G` is the character on the right.
    rw [hρ, submatrix_mul_equiv]
    exact (A.sum_comp fun x ↦ diag _ x).trans
      (trace_permMatrixHom_finRotate_mul_kroneckerPi_iterate ω (kroneckerPiHom G) δ)

end Matrix
