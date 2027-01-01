/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.Pi
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Realizing an integral tracial form by matrices

A tracial linear form on a finite product of matrix algebras over a commutative semiring of
characteristic zero is the trace of a matrix representation if its values on every diagonal matrix
unit are natural numbers. Empty blocks are allowed. Its value at one is the dimension of the
representation.
This includes dimension zero. The matrix representation repeats each Wedderburn block with
the multiplicity prescribed by the form. Both the input blocks and the output matrices may use
arbitrary finite index types.

## Main results

* `Matrix.exists_algHom_trace_eq_sum`: a finite family of matrix representations has a block sum,
  whose trace is the sum of the traces.
* `LinearMap.exists_algHom_trace_eq_pi_matrix` realizes the form by matrices indexed by any
  finite type whose cardinality is its value at one.

## Provenance

`LinearMap.exists_algHom_trace_eq_pi_matrix` adapts the repeated-block construction
of `New.exists_rep_of_trace` in `src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean`
in grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC). The algebra-homomorphism formulation over commutative semirings
is new here.

## References

* R. Rouquier, *Caractérisation des caractères et pseudo-caractères*, J. Algebra 180 (1996),
  571–586. https://www.math.ucla.edu/~rouquier/papers.html
-/

public section

noncomputable section

open Matrix Fintype Finset LinearMap

/-- **Block sums of matrix representations.** A finite family of matrix representations of an
algebra `B` has a block sum, whose trace is the sum of the traces. It can be indexed by every finite
type whose cardinality is the sum of the sizes. -/
theorem Matrix.exists_algHom_trace_eq_sum {F B L ι N : Type*} [CommSemiring F] [Semiring B]
    [Algebra F B] [Semiring L] [Algebra F L] [Fintype ι] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] [Fintype N] [DecidableEq N]
    (hN : Fintype.card N = ∑ i, Fintype.card (m i)) (φ : ∀ i, B →ₐ[F] Matrix (m i) (m i) L) :
    ∃ ψ : B →ₐ[F] Matrix N N L, ∀ b, (ψ b).trace = ∑ i, (φ i b).trace := by
  classical
  let e : (Σ i, m i) ≃ N := Fintype.equivOfCardEq (Fintype.card_sigma.trans hN.symm)
  refine ⟨((reindexAlgEquiv F L e).toAlgHom.comp (blockDiagonal'AlgHom m F L)).comp
    (AlgHom.pi φ), fun b ↦ ?_⟩
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, coe_reindexAlgEquiv, trace_reindex_self,
    blockDiagonal'AlgHom_apply, trace_blockDiagonal', AlgHom.pi_apply]

namespace LinearMap

variable {k : Type*} [CommSemiring k]

/-- A tracial form on a finite product of matrix algebras is the trace of an algebra
homomorphism if its values on diagonal matrix units are natural numbers. Empty blocks are allowed.
The matrix size is its value at one; it may be zero. -/
theorem exists_algHom_trace_eq_pi_matrix [CharZero k]
    {ι : Type*} [Finite ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (τ : (Π i, Matrix (n i) (n i) k) →ₗ[k] k)
    (hcomm : ∀ x y, τ (x * y) = τ (y * x))
    (hnat : ∀ i (b : n i), ∃ c : ℕ, τ (Pi.single i (Matrix.single b b 1)) = c)
    {N : Type*} [Fintype N] [DecidableEq N] (hone : τ 1 = Fintype.card N) :
    ∃ φ : (Π i, Matrix (n i) (n i) k) →ₐ[k] Matrix N N k,
      ∀ z, (φ z).trace = τ z := by
  classical
  let _ := Fintype.ofFinite ι
  let c (i : ι) := if h : Nonempty (n i) then (hnat i (Classical.choice h)).choose else 0
  obtain ⟨w, hw, hτw⟩ := τ.exists_apply_eq_sum_mul_trace_of_map_mul_comm hcomm
  have hτ (z : Π i, Matrix (n i) (n i) k) :
      τ z = ∑ i, c i * (z i).trace := by
    rw [hτw]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Nonempty (n i)
    · rw [← hw i (Classical.choice hi), (hnat i (Classical.choice hi)).choose_spec]
      simp only [c, dite_eq_left hi]
    · have : IsEmpty (n i) := not_nonempty_iff.mp hi
      simp [Matrix.trace, Matrix.diag]
  have htrace (z : Π i, Matrix (n i) (n i) k) :
      ∑ p : Σ i : ι, Fin (c i), (z p.1).trace = τ z := by
    rw [hτ, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_const (s := Finset.univ (α := Fin (c i))) (z i).trace)
  have hcard : Fintype.card N = ∑ p : Σ i : ι, Fin (c i), Fintype.card (n p.1) := by
    apply Nat.cast_injective (R := k)
    rw [← hone, ← htrace, Nat.cast_sum]
    simp only [Pi.one_apply, Matrix.trace_one]
  obtain ⟨φ, hφ⟩ := Matrix.exists_algHom_trace_eq_sum hcard
    fun p ↦ Pi.evalAlgHom k (fun i ↦ Matrix (n i) (n i) k) p.1
  exact ⟨φ, fun z ↦ (hφ z).trans (htrace z)⟩

end LinearMap
