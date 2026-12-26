/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.Algebra.CyclicQuotient
import Mathlib.Algebra.CharP.Lemmas
import TauCeti.Algebra.Algebra.PPowerCommutator.Basic
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Matrix traces and the commutator submodule

The trace of a finite square matrix whose entries form an additive commutative monoid with a
commutative multiplication is invariant under exchanging the two factors of a product.  Hence the
trace of a multiplicative `k`-linear map `f` to such matrices kills the commutator submodule
`TauCeti.commutatorSubmodule` over the semiring `k`: an element `x` with `(f x).trace ≠ 0` does
not lie in it.  When `k` is a ring, such an `x` therefore has nonzero class in the cyclic quotient
`TauCeti.cyclicQuotient k A`, which is `A / [A, A]`.

For matrices over a commutative ring `R` the commutator submodule is exactly the kernel of the
trace: the matrix units `E_ij` with `i ≠ j` and the differences `E_ii - E_jj` are commutators. In
characteristic `p` this gives `tr (a ^ (p ^ m)) = (tr a) ^ (p ^ m)` (Webb, Lemma 9.3.1(iii)), as
the `p ^ m`-th power map is additive modulo commutators.

Over an arbitrary ring `A` the trace still carries commutators of matrices to sums of commutators.
If `A` is unital and the index type is nonempty, then the induced map
`M_n(A) / [M_n(A), M_n(A)] → A / [A, A]` is an isomorphism, with inverse induced by the embedding of
`A` at any diagonal position. This is matrix Morita invariance of Hochschild homology in degree
zero.

## Main definitions

* `TauCeti.cyclicQuotientMatrixTrace`: the map of cyclic quotients induced by the trace.
* `TauCeti.cyclicQuotientMatrixEquiv`: the isomorphism `M_n(A) / [M_n(A), M_n(A)] ≃ A / [A, A]`.

## Main results

* `TauCeti.trace_map_eq_zero_of_mem_commutatorSubmodule`: for a multiplicative `k`-linear map `f`
  from `A` to square matrices with finitely many indices and entries in a commutative magma `R`
  which is an additive `k`-module, the trace of `f x` vanishes for every `x` in the commutator
  submodule over `k`.
* `TauCeti.sub_single_trace_mem_commutatorSubmodule`: a matrix over a unital ring is congruent,
  modulo commutators, to the matrix with its trace as only entry.
* `TauCeti.commutatorSubmodule_matrix_eq_comap_traceLinearMap`: `[M_n(A), M_n(A)] = tr⁻¹ [A, A]`
  for unital `A`.
* `TauCeti.commutatorSubmodule_matrix_eq_ker_trace`: `[M_n(R), M_n(R)] = ker tr` for commutative
  `R`.
* `TauCeti.mem_commutatorSubmodule_matrix_iff`: `a ∈ [M_n(R), M_n(R)] ↔ tr a = 0` for commutative
  `R`.
* `TauCeti.trace_pow_char_pow`: `tr (a ^ (p ^ m)) = (tr a) ^ (p ^ m)` in characteristic `p`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, Lemma 9.3.1.
* J.-L. Loday, *Cyclic Homology*, §1.2.
-/

public section

namespace TauCeti

/-- **The trace of a matrix representation kills commutators**: if `f` is a multiplicative
`k`-linear map to square matrices with finitely many indices and entries in `R`, where `R` is an
additive `k`-module with a commutative (not necessarily distributive or associative)
multiplication, then the trace of `f x` vanishes for every `x` in the commutator submodule. -/
theorem trace_map_eq_zero_of_mem_commutatorSubmodule {k A n R F : Type*} [Semiring k]
    [NonUnitalNonAssocRing A] [Module k A] [Fintype n] [AddCommMonoid R] [CommMagma R]
    [Module k R] [FunLike F A (Matrix n n R)] [MulHomClass F A (Matrix n n R)]
    [LinearMapClass F k A (Matrix n n R)] (f : F) {x : A} (hx : x ∈ commutatorSubmodule k A) :
    (f x).trace = 0 := by
  -- the trace of `f`, as a `k`-linear map, is invariant under exchanging the factors of a product
  have hle := (commutatorSubmodule_le_ker_iff
    ((Matrix.traceLinearMap n k R).comp (f : A →ₗ[k] Matrix n n R))).2 fun x y => by
      simpa only [LinearMap.comp_apply, LinearMap.coe_ofClass, map_mul,
        Matrix.traceLinearMap_apply] using Matrix.trace_mul_comm (f x) (f y)
  simpa only [LinearMap.comp_apply, LinearMap.coe_ofClass, Matrix.traceLinearMap_apply] using
    LinearMap.mem_ker.1 (hle hx)

section Matrix

open Matrix

variable (k : Type*) {A n : Type*} [Fintype n]

/-- The trace carries the commutator submodule of a matrix algebra into that of the algebra of
entries, which need not be commutative, unital or associative. -/
theorem commutatorSubmodule_matrix_le_comap_traceLinearMap [Semiring k] [NonUnitalNonAssocRing A]
    [Module k A] :
    commutatorSubmodule k (Matrix n n A) ≤
      (commutatorSubmodule k A).comap (traceLinearMap n k A) :=
  commutatorSubmodule_le_iff.2 fun x y ↦ by
    have h : (x * y - y * x).trace = ∑ i, ∑ j, (x i j * y j i - y j i * x i j) := by
      rw [trace_sub]
      simp only [trace, diag_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i j ↦ y i j * x j i)]
    rw [Submodule.mem_comap, traceLinearMap_apply, h]
    exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ mul_sub_mul_mem_commutatorSubmodule k A _ _

variable (A n) in
/-- The map `M_n(A) / [M_n(A), M_n(A)] → A / [A, A]` of cyclic quotients induced by the trace. -/
def cyclicQuotientMatrixTrace [Ring k] [NonUnitalNonAssocRing A] [Module k A] :
    cyclicQuotient k (Matrix n n A) →ₗ[k] cyclicQuotient k A :=
  Submodule.mapQ _ _ (traceLinearMap n k A) (commutatorSubmodule_matrix_le_comap_traceLinearMap k)

/-- `cyclicQuotientMatrixTrace` sends the class of a matrix to the class of its trace. -/
@[simp]
theorem cyclicQuotientMatrixTrace_mk [Ring k] [NonUnitalNonAssocRing A] [Module k A]
    (a : Matrix n n A) :
    cyclicQuotientMatrixTrace k A n (Submodule.Quotient.mk a) = Submodule.Quotient.mk a.trace := by
  rw [cyclicQuotientMatrixTrace, Submodule.mapQ_apply, traceLinearMap_apply]

/-- `cyclicQuotientMatrixTrace` is natural in the algebra of entries. -/
@[simp]
theorem cyclicQuotientMatrixTrace_cyclicQuotientMap [Ring k] [NonUnitalNonAssocRing A] [Module k A]
    {B : Type*} [NonUnitalNonAssocRing B] [Module k B] (f : A →ₙₐ[k] B)
    (c : cyclicQuotient k (Matrix n n A)) :
    cyclicQuotientMatrixTrace k B n (cyclicQuotientMap k f.mapMatrix c) =
      cyclicQuotientMap k f (cyclicQuotientMatrixTrace k A n c) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  simp [AddMonoidHom.map_trace]

section Unital

variable [NonAssocRing A]

/-- A matrix over a unital ring differs from the matrix with its trace as only entry, at any
diagonal position `(r, r)`, by a sum of commutators. -/
theorem sub_single_trace_mem_commutatorSubmodule [Semiring k] [Module k A]
    [DecidableEq n] (r : n) (a : Matrix n n A) :
    a - single r r a.trace ∈ commutatorSubmodule k (Matrix n n A) := by
  rw [sub_single_trace_eq_sum_sum]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
  -- Off-diagonal matrix units and differences of diagonal ones are commutators.
  by_cases hij : i = j
  · subst hij
    simpa using mul_sub_mul_mem_commutatorSubmodule k _ (single i r (a i i)) (single r i (1 : A))
  · simpa [hij, Ne.symm hij] using
      mul_sub_mul_mem_commutatorSubmodule k _ (single i j (a i j)) (single j j (1 : A))

/-- A matrix over a unital ring `A`, not necessarily commutative or associative, lies in the
commutator submodule exactly when its trace lies in the commutator submodule of `A`:
`[M_n(A), M_n(A)] = tr⁻¹ [A, A]`. -/
theorem commutatorSubmodule_matrix_eq_comap_traceLinearMap [Semiring k] [Module k A] :
    commutatorSubmodule k (Matrix n n A) =
      (commutatorSubmodule k A).comap (traceLinearMap n k A) := by
  classical
  refine le_antisymm (commutatorSubmodule_matrix_le_comap_traceLinearMap k) fun a ha ↦ ?_
  rw [Submodule.mem_comap, traceLinearMap_apply] at ha
  cases isEmpty_or_nonempty n with
  | inl _ => simp [Subsingleton.elim a 0]
  | inr h =>
    simpa using add_mem (sub_single_trace_mem_commutatorSubmodule k h.some a)
      (map_mem_commutatorSubmodule (singleNonUnitalAlgHom k h.some) ha)

variable (A n) in
/-- **Matrix Morita invariance of the cyclic quotient.** For a unital, not necessarily
associative, ring `A` and a nonempty finite index type, the trace induces an isomorphism
`M_n(A) / [M_n(A), M_n(A)] ≃ A / [A, A]`. -/
noncomputable def cyclicQuotientMatrixEquiv [Ring k] [Module k A] [Nonempty n] :
    cyclicQuotient k (Matrix n n A) ≃ₗ[k] cyclicQuotient k A :=
  (Submodule.quotEquivOfEq _ _ (commutatorSubmodule_matrix_eq_comap_traceLinearMap k)).trans
    ((traceLinearMap n k A).quotientComapEquivOfSupEqTop (commutatorSubmodule k A) (by
      rw [LinearMap.range_eq_top.2 trace_surjective, top_sup_eq]))

/-- `cyclicQuotientMatrixEquiv` sends the class of a matrix to the class of its trace. -/
@[simp]
theorem cyclicQuotientMatrixEquiv_mk [Ring k] [Module k A] [Nonempty n] (a : Matrix n n A) :
    cyclicQuotientMatrixEquiv k A n (Submodule.Quotient.mk a) = Submodule.Quotient.mk a.trace := by
  rw [cyclicQuotientMatrixEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotientComapEquivOfSupEqTop_mk, traceLinearMap_apply]

/-- `cyclicQuotientMatrixEquiv` is the map `cyclicQuotientMatrixTrace` induced by the trace. -/
-- Not a `simp` lemma: `simp` could no longer cancel the equivalence against its inverse.
theorem cyclicQuotientMatrixEquiv_apply [Ring k] [Module k A] [Nonempty n]
    (c : cyclicQuotient k (Matrix n n A)) :
    cyclicQuotientMatrixEquiv k A n c = cyclicQuotientMatrixTrace k A n c := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [cyclicQuotientMatrixEquiv_mk, cyclicQuotientMatrixTrace_mk]

/-- The inverse of `cyclicQuotientMatrixEquiv` sends the class of `x` to the class of the matrix
with `x` as only entry, at any diagonal position. -/
theorem cyclicQuotientMatrixEquiv_symm_mk [Ring k] [Module k A] [Nonempty n]
    [DecidableEq n] (r : n) (x : A) :
    (cyclicQuotientMatrixEquiv k A n).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (single r r x) :=
  (LinearEquiv.symm_apply_eq _).2 (by simp)

end Unital

section Commutative

variable (A n) [Semiring k] [NonAssocCommRing A] [Module k A]

/-- The commutators of a matrix algebra over a commutative, not necessarily associative, unital ring
span the kernel of the trace. -/
theorem commutatorSubmodule_matrix_eq_ker_trace :
    commutatorSubmodule k (Matrix n n A) = LinearMap.ker (traceLinearMap n k A) := by
  rw [commutatorSubmodule_matrix_eq_comap_traceLinearMap, commutatorSubmodule_eq_bot,
    Submodule.comap_bot]

/-- A matrix over a commutative, not necessarily associative, unital ring is a sum of commutators
exactly when its trace vanishes. -/
theorem mem_commutatorSubmodule_matrix_iff {a : Matrix n n A} :
    a ∈ commutatorSubmodule k (Matrix n n A) ↔ trace a = 0 := by
  rw [commutatorSubmodule_matrix_eq_ker_trace, LinearMap.mem_ker, traceLinearMap_apply]

end Commutative

end Matrix

section CommRing

open Matrix

variable (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n]
variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

include hp in
/-- In characteristic `p`, the trace of the `p ^ m`-th power of a matrix is the `p ^ m`-th power of
its trace (Webb, Lemma 9.3.1(iii)). -/
theorem trace_pow_char_pow (a : Matrix n n R) (m : ℕ) :
    trace (a ^ p ^ m) = trace a ^ p ^ m := by
  classical
  -- `a` differs from its diagonal by a matrix of trace zero, hence by commutators.
  have hd : a - diagonal (diag a) ∈ commutatorSubmodule R (Matrix n n R) := by
    rw [mem_commutatorSubmodule_matrix_iff, trace_sub, trace_diagonal]
    exact sub_self _
  have h := pow_char_pow_sub_pow_char_pow_mem_commutatorSubmodule p R hd m
  rw [mem_commutatorSubmodule_matrix_iff, trace_sub, sub_eq_zero, diagonal_pow,
    trace_diagonal] at h
  simp only [Pi.pow_apply] at h
  rw [h, trace, sum_pow_char_pow]

end CommRing

end TauCeti
