/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Upper triangular semi-invariants and dual Weyl modules

The column-degree and elementary-column-operation definition of `TauCeti.dualWeylModule`
agrees with the upper triangular semi-invariant description for any degree vector `d`.
A polynomial satisfies `f(Y * B) = (∏ i, B i i ^ d i) * f(Y)` for every upper triangular
matrix `B` exactly when it belongs to the dual Weyl module. Testing commutative algebras in
the coefficient ring's universe suffices. The diagonal entries need not be units, and the
coefficient ring can have zero divisors.

The forward implication is
`TauCeti.DualWeylModule.aeval_mul_of_isUpperTriangular`; the converse,
`TauCeti.DualWeylModule.mem_dualWeylModule_of_forall_aeval_mul_of_isUpperTriangular`, lives in
`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basic`. Because the test algebras
are arbitrary, the criterion is an identity of polynomials, even over finite coefficient rings;
testing only matrices over the coefficient ring would not suffice. This is the form in which
the characterization is used, for instance to recognise a polynomial as a member after
substituting an inverse-transpose matrix and clearing denominators.

## References

The semi-invariant model being characterized is used in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
`src/Lib/GLn/SchurModule/Basic.lean`. The column-operation model and the sources for its
bideterminant basis are documented in the imported dual Weyl modules.
-/

public section

open MvPolynomial Matrix

universe u v

namespace TauCeti.DualWeylModule

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  {N n : ℕ} {μ : YoungDiagram}

/-- For a shape with at most `n` rows, a dual Weyl polynomial transforms under right
multiplication by an upper triangular matrix through its degree character. -/
private theorem aeval_mul_of_isUpperTriangular_shape (hμ : μ.colLen 0 ≤ n)
    {f : MvPolynomial (Fin N × Fin n) R}
    (hf : f ∈ dualWeylModule R N fun s : Fin n => μ.rowLen s)
    (Y : Matrix (Fin N) (Fin n) S) {B : Matrix (Fin n) (Fin n) S}
    (hB : B.IsUpperTriangular) :
    aeval (fun p => (Y * B) p.1 p.2) f =
      (∏ i : Fin n, B i i ^ μ.rowLen i) * aeval (fun p => Y p.1 p.2) f := by
  classical
  have hev := evalVector_mul_of_isUpperTriangular μ hμ Y hB
  rw [← sum_standardBasis_repr_smul hμ hf]
  simp only [map_sum, map_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hT := congrFun hev T
  simp only [evalVector_apply, Pi.smul_apply, smul_eq_mul] at hT
  have hT' : aeval (fun p => (Y * B) p.1 p.2) (bideterminant R μ hμ (ssytFilling T)) =
      (∏ i : Fin n, B i i ^ μ.rowLen i) *
        aeval (fun p => Y p.1 p.2) (bideterminant R μ hμ (ssytFilling T)) := by
    simpa only [aeval_def, eval₂_eq_eval_map, map_bideterminant] using hT
  simp [hT', Algebra.smul_def, mul_left_comm]

/-- A dual Weyl polynomial of any column degrees transforms under right multiplication by an
upper triangular matrix through its degree character, over every commutative algebra. -/
theorem aeval_mul_of_isUpperTriangular
    {d : Fin n → ℕ} {f : MvPolynomial (Fin N × Fin n) R}
    (hf : f ∈ dualWeylModule R N d)
    (Y : Matrix (Fin N) (Fin n) S) {B : Matrix (Fin n) (Fin n) S}
    (hB : B.IsUpperTriangular) :
    aeval (fun p => (Y * B) p.1 p.2) f =
      (∏ i : Fin n, B i i ^ d i) * aeval (fun p => Y p.1 p.2) f := by
  by_cases hf0 : f = 0
  · simp [hf0]
  have hd := antitone_of_mem_dualWeylModule hf hf0
  let μ := YoungDiagram.ofRowLensFin d hd
  have hμ : μ.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le d hd
  have hrow (i : Fin n) : μ.rowLen i = d i := YoungDiagram.rowLen_ofRowLensFin d hd i
  have hfμ : f ∈ dualWeylModule R N (fun i : Fin n => μ.rowLen i) := by
    simpa only [hrow] using hf
  simpa only [hrow] using aeval_mul_of_isUpperTriangular_shape hμ hfμ Y hB

/-- Dual Weyl polynomials of any column degrees are exactly the upper triangular semi-invariants.
Testing commutative algebras in the coefficient ring's universe suffices; testing just `R`-points
does not. -/
theorem mem_dualWeylModule_iff_forall_aeval_mul_of_isUpperTriangular
    {d : Fin n → ℕ} {f : MvPolynomial (Fin N × Fin n) R} :
    f ∈ dualWeylModule R N d ↔
      ∀ (S : Type u) [CommRing S] [Algebra R S]
        (Y : Matrix (Fin N) (Fin n) S) (B : Matrix (Fin n) (Fin n) S),
        B.IsUpperTriangular → aeval (fun p => (Y * B) p.1 p.2) f =
          (∏ i : Fin n, B i i ^ d i) * aeval (fun p => Y p.1 p.2) f := by
  exact ⟨fun hf _ _ _ Y _ hB => aeval_mul_of_isUpperTriangular hf Y hB,
    fun hf => mem_dualWeylModule_of_forall_aeval_mul_of_isUpperTriangular
      (fun S _ _ => by
        let : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
        exact hf S)⟩

end TauCeti.DualWeylModule
