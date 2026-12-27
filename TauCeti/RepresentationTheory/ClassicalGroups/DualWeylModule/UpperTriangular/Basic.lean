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

The forward implication uses `TauCeti.DualWeylModule.sum_standardBasis_repr_smul` and
`TauCeti.DualWeylModule.evalVector_mul_of_isUpperTriangular`, built from
`TauCeti.DualWeylModule.schurMatrix_mulVec_evalVector` and
`TauCeti.DualWeylModule.schurMatrix_mulVec_evalVector_one_of_blockTriangular`.
The converse, in `TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basic`,
tests generic column scaling and addition, using `MvPolynomial.coeff_aeval_C_X_mul_X_pow`.
Thus the criterion is an identity of polynomials, even over finite coefficient rings;
testing only matrices over the coefficient ring would not suffice.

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
    mem_dualWeylModule_of_forall_aeval_mul_of_isUpperTriangular⟩

/-- Clearing the last row of a variable matrix beyond column `0` via elementary column operations
scales any polynomial in `dualWeylModule R (N + 1) d` by the pivot `M (Fin.last N, ⟨0, hn⟩)` raised
to the sum of the degrees of all columns other than column `0`. -/
theorem aeval_ite_mul_sub_mul_eq_pow_mul_aeval_of_mem_dualWeylModule (hn : 0 < n)
    {d : Fin n → ℕ} {f : MvPolynomial (Fin (N + 1) × Fin n) R}
    (hf : f ∈ dualWeylModule R (N + 1) d) (M : Fin (N + 1) × Fin n → S) :
    aeval (fun p : Fin (N + 1) × Fin n ↦
        if p.snd = ⟨0, hn⟩ then M p
        else M (Fin.last N, ⟨0, hn⟩) * M p - M (Fin.last N, p.snd) * M (p.fst, ⟨0, hn⟩)) f =
      M (Fin.last N, ⟨0, hn⟩) ^ (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, d j) * aeval M f := by
  classical
  let z0 : Fin n := ⟨0, hn⟩
  let Y : Matrix (Fin (N + 1)) (Fin n) S := Matrix.of (Function.curry M)
  let B : Matrix (Fin n) (Fin n) S := Matrix.of fun i j ↦
    if i = j then (if j = z0 then 1 else M (Fin.last N, z0))
    else if i = z0 then -M (Fin.last N, j) else 0
  have hB : B.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hi0 : i ≠ z0 := fun h ↦ by subst h; exact Nat.not_lt_zero _ hij
    simp [B, hne, hi0]
  have hYB : (fun p : Fin (N + 1) × Fin n ↦ (Y * B) p.fst p.snd) = fun p ↦
      if p.snd = z0 then M p
      else M (Fin.last N, z0) * M p - M (Fin.last N, p.snd) * M (p.fst, z0) := by
    ext ⟨i, j⟩
    by_cases hj : j = z0
    · subst hj
      simp only [Matrix.mul_apply, Y, B, Matrix.of_apply, Function.curry_apply, ↓reduceIte]
      rw [Finset.sum_eq_single z0] <;> simp +contextual
    · simp only [Matrix.mul_apply, Y, B, Matrix.of_apply, Function.curry_apply, hj, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
        Finset.sum_eq_single j (fun k hk hkj ↦ by simp [hkj, (Finset.mem_erase.mp hk).1])
          (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h)]
      simp only [↓reduceIte, Ne.symm hj]
      ring
  have hprod : ∏ i : Fin n, B i i ^ d i =
      M (Fin.last N, z0) ^ ∑ j ∈ Finset.univ.erase z0, d j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)]
    simp only [B, Matrix.of_apply, ↓reduceIte, one_pow, one_mul]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  have h := aeval_mul_of_isUpperTriangular hf Y hB
  simpa only [hYB, hprod, Y, Matrix.of_apply, Function.curry_apply] using h

end TauCeti.DualWeylModule
