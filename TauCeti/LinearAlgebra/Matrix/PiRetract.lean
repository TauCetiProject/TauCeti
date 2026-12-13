/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Algebra.Matrix.Pi
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Trace.Idempotent
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Intertwiners and retracts for homomorphisms of products of matrix algebras

Let `f : (Π i, M_{d i}(K)) → M_N(K)` and `f' : (Π i, M_{d i}(K)) → M_n(K)` be algebra homomorphisms
out of a finite product of matrix algebras over a field `K`, where `f` need not be unital and `f'`
is unital. Whenever for every block `i` and index `b : d i` the rank of `f' (E^i_{b, b})` is at
most that of `f (E^i_{b, b})`, there exist intertwining matrices `P : Matrix N n K` and
`Q : Matrix n N K` with `Q * P = 1`, `f z * P = P * f' z`, and `f' z * Q = Q * f z` for all `z`.

## Main results

* `Matrix.exists_piMatrix_retract`: rank criterion for `f'` to be a retract of `f` (allowing empty
  blocks `d i` and non-unital `f`).
* `Matrix.isUnit_of_mul_eq_one_of_mul_eq_mul`: if `Q * P = 1` and `B * Q = Q * U` with `U`
  invertible, then `B` is invertible (its inverse is `Q * U⁻¹ * P`).
* `Matrix.exists_piMatrix_retract_of_trace_eq_one`: characteristic-zero specialization when every
  `f (E^i_{b, b})` is nonzero and every `f' (E^i_{b, b})` has trace `1`.

## Provenance

Adapted from `New.exists_piMatrix_retract` in
`src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean` and
`New.exists_retract_of_trace_map_piMatrixUnit_eq_one` in `src/Lib/GaloisRep/Main/CuspidalTypes.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
Generalized to arbitrary finite index types (including empty blocks), non-unital `f`, and two-sided
intertwining for both `P` and `Q`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer GTM 131 (2001), §3.
-/

public section

namespace Matrix

section Retract

variable {K ι N n : Type*} {d : ι → Type*} [Field K] [Finite ι] [DecidableEq ι]
  [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [Fintype N] [Fintype n] [DecidableEq n]
  {F F' : Type*}
  [FunLike F (Π i, Matrix (d i) (d i) K) (Matrix N N K)]
  [NonUnitalAlgHomClass F K (Π i, Matrix (d i) (d i) K) (Matrix N N K)]
  [FunLike F' (Π i, Matrix (d i) (d i) K) (Matrix n n K)]
  [AlgHomClass F' K (Π i, Matrix (d i) (d i) K) (Matrix n n K)]

/-- Let `f` (not necessarily unital) and `f'` (unital) be `K`-algebra homomorphisms from
`Π i, M_{d i}(K)` to `M_N(K)` and `M_n(K)`. If `(f' (E^i_{b, b})).rank ≤ (f (E^i_{b, b})).rank`
for every `i` and `b : d i`, then `f'` is a retract of `f`: there exist `P` and `Q` with
`Q * P = 1`, `f z * P = P * f' z`, and `f' z * Q = Q * f z` for all `z`. Empty blocks `d i` are
allowed. -/
theorem exists_piMatrix_retract (f : F) (f' : F')
    (h_rank : ∀ i (b : d i),
      (f' (Pi.single i (single b b 1))).rank ≤ (f (Pi.single i (single b b 1))).rank) :
    ∃ (P : Matrix N n K) (Q : Matrix n N K),
      Q * P = 1 ∧ (∀ z, f z * P = P * f' z) ∧ (∀ z, f' z * Q = Q * f z) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let ι' := {i : ι // Nonempty (d i)}
  let e := piMatrixNonemptyExtend K d
  let g := (f : (Π i, Matrix (d i) (d i) K) →ₙₐ[K] Matrix N N K).comp e.toNonUnitalAlgHom
  let g' := (AlgHom.ofClass f').comp e
  have hg (z) : g z = f (e z) := rfl
  have hg' (z) : g' z = f' (e z) := rfl
  let b : ∀ i : ι', d i.val := fun i ↦ Classical.choice i.property
  have h_fac (i : ι') : ∃ (U' : Matrix n N K) (U : Matrix N n K),
      U' * g (Pi.single i (single (b i) (b i) 1)) * U = g' (Pi.single i (single (b i) (b i) 1)) :=
    rank_le_iff_exists_mul_mul_eq.mp (by simpa [hg, hg', e] using h_rank i.val (b i))
  choose U' U hU using h_fac
  refine ⟨piMatrixIntertwiner g g' b U, piMatrixIntertwiner g' g b U', ?_,
    fun z ↦ by
      simpa [hg, hg', e, ι'] using mul_piMatrixIntertwiner g g' b U fun i ↦ z i.val,
    fun z ↦ by
      simpa [hg, hg', e, ι'] using mul_piMatrixIntertwiner g' g b U' fun i ↦ z i.val⟩
  have h_sum : ∑ i : ι', ∑ a : d i.val, Pi.single i (single a a (1 : K)) = 1 := by
    conv_rhs => rw [piMatrix_eq_sum_single (1 : Π i : ι', Matrix (d i.val) (d i.val) K)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Matrix.one_apply]
  rw [piMatrixIntertwiner_mul_piMatrixIntertwiner]
  calc
    _ = ∑ i : ι', ∑ a : d i.val, g' (Pi.single i (single a a 1)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hU i, ← map_mul, ← map_mul, ← Pi.single_mul, ← Pi.single_mul]; simp
    _ = 1 := by simp_rw [← map_sum]; rw [h_sum, map_one]

/-- Over a field of characteristic zero, if `f` kills no diagonal block unit `E^i_{b, b}` and `f'`
maps every diagonal block unit `E^i_{b, b}` to a matrix of trace `1`, then `f'` is a retract of
`f`: there exist `P` and `Q` with `Q * P = 1`, `f z * P = P * f' z`, and `f' z * Q = Q * f z`
for all `z`. -/
theorem exists_piMatrix_retract_of_trace_eq_one [CharZero K] (f : F) (f' : F')
    (hf_ne : ∀ i (b : d i), f (Pi.single i (single b b 1)) ≠ 0)
    (hf'_trace : ∀ i (b : d i), (f' (Pi.single i (single b b 1))).trace = 1) :
    ∃ (P : Matrix N n K) (Q : Matrix n N K),
      Q * P = 1 ∧ (∀ z, f z * P = P * f' z) ∧ (∀ z, f' z * Q = Q * f z) := by
  refine exists_piMatrix_retract f f' fun i b ↦ ?_
  have hidem : IsIdempotentElem (Pi.single i (single b b (1 : K)) : Π j, Matrix (d j) (d j) K) := by
    simp [IsIdempotentElem, ← Pi.single_mul]
  have hrank' : (f' (Pi.single i (single b b 1))).rank = 1 :=
    Nat.cast_injective (R := K) <| by
      rw [← Matrix.IsIdempotentElem.trace_eq_rank (hidem.map f'), hf'_trace i b, Nat.cast_one]
  have hrank_pos : 0 < (f (Pi.single i (single b b 1))).rank := by
    by_contra h0
    have htr0 : (f (Pi.single i (single b b 1))).trace = 0 := by
      rw [Matrix.IsIdempotentElem.trace_eq_rank (hidem.map f), Nat.eq_zero_of_not_pos h0,
        Nat.cast_zero]
    exact hf_ne i b ((Matrix.IsIdempotentElem.trace_eq_zero_iff (hidem.map f)).mp htr0)
  omega

end Retract

/-- If `Q * P = 1` and `B * Q = Q * U` with `U` invertible, then `B` is invertible: its inverse is
`Q * U⁻¹ * P`. -/
theorem isUnit_of_mul_eq_one_of_mul_eq_mul {m N K : Type*} [Fintype m] [DecidableEq m]
    [Fintype N] [DecidableEq N] [CommSemiring K] {P : Matrix N m K} {Q : Matrix m N K}
    (hQP : Q * P = 1) (U : GL N K) {B : Matrix m m K} (h : B * Q = Q * (U : Matrix N N K)) :
    IsUnit B := by
  have h1 : B * (Q * ((U⁻¹ : GL N K) : Matrix N N K) * P) = 1 :=
    calc B * (Q * ((U⁻¹ : GL N K) : Matrix N N K) * P)
        = Q * ((U : Matrix N N K) * ((U⁻¹ : GL N K) : Matrix N N K)) * P := by
          simp only [← Matrix.mul_assoc, h]
      _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, hQP]
  exact ⟨⟨_, _, h1, mul_eq_one_comm.1 h1⟩, rfl⟩

end Matrix
