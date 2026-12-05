/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Intertwiners and retracts for homomorphisms of products of matrix algebras

Let `f : (Π i, M_{d i}(K)) → M_N(K)` and `f' : (Π i, M_{d i}(K)) → M_n(K)` be algebra homomorphisms
out of a finite product of matrix algebras over a field `K`, where `f` need not be unital and `f'`
is unital. Whenever for every block `i` and index `b : d i` the rank of `f' (E^i_{b, b})` is at
most that of `f (E^i_{b, b})`, there exist intertwining matrices `P : Matrix N n K` and
`Q : Matrix n N K` with `Q * P = 1`, `f z * P = P * f' z`, and `f' z * Q = Q * f z` for all `z`.

## Main definitions and results

* `Matrix.piMatrix_eq_sum_single`: decomposition of an element of `Π i, M_{d i}(R)` into blockwise
  matrix units `Pi.single i (single a c 1)`.
* `Matrix.piMatrixIntertwiner`: the intertwiner
  `∑ i, ∑ a : d i, f (E^i_{a, b i}) * U i * f' (E^i_{b i, a})`, with defining equation
  `Matrix.piMatrixIntertwiner_def`.
* `Matrix.piMatrixIntertwiner_mul_map_single`, `Matrix.map_single_mul_piMatrixIntertwiner`,
  `Matrix.piMatrixIntertwiner_mul_piMatrixIntertwiner`, `Matrix.mul_piMatrixIntertwiner`:
  multiplication, composition, and intertwining rules.
* `Matrix.piMatrixNonemptyExtend`: extension by zero from the nonempty blocks
  `{i // Nonempty (d i)}` to all blocks `ι` as an `R`-algebra homomorphism.
* `Matrix.exists_piMatrix_retract`: rank criterion for `f'` to be a retract of `f` (allowing empty
  blocks `d i` and non-unital `f`).
* `Matrix.exists_piMatrix_retract_of_trace_eq_one`: characteristic-zero specialization when every
  `f (E^i_{b, b})` is nonzero and every `f' (E^i_{b, b})` has trace `1`.

## Provenance

Adapted from `New.intertwiner`, `New.intertwiner_mul_map_piMatrixUnit`,
`New.map_piMatrixUnit_mul_intertwiner`, `New.mul_intertwiner`, and `New.exists_piMatrix_retract` in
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

/-- Every element of `Π i, Matrix (d i) (d i) R` decomposes as a linear combination of the
blockwise matrix units `Pi.single i (single a c 1)`. -/
theorem piMatrix_eq_sum_single {R ι : Type*} {d : ι → Type*} [Semiring R] [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (z : Π i, Matrix (d i) (d i) R) :
    z = ∑ i, ∑ a : d i, ∑ c : d i, z i a c • Pi.single i (single a c (1 : R)) := by
  conv_lhs => rw [← Finset.univ_sum_single z]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← AddMonoidHom.single_apply (f := fun j ↦ Matrix (d j) (d j) R) i (z i),
    Matrix.matrix_eq_sum_single (z i)]
  simp only [map_sum, AddMonoidHom.single_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Pi.single_smul, Matrix.smul_single, smul_eq_mul, mul_one]

section Intertwiner

variable {R ι N n : Type*} {d : ι → Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [Fintype N] [Fintype n] {F F' : Type*}
  [FunLike F (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
  [FunLike F' (Π i, Matrix (d i) (d i) R) (Matrix n n R)]

/-- The intertwining matrix `∑ i, ∑ a : d i, f (E^i_{a, b i}) * U i * f' (E^i_{b i, a})` between
two maps `f` and `f'` out of `Π i, M_{d i}(R)`. -/
def piMatrixIntertwiner (f : F) (f' : F') (b : ∀ i, d i) (U : ι → Matrix N n R) :
    Matrix N n R :=
  ∑ i, ∑ a : d i,
    f (Pi.single i (single a (b i) 1)) * U i * f' (Pi.single i (single (b i) a 1))

/-- Defining equation of `piMatrixIntertwiner`. -/
theorem piMatrixIntertwiner_def (f : F) (f' : F') (b : ∀ i, d i) (U : ι → Matrix N n R) :
    piMatrixIntertwiner f f' b U =
      ∑ i, ∑ a : d i,
        f (Pi.single i (single a (b i) 1)) * U i * f' (Pi.single i (single (b i) a 1)) :=
  (rfl)

/-- Multiplying `piMatrixIntertwiner f f' b U` on the right by `f' (E^i_{a, c})`. -/
theorem piMatrixIntertwiner_mul_map_single
    [NonUnitalRingHomClass F' (Π i, Matrix (d i) (d i) R) (Matrix n n R)]
    (f : F) (f' : F') (b : ∀ i, d i) (U : ι → Matrix N n R) (i : ι) (a c : d i) :
    piMatrixIntertwiner f f' b U * f' (Pi.single i (single a c 1)) =
      f (Pi.single i (single a (b i) 1)) * U i * f' (Pi.single i (single (b i) c 1)) := by
  simp only [piMatrixIntertwiner_def, Matrix.sum_mul, Matrix.mul_assoc, ← map_mul]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single a]
    · simp [← Pi.single_mul]
    · intro x hxa; rw [← Pi.single_mul, single_mul_single_of_ne _ _ _ _ hxa]; simp
  · intro j hji
    have hmul (x : d j) : (Pi.single j (single (b j) x (1 : R)) : Π k, Matrix (d k) (d k) R) *
        Pi.single i (single a c 1) = 0 := by
      ext k r s; by_cases hk : k = i <;> simp [hk, hji]
    simp [hmul]

/-- Multiplying `piMatrixIntertwiner f f' b U` on the left by `f (E^i_{a, c})`. -/
theorem map_single_mul_piMatrixIntertwiner
    [NonUnitalRingHomClass F (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
    (f : F) (f' : F') (b : ∀ i, d i) (U : ι → Matrix N n R) (i : ι) (a c : d i) :
    f (Pi.single i (single a c 1)) * piMatrixIntertwiner f f' b U =
      f (Pi.single i (single a (b i) 1)) * U i * f' (Pi.single i (single (b i) c 1)) := by
  simp only [piMatrixIntertwiner_def, Matrix.mul_sum, ← Matrix.mul_assoc, ← map_mul]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single c]
    · simp [← Pi.single_mul]
    · intro x hxc; rw [← Pi.single_mul, single_mul_single_of_ne _ _ _ _ hxc.symm]; simp
  · intro j hji
    have hmul (x : d j) : (Pi.single i (single a c (1 : R)) : Π k, Matrix (d k) (d k) R) *
        Pi.single j (single x (b j) 1) = 0 := by
      ext k r s; by_cases hk : k = j <;> simp [hk, hji.symm]
    simp [hmul]

/-- The product of two opposite `piMatrixIntertwiner`s collapses to a blockwise sum. -/
theorem piMatrixIntertwiner_mul_piMatrixIntertwiner
    [NonUnitalRingHomClass F (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
    (f : F) (f' : F') (b : ∀ i, d i) (U' : ι → Matrix n N R) (U : ι → Matrix N n R) :
    piMatrixIntertwiner f' f b U' * piMatrixIntertwiner f f' b U =
      ∑ i, ∑ a : d i, f' (Pi.single i (single a (b i) 1)) *
        (U' i * f (Pi.single i (single (b i) (b i) 1)) * U i) *
        f' (Pi.single i (single (b i) a 1)) := by
  conv_lhs => rw [piMatrixIntertwiner_def]
  simp only [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, map_single_mul_piMatrixIntertwiner]
  simp [Matrix.mul_assoc]

end Intertwiner

/-- `piMatrixIntertwiner f f' b U` intertwines `f` and `f'` on `Π i, M_{d i}(R)`. -/
theorem mul_piMatrixIntertwiner {R ι N n : Type*} {d : ι → Type*}
    [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [Fintype N] [Fintype n] {F F' : Type*}
    [FunLike F (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
    [NonUnitalAlgHomClass F R (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
    [FunLike F' (Π i, Matrix (d i) (d i) R) (Matrix n n R)]
    [NonUnitalAlgHomClass F' R (Π i, Matrix (d i) (d i) R) (Matrix n n R)]
    (f : F) (f' : F') (b : ∀ i, d i) (U : ι → Matrix N n R) (z : Π i, Matrix (d i) (d i) R) :
    f z * piMatrixIntertwiner f f' b U = piMatrixIntertwiner f f' b U * f' z := by
  conv_lhs => rw [piMatrix_eq_sum_single z]
  conv_rhs => rw [piMatrix_eq_sum_single z]
  simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    map_single_mul_piMatrixIntertwiner, piMatrixIntertwiner_mul_map_single]

section NonemptyExtend

variable (R : Type*) {ι : Type*} (d : ι → Type*) [CommSemiring R] [∀ i, Fintype (d i)]
  [∀ i, DecidableEq (d i)]

open scoped Classical in
/-- Extension by zero from the nonempty blocks `{i // Nonempty (d i)}` to all blocks `ι`
as an `R`-algebra homomorphism. -/
noncomputable def piMatrixNonemptyExtend :
    (Π i : {i : ι // Nonempty (d i)}, Matrix (d i.val) (d i.val) R) →ₐ[R]
      Π i : ι, Matrix (d i) (d i) R :=
  AlgHom.pi fun i ↦
    if h : Nonempty (d i) then
      Pi.evalAlgHom R (fun j : {j : ι // Nonempty (d j)} ↦ Matrix (d j.val) (d j.val) R) ⟨i, h⟩
    else
      haveI : IsEmpty (d i) := not_nonempty_iff.mp h
      ({ toFun _ := 0
         map_one' := Subsingleton.elim _ _
         map_mul' _ _ := Subsingleton.elim _ _
         map_zero' := rfl
         map_add' _ _ := Subsingleton.elim _ _
         commutes' _ := Subsingleton.elim _ _ } :
        (Π j : {j : ι // Nonempty (d j)}, Matrix (d j.val) (d j.val) R) →ₐ[R]
          Matrix (d i) (d i) R)

variable {R d}

/-- Evaluating `piMatrixNonemptyExtend` at a nonempty block `i` recovers `z ⟨i, h⟩`. -/
@[simp]
theorem piMatrixNonemptyExtend_apply_of_nonempty
    (z : Π i : {i : ι // Nonempty (d i)}, Matrix (d i.val) (d i.val) R)
    {i : ι} (h : Nonempty (d i)) :
    piMatrixNonemptyExtend R d z i = z ⟨i, h⟩ := by
  simp [piMatrixNonemptyExtend, h]

/-- `piMatrixNonemptyExtend` maps `Pi.single i x` on a nonempty block `i` to `Pi.single i.val x`. -/
@[simp]
theorem piMatrixNonemptyExtend_single [DecidableEq ι] (i : {i : ι // Nonempty (d i)})
    (x : Matrix (d i.val) (d i.val) R) :
    piMatrixNonemptyExtend R d (Pi.single i x) = Pi.single i.val x := by
  rcases i with ⟨i, hi⟩
  ext j a c
  rw [piMatrixNonemptyExtend_apply_of_nonempty _ ⟨a⟩]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : (⟨j, ⟨a⟩⟩ : {i : ι // Nonempty (d i)}) ≠ ⟨i, hi⟩ :=
      fun h ↦ hji (congrArg Subtype.val h)
    simp [hne, hji]

/-- Restricting `z` to the nonempty blocks and extending back recovers `z`. -/
@[simp]
theorem piMatrixNonemptyExtend_restrict (z : Π i, Matrix (d i) (d i) R) :
    piMatrixNonemptyExtend R d (fun i ↦ z i.val) = z := by
  ext i a c
  rw [piMatrixNonemptyExtend_apply_of_nonempty _ ⟨a⟩]

end NonemptyExtend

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
    exact hf_ne i b (Matrix.IsIdempotentElem.eq_zero_of_trace_eq_zero (hidem.map f) htr0)
  omega

end Retract

end Matrix
