/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Regular.Matrix
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# PBW coordinates and generator matrices for the regular shuffle module

The mask/PBW basis identifies the shuffle of the left regular Hecke module with one fixed
matrix carrier. At unit parameters the explicit scalar matrices give the rescaled generators.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.regularShuffleRep`: the shuffle action on the PBW coordinates.
* `TauCeti.TypeAHeckeAlgebra.regularShuffleMatrix`: the explicit generator matrices.

## Main results

* `TauCeti.TypeAHeckeAlgebra.regularShuffleRep_smul_T`: the explicit matrices are the action of
  `g_i = q T_i`.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Matrix

variable {R : Type*} [CommRing R] {k n : ℕ}

/-- The PBW basis of the shuffle module of the left regular module of `H_(n+1)`: the function
supported at the mask `S` with value `T_w`, indexed by the pair `(S, w)`. -/
noncomputable def regularShuffleBasis (q : Rˣ) (k n : ℕ) :
    Module.Basis (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) R
      (ShuffleMask k (n + 1) → TypeAHeckeAlgebra R q (n + 1)) :=
  (Pi.basis fun _ => basisTw q (permCoxeterSystem (n + 1))).reindex
    (Equiv.sigmaEquivProd _ _)

/-- The coordinates of the regular shuffle basis are the PBW coordinates at each mask. -/
@[simp]
theorem regularShuffleBasis_repr_apply (q : Rˣ)
    (f : ShuffleMask k (n + 1) → TypeAHeckeAlgebra R q (n + 1))
    (x : ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) :
    (regularShuffleBasis q k n).repr f x =
      (basisTw q (permCoxeterSystem (n + 1))).repr (f x.1) x.2 := by
  simp [regularShuffleBasis, Pi.basis_repr]

/-- The regular shuffle basis vector at `(S, w)` is `T_w` placed at the mask `S`. -/
@[simp]
theorem regularShuffleBasis_apply (q : Rˣ)
    (x : ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) :
    regularShuffleBasis q k n x = Pi.single x.1 (Tw q (permCoxeterSystem (n + 1)) x.2) := by
  classical
  ext S
  simp [regularShuffleBasis, Pi.basis_apply, Pi.single_apply]

open Classical in
/-- An explicit matrix formula on the regular shuffle carrier, defined for every scalar `s`.
At a unit `s`, it is the action of the rescaled generator `g_i = s T_i` of `H_(k+n+1)`.
Two selected positions give `s²`; a selected position
before a rest position gives `s² - 1` on the diagonal and couples the mask to the exchanged mask
with coefficient `-s`; a rest position before a selected one gives only that coupling; two rest
positions act on the PBW coordinates by the left regular matrix `CoxeterSystem.heckeLeftMatrix`
of the corresponding generator of `H_(n+1)`. -/
noncomputable def regularShuffleMatrix (k : ℕ) (s : R) (i : Fin (k + (n + 1) - 1)) :
    Matrix (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
      (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) R :=
  fun x y =>
    if BraidGroup.strand i ∈ x.1.val then
      if BraidGroup.strandSucc i ∈ x.1.val then (if y = x then s ^ 2 else 0)
      else (if y = x then s ^ 2 - 1 else 0) -
        if y = (x.1.swap (BraidGroup.strand i) (BraidGroup.strandSucc i), x.2) then s else 0
    else if BraidGroup.strandSucc i ∈ x.1.val then
      -if y = (x.1.swap (BraidGroup.strand i) (BraidGroup.strandSucc i), x.2) then s else 0
    else if h : x.1.restIndex (BraidGroup.strand i) < n + 1 - 1 then
      if y.1 = x.1 then
        (permCoxeterSystem (n + 1)).heckeLeftMatrix s ⟨_, h⟩ x.2 y.2 else 0
    else 0

open Classical in
/-- The generator entry formula when the first strand is selected
and the next strand is selected. -/
theorem regularShuffleMatrix_apply_of_mem_of_mem (s : R) (i : Fin (k + (n + 1) - 1))
    (x y : ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
    (ha : BraidGroup.strand i ∈ x.1.val) (hb : BraidGroup.strandSucc i ∈ x.1.val) :
    regularShuffleMatrix k s i x y =
      if y = x then s ^ 2 else 0 := by
  simp [regularShuffleMatrix, ha, hb]

open Classical in
/-- The generator entry formula when the first strand is selected
and the next strand is rest. -/
theorem regularShuffleMatrix_apply_of_mem_of_notMem (s : R) (i : Fin (k + (n + 1) - 1))
    (x y : ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
    (ha : BraidGroup.strand i ∈ x.1.val) (hb : BraidGroup.strandSucc i ∉ x.1.val) :
    regularShuffleMatrix k s i x y =
      (if y = x then s ^ 2 - 1 else 0) -
        if y = (x.1.swap (BraidGroup.strand i) (BraidGroup.strandSucc i), x.2) then s else 0 := by
  simp [regularShuffleMatrix, ha, hb]

open Classical in
/-- The generator entry formula when the first strand is rest
and the next strand is selected. -/
theorem regularShuffleMatrix_apply_of_notMem_of_mem (s : R) (i : Fin (k + (n + 1) - 1))
    (x y : ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
    (ha : BraidGroup.strand i ∉ x.1.val) (hb : BraidGroup.strandSucc i ∈ x.1.val) :
    regularShuffleMatrix k s i x y =
      -if y = (x.1.swap (BraidGroup.strand i) (BraidGroup.strandSucc i), x.2) then s else 0 := by
  simp [regularShuffleMatrix, ha, hb]

open Classical in
/-- The generator entry formula when the first strand is rest
and the next strand is rest. -/
theorem regularShuffleMatrix_apply_of_notMem_of_notMem (s : R) (i : Fin (k + (n + 1) - 1))
    (x y : ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
    (ha : BraidGroup.strand i ∉ x.1.val) (hb : BraidGroup.strandSucc i ∉ x.1.val) :
    regularShuffleMatrix k s i x y =
      if y.1 = x.1 then
        (permCoxeterSystem (n + 1)).heckeLeftMatrix s
          ⟨x.1.restIndex (BraidGroup.strand i),
            ShuffleMask.restIndex_lt_sub_one (by simp [Fin.lt_def]) ha hb⟩ x.2 y.2 else 0 := by
  have hr := ShuffleMask.restIndex_lt_sub_one (by simp [Fin.lt_def]) ha hb
  simp only [regularShuffleMatrix, ha, hb, hr, ↓reduceIte, ↓reduceDIte]

/-- The action of `H_(k+n+1)` on the shuffle module `Sh_k` of the left regular module of
`H_(n+1)`, as matrices in the PBW coordinates `TauCeti.TypeAHeckeAlgebra.regularShuffleBasis`. -/
noncomputable def regularShuffleRep (q : Rˣ) (k n : ℕ) :
    TypeAHeckeAlgebra R q (k + (n + 1)) →ₐ[R]
      Matrix (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
        (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) R :=
  (LinearMap.toMatrixAlgEquiv (regularShuffleBasis q k n)).toAlgHom.comp
    (shuffleRep k (Algebra.lmul R (TypeAHeckeAlgebra R q (n + 1))))

/-- The regular shuffle representation is the shuffle action transported to PBW matrices. -/
theorem regularShuffleRep_eq_toMatrixAlgEquiv (q : Rˣ)
    (x : TypeAHeckeAlgebra R q (k + (n + 1))) :
    regularShuffleRep q k n x = LinearMap.toMatrixAlgEquiv (regularShuffleBasis q k n)
      (shuffleRep k (Algebra.lmul R (TypeAHeckeAlgebra R q (n + 1))) x) := by rfl

/-- The entries of the shuffle action in PBW coordinates. -/
theorem regularShuffleRep_apply (q : Rˣ) (x : TypeAHeckeAlgebra R q (k + (n + 1)))
    (y z : ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) :
    regularShuffleRep q k n x y z =
      (basisTw q (permCoxeterSystem (n + 1))).repr
        (shuffleRep k (Algebra.lmul R (TypeAHeckeAlgebra R q (n + 1))) x
          (Pi.single z.1 (Tw q (permCoxeterSystem (n + 1)) z.2)) y.1) y.2 := by
  simp [regularShuffleRep, LinearMap.toMatrixAlgEquiv_apply]

/-- At a unit parameter, the explicit generator matrix is the shuffle action of `g_i = q T_i`. -/
theorem regularShuffleRep_smul_T (q : Rˣ) (i : Fin (k + (n + 1) - 1)) :
    regularShuffleRep q k n ((q : R) • T q i) = regularShuffleMatrix k (q : R) i := by
  classical
  ext ⟨S, v⟩ ⟨S', w⟩
  rw [map_smul, Matrix.smul_apply, regularShuffleRep_apply, smul_eq_mul]
  have hT : (basisTw q (permCoxeterSystem (n + 1))).repr (Tw q (permCoxeterSystem (n + 1)) w) =
      Finsupp.single w 1 := by
    simpa using (basisTw q (permCoxeterSystem (n + 1))).repr_self w
  by_cases ha : BraidGroup.strand i ∈ S.val <;> by_cases hb : BraidGroup.strandSucc i ∈ S.val
  · rw [shuffleRep_T_apply_of_mem_of_mem _ ha hb]
    simp only [regularShuffleMatrix, ha, hb, Pi.single_apply, ↓reduceIte, Prod.mk.injEq]
    by_cases h1 : S' = S
    · subst h1; simp [hT, Finsupp.single_apply, eq_comm, sq]
    · simp [h1, Ne.symm h1]
  · rw [shuffleRep_T_apply_of_mem_of_notMem _ ha hb]
    simp only [regularShuffleMatrix, ha, hb, Pi.single_apply, ↓reduceIte, Prod.mk.injEq]
    by_cases h1 : S' = S
    · subst h1
      simp only [↓reduceIte, eq_comm, map_sub, map_smul, hT, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.single_sub, Finsupp.coe_sub, Pi.sub_apply,
        Finsupp.single_apply, mul_sub, mul_ite, mul_zero, Units.mul_inv,
        (ShuffleMask.swap_ne_self (S := S') (a := BraidGroup.strand i)
          (b := BraidGroup.strandSucc i) (by tauto)).symm, false_and, true_and,
        map_zero, Finsupp.coe_zero, Pi.zero_apply, sq]
      split_ifs <;> ring
    · by_cases h2 : S' = S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)
      · subst h2
        simp [hT, Finsupp.single_apply, eq_comm,
          (ShuffleMask.swap_ne_self (S := S) (a := BraidGroup.strand i)
            (b := BraidGroup.strandSucc i) (by tauto)).symm]
      · simp [h1, Ne.symm h1, h2, Ne.symm h2]
  · rw [shuffleRep_T_apply_of_notMem_of_mem _ ha hb]
    simp only [regularShuffleMatrix, ha, hb, Pi.single_apply, ↓reduceIte, Prod.mk.injEq]
    by_cases h2 : S' = S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)
    · subst h2; simp [hT, Finsupp.single_apply, eq_comm]
    · simp [h2, Ne.symm h2]
  · rw [shuffleRep_T_apply_of_notMem_of_notMem _ ha hb]
    simp only [regularShuffleMatrix, ha, hb, Pi.single_apply, ↓reduceIte]
    by_cases h1 : S' = S
    · subst h1
      have hr := ShuffleMask.restIndex_lt_sub_one (by simp [Fin.lt_def]) ha hb
      simp only [hr, ↓reduceDIte, ↓reduceIte, CoxeterSystem.heckeLeftMatrix_eq_leftMulMatrix,
        Algebra.leftMulMatrix_eq_repr_mul, coe_basisTw, Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply',
        smul_mul_assoc,
        map_smul, Finsupp.smul_apply, smul_eq_mul]
    · simp [h1, Ne.symm h1]

/-- The explicit generator matrices are symmetric, for every scalar. -/
@[simp]
theorem transpose_regularShuffleMatrix (s : R) (i : Fin (k + (n + 1) - 1)) :
    (regularShuffleMatrix k s i)ᵀ = regularShuffleMatrix k s i := by
  classical
  ext ⟨S, v⟩ ⟨S', w⟩
  simp only [transpose_apply, regularShuffleMatrix, Prod.mk.injEq]
  by_cases h1 : S' = S
  · subst h1
    by_cases ha : BraidGroup.strand i ∈ S'.val <;> by_cases hb : BraidGroup.strandSucc i ∈ S'.val
    · simp [ha, hb, eq_comm]
    · simp [ha, hb, eq_comm, (ShuffleMask.swap_ne_self (S := S') (a := BraidGroup.strand i)
        (b := BraidGroup.strandSucc i) (by tauto)).symm]
    · simp [ha, hb, eq_comm, (ShuffleMask.swap_ne_self (S := S') (a := BraidGroup.strand i)
        (b := BraidGroup.strandSucc i) (by tauto)).symm]
    · simp only [ha, hb, ↓reduceIte]
      split_ifs
      · exact congrFun (congrFun (CoxeterSystem.transpose_heckeLeftMatrix _ _ _) v) w
      · rfl
  · by_cases h2 : S' = S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)
    · subst h2
      by_cases ha : BraidGroup.strand i ∈ S.val <;> by_cases hb : BraidGroup.strandSucc i ∈ S.val
      · exact absurd (ShuffleMask.swap_eq_self (by tauto)) h1
      · simp [ha, hb, h1, eq_comm]
      · simp [ha, hb, Ne.symm h1, eq_comm]
      · exact absurd (ShuffleMask.swap_eq_self (by tauto)) h1
    · have h3 : S ≠ S'.swap (BraidGroup.strand i) (BraidGroup.strandSucc i) := by
        rintro rfl; simp at h2
      simp [h1, Ne.symm h1, h2, h3]

/-- The explicit generator matrices depend continuously on the scalar. -/
@[fun_prop]
theorem continuous_regularShuffleMatrix [TopologicalSpace R] [IsTopologicalRing R]
    (i : Fin (k + (n + 1) - 1)) :
    Continuous fun s : R => regularShuffleMatrix (n := n) k s i := by
  classical
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [regularShuffleMatrix]
  split_ifs
  all_goals fun_prop

/-- At a unit parameter, a generator `T_i` acts on the regular shuffle carrier by
`q⁻¹ g_i`. -/
theorem regularShuffleRep_T (q : Rˣ) (i : Fin (k + (n + 1) - 1)) :
    regularShuffleRep q k n (T q i) = (↑q⁻¹ : R) • regularShuffleMatrix k (q : R) i := by
  rw [← regularShuffleRep_smul_T, map_smul, smul_smul, Units.inv_mul, one_smul]

/-- In the PBW coordinates, transposition corresponds to the reversal anti-automorphism. -/
theorem transpose_regularShuffleRep (q : Rˣ) (x : TypeAHeckeAlgebra R q (k + (n + 1))) :
    (regularShuffleRep q k n x)ᵀ = regularShuffleRep q k n (reverse q x) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (n := k + (n + 1)) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [reverse_T, regularShuffleRep_T, transpose_smul, transpose_regularShuffleMatrix]
  | algebraMap r =>
    rw [reverse_algebraMap, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
      Pi.algebraMap_def, diagonal_transpose]
  | add x y _ _ hx hy => rw [map_add, transpose_add, hx, hy, map_add, map_add]
  | mul x y _ _ hx hy => rw [map_mul, transpose_mul, hx, hy, reverse_mul, map_mul]

end TauCeti.TypeAHeckeAlgebra
