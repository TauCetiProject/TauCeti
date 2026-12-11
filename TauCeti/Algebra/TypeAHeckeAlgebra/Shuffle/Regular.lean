/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Regular.RightProjector
public import TauCeti.LinearAlgebra.Matrix.Rank.Continuous
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Continuous Young and path projections on the regular shuffle carrier

Let `H_(n+1)^reg` be the left regular module of the type-A Hecke algebra on `n + 1` strands. Its
shuffle module `Sh_k(H_(n+1)^reg)` (`TauCeti.TypeAHeckeAlgebra.shuffleRep`) is a module over the
Hecke algebra on `k + n + 1` strands. In the coordinates given by the masks and the PBW basis
`T_w` (`TauCeti.TypeAHeckeAlgebra.regularShuffleBasis`) all these modules live on one fixed
carrier, the functions on `ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))`. For a positive real
parameter the `T_w` are orthonormal for the regular trace form, so this carrier is the
orthonormal-mask Hilbert space `Sh_k(H_(n+1)^reg)` in Euclidean coordinates.

On this carrier the rescaled generators `g_i = √Q T_i` act by the explicit matrices
`TauCeti.TypeAHeckeAlgebra.regularShuffleMatrix`, whose entries are `Q`, `Q - 1`, `-√Q`, or
entries of the left regular matrices `CoxeterSystem.heckeLeftMatrix`. They are symmetric and
continuous in `Q`, including at `Q = 1`.

For a standard tableau `t` of a partition of `n + 1`, the matrix
`B_t = 1_masks ⊗ right(e_t)` (`TauCeti.TypeAHeckeAlgebra.regularShuffleRightProjector`) applies
the continuous right path projection `TauCeti.TypeAHeckeAlgebra.regularRightPathProjector` at
every mask. It commutes with the whole action of the big Hecke algebra, because right
multiplication commutes with the left regular action. For a partition `Λ` of `k + n + 1`, the
central Young projector `z_Λ(Q)` (`TauCeti.TypeAHeckeAlgebra.regularShuffleYoungProjector`) is the
action of the sum of the seminormal path idempotents of shape `Λ`. Expanding it in the PBW basis
gives coefficients from the continuous regular Young projector
`TauCeti.TypeAHeckeAlgebra.regularYoungProjector`, which makes `z_Λ` continuous through `Q = 1`.

Consequently `z_Λ(Q) B_t(Q)` is a continuous family of orthogonal projections on one fixed
finite-dimensional Euclidean space, and its rank is the same at every `Q > 0`. This is the rank
transport used to compute the multiplicities of the parabolic Pieri rule at `Q = 1`.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.regularShuffleRep`: the shuffle action on the PBW coordinates.
* `TauCeti.TypeAHeckeAlgebra.regularShuffleMatrix`: the explicit generator matrices.
* `TauCeti.TypeAHeckeAlgebra.regularShuffleRightProjector`: the projections `B_t`.
* `TauCeti.TypeAHeckeAlgebra.regularShuffleYoungProjector`: the central Young projectors `z_Λ`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.regularShuffleRep_smul_T`: the explicit matrices are the action of
  `g_i = q T_i`.
* `TauCeti.TypeAHeckeAlgebra.commute_regularShuffleRightProjector_regularShuffleRep`: `B_t`
  commutes with the action of every element of the big Hecke algebra.
* `TauCeti.TypeAHeckeAlgebra.continuousOn_regularShuffleYoungProjector`: `z_Λ` is continuous on
  `Q > 0`.
* `isStarProjection_regularShuffleYoungProjector_mul_regularShuffleRightProjector`:
  `z_Λ B_t` is an orthogonal projection.
* `rank_regularShuffleYoungProjector_mul_regularShuffleRightProjector_eq`:
  its rank is independent of `Q > 0`.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, for induction from parabolic subalgebras.
* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988),
  349–383, Section 2.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Matrix
open scoped Kronecker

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
/-- The matrix of a rescaled generator `g_i = s T_i` of `H_(k+n+1)` on the regular shuffle
carrier, defined for every scalar `s`. Two selected positions give `s²`; a selected position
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

/-- The action of `H_(k+n+1)` on the shuffle module `Sh_k` of the left regular module of
`H_(n+1)`, as matrices in the PBW coordinates `TauCeti.TypeAHeckeAlgebra.regularShuffleBasis`. -/
noncomputable def regularShuffleRep (q : Rˣ) (k n : ℕ) :
    TypeAHeckeAlgebra R q (k + (n + 1)) →ₐ[R]
      Matrix (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
        (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) R :=
  (LinearMap.toMatrixAlgEquiv (regularShuffleBasis q k n)).toAlgHom.comp
    (shuffleRep k (Algebra.lmul R (TypeAHeckeAlgebra R q (n + 1))))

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
  have hsw (h : (BraidGroup.strand i ∈ S.val ↔ BraidGroup.strandSucc i ∉ S.val)) :
      S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i) ≠ S := by
    intro he
    have := congrArg (BraidGroup.strand i ∈ ·.val) he
    simp only [ShuffleMask.mem_swap, Equiv.swap_apply_left, eq_iff_iff] at this
    tauto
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
      simp [hT, Finsupp.single_apply, eq_comm, Ne.symm (hsw (by tauto)), mul_sub, sq]
      split_ifs <;> ring
    · by_cases h2 : S' = S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)
      · subst h2
        have h3 : S ≠ S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i) :=
          Ne.symm (hsw (by tauto))
        simp [hT, Finsupp.single_apply, eq_comm, h3]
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
    have hsw (h : (BraidGroup.strand i ∈ S'.val ↔ BraidGroup.strandSucc i ∉ S'.val)) :
        S' ≠ S'.swap (BraidGroup.strand i) (BraidGroup.strandSucc i) := by
      intro he
      have := congrArg (BraidGroup.strand i ∈ ·.val) he
      simp only [ShuffleMask.mem_swap, Equiv.swap_apply_left, eq_iff_iff] at this
      tauto
    by_cases ha : BraidGroup.strand i ∈ S'.val <;> by_cases hb : BraidGroup.strandSucc i ∈ S'.val
    · simp [ha, hb, eq_comm]
    · simp [ha, hb, eq_comm, hsw (by tauto)]
    · simp [ha, hb, eq_comm, hsw (by tauto)]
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

/-- The projection `B_t = 1_masks ⊗ right(e_t)` on the regular shuffle carrier: right
multiplication by the continuous path projection
`TauCeti.TypeAHeckeAlgebra.regularRightPathProjector` in the rest coordinates, and the identity
on masks. -/
noncomputable def regularShuffleRightProjector (k : ℕ) (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Matrix (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
      (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) ℝ :=
  (1 : Matrix (ShuffleMask k (n + 1)) (ShuffleMask k (n + 1)) ℝ) ⊗ₖ
    regularRightPathProjector Q t

open Classical in
/-- The entries of `B_t`. -/
theorem regularShuffleRightProjector_apply (k : ℕ) (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (x y : ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) :
    regularShuffleRightProjector k Q t x y =
      if x.1 = y.1 then regularRightPathProjector Q t x.2 y.2 else 0 := by
  simp [regularShuffleRightProjector, Matrix.one_apply]

/-- `B_t` is symmetric. -/
@[simp]
theorem transpose_regularShuffleRightProjector (k : ℕ) (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (regularShuffleRightProjector k Q t)ᵀ = regularShuffleRightProjector k Q t := by
  rw [regularShuffleRightProjector, ← kroneckerMap_transpose, transpose_one,
    transpose_regularRightPathProjector]

/-- `B_t` varies continuously on the whole positive half-line, including `Q = 1`. -/
@[fun_prop]
theorem continuousOn_regularShuffleRightProjector (k : ℕ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ContinuousOn (fun Q : ℝ => regularShuffleRightProjector k Q t) (Set.Ioi 0) := by
  refine continuousOn_pi.mpr fun x => continuousOn_pi.mpr fun y => ?_
  simp only [regularShuffleRightProjector, kroneckerMap_apply]
  exact continuousOn_const.mul (continuousOn_pi.mp (continuousOn_pi.mp
    (continuousOn_regularRightPathProjector t) x.2) y.2)

/-- The projections `B_t` are pairwise orthogonal idempotents at every positive parameter. -/
theorem regularShuffleRightProjector_mul (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (t u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    regularShuffleRightProjector k Q t * regularShuffleRightProjector k Q u =
      if t = u then regularShuffleRightProjector k Q t else 0 := by
  rw [regularShuffleRightProjector, regularShuffleRightProjector, ← mul_kronecker_mul, one_mul,
    regularRightPathProjector_mul hQ]
  split_ifs <;> simp

/-- `B_t` is idempotent at every positive parameter. -/
theorem isIdempotentElem_regularShuffleRightProjector (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    IsIdempotentElem (regularShuffleRightProjector k Q t) := by
  simp [IsIdempotentElem, regularShuffleRightProjector_mul k hQ]

/-- The projections `B_t` resolve the identity at every positive parameter. -/
@[simp]
theorem sum_regularShuffleRightProjector (k : ℕ) {Q : ℝ} (hQ : 0 < Q) :
    ∑ t, regularShuffleRightProjector (n := n) k Q t = 1 := by
  classical
  ext ⟨S, v⟩ ⟨S', w⟩
  have h := congrFun (congrFun (sum_regularRightPathProjector (n := n) hQ) v) w
  rw [Matrix.sum_apply] at h
  by_cases hS : S = S'
  · subst hS
    simp only [Matrix.sum_apply, regularShuffleRightProjector_apply, ↓reduceIte, h,
      Matrix.one_apply, Prod.mk.injEq, true_and]
  · simp [Matrix.sum_apply, regularShuffleRightProjector_apply, hS]

/-- At a positive unit parameter, `B_t` is the matrix of right multiplication by the path
idempotent `e_t`, applied at every mask. -/
theorem regularShuffleRightProjector_eq_toMatrix (q : ℝˣ) (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    regularShuffleRightProjector k ((q : ℝ) ^ 2) t =
      LinearMap.toMatrix (regularShuffleBasis q k n) (regularShuffleBasis q k n)
        ((LinearMap.mulRight ℝ (seminormalPathIdempotent hn t)).compLeft
          (ShuffleMask k (n + 1))) := by
  classical
  ext ⟨S, v⟩ ⟨S', w⟩
  rw [regularShuffleRightProjector_apply, LinearMap.toMatrix_apply,
    regularRightPathProjector_eq_toMatrix q hq hn, LinearMap.toMatrix_apply]
  by_cases h : S = S' <;>
    simp [h, coe_basisTw]

/-- At every positive parameter, `B_t` commutes with the whole action of `H_(k+n+1)` on the
regular shuffle carrier. -/
theorem commute_regularShuffleRightProjector_regularShuffleRep (q : ℝˣ) (hq : 0 < (q : ℝ))
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (x : TypeAHeckeAlgebra ℝ q (k + (n + 1))) :
    Commute (regularShuffleRightProjector k ((q : ℝ) ^ 2) t) (regularShuffleRep q k n x) := by
  have hn (d : ℕ) (hd : 0 < d) (_ : d ≤ n + 1) : additiveContent ((q : ℝ) ^ 2) d ≠ 0 :=
    additiveContent_natCast_ne_zero_of_pos (sq_pos_of_pos hq) hd
  have h := compLeft_comp_shuffleRep (k := k)
    (ρ := Algebra.lmul ℝ (TypeAHeckeAlgebra ℝ q (n + 1)))
    (ρ' := Algebra.lmul ℝ (TypeAHeckeAlgebra ℝ q (n + 1)))
    (LinearMap.mulRight ℝ (seminormalPathIdempotent hn t))
    (fun i => LinearMap.ext fun y => by simp [mul_assoc]) x
  have hm := congrArg (LinearMap.toMatrixAlgEquiv (regularShuffleBasis q k n)) h
  simp only [← Module.End.mul_eq_comp, map_mul] at hm
  rw [regularShuffleRightProjector_eq_toMatrix q hq hn, regularShuffleRep]
  exact hm

/-- The positive square root of a positive real number, as a unit. -/
private noncomputable def sqrtUnit {Q : ℝ} (hQ : 0 < Q) : ℝˣ :=
  Units.mk0 (Real.sqrt Q) (Real.sqrt_pos.mpr hQ).ne'

private theorem sqrtUnit_pos {Q : ℝ} (hQ : 0 < Q) : 0 < (sqrtUnit hQ : ℝ) :=
  Real.sqrt_pos.mpr hQ

private theorem sqrtUnit_sq {Q : ℝ} (hQ : 0 < Q) : (sqrtUnit hQ : ℝ) ^ 2 = Q :=
  Real.sq_sqrt hQ.le

private theorem additiveContent_sq_ne_zero {q : ℝˣ} (hq : 0 < (q : ℝ)) {m : ℕ} :
    ∀ d : ℕ, 0 < d → d ≤ m → additiveContent ((q : ℝ) ^ 2) d ≠ 0 :=
  fun _ hd _ => additiveContent_natCast_ne_zero_of_pos (sq_pos_of_pos hq) hd

/-- The central Young projector `z_Λ(Q)` on the regular shuffle carrier: for `Q > 0`, the action
of the sum of the seminormal path idempotents of shape `Λ` in `H_(k+n+1)(√Q)`, in the PBW
coordinates `TauCeti.TypeAHeckeAlgebra.regularShuffleBasis`. It is `0` for `Q ≤ 0`. -/
noncomputable def regularShuffleYoungProjector (k : ℕ) (Q : ℝ) (Λ : (k + (n + 1)).Partition) :
    Matrix (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
      (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) ℝ :=
  if hQ : 0 < Q then
    regularShuffleRep (sqrtUnit hQ) k n
      (∑ t, seminormalPathIdempotent (additiveContent_sq_ne_zero (sqrtUnit_pos hQ)) ⟨Λ, t⟩)
  else 0

/-- At a positive unit parameter `q`, the Young projector at `Q = q²` is the action of the sum
of the path idempotents of shape `Λ`. -/
theorem regularShuffleYoungProjector_sq (q : ℝˣ) (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + (n + 1) → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (Λ : (k + (n + 1)).Partition) :
    regularShuffleYoungProjector k ((q : ℝ) ^ 2) Λ =
      regularShuffleRep q k n (∑ t, seminormalPathIdempotent hn ⟨Λ, t⟩) := by
  have hQ : 0 < (q : ℝ) ^ 2 := sq_pos_of_pos hq
  have hu : sqrtUnit hQ = q := Units.ext (Real.sqrt_sq hq.le)
  have key : ∀ (q' : ℝˣ) (_ : q' = q)
      (hn' : ∀ d : ℕ, 0 < d → d ≤ k + (n + 1) → additiveContent ((q' : ℝ) ^ 2) d ≠ 0),
      regularShuffleRep q' k n (∑ t, seminormalPathIdempotent hn' ⟨Λ, t⟩) =
        regularShuffleRep q k n (∑ t, seminormalPathIdempotent hn ⟨Λ, t⟩) := by
    rintro q' rfl hn'
    rfl
  simp only [regularShuffleYoungProjector, hQ, ↓reduceDIte]
  exact key _ hu _

/-- The Young projectors are idempotent at every positive parameter. -/
theorem isIdempotentElem_regularShuffleYoungProjector (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (Λ : (k + (n + 1)).Partition) :
    IsIdempotentElem (regularShuffleYoungProjector (n := n) k Q Λ) := by
  simp only [regularShuffleYoungProjector, hQ, ↓reduceDIte]
  have he := (completeOrthogonalIdempotents_seminormalPathIdempotent
    (additiveContent_sq_ne_zero (sqrtUnit_pos hQ))).toOrthogonalIdempotents.embedding
      ⟨Sigma.mk Λ, sigma_mk_injective⟩
  exact he.isIdempotentElem_sum.map _

/-- The Young projectors of distinct shapes are orthogonal at every positive parameter. -/
theorem regularShuffleYoungProjector_mul (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (Λ Λ' : (k + (n + 1)).Partition) :
    regularShuffleYoungProjector (n := n) k Q Λ * regularShuffleYoungProjector k Q Λ' =
      if Λ = Λ' then regularShuffleYoungProjector k Q Λ else 0 := by
  classical
  simp only [regularShuffleYoungProjector, hQ, ↓reduceDIte, ← map_mul]
  by_cases h : Λ = Λ'
  · subst Λ'
    simp [Finset.sum_mul, Finset.mul_sum, seminormalPathIdempotent_mul]
  · simp [Finset.sum_mul, Finset.mul_sum, seminormalPathIdempotent_mul, h]

/-- The Young projectors resolve the identity at every positive parameter. -/
@[simp]
theorem sum_regularShuffleYoungProjector (k : ℕ) {Q : ℝ} (hQ : 0 < Q) :
    ∑ Λ : (k + (n + 1)).Partition, regularShuffleYoungProjector (n := n) k Q Λ = 1 := by
  simp only [regularShuffleYoungProjector, hQ, ↓reduceDIte, ← map_sum]
  rw [← Fintype.sum_sigma (fun t => seminormalPathIdempotent _ t), sum_seminormalPathIdempotent,
    map_one]

/-- The Young projectors are symmetric at every parameter. -/
@[simp]
theorem transpose_regularShuffleYoungProjector (k : ℕ) (Q : ℝ) (Λ : (k + (n + 1)).Partition) :
    (regularShuffleYoungProjector (n := n) k Q Λ)ᵀ = regularShuffleYoungProjector k Q Λ := by
  rw [regularShuffleYoungProjector]
  split_ifs with hQ
  · rw [transpose_regularShuffleRep, map_sum]
    simp only [reverse_seminormalPathIdempotent]
  · exact transpose_zero

/-- The Young projectors commute with `B_t` at every parameter. -/
theorem commute_regularShuffleYoungProjector_regularShuffleRightProjector (k : ℕ) (Q : ℝ)
    (Λ : (k + (n + 1)).Partition)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Commute (regularShuffleYoungProjector k Q Λ) (regularShuffleRightProjector k Q t) := by
  rw [regularShuffleYoungProjector]
  split_ifs with hQ
  · have h := commute_regularShuffleRightProjector_regularShuffleRep (sqrtUnit hQ)
      (sqrtUnit_pos hQ) t
      (∑ t, seminormalPathIdempotent (additiveContent_sq_ne_zero (sqrtUnit_pos hQ)) ⟨Λ, t⟩)
    rw [sqrtUnit_sq hQ] at h
    exact h.symm
  · exact Commute.zero_left _

/-- The PBW expansion of a Young projector on the regular shuffle carrier: its coefficients are
the entries of the regular Young projector, and each `T_w` acts through a reduced word in the
explicit generator matrices. Every factor is continuous in `Q > 0`. -/
private theorem regularShuffleYoungProjector_eq_sum (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (Λ : (k + (n + 1)).Partition) :
    regularShuffleYoungProjector k Q Λ =
      ∑ w : Equiv.Perm (Fin (k + (n + 1))), regularYoungProjector (n := k + n) Q Λ w 1 •
        ((Classical.choose ((permCoxeterSystem (k + (n + 1))).exists_isReduced w)).map
          fun i => (Real.sqrt Q)⁻¹ • regularShuffleMatrix k (Real.sqrt Q) i).prod := by
  classical
  let q := sqrtUnit hQ
  let cs := permCoxeterSystem (k + (n + 1))
  have hn := additiveContent_sq_ne_zero (m := k + (n + 1)) (sqrtUnit_pos hQ)
  let z : TypeAHeckeAlgebra ℝ q (k + (n + 1)) := ∑ t, seminormalPathIdempotent hn ⟨Λ, t⟩
  have hcoef (w : Equiv.Perm (Fin (k + (n + 1)))) :
      regularYoungProjector (n := k + n) Q Λ w 1 = (basisTw q cs).repr z w := by
    have h (t) := regularPathProjector_eq_leftMulMatrix (n := k + n) q (sqrtUnit_pos hQ) hn ⟨Λ, t⟩
    simp only [q, sqrtUnit_sq hQ] at h
    rw [regularYoungProjector_def]
    simp only [h, ← map_sum]
    rw [Algebra.leftMulMatrix_eq_repr_mul, coe_basisTw, Tw_one, mul_one]
    rfl
  have hTw (w : Equiv.Perm (Fin (k + (n + 1)))) :
      regularShuffleRep q k n (Tw q cs w) =
        ((Classical.choose (cs.exists_isReduced w)).map
          fun i => (Real.sqrt Q)⁻¹ • regularShuffleMatrix k (Real.sqrt Q) i).prod := by
    obtain ⟨hω, hw⟩ := Classical.choose_spec (cs.exists_isReduced w)
    conv_lhs => rw [hw, Tw_wordProd cs hω, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply, regularShuffleRep_T]
    simp [q, sqrtUnit]
  have hz : z = ∑ w, (basisTw q cs).repr z w • Tw q cs w := by
    conv_lhs => rw [← (basisTw q cs).sum_repr z]
    simp only [coe_basisTw]
  simp only [regularShuffleYoungProjector, hQ, ↓reduceDIte]
  change regularShuffleRep q k n z = _
  rw [hz, map_sum]
  simp only [map_smul, hTw, hcoef]

/-- The Young projectors vary continuously on the whole positive half-line, including
`Q = 1`. -/
@[fun_prop]
theorem continuousOn_regularShuffleYoungProjector (k : ℕ) (Λ : (k + (n + 1)).Partition) :
    ContinuousOn (fun Q : ℝ => regularShuffleYoungProjector (n := n) k Q Λ) (Set.Ioi 0) := by
  refine ContinuousOn.congr (f := fun Q : ℝ =>
      ∑ w : Equiv.Perm (Fin (k + (n + 1))), regularYoungProjector (n := k + n) Q Λ w 1 •
        ((Classical.choose ((permCoxeterSystem (k + (n + 1))).exists_isReduced w)).map
          fun i => (Real.sqrt Q)⁻¹ • regularShuffleMatrix k (Real.sqrt Q) i).prod) ?_
    fun Q hQ => regularShuffleYoungProjector_eq_sum k hQ Λ
  refine continuousOn_finsetSum _ fun w _ => ?_
  have hc : ContinuousOn (fun Q : ℝ => regularYoungProjector (n := k + n) Q Λ w 1) (Set.Ioi 0) :=
    continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_regularYoungProjector (n := k + n) Λ) w) 1
  have hg (i : Fin (k + (n + 1) - 1)) : ContinuousOn
      (fun Q : ℝ => (Real.sqrt Q)⁻¹ • regularShuffleMatrix k (Real.sqrt Q) i) (Set.Ioi 0) :=
    ((Real.continuous_sqrt.continuousOn).inv₀ fun Q hQ => (Real.sqrt_pos.mpr hQ).ne').smul
      ((continuous_regularShuffleMatrix i).comp Real.continuous_sqrt).continuousOn
  exact hc.smul (continuousOn_list_prod _ fun i _ => hg i)

/-- At every positive parameter, `z_Λ B_t` is an orthogonal projection of the fixed Euclidean
carrier: a symmetric idempotent matrix. -/
theorem isStarProjection_regularShuffleYoungProjector_mul_regularShuffleRightProjector (k : ℕ)
    {Q : ℝ} (hQ : 0 < Q) (Λ : (k + (n + 1)).Partition)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    IsStarProjection (regularShuffleYoungProjector k Q Λ * regularShuffleRightProjector k Q t) := by
  have hc := commute_regularShuffleYoungProjector_regularShuffleRightProjector k Q Λ t
  refine ⟨(isIdempotentElem_regularShuffleYoungProjector k hQ Λ).mul_of_commute hc
    (isIdempotentElem_regularShuffleRightProjector k hQ t), ?_⟩
  rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_regularShuffleYoungProjector, transpose_regularShuffleRightProjector, hc.eq]

/-- `z_Λ B_t` varies continuously on the whole positive half-line, including `Q = 1`. -/
@[fun_prop]
theorem continuousOn_regularShuffleYoungProjector_mul_regularShuffleRightProjector (k : ℕ)
    (Λ : (k + (n + 1)).Partition)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ContinuousOn
      (fun Q : ℝ => regularShuffleYoungProjector k Q Λ * regularShuffleRightProjector k Q t)
      (Set.Ioi 0) :=
  (continuousOn_regularShuffleYoungProjector k Λ).mul
    (continuousOn_regularShuffleRightProjector k t)

/-- **Rank constancy.** The rank of `z_Λ B_t` on the fixed regular shuffle carrier is the same at
all positive parameters, so it may be computed at `Q = 1`. -/
theorem rank_regularShuffleYoungProjector_mul_regularShuffleRightProjector_eq (k : ℕ)
    {Q Q' : ℝ} (hQ : 0 < Q) (hQ' : 0 < Q') (Λ : (k + (n + 1)).Partition)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (regularShuffleYoungProjector k Q Λ * regularShuffleRightProjector k Q t).rank =
      (regularShuffleYoungProjector k Q' Λ * regularShuffleRightProjector k Q' t).rank :=
  ContinuousOn.matrix_rank_mul_eq_of_isIdempotentElem
    (continuousOn_regularShuffleYoungProjector k Λ)
    (continuousOn_regularShuffleRightProjector k t)
    (fun _ hQ => isIdempotentElem_regularShuffleYoungProjector k hQ Λ)
    (fun _ hQ => isIdempotentElem_regularShuffleRightProjector k hQ t)
    (fun Q _ => commute_regularShuffleYoungProjector_regularShuffleRightProjector k Q Λ t)
    isPreconnected_Ioi hQ hQ'

end TauCeti.TypeAHeckeAlgebra
