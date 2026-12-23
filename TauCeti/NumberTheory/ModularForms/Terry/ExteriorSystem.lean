/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ExteriorAlgebra

/-!
# Exterior systems for graded covariant jets

This module constructs induced infinitesimal systems, their graded companion matrices, cusp
spectra, and the explicit rank-three second-exterior-power interface.
-/

public noncomputable section

open Finset Matrix
open scoped BigOperators

namespace TauCeti

/-- Summing one replacement coefficient against exterior coordinates selects its unique sorted
replacement coordinate, or vanishes for an invalid or repeated replacement. -/
public theorem sum_exteriorReplacementTerm_mul [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) (I : ExteriorIndex s r)
    (j l : Fin s) (w : ExteriorIndex s r → R) :
    (∑ J, exteriorReplacementTerm A I J j l * w J) =
      if hj : j ∈ I.val then
        if hl : l ∈ erase I.val j then 0 else
          (exteriorReplacementSign I.val j l : R) * A j l *
            w (exteriorReplacementIndex I j l hj hl)
      else 0 := by
  by_cases hj : j ∈ I.val
  · by_cases hl : l ∈ erase I.val j
    · simp [hj, hl, exteriorReplacementTerm]
    · rw [dite_eq_left hj, dite_eq_right hl]
      let K := exteriorReplacementIndex I j l hj hl
      rw [Finset.sum_eq_single K]
      · simp [exteriorReplacementTerm, hj, hl, K, exteriorReplacementIndex]
      · intro J _ hJK
        unfold exteriorReplacementTerm
        rw [ite_eq_right]
        · simp
        · intro hJ
          apply hJK
          exact Subtype.ext hJ.2.2.symm
      · simp
  · simp [hj, exteriorReplacementTerm]

/-- Sum over canonical positions equals sum over the underlying exterior subset. -/
public theorem sum_orderEmb (I : ExteriorIndex s r) (f : Fin s → R) [AddCommMonoid R] :
    ∑ p, f (I.orderEmb p) = ∑ j ∈ I.val, f j := by
  refine Finset.sum_bij (fun p _ ↦ I.orderEmb p) ?_ ?_ ?_ ?_
  · exact fun p _ ↦ I.orderEmb_mem p
  · intro p _ q _ hpq
    exact I.orderEmb.injective hpq
  · intro j hj
    have hrange : Set.range I.orderEmb = I.val := by
      unfold ExteriorIndex.orderEmb
      exact Finset.range_orderEmbOfFin I.val I.property
    have hj' : j ∈ Set.range I.orderEmb := by
      rw [hrange]
      exact hj
    obtain ⟨p, rfl⟩ := hj'
    exact ⟨p, Finset.mem_univ p, rfl⟩
  · simp

/-- The exterior coordinate weight is the sum of the selected covariant-jet row weights. -/
public theorem exteriorCoordinateWeight_eq_sum_orderEmb (k : ℤ) (I : ExteriorIndex s r) :
    exteriorCoordinateWeight k I =
      ∑ p : Fin r, (k + 2 * (I.orderEmb p).val : ℤ) := by
  rw [sum_add_distrib, sum_orderEmb I (fun j : Fin s ↦ (2 * j.val : ℤ))]
  simp only [sum_const, card_fin, nsmul_eq_mul]
  unfold exteriorCoordinateWeight exteriorIndexSum
  rw [Finset.mul_sum]

/-- Products of the selected graded automorphy factors combine to the exact exterior weight. -/
public theorem prod_zpow_covariantJetWeight [Field R] (a : R) (ha : a ≠ 0)
    (k : ℤ) (I : ExteriorIndex s r) :
    (∏ p : Fin r, a ^ (k + 2 * (I.orderEmb p).val : ℤ)) =
      a ^ exteriorCoordinateWeight k I := by
  rw [exteriorCoordinateWeight_eq_sum_orderEmb]
  have hprod : ∀ S : Finset (Fin r),
      (∏ p ∈ S, a ^ (k + 2 * (I.orderEmb p).val : ℤ)) =
        a ^ ∑ p ∈ S, (k + 2 * (I.orderEmb p).val : ℤ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
        rw [prod_insert hp, sum_insert hp, ih]
        exact (zpow_add₀ ha _ _).symm
  simpa using hprod univ

/-- Matrix multiplication by the induced exterior-system matrix is exactly the signed sum over
ambient row replacements. -/
public theorem exteriorSystemMatrix_mul [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) (I : ExteriorIndex s r)
    (w : ExteriorIndex s r → R) :
    (∑ J, exteriorSystemMatrix A I J * w J) =
      ∑ j ∈ I.val, ∑ l : Fin s,
        if hj : j ∈ I.val then
          if hl : l ∈ erase I.val j then 0 else
            (exteriorReplacementSign I.val j l : R) * A j l *
              w (exteriorReplacementIndex I j l hj hl)
        else 0 := by
  let F : Fin s → R := fun j ↦ ∑ l : Fin s,
    if hj : j ∈ I.val then
      if hl : l ∈ erase I.val j then 0 else
        (exteriorReplacementSign I.val j l : R) * A j l *
          w (exteriorReplacementIndex I j l hj hl)
    else 0
  calc
    (∑ J, exteriorSystemMatrix A I J * w J) = ∑ j, F j := by
      simp_rw [exteriorSystemMatrix, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      exact sum_exteriorReplacementTerm_mul A I j l w
    _ = ∑ j ∈ I.val, F j :=
      (Finset.sum_subset (Finset.subset_univ I.val) (by
        intro j _ hj
        simp [F, hj])).symm
    _ = _ := by rfl

/-- First variation of the matrix of exterior minors in an arbitrary matrix direction. -/
@[expose] public def exteriorMatrixTangent [CommRing R]
    (P Q : Matrix (Fin s) (Fin s) R) :
    Matrix (ExteriorIndex s r) (ExteriorIndex s r) R :=
  fun I K => ∑ p : Fin r,
    ((P.submatrix I.orderEmb K.orderEmb).updateRow p
      (fun q => Q (I.orderEmb p) (K.orderEmb q))).det

/-- The tangent of exterior minors is unchanged when the base and direction are both
transposed. -/
public theorem exteriorMatrixTangent_transpose [CommRing R]
    (P Q : Matrix (Fin s) (Fin s) R) :
    exteriorMatrixTangent (r := r) P.transpose Q.transpose =
      (exteriorMatrixTangent (r := r) P Q).transpose := by
  ext K I
  let M := P.submatrix I.orderEmb K.orderEmb
  let N := Q.submatrix I.orderEmb K.orderEmb
  change (∑ p, (M.transpose.updateRow p (N.transpose p)).det) =
    ∑ p, (M.updateRow p (N p)).det
  calc
    _ = ∑ p, (M.updateCol p (fun q => N q p)).det := by
      apply sum_congr rfl
      intro p _
      rw [Matrix.updateRow_transpose, Matrix.det_transpose]
      rfl
    _ = _ := (sum_det_updateRow_eq_sum_det_updateCol M N).symm

/-- Acting infinitesimally before taking exterior minors is the first variation in direction
`A * P`. -/
public theorem exteriorSystemMatrix_mul_exteriorMatrix [CommRing R]
    (A P : Matrix (Fin s) (Fin s) R) :
    exteriorSystemMatrix (r := r) A * exteriorMatrix r P =
      exteriorMatrixTangent P (A * P) := by
  ext I K
  cases r with
  | zero =>
      have hzero : exteriorSystemMatrix (r := 0) A = 0 := by
        ext I J
        rw [I.eq_empty, J.eq_empty]
        simp [exteriorSystemMatrix, exteriorReplacementTerm, ExteriorIndex.empty]
      rw [hzero]
      simp [exteriorMatrixTangent]
  | succ n =>
      rw [Matrix.mul_apply, exteriorSystemMatrix_mul]
      unfold exteriorMatrixTangent
      simp_rw [Matrix.mul_apply, det_updateRow_fintype_sum_smul]
      rw [← sum_orderEmb I]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro l _
      have hj := I.orderEmb_mem p
      rw [dite_eq_left hj]
      by_cases hl : l ∈ erase I.val (I.orderEmb p)
      · rw [dite_eq_left hl]
        have hlrange : l ∈ Set.range I.orderEmb := by
          rw [ExteriorIndex.orderEmb, Finset.range_orderEmbOfFin]
          exact mem_of_mem_erase hl
        obtain ⟨p', hp'⟩ := hlrange
        have hne : p' ≠ p := by
          intro _h
          subst p'
          exact (Finset.notMem_erase (I.orderEmb p) I.val) (hp' ▸ hl)
        have hzero :
            ((P.submatrix I.orderEmb K.orderEmb).updateRow p
              (fun q => P l (K.orderEmb q))).det = 0 := by
          apply Matrix.det_zero_of_row_eq hne
          funext q
          simp [Matrix.updateRow_ne hne, hp']
        rw [hzero, mul_zero]
      · rw [dite_eq_right hl]
        change (exteriorReplacementSign I.val (I.orderEmb p) l : R) *
              A (I.orderEmb p) l *
                exteriorMatrix (n + 1) P
                  (exteriorReplacementIndex I (I.orderEmb p) l hj hl) K =
            A (I.orderEmb p) l *
              ((Matrix.of fun i q => P (I.orderEmb i) (K.orderEmb q)).updateRow p
                (fun q => P l (K.orderEmb q))).det
        rw [solutionMinor_updateRow_eq_replacementSign
          (fun i q => P i (K.orderEmb q)) I p l hl]
        change _ = A (I.orderEmb p) l *
          ((exteriorReplacementSign I.val (I.orderEmb p) l : R) *
            exteriorMatrix (n + 1) P
              (exteriorReplacementIndex I (I.orderEmb p) l hj hl) K)
        ring

/-- Acting infinitesimally after taking exterior minors is the first variation in direction
`P * B`. -/
public theorem exteriorMatrix_mul_exteriorSystemMatrix [CommRing R]
    (P B : Matrix (Fin s) (Fin s) R) :
    exteriorMatrix r P * exteriorSystemMatrix (r := r) B =
      exteriorMatrixTangent P (P * B) := by
  rw [← Matrix.transpose_inj]
  rw [Matrix.transpose_mul, ← exteriorSystemMatrix_transpose, ← exteriorMatrix_transpose,
    ← exteriorMatrixTangent_transpose, Matrix.transpose_mul]
  exact exteriorSystemMatrix_mul_exteriorMatrix B.transpose P.transpose

/-- An ambient intertwining relation induces the corresponding relation on every exterior
system. -/
public theorem exteriorSystemMatrix_intertwines [CommRing R]
    (A P B : Matrix (Fin s) (Fin s) R) (hintertwines : A * P = P * B) :
    exteriorSystemMatrix (r := r) A * exteriorMatrix r P =
      exteriorMatrix r P * exteriorSystemMatrix (r := r) B := by
  calc
    _ = exteriorMatrixTangent P (A * P) :=
      exteriorSystemMatrix_mul_exteriorMatrix A P
    _ = exteriorMatrixTangent P (P * B) := congrArg (exteriorMatrixTangent P) hintertwines
    _ = _ := (exteriorMatrix_mul_exteriorSystemMatrix P B).symm

@[simp]
theorem exteriorReplacementTerm_repeated [CommRing R] (A : Matrix (Fin s) (Fin s) R)
    (I J : ExteriorIndex s r) (j l : Fin s) (hl : l ∈ erase I.val j) :
    exteriorReplacementTerm A I J j l = 0 := by
  simp [exteriorReplacementTerm, hl]

@[simp]
theorem exteriorSystemMatrix_zero [CommRing R] (A : Matrix (Fin s) (Fin s) R) :
    exteriorSystemMatrix (r := 0) A = 0 := by
  ext I J
  rw [I.eq_empty, J.eq_empty]
  simp [exteriorSystemMatrix, exteriorReplacementTerm, ExteriorIndex.empty]

/-- An upper-triangular ambient system induces an upper block-triangular exterior system when
coordinates are grouped by the sum of their indices.  Equal-sum blocks are retained, so this
statement does not discard nilpotent couplings inside a repeated-exponent block. -/
public theorem exteriorSystemMatrix_blockTriangular_indexSum [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) (hA : A.IsUpperTriangular) :
    (exteriorSystemMatrix (r := r) A).BlockTriangular exteriorIndexSum := by
  classical
  intro I _J hJI
  unfold exteriorSystemMatrix
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro l _
  unfold exteriorReplacementTerm
  split
  · rename_i hreplace
    obtain ⟨hj, hl, hJ⟩ := hreplace
    by_cases hlj : l < j
    · rw [hA hlj, mul_zero]
    · have hsum := sum_exteriorReplacement I.val j l hj hl
      rw [hJ] at hsum
      unfold exteriorIndexSum at hJI
      omega
  · rfl

/-- The diagonal entry of an induced exterior system is the sum of the selected ambient diagonal
entries. -/
public theorem exteriorSystemMatrix_apply_self [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) (I : ExteriorIndex s r) :
    exteriorSystemMatrix A I I = ∑ j ∈ I.val, A j j := by
  classical
  unfold exteriorSystemMatrix
  have hinner : ∀ j : Fin s, (∑ l, exteriorReplacementTerm A I I j l) =
      if j ∈ I.val then A j j else 0 := by
    intro j
    by_cases hjI : j ∈ I.val
    · simp only [hjI, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [exteriorReplacementTerm, hjI]
      · intro l _ hlj
        unfold exteriorReplacementTerm
        split
        · rename_i hreplace
          obtain ⟨hj, hl, hI⟩ := hreplace
          have hsum := sum_exteriorReplacement I.val j l hj hl
          rw [hI] at hsum
          have hjl : j = l := Fin.ext (by omega)
          exact (hlj hjl.symm).elim
        · rfl
      · simp
    · simp [hjI]
      simp [exteriorReplacementTerm, hjI]
  simp_rw [hinner]
  symm
  simp

/-- Distinct exterior coordinates with the same index sum do not couple. -/
public theorem exteriorSystemMatrix_eq_zero_of_indexSum_eq [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) (I J : ExteriorIndex s r)
    (hIJ : I ≠ J) (hsum : exteriorIndexSum I = exteriorIndexSum J) :
    exteriorSystemMatrix A I J = 0 := by
  classical
  unfold exteriorSystemMatrix
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro l _
  unfold exteriorReplacementTerm
  split
  · rename_i hreplace
    obtain ⟨hj, hl, hJ⟩ := hreplace
    have hreplSum := sum_exteriorReplacement I.val j l hj hl
    rw [hJ] at hreplSum
    unfold exteriorIndexSum at hsum
    have _hjl : j = l := Fin.ext (by omega)
    subst l
    have hsets : I.val = J.val := (exteriorReplacement_self I.val j hj).symm.trans hJ
    exact (hIJ (Subtype.ext hsets)).elim
  · rfl

/-- For an upper-triangular ambient system, the characteristic polynomial of every exterior
power is the product of the linear factors indexed by subsets.  Repeated subset sums remain
repeated factors; no distinctness assumption on the diagonal entries is needed. -/
public theorem charpoly_exteriorSystemMatrix_of_isUpperTriangular [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) (hA : A.IsUpperTriangular) :
    (exteriorSystemMatrix (r := r) A).charpoly =
      ∏ I : ExteriorIndex s r, (Polynomial.X - Polynomial.C (∑ j ∈ I.val, A j j)) := by
  classical
  let B := exteriorSystemMatrix (r := r) A
  have hblocks (a : ℤ) : B.toSquareBlock exteriorIndexSum a =
      Matrix.diagonal (fun I : {I : ExteriorIndex s r // exteriorIndexSum I = a} =>
        ∑ j ∈ I.val.val, A j j) := by
    ext I J
    change exteriorSystemMatrix A I.val J.val = _
    by_cases hIJ : I = J
    · subst J
      rw [exteriorSystemMatrix_apply_self]
      simp
    · rw [exteriorSystemMatrix_eq_zero_of_indexSum_eq A I.val J.val]
      · simp [hIJ]
      · exact fun h => hIJ (Subtype.ext h)
      · exact I.property.trans J.property.symm
  rw [(exteriorSystemMatrix_blockTriangular_indexSum A hA).charpoly_eq]
  apply Finset.prod_image'
  intro I _
  rw [hblocks, Matrix.charpoly_diagonal]
  simpa using
    (Finset.prod_subtype
      (Finset.univ.filter fun J : ExteriorIndex s r => exteriorIndexSum J = exteriorIndexSum I)
      (by simp) (fun J : ExteriorIndex s r =>
        Polynomial.X - Polynomial.C (∑ j ∈ J.val, A j j))).symm

/-- Transfer the complete exterior spectrum through an ambient intertwiner to an
upper-triangular indicial presentation.  The triangular matrix need not be diagonal: repeated
diagonal entries and nilpotent blocks are retained.  The coefficients form an arbitrary commutative
ring, such as a ring of holomorphic functions: the exterior system matrix is conjugated by the unit
`exteriorMatrix r P`. -/
public theorem charpoly_exteriorSystemMatrix_of_intertwines_upperTriangular [CommRing R]
    (A T P : Matrix (Fin s) (Fin s) R) (hP : IsUnit P) (hT : T.IsUpperTriangular)
    (hintertwines : A * P = P * T) :
    (exteriorSystemMatrix (r := r) A).charpoly =
      ∏ I : ExteriorIndex s r, (Polynomial.X - Polynomial.C (∑ j ∈ I.val, T j j)) := by
  obtain ⟨U, hU⟩ := isUnit_exteriorMatrix (r := r) hP
  have hintertwinesExterior := exteriorSystemMatrix_intertwines (r := r) A P T hintertwines
  rw [← hU] at hintertwinesExterior
  have hconj : exteriorSystemMatrix (r := r) A =
      U.val * exteriorSystemMatrix (r := r) T * U.val⁻¹ := by
    rw [← hintertwinesExterior, ← Matrix.coe_units_inv, mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj]
  exact charpoly_exteriorSystemMatrix_of_isUpperTriangular T hT

/-- Companion matrix of a monic order-`s` covariant equation.  Rows below the last shift a jet
index up by one; the last row contains `-b_l`. -/
@[expose] public def covariantCompanionMatrix [CommRing R] (b : Fin s → R) :
    Matrix (Fin s) (Fin s) R :=
  fun j l ↦
    if h : j.val + 1 < s then
      if l = ⟨j.val + 1, h⟩ then 1 else 0
    else -b l

theorem covariantCompanionMatrix_of_not_last [CommRing R] (b : Fin s → R) (j l : Fin s)
    (h : j.val + 1 < s) :
    covariantCompanionMatrix b j l = if l = ⟨j.val + 1, h⟩ then 1 else 0 := by
  simp [covariantCompanionMatrix, h]

theorem covariantCompanionMatrix_last [CommRing R] (b : Fin (s + 1) → R) (l : Fin (s + 1)) :
    covariantCompanionMatrix b (Fin.last s) l = -b l := by
  simp [covariantCompanionMatrix]

/-- Full native exterior coefficient matrix of the monic covariant jet system. -/
@[expose] public def exteriorCovariantJetMatrix [CommRing R] (b : Fin s → R) (r : ℕ) :
    Matrix (ExteriorIndex s r) (ExteriorIndex s r) R :=
  exteriorSystemMatrix (covariantCompanionMatrix b)

@[simp]
theorem exteriorCovariantJetMatrix_zero [CommRing R] (b : Fin s → R) :
    exteriorCovariantJetMatrix b 0 = 0 :=
  exteriorSystemMatrix_zero _

/-- The weight required of an entry from coordinate `J` into the derivative of coordinate `I`. -/
@[expose] public def exteriorEntryWeight (k : ℤ) (I J : ExteriorIndex s r) : ℤ :=
  exteriorCoordinateWeight k I + 2 - exteriorCoordinateWeight k J

theorem exteriorEntryWeight_eq (k : ℤ) (I J : ExteriorIndex s r) :
    exteriorEntryWeight k I J =
      2 + 2 * (exteriorIndexSum I - exteriorIndexSum J) := by
  unfold exteriorEntryWeight exteriorCoordinateWeight
  ring

/-- Exact degree of a non-repeated replacement coefficient from `J` into the derivative of `I`.
For a companion shift `l = j + 1` this is zero; for replacement of the last jet by `l` it is
`2 (s - l)`. -/
public theorem exteriorEntryWeight_of_replacement (k : ℤ) (I J : ExteriorIndex s r)
    (j l : Fin s) (hj : j ∈ I.val) (hl : l ∉ erase I.val j)
    (hJ : exteriorReplacement I.val j l = J.val) :
    exteriorEntryWeight k I J = 2 + 2 * ((j.val : ℤ) - l.val) := by
  rw [exteriorEntryWeight_eq]
  have hsum := sum_exteriorReplacement I.val j l hj hl
  rw [hJ] at hsum
  unfold exteriorIndexSum
  rw [hsum]
  ring

/-- Every nonzero summand of the covariant companion exterior matrix has its exact graded degree:
zero for a jet shift and `2 (s-l)` for a last-row MLDE coefficient. -/
public theorem exteriorEntryWeight_covariantTerm (k : ℤ) (b : Fin s → R)
    [CommRing R] (I J : ExteriorIndex s r) (j l : Fin s)
    (hterm : exteriorReplacementTerm (covariantCompanionMatrix b) I J j l ≠ 0) :
    if _h : j.val + 1 < s then exteriorEntryWeight k I J = 0
    else exteriorEntryWeight k I J = 2 * ((s : ℤ) - l.val) := by
  simp only [exteriorReplacementTerm] at hterm
  split at hterm <;> rename_i hreplace
  · obtain ⟨hj, hl, hJ⟩ := hreplace
    have hweight := exteriorEntryWeight_of_replacement k I J j l hj hl hJ
    split <;> rename_i hshift
    · have hal : covariantCompanionMatrix b j l ≠ 0 := by
        intro hal
        simp [hal] at hterm
      have _hlsucc : l = ⟨j.val + 1, hshift⟩ := by
        by_contra hne
        simp [covariantCompanionMatrix, hshift, hne] at hal
      subst l
      simpa using hweight
    · rw [hweight]
      omega
  · exact (hterm rfl).elim

/-- Exterior indicial exponent attached to a subset.  Equal sums are intentionally retained at
distinct subset indices, so this family records algebraic multiplicity rather than a set. -/
@[expose] public def exteriorIndicialExponent (alpha : Fin s → ℂ) (I : ExteriorIndex s r) : ℂ :=
  ∑ i ∈ I.val, alpha i

/-- Diagonal exterior indicial matrix for a diagonal original indicial system. -/
@[expose] public def exteriorDiagonalIndicialMatrix (alpha : Fin s → ℂ) :
    Matrix (ExteriorIndex s r) (ExteriorIndex s r) ℂ :=
  diagonal (exteriorIndicialExponent alpha)

/-- In a diagonal ambient system, the sum over possible replacement columns keeps only the
self-replacement, and only on the same exterior coordinate. -/
public theorem sum_exteriorReplacementTerm_diagonal [CommRing R]
    (d : Fin s → R) (I J : ExteriorIndex s r) (j : Fin s) :
    (∑ l, exteriorReplacementTerm (diagonal d) I J j l) =
      if j ∈ I.val ∧ I = J then d j else 0 := by
  classical
  rw [Finset.sum_eq_single j]
  · by_cases hj : j ∈ I.val
    · by_cases hIJ : I = J
      · subst J
        simp [exteriorReplacementTerm, hj]
      · have hval : I.val ≠ J.val := fun h ↦ hIJ (Subtype.ext h)
        simp [exteriorReplacementTerm, hj, hIJ, hval]
    · simp [exteriorReplacementTerm, hj]
  · intro l _ hlj
    have hjl : j ≠ l := Ne.symm hlj
    simp [exteriorReplacementTerm, hjl]
  · simp

/-- For a diagonal constant indicial system, the induced exterior system is exactly diagonal
with the subset-indexed sums of the original exponents. -/
public theorem exteriorSystemMatrix_diagonal [CommRing R] (d : Fin s → R) (r : ℕ) :
    exteriorSystemMatrix (r := r) (diagonal d) =
      diagonal (fun I : ExteriorIndex s r => ∑ j ∈ I.val, d j) := by
  classical
  ext I J
  unfold exteriorSystemMatrix
  simp_rw [sum_exteriorReplacementTerm_diagonal]
  by_cases hIJ : I = J
  · subst J
    simp
  · simp [hIJ]

/-- For a diagonal constant indicial system, the induced exterior system is exactly diagonal
with the subset-indexed sums of the original exponents. -/
public theorem exteriorSystemMatrix_diagonal_indicial (alpha : Fin s → ℂ) (r : ℕ) :
    exteriorSystemMatrix (r := r) (diagonal alpha) =
      exteriorDiagonalIndicialMatrix (r := r) alpha := by
  rw [exteriorSystemMatrix_diagonal]
  rfl

/-- The infinitesimal exterior-system construction is additive. -/
public theorem exteriorSystemMatrix_add [CommRing R]
    (A B : Matrix (Fin s) (Fin s) R) :
    exteriorSystemMatrix (r := r) (A + B) =
      exteriorSystemMatrix A + exteriorSystemMatrix B := by
  ext I J
  have hterm (j l : Fin s) :
      exteriorReplacementTerm (A + B) I J j l =
        exteriorReplacementTerm A I J j l + exteriorReplacementTerm B I J j l := by
    unfold exteriorReplacementTerm
    split <;> simp [mul_add, *]
  simp only [exteriorSystemMatrix, hterm, sum_add_distrib, Matrix.add_apply]

/-- The diagonal cusp spectrum is the product indexed by all exterior coordinates.  Since the
product ranges over `ExteriorIndex s r`, repeated exponent sums retain their multiplicities. -/
public theorem charpoly_exteriorSystemMatrix_diagonal_indicial
    (alpha : Fin s → ℂ) (r : ℕ) :
    (exteriorSystemMatrix (r := r) (diagonal alpha)).charpoly =
      ∏ I : ExteriorIndex s r,
        (Polynomial.X - Polynomial.C (exteriorIndicialExponent alpha I)) := by
  rw [exteriorSystemMatrix_diagonal_indicial]
  exact Matrix.charpoly_diagonal _

@[simp]
theorem exteriorDiagonalIndicialMatrix_apply (alpha : Fin s → ℂ)
    (I : ExteriorIndex s r) :
    exteriorDiagonalIndicialMatrix alpha I I = exteriorIndicialExponent alpha I := by
  simp [exteriorDiagonalIndicialMatrix]

@[simp]
theorem exteriorIndicialExponent_zero (alpha : Fin s → ℂ) (I : ExteriorIndex s 0) :
    exteriorIndicialExponent alpha I = 0 := by
  rw [I.eq_empty]
  simp [exteriorIndicialExponent, ExteriorIndex.empty]

/-! ### Rank-three, second-exterior-power regression interface -/

/-- The `01` coordinate of the second exterior power in rank three. -/
@[expose] public def exteriorIndexThree01 : ExteriorIndex 3 2 := ⟨{0, 1}, by decide⟩

/-- The `02` coordinate of the second exterior power in rank three. -/
@[expose] public def exteriorIndexThree02 : ExteriorIndex 3 2 := ⟨{0, 2}, by decide⟩

/-- The `12` coordinate of the second exterior power in rank three. -/
@[expose] public def exteriorIndexThree12 : ExteriorIndex 3 2 := ⟨{1, 2}, by decide⟩

/-- The canonical enumeration `01, 02, 12` of the second exterior coordinates in rank three. -/
@[expose] public def rankThreeExteriorIndex : Fin 3 → ExteriorIndex 3 2 :=
  ![exteriorIndexThree01, exteriorIndexThree02, exteriorIndexThree12]

@[simp] theorem exteriorIndexThree01_orderEmb_zero : exteriorIndexThree01.orderEmb 0 = 0 := by
  simpa [ExteriorIndex.orderEmb, exteriorIndexThree01] using
    (Finset.orderEmbOfFin_zero (s := ({0, 1} : Finset (Fin 3))) (k := 2) (by decide)
      (by decide))

@[simp] theorem exteriorIndexThree01_orderEmb_one : exteriorIndexThree01.orderEmb 1 = 1 := by
  simpa [ExteriorIndex.orderEmb, exteriorIndexThree01] using
    (Finset.orderEmbOfFin_last (s := ({0, 1} : Finset (Fin 3))) (k := 2) (by decide)
      (by decide))

@[simp] theorem exteriorIndexThree02_orderEmb_zero : exteriorIndexThree02.orderEmb 0 = 0 := by
  simpa [ExteriorIndex.orderEmb, exteriorIndexThree02] using
    (Finset.orderEmbOfFin_zero (s := ({0, 2} : Finset (Fin 3))) (k := 2) (by decide)
      (by decide))

@[simp] theorem exteriorIndexThree02_orderEmb_one : exteriorIndexThree02.orderEmb 1 = 2 := by
  simpa [ExteriorIndex.orderEmb, exteriorIndexThree02] using
    (Finset.orderEmbOfFin_last (s := ({0, 2} : Finset (Fin 3))) (k := 2) (by decide)
      (by decide))

@[simp] theorem exteriorIndexThree12_orderEmb_zero : exteriorIndexThree12.orderEmb 0 = 1 := by
  simpa [ExteriorIndex.orderEmb, exteriorIndexThree12] using
    (Finset.orderEmbOfFin_zero (s := ({1, 2} : Finset (Fin 3))) (k := 2) (by decide)
      (by decide))

@[simp] theorem exteriorIndexThree12_orderEmb_one : exteriorIndexThree12.orderEmb 1 = 2 := by
  simpa [ExteriorIndex.orderEmb, exteriorIndexThree12] using
    (Finset.orderEmbOfFin_last (s := ({1, 2} : Finset (Fin 3))) (k := 2) (by decide)
      (by decide))

/-- The second compound matrix in rank three, displayed in the canonical order `01, 02, 12`. -/
@[expose] public def exteriorMatrixThreeTwo [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  fun i j ↦ exteriorMatrix 2 M (rankThreeExteriorIndex i) (rankThreeExteriorIndex j)

/-- The second exterior matrix in rank three, in the ordered `01`, `02`, `12` basis. -/
@[simp]
public theorem exteriorMatrixThreeTwo_apply [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    exteriorMatrixThreeTwo M = !![
      M 0 0 * M 1 1 - M 0 1 * M 1 0,
        M 0 0 * M 1 2 - M 0 2 * M 1 0,
        M 0 1 * M 1 2 - M 0 2 * M 1 1;
      M 0 0 * M 2 1 - M 0 1 * M 2 0,
        M 0 0 * M 2 2 - M 0 2 * M 2 0,
        M 0 1 * M 2 2 - M 0 2 * M 2 1;
      M 1 0 * M 2 1 - M 1 1 * M 2 0,
        M 1 0 * M 2 2 - M 1 2 * M 2 0,
        M 1 1 * M 2 2 - M 1 2 * M 2 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [exteriorMatrixThreeTwo, rankThreeExteriorIndex, exteriorMatrix,
      exteriorMinor, Matrix.det_fin_two]

/-- The rank-three instance of the compound-matrix determinant theorem.  It is the exponent-two
case required by a second exterior power and is proved from the actual minors. -/
public theorem det_exteriorMatrixThreeTwo [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    (exteriorMatrixThreeTwo M).det = M.det ^ 2 := by
  rw [exteriorMatrixThreeTwo_apply]
  simp [Matrix.det_fin_three]
  ring

/-- A nonzero nilpotent rank-three indicial block. -/
@[expose] public def rankThreeNilpotentIndicial : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- The induced infinitesimal action, displayed in the canonical order `01, 02, 12`. -/
@[expose] public def exteriorSystemMatrixThreeTwo [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  fun i j ↦ exteriorSystemMatrix A (rankThreeExteriorIndex i) (rankThreeExteriorIndex j)

/-- The additive second exterior system in rank three, in the ordered exterior basis. -/
@[simp]
public theorem exteriorSystemMatrixThreeTwo_apply [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    exteriorSystemMatrixThreeTwo A = !![
      A 0 0 + A 1 1, A 1 2, -A 0 2;
      A 2 1, A 0 0 + A 2 2, A 0 1;
      -A 2 0, A 1 0, A 1 1 + A 2 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [exteriorSystemMatrixThreeTwo, rankThreeExteriorIndex,
      exteriorSystemMatrix, exteriorReplacementTerm, exteriorReplacement,
      exteriorReplacementSign, exteriorPosition, Fin.sum_univ_succ]

/-- The trace of the second additive compound in rank three is twice the original trace. -/
public theorem trace_exteriorSystemMatrixThreeTwo [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    (exteriorSystemMatrixThreeTwo A).trace = 2 * A.trace := by
  rw [exteriorSystemMatrixThreeTwo_apply]
  simp [Matrix.trace, Fin.sum_univ_succ]
  ring

/-- The quadratic characteristic coefficient of the rank-three second additive compound. -/
public theorem charpoly_coeff_two_exteriorSystemMatrixThreeTwo [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    (exteriorSystemMatrixThreeTwo A).charpoly.coeff 2 = 2 * A.charpoly.coeff 2 := by
  have hA : A.trace = -A.charpoly.coeff 2 := by
    simpa only [Fintype.card_fin, Nat.reduceSub] using Matrix.trace_eq_neg_charpoly_coeff A
  have hB : (exteriorSystemMatrixThreeTwo A).trace =
      -(exteriorSystemMatrixThreeTwo A).charpoly.coeff 2 := by
    simpa only [Fintype.card_fin, Nat.reduceSub] using
      Matrix.trace_eq_neg_charpoly_coeff (exteriorSystemMatrixThreeTwo A)
  calc
    _ = -(exteriorSystemMatrixThreeTwo A).trace := by rw [hB]; simp
    _ = -(2 * A.trace) := by rw [trace_exteriorSystemMatrixThreeTwo]
    _ = _ := by rw [hA]; ring

/-- The characteristic polynomial of a three-by-three matrix, with its middle coefficient
written as the sum of the three principal two-by-two minors. -/
public theorem charpoly_fin_three_explicit [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    A.charpoly = Polynomial.X ^ 3 - Polynomial.C A.trace * Polynomial.X ^ 2 +
      Polynomial.C
          (A 0 0 * A 1 1 - A 0 1 * A 1 0 + A 0 0 * A 2 2 - A 0 2 * A 2 0 +
            A 1 1 * A 2 2 - A 1 2 * A 2 1) * Polynomial.X -
        Polynomial.C A.det := by
  simp [Matrix.charpoly, Matrix.trace, Matrix.det_fin_three, Fin.sum_univ_succ]
  ring

private theorem coeff_cubic_zero [CommRing R] (t q d : R) :
    (Polynomial.X ^ 3 - Polynomial.C t * Polynomial.X ^ 2 +
        Polynomial.C q * Polynomial.X - Polynomial.C d).coeff 0 = -d := by
  simp

private theorem coeff_cubic_one [CommRing R] (t q d : R) :
    (Polynomial.X ^ 3 - Polynomial.C t * Polynomial.X ^ 2 +
        Polynomial.C q * Polynomial.X - Polynomial.C d).coeff 1 = q := by
  simp [Polynomial.coeff_C_mul]

private theorem coeff_cubic_two [CommRing R] (t q d : R) :
    (Polynomial.X ^ 3 - Polynomial.C t * Polynomial.X ^ 2 +
        Polynomial.C q * Polynomial.X - Polynomial.C d).coeff 2 = -t := by
  simp [Polynomial.coeff_C_mul]

/-- The linear characteristic coefficient of the rank-three second additive compound. -/
public theorem charpoly_coeff_one_exteriorSystemMatrixThreeTwo [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    (exteriorSystemMatrixThreeTwo A).charpoly.coeff 1 =
      A.charpoly.coeff 2 ^ 2 + A.charpoly.coeff 1 := by
  rw [charpoly_fin_three_explicit (exteriorSystemMatrixThreeTwo A),
    charpoly_fin_three_explicit A]
  rw [coeff_cubic_one, coeff_cubic_two, coeff_cubic_one]
  rw [exteriorSystemMatrixThreeTwo_apply]
  simp [Matrix.trace, Fin.sum_univ_succ]
  ring

/-- The constant characteristic coefficient of the rank-three second additive compound. -/
public theorem charpoly_coeff_zero_exteriorSystemMatrixThreeTwo [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    (exteriorSystemMatrixThreeTwo A).charpoly.coeff 0 =
      A.charpoly.coeff 2 * A.charpoly.coeff 1 - A.charpoly.coeff 0 := by
  rw [charpoly_fin_three_explicit (exteriorSystemMatrixThreeTwo A),
    charpoly_fin_three_explicit A]
  rw [coeff_cubic_zero, coeff_cubic_two, coeff_cubic_one, coeff_cubic_zero]
  rw [exteriorSystemMatrixThreeTwo_apply]
  simp [Matrix.trace, Matrix.det_fin_three, Fin.sum_univ_succ]
  ring

/-- The full characteristic polynomial of the rank-three second additive compound.  The
coefficient formulation does not require the original matrix to be diagonalizable. -/
public theorem charpoly_exteriorSystemMatrixThreeTwo [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    (exteriorSystemMatrixThreeTwo A).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (2 * A.charpoly.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (A.charpoly.coeff 2 ^ 2 + A.charpoly.coeff 1) * Polynomial.X +
          Polynomial.C (A.charpoly.coeff 2 * A.charpoly.coeff 1 - A.charpoly.coeff 0) := by
  have hA₂ : A.charpoly.coeff 2 = -A.trace := by
    rw [charpoly_fin_three_explicit, coeff_cubic_two]
  have hA₁ : A.charpoly.coeff 1 =
      A 0 0 * A 1 1 - A 0 1 * A 1 0 + A 0 0 * A 2 2 - A 0 2 * A 2 0 +
        A 1 1 * A 2 2 - A 1 2 * A 2 1 := by
    rw [charpoly_fin_three_explicit, coeff_cubic_one]
  have hA₀ : A.charpoly.coeff 0 = -A.det := by
    rw [charpoly_fin_three_explicit, coeff_cubic_zero]
  rw [charpoly_fin_three_explicit, hA₂, hA₁, hA₀,
    exteriorSystemMatrixThreeTwo_apply]
  simp [Matrix.trace, Matrix.det_fin_three, Fin.sum_univ_succ]
  simp only [Polynomial.C_ofNat]
  ring

/-- If the original rank-three characteristic polynomial has roots `a`, `b`, and `c`, the
second additive compound has the three pairwise sums as roots, with multiplicity. -/
public theorem charpoly_exteriorSystemMatrixThreeTwo_of_roots [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (a b c : R)
    (hA : A.charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C c)) :
    (exteriorSystemMatrixThreeTwo A).charpoly =
      (Polynomial.X - Polynomial.C (a + b)) *
        (Polynomial.X - Polynomial.C (a + c)) *
          (Polynomial.X - Polynomial.C (b + c)) := by
  have hfactor : A.charpoly =
      Polynomial.X ^ 3 - Polynomial.C (a + b + c) * Polynomial.X ^ 2 +
        Polynomial.C (a * b + a * c + b * c) * Polynomial.X -
          Polynomial.C (a * b * c) := by
    rw [hA]
    simp only [Polynomial.C_add, Polynomial.C_mul]
    ring
  rw [charpoly_exteriorSystemMatrixThreeTwo, hfactor, coeff_cubic_two,
    coeff_cubic_one, coeff_cubic_zero]
  ring_nf
  simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow,
    Polynomial.C_neg, Polynomial.C_ofNat]
  ring

/-- The chosen nilpotent rank-three indicial matrix induces the displayed exterior block. -/
public theorem exteriorSystemMatrixThreeTwo_nilpotent :
    exteriorSystemMatrixThreeTwo rankThreeNilpotentIndicial =
      !![0, 0, 0; 0, 0, 1; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [exteriorSystemMatrixThreeTwo, rankThreeExteriorIndex,
      rankThreeNilpotentIndicial, exteriorSystemMatrix, exteriorReplacementTerm,
      exteriorReplacement, exteriorReplacementSign, exteriorPosition, Fin.sum_univ_succ]

/-- The induced nilpotent exterior block is nonzero. -/
public theorem exteriorSystemMatrixThreeTwo_nilpotent_ne_zero :
    exteriorSystemMatrixThreeTwo rankThreeNilpotentIndicial ≠ 0 := by
  intro h
  rw [exteriorSystemMatrixThreeTwo_nilpotent] at h
  have hentry := congr_fun (congr_fun h 1) 2
  simp at hentry

/-- The square of the induced nilpotent exterior block vanishes. -/
public theorem exteriorSystemMatrixThreeTwo_nilpotent_sq :
    exteriorSystemMatrixThreeTwo rankThreeNilpotentIndicial ^ 2 = 0 := by
  rw [pow_two, exteriorSystemMatrixThreeTwo_nilpotent]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- The `01` exterior coordinate has weight `2k+2`. -/
@[simp]
public theorem exteriorCoordinateWeight_three01 (k : ℤ) :
    exteriorCoordinateWeight k exteriorIndexThree01 = 2 * k + 2 := by
  simp [exteriorIndexThree01, exteriorCoordinateWeight, exteriorIndexSum]

/-- The `02` exterior coordinate has weight `2k+4`. -/
@[simp]
public theorem exteriorCoordinateWeight_three02 (k : ℤ) :
    exteriorCoordinateWeight k exteriorIndexThree02 = 2 * k + 4 := by
  simp [exteriorIndexThree02, exteriorCoordinateWeight, exteriorIndexSum]

/-- The `12` exterior coordinate has weight `2k+6`. -/
@[simp]
public theorem exteriorCoordinateWeight_three12 (k : ℤ) :
    exteriorCoordinateWeight k exteriorIndexThree12 = 2 * k + 6 := by
  simp [exteriorIndexThree12, exteriorCoordinateWeight, exteriorIndexSum]

/-- The `01` row advances to the `02` coordinate with coefficient one. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three01_three02 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 exteriorIndexThree01 exteriorIndexThree02 = 1 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    exteriorIndexThree01, exteriorIndexThree02, Fin.sum_univ_succ]

/-- The `02` row has `01` coefficient `-b₁`. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three02_three01 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 exteriorIndexThree02 exteriorIndexThree01 = -b 1 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    exteriorIndexThree01, exteriorIndexThree02, Fin.sum_univ_succ]

/-- The `02` row has diagonal coefficient `-b₂`. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three02_three02 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 exteriorIndexThree02 exteriorIndexThree02 = -b 2 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    exteriorIndexThree02, Fin.sum_univ_succ]

/-- The `02` row advances to the `12` coordinate with coefficient one. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three02_three12 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 exteriorIndexThree02 exteriorIndexThree12 = 1 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    exteriorIndexThree02, exteriorIndexThree12, Fin.sum_univ_succ]

/-- The `12` row has `01` coefficient `b₀`. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three12_three01 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 exteriorIndexThree12 exteriorIndexThree01 = b 0 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    exteriorIndexThree01, exteriorIndexThree12, Fin.sum_univ_succ]

/-- The `12` row has diagonal coefficient `-b₂`. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three12_three12 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 exteriorIndexThree12 exteriorIndexThree12 = -b 2 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    exteriorIndexThree12, Fin.sum_univ_succ]

/-- In top exterior degree the rank-three companion system is the scalar trace equation. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three_top [CommRing R] (b : Fin 3 → R)
    (I J : ExteriorIndex 3 3) : exteriorCovariantJetMatrix b 3 I J = -b 2 := by
  rw [I.eq_full, J.eq_full]
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    ExteriorIndex.full, Fin.sum_univ_succ]

/-- The `01` exterior indicial exponent is `α₀+α₁`. -/
@[simp]
public theorem exteriorIndicialExponent_three01 (alpha : Fin 3 → ℂ) :
    exteriorIndicialExponent alpha exteriorIndexThree01 = alpha 0 + alpha 1 := by
  simp [exteriorIndicialExponent, exteriorIndexThree01]

/-- The `02` exterior indicial exponent is `α₀+α₂`. -/
@[simp]
public theorem exteriorIndicialExponent_three02 (alpha : Fin 3 → ℂ) :
    exteriorIndicialExponent alpha exteriorIndexThree02 = alpha 0 + alpha 2 := by
  simp [exteriorIndicialExponent, exteriorIndexThree02]

/-- The `12` exterior indicial exponent is `α₁+α₂`. -/
@[simp]
public theorem exteriorIndicialExponent_three12 (alpha : Fin 3 → ℂ) :
    exteriorIndicialExponent alpha exteriorIndexThree12 = alpha 1 + alpha 2 := by
  simp [exteriorIndicialExponent, exteriorIndexThree12]

end TauCeti

end

