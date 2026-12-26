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
open Set.powersetCard (ofFinEmbEquiv mem_range_ofFinEmbEquiv_symm_iff_mem
  sum_comp_ofFinEmbEquiv_symm prod_comp_ofFinEmbEquiv_symm)
open scoped BigOperators

namespace TauCeti

/-- Summing one replacement coefficient against exterior coordinates selects its unique sorted
replacement coordinate, or vanishes for an invalid or repeated replacement. -/
public theorem sum_exteriorReplacementTerm_mul [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) (I : Set.powersetCard (Fin s) r)
    (j l : Fin s) (w : Set.powersetCard (Fin s) r → R) :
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

/-- The exterior coordinate weight is the sum of the selected covariant-jet row weights. -/
public theorem exteriorCoordinateWeight_eq_sum_orderEmb (k : ℤ) (I : Set.powersetCard (Fin s) r) :
    exteriorCoordinateWeight k I =
      ∑ p : Fin r, (k + 2 * (ofFinEmbEquiv.symm I p).val : ℤ) := by
  rw [sum_add_distrib, sum_comp_ofFinEmbEquiv_symm I (fun j : Fin s ↦ (2 * j.val : ℤ))]
  simp only [sum_const, card_fin, nsmul_eq_mul]
  unfold exteriorCoordinateWeight exteriorIndexSum
  rw [Finset.mul_sum]

/-- Matrix multiplication by the induced exterior-system matrix is exactly the signed sum over
ambient row replacements. -/
public theorem exteriorSystemMatrix_mul [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) (I : Set.powersetCard (Fin s) r)
    (w : Set.powersetCard (Fin s) r → R) :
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

/-- First variation of a compound matrix in the direction `Q`, given by Jacobi's formula
on each selected submatrix. -/
@[expose] public def compoundTangent [CommRing R]
    (r : ℕ) (P Q : Matrix (Fin s) (Fin t) R) :
    Matrix (Set.powersetCard (Fin s) r) (Set.powersetCard (Fin t) r) R :=
  fun I K ↦
    ((P.submatrix (ofFinEmbEquiv.symm I) (ofFinEmbEquiv.symm K)).adjugate *
      Q.submatrix (ofFinEmbEquiv.symm I) (ofFinEmbEquiv.symm K)).trace

private theorem compoundTangent_transpose [CommRing R]
    (P Q : Matrix (Fin s) (Fin t) R) :
    compoundTangent r P.transpose Q.transpose = (compoundTangent r P Q).transpose := by
  ext K I
  simp only [compoundTangent, Matrix.transpose_apply, ← Matrix.transpose_submatrix,
    ← Matrix.adjugate_transpose, ← Matrix.transpose_mul, Matrix.trace_transpose]
  exact Matrix.trace_mul_comm _ _

/-- A compound of a matrix differentiated entrywise in a differential ring is differentiated by
the same tangent formula used for left and right infinitesimal multiplication. -/
public theorem map_compound_derivation [CommRing R] (D : Derivation ℤ R R)
    (P : Matrix (Fin s) (Fin t) R) (r : ℕ) :
    (P.compound r).map D = compoundTangent r P (P.map D) := by
  ext I K
  rw [Matrix.map_apply, Matrix.compound_apply, compoundTangent]
  exact D.leibniz_det (P.submatrix (ofFinEmbEquiv.symm I) (ofFinEmbEquiv.symm K))

/-- Applying the ambient action before taking a rectangular compound gives the action of the
additive compound on its rows. -/
public theorem exteriorSystemMatrix_mul_compound [CommRing R]
    (A : Matrix (Fin s) (Fin s) R) (P : Matrix (Fin s) (Fin t) R) :
    exteriorSystemMatrix (r := r) A * P.compound r = compoundTangent r P (A * P) := by
  ext I K
  rw [Matrix.mul_apply, exteriorSystemMatrix_mul]
  cases r with
  | zero =>
    simp [compoundTangent]
  | succ n =>
    rw [compoundTangent, ← Matrix.sum_det_updateRow_eq_trace_adjugate_mul,
      ← sum_comp_ofFinEmbEquiv_symm I]
    refine sum_congr rfl fun p _ ↦ ?_
    have hj : ofFinEmbEquiv.symm I p ∈ I.val :=
      (mem_range_ofFinEmbEquiv_symm_iff_mem I _).1 ⟨p, rfl⟩
    simp only [dite_eq_left hj]
    let j : Fin s := ofFinEmbEquiv.symm I p
    let f (l : Fin s) : Fin (n + 1) → R := fun q ↦ P l (ofFinEmbEquiv.symm K q)
    let B := P.submatrix (ofFinEmbEquiv.symm I) (ofFinEmbEquiv.symm K)
    have hrow : (A * P).submatrix (ofFinEmbEquiv.symm I) (ofFinEmbEquiv.symm K) p =
        ∑ l, A j l • f l := by
      funext q
      simp [j, f, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hdet := (Matrix.detRowAlternating (n := Fin (n + 1)) (R := R)).map_update_sum
      (Finset.univ : Finset (Fin s)) p (fun l ↦ A j l • f l) B
    change (B.updateRow p (∑ l, A j l • f l)).det =
      ∑ l, (B.updateRow p (A j l • f l)).det at hdet
    rw [hrow, hdet]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.det_updateRow_smul]
    by_cases hl : l ∈ erase I.val (ofFinEmbEquiv.symm I p)
    · rw [dite_eq_left hl, ← mul_zero (A j l)]
      congr 1
      obtain ⟨p', hp'⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem I l).2 (mem_of_mem_erase hl)
      have hne : p' ≠ p := fun h ↦ (mem_erase.mp hl).1 (h ▸ hp').symm
      have hf : f l = B p' := by
        funext q
        simp [B, f, hp']
      rw [hf, Matrix.det_updateRow_eq_zero hne]
    · rw [dite_eq_right hl]
      change _ = A (ofFinEmbEquiv.symm I p) l *
        ((Matrix.of fun i q ↦ f (ofFinEmbEquiv.symm I i) q).updateRow p (f l)).det
      rw [solutionMinor_updateRow_eq_replacementSign (fun i q ↦ f i q) I p l hl]
      rw [mul_left_comm, Matrix.compound_apply]
      exact mul_assoc _ _ _

/-- Applying an ambient action on columns before taking a rectangular compound gives the right
action of the additive compound. -/
public theorem compound_mul_exteriorSystemMatrix [CommRing R]
    (P : Matrix (Fin s) (Fin t) R) (B : Matrix (Fin t) (Fin t) R) :
    P.compound r * exteriorSystemMatrix (r := r) B = compoundTangent r P (P * B) := by
  rw [← Matrix.transpose_inj]
  rw [Matrix.transpose_mul, ← exteriorSystemMatrix_transpose, Matrix.compound_transpose,
    ← compoundTangent_transpose, Matrix.transpose_mul]
  exact exteriorSystemMatrix_mul_compound B.transpose P.transpose

/-- An ambient intertwining relation induces the corresponding relation on every exterior
system. -/
public theorem exteriorSystemMatrix_intertwines [CommRing R]
    (A P B : Matrix (Fin s) (Fin s) R) (hintertwines : A * P = P * B) :
    exteriorSystemMatrix (r := r) A * P.compound r =
      P.compound r * exteriorSystemMatrix (r := r) B := by
  calc
    _ = compoundTangent r P (A * P) :=
      exteriorSystemMatrix_mul_compound A P
    _ = compoundTangent r P (P * B) := congrArg (compoundTangent r P) hintertwines
    _ = _ := (compound_mul_exteriorSystemMatrix P B).symm

@[simp]
theorem exteriorReplacementTerm_repeated [CommRing R] (A : Matrix (Fin s) (Fin s) R)
    (I J : Set.powersetCard (Fin s) r) (j l : Fin s) (hl : l ∈ erase I.val j) :
    exteriorReplacementTerm A I J j l = 0 := by
  simp [exteriorReplacementTerm, hl]

@[simp]
theorem exteriorSystemMatrix_zero [CommRing R] (A : Matrix (Fin s) (Fin s) R) :
    exteriorSystemMatrix (r := 0) A = 0 := by
  ext I J
  simp [exteriorSystemMatrix, exteriorReplacementTerm]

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
    (A : Matrix (Fin s) (Fin s) R) (I : Set.powersetCard (Fin s) r) :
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
    (A : Matrix (Fin s) (Fin s) R) (I J : Set.powersetCard (Fin s) r)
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
      ∏ I : Set.powersetCard (Fin s) r, (Polynomial.X - Polynomial.C (∑ j ∈ I.val, A j j)) := by
  classical
  let B := exteriorSystemMatrix (r := r) A
  have hblocks (a : ℤ) : B.toSquareBlock exteriorIndexSum a =
      Matrix.diagonal (fun I : {I : Set.powersetCard (Fin s) r // exteriorIndexSum I = a} =>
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
      (Finset.univ.filter fun J : Set.powersetCard (Fin s) r ↦
        exteriorIndexSum J = exteriorIndexSum I)
      (by simp) (fun J : Set.powersetCard (Fin s) r =>
        Polynomial.X - Polynomial.C (∑ j ∈ J.val, A j j))).symm

/-- Transfer the complete exterior spectrum through an ambient intertwiner to an
upper-triangular indicial presentation.  The triangular matrix need not be diagonal: repeated
diagonal entries and nilpotent blocks are retained.  The coefficients form an arbitrary commutative
ring, such as a ring of holomorphic functions: the exterior system matrix is conjugated by the unit
`P.compound r`. -/
public theorem charpoly_exteriorSystemMatrix_of_intertwines_upperTriangular [CommRing R]
    (A T P : Matrix (Fin s) (Fin s) R) (hP : IsUnit P) (hT : T.IsUpperTriangular)
    (hintertwines : A * P = P * T) :
    (exteriorSystemMatrix (r := r) A).charpoly =
      ∏ I : Set.powersetCard (Fin s) r, (Polynomial.X - Polynomial.C (∑ j ∈ I.val, T j j)) := by
  let compoundHom : Matrix (Fin s) (Fin s) R →*
      Matrix (Set.powersetCard (Fin s) r) (Set.powersetCard (Fin s) r) R :=
    { toFun := fun M ↦ M.compound r
      map_one' := Matrix.compound_one r
      map_mul' := fun M N ↦ (Matrix.compound_mul M N r) }
  obtain ⟨U, hU⟩ := hP.map compoundHom
  change ↑U = P.compound r at hU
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
    Matrix (Set.powersetCard (Fin s) r) (Set.powersetCard (Fin s) r) R :=
  exteriorSystemMatrix (covariantCompanionMatrix b)

@[simp]
theorem exteriorCovariantJetMatrix_zero [CommRing R] (b : Fin s → R) :
    exteriorCovariantJetMatrix b 0 = 0 :=
  exteriorSystemMatrix_zero _

/-- The weight required of an entry from coordinate `J` into the derivative of coordinate `I`. -/
@[expose] public def exteriorEntryWeight (k : ℤ) (I J : Set.powersetCard (Fin s) r) : ℤ :=
  exteriorCoordinateWeight k I + 2 - exteriorCoordinateWeight k J

theorem exteriorEntryWeight_eq (k : ℤ) (I J : Set.powersetCard (Fin s) r) :
    exteriorEntryWeight k I J =
      2 + 2 * (exteriorIndexSum I - exteriorIndexSum J) := by
  unfold exteriorEntryWeight exteriorCoordinateWeight
  ring

/-- Exact degree of a non-repeated replacement coefficient from `J` into the derivative of `I`.
For a companion shift `l = j + 1` this is zero; for replacement of the last jet by `l` it is
`2 (s - l)`. -/
public theorem exteriorEntryWeight_of_replacement (k : ℤ) (I J : Set.powersetCard (Fin s) r)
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
    [CommRing R] (I J : Set.powersetCard (Fin s) r) (j l : Fin s)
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
@[expose] public def exteriorIndicialExponent (alpha : Fin s → ℂ)
    (I : Set.powersetCard (Fin s) r) : ℂ :=
  ∑ i ∈ I.val, alpha i

/-- Diagonal exterior indicial matrix for a diagonal original indicial system. -/
@[expose] public def exteriorDiagonalIndicialMatrix (alpha : Fin s → ℂ) :
    Matrix (Set.powersetCard (Fin s) r) (Set.powersetCard (Fin s) r) ℂ :=
  diagonal (exteriorIndicialExponent alpha)

/-- In a diagonal ambient system, the sum over possible replacement columns keeps only the
self-replacement, and only on the same exterior coordinate. -/
public theorem sum_exteriorReplacementTerm_diagonal [CommRing R]
    (d : Fin s → R) (I J : Set.powersetCard (Fin s) r) (j : Fin s) :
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
      diagonal (fun I : Set.powersetCard (Fin s) r => ∑ j ∈ I.val, d j) := by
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
product ranges over `Set.powersetCard (Fin s) r`, repeated exponent sums retain their
multiplicities. -/
public theorem charpoly_exteriorSystemMatrix_diagonal_indicial
    (alpha : Fin s → ℂ) (r : ℕ) :
    (exteriorSystemMatrix (r := r) (diagonal alpha)).charpoly =
      ∏ I : Set.powersetCard (Fin s) r,
        (Polynomial.X - Polynomial.C (exteriorIndicialExponent alpha I)) := by
  rw [exteriorSystemMatrix_diagonal_indicial]
  exact Matrix.charpoly_diagonal _

@[simp]
theorem exteriorDiagonalIndicialMatrix_apply (alpha : Fin s → ℂ)
    (I : Set.powersetCard (Fin s) r) :
    exteriorDiagonalIndicialMatrix alpha I I = exteriorIndicialExponent alpha I := by
  simp [exteriorDiagonalIndicialMatrix]

@[simp]
theorem exteriorIndicialExponent_zero (alpha : Fin s → ℂ) (I : Set.powersetCard (Fin s) 0) :
    exteriorIndicialExponent alpha I = 0 := by
  simp [exteriorIndicialExponent]

/-! ### Rank-three, second-exterior-power regression interface -/

/-- A nonzero nilpotent rank-three indicial block. -/
@[expose] public def rankThreeNilpotentIndicial : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- The induced infinitesimal action, displayed in the canonical order `01, 02, 12`. -/
@[expose] public def exteriorSystemMatrixThreeTwo [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  (exteriorSystemMatrix (r := 2) A).submatrix
    Matrix.exteriorSquareIndexFinThree Matrix.exteriorSquareIndexFinThree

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
    simp +decide [exteriorSystemMatrixThreeTwo, Matrix.val_exteriorSquareIndexFinThree,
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
    simp +decide [exteriorSystemMatrixThreeTwo, Matrix.val_exteriorSquareIndexFinThree,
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
    exteriorCoordinateWeight k (Matrix.exteriorSquareIndexFinThree 0) = 2 * k + 2 := by
  simp [Matrix.val_exteriorSquareIndexFinThree, exteriorCoordinateWeight, exteriorIndexSum]

/-- The `02` exterior coordinate has weight `2k+4`. -/
@[simp]
public theorem exteriorCoordinateWeight_three02 (k : ℤ) :
    exteriorCoordinateWeight k (Matrix.exteriorSquareIndexFinThree 1) = 2 * k + 4 := by
  simp [Matrix.val_exteriorSquareIndexFinThree, exteriorCoordinateWeight, exteriorIndexSum]

/-- The `12` exterior coordinate has weight `2k+6`. -/
@[simp]
public theorem exteriorCoordinateWeight_three12 (k : ℤ) :
    exteriorCoordinateWeight k (Matrix.exteriorSquareIndexFinThree 2) = 2 * k + 6 := by
  simp [Matrix.val_exteriorSquareIndexFinThree, exteriorCoordinateWeight, exteriorIndexSum]

/-- The `01` row advances to the `02` coordinate with coefficient one. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three01_three02 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 (Matrix.exteriorSquareIndexFinThree 0)
      (Matrix.exteriorSquareIndexFinThree 1) = 1 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    Matrix.val_exteriorSquareIndexFinThree, Fin.sum_univ_succ]

/-- The `02` row has `01` coefficient `-b₁`. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three02_three01 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 (Matrix.exteriorSquareIndexFinThree 1)
      (Matrix.exteriorSquareIndexFinThree 0) = -b 1 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    Matrix.val_exteriorSquareIndexFinThree, Fin.sum_univ_succ]

/-- The `02` row has diagonal coefficient `-b₂`. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three02_three02 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 (Matrix.exteriorSquareIndexFinThree 1)
      (Matrix.exteriorSquareIndexFinThree 1) = -b 2 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    Matrix.val_exteriorSquareIndexFinThree, Fin.sum_univ_succ]

/-- The `02` row advances to the `12` coordinate with coefficient one. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three02_three12 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 (Matrix.exteriorSquareIndexFinThree 1)
      (Matrix.exteriorSquareIndexFinThree 2) = 1 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    Matrix.val_exteriorSquareIndexFinThree, Fin.sum_univ_succ]

/-- The `12` row has `01` coefficient `b₀`. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three12_three01 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 (Matrix.exteriorSquareIndexFinThree 2)
      (Matrix.exteriorSquareIndexFinThree 0) = b 0 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    Matrix.val_exteriorSquareIndexFinThree, Fin.sum_univ_succ]

/-- The `12` row has diagonal coefficient `-b₂`. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three12_three12 [CommRing R] (b : Fin 3 → R) :
    exteriorCovariantJetMatrix b 2 (Matrix.exteriorSquareIndexFinThree 2)
      (Matrix.exteriorSquareIndexFinThree 2) = -b 2 := by
  simp +decide [exteriorCovariantJetMatrix, exteriorSystemMatrix, exteriorReplacementTerm,
    exteriorReplacement, exteriorReplacementSign, exteriorPosition, covariantCompanionMatrix,
    Matrix.val_exteriorSquareIndexFinThree, Fin.sum_univ_succ]

/-- In top exterior degree the rank-three companion system is the scalar trace equation. -/
@[simp]
public theorem exteriorCovariantJetMatrix_three_top [CommRing R] (b : Fin 3 → R)
    (I J : Set.powersetCard (Fin 3) 3) : exteriorCovariantJetMatrix b 3 I J = -b 2 := by
  have hIJ : I = J := by
    apply Subtype.ext
    exact (I.val.eq_univ_of_card (by simp)).trans
      (J.val.eq_univ_of_card (by simp)).symm
  subst J
  rw [exteriorCovariantJetMatrix, exteriorSystemMatrix_apply_self,
    I.val.eq_univ_of_card (by simp)]
  simp +decide [covariantCompanionMatrix, Fin.sum_univ_succ]

/-- The `01` exterior indicial exponent is `α₀+α₁`. -/
@[simp]
public theorem exteriorIndicialExponent_three01 (alpha : Fin 3 → ℂ) :
    exteriorIndicialExponent alpha (Matrix.exteriorSquareIndexFinThree 0) = alpha 0 + alpha 1 := by
  simp [exteriorIndicialExponent, Matrix.val_exteriorSquareIndexFinThree]

/-- The `02` exterior indicial exponent is `α₀+α₂`. -/
@[simp]
public theorem exteriorIndicialExponent_three02 (alpha : Fin 3 → ℂ) :
    exteriorIndicialExponent alpha (Matrix.exteriorSquareIndexFinThree 1) = alpha 0 + alpha 2 := by
  simp [exteriorIndicialExponent, Matrix.val_exteriorSquareIndexFinThree]

/-- The `12` exterior indicial exponent is `α₁+α₂`. -/
@[simp]
public theorem exteriorIndicialExponent_three12 (alpha : Fin 3 → ℂ) :
    exteriorIndicialExponent alpha (Matrix.exteriorSquareIndexFinThree 2) = alpha 1 + alpha 2 := by
  simp [exteriorIndicialExponent, Matrix.val_exteriorSquareIndexFinThree]

end TauCeti

end
