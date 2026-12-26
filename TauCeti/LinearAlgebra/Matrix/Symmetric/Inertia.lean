/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Polynomial.Coeff.SignVariations
import TauCeti.Algebra.Polynomial.RuleOfSigns.Reflection
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.BilinearForm.Spectral
import TauCeti.LinearAlgebra.Eigenspace.KernelChain
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Dual.Basic

/-!
# Inertia of symmetric matrices by Descartes' rule of signs

For a symmetric matrix with characteristic polynomial `p`, the positive and negative
indices over any ordered real closed extension are the sign variations of `p(X)` and
`p(-X)`. The multiplicity of zero gives the nullity. All three quantities can therefore
be read off over the original ring. For a matrix of size `N`, the traces of powers
`1` through `N` determine all three by `Matrix.charpoly_eq_of_trace_pow_eq`.

The spectral theorem gives an orthogonal diagonalization, so the weights in Sylvester's
law of inertia are precisely the characteristic roots with multiplicity. Descartes' rule
is exact for this split polynomial. For the signature formula in terms of power traces
see Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Proposition
8.20 and Algorithm 8.18, pp. 300–301.

The difference `Var(p(X)) - Var(p(-X))` of the two variation counts is
`Matrix.charpolySignVariationsDiff`; for a symmetric matrix it is the signature over any ordered
real closed extension (`Matrix.IsSymm.sigPos_sub_sigNeg_eq_charpolySignVariationsDiff`).
-/

public section

open Module Polynomial

namespace Matrix.IsSymm

variable {n R : Type*} [Fintype n] [DecidableEq n] [Field R] {A : Matrix n n R}

/-- Over a formally real field, the nullity of a symmetric matrix equals the multiplicity
of zero in its characteristic polynomial. -/
theorem finrank_ker_mulVecLin_eq_natTrailingDegree_charpoly [IsSemireal R] (hA : A.IsSymm) :
    finrank R (LinearMap.ker A.mulVecLin) = A.charpoly.natTrailingDegree := by
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
  have hker : LinearMap.ker (A.mulVecLin ^ 2) = LinearMap.ker A.mulVecLin := by
    simpa only [hA.eq, ← sq, mulVecLin_pow] using ker_mulVecLin_transpose_mul_self A
  rw [← charpoly_mulVecLin, ← LinearMap.finrank_maxGenEigenspace_zero_eq,
    Module.End.maxGenEigenspace_zero_eq_ker_of_ker_sq_eq _ hker]

variable [IsRealClosed R]

/-- A symmetric matrix over a real closed field is orthogonally diagonalizable. -/
theorem exists_mem_orthogonalGroup_mul_eq_mul_diagonal (hA : A.IsSymm) :
    ∃ P ∈ orthogonalGroup n R, ∃ d : n → R, A * P = P * diagonal d := by
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
  let B : LinearMap.BilinForm R (n → R) := dotProductBilin R R
  have hp : B.toQuadraticMap.PosDef := by
    intro x hx
    rw [LinearMap.BilinMap.toQuadraticMap_apply, dotProductBilin_apply_apply]
    exact (dotProduct_self_nonneg x).lt_of_ne' (dotProduct_self_eq_zero.not.mpr hx)
  have hf : B.IsSelfAdjoint A.mulVecLin := by
    intro x y
    simp only [B, dotProductBilin_apply_apply, mulVecLin_apply]
    rw [dotProduct_comm, hA.dotProduct_mulVec_comm]
  obtain ⟨b, d, hb, hd⟩ := hf.exists_orthonormal_eigenbasis TauCeti.isSymm_dotProductBilin hp
    (finrank_fintype_fun_eq_card R (η := n)).symm
  let P : Matrix n n R := of fun i j ↦ b j i
  have hcol (j : n) : P.col j = b j := by
    funext i
    simp [P]
  have hP : P ∈ orthogonalGroup n R := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    rw [← col_apply (Pᵀ * P), col_mul_eq_mulVec_col, Matrix.one_apply]
    simpa only [mulVec_apply, row_transpose, hcol, B, dotProductBilin_apply_apply] using hb i j
  refine ⟨P, hP, d, ?_⟩
  ext i j
  rw [← col_apply (A * P), col_mul_eq_mulVec_col, hcol, ← mulVecLin_apply, hd j]
  simp [mul_diagonal, P, mul_comm]

/-- The characteristic polynomial of a symmetric matrix splits over a real closed field. -/
theorem splits_charpoly (hA : A.IsSymm) : A.charpoly.Splits := by
  obtain ⟨P, hP, d, hAP⟩ := hA.exists_mem_orthogonalGroup_mul_eq_mul_diagonal
  have hdet := det_ne_zero_of_left_inverse ((mem_orthogonalGroup_iff' _ _).mp hP)
  rw [charpoly_eq_of_mul_eq_mul hdet hAP, charpoly_diagonal]
  exact Splits.prod fun _ _ ↦ Splits.X_sub_C _

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The positive index of a symmetric matrix over a real closed field counts the
variations of its characteristic coefficients. -/
theorem sigPos_toQuadraticForm'_eq_signVariations_charpoly (hA : A.IsSymm) :
    sigPos A.toQuadraticForm' = A.charpoly.signVariations := by
  rw [signVariations_eq_countP_pos_of_card_roots_eq_natDegree
    hA.splits_charpoly.natDegree_eq_card_roots.symm]
  obtain ⟨P, hP, d, hAP⟩ := hA.exists_mem_orthogonalGroup_mul_eq_mul_diagonal
  have hPP := (mem_orthogonalGroup_iff _ _).mp hP
  have hdet := isUnit_det_of_right_inverse hPP
  -- The same diagonal entries give the weights of the form and the characteristic roots.
  have he : A.toQuadraticForm'.Equivalent (diagonal d).toQuadraticForm' := by
    have hd : P * diagonal d * Pᵀ = A := by rw [← hAP, Matrix.mul_assoc, hPP, Matrix.mul_one]
    rw [← hd]
    exact ⟨isometryEquivCongr hdet _⟩
  rw [he.sigPos_eq, toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares]
  rw [charpoly_eq_of_mul_eq_mul hdet.ne_zero hAP, roots_charpoly_diagonal, Multiset.countP_map]
  -- Both sides count the indices of positive diagonal entries, including repeated weights.
  simp [Set.ncard_eq_toFinset_card', ← Finset.filter_val]

/-- The negative index of a symmetric matrix over a real closed field counts the
variations after replacing `X` by `-X` in its characteristic polynomial. -/
theorem sigNeg_toQuadraticForm'_eq_signVariations_charpoly_comp_neg_X (hA : A.IsSymm) :
    sigNeg A.toQuadraticForm' = (A.charpoly.comp (-X)).signVariations := by
  have hscalar : (-1 : R[X]) ^ Fintype.card n = C ((-1 : R) ^ Fintype.card n) := by simp
  rw [← sigPos_neg, ← toQuadraticForm'_neg,
    hA.neg.sigPos_toQuadraticForm'_eq_signVariations_charpoly,
    charpoly_neg, hscalar, signVariations_C_mul _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]

variable {K : Type*} [CommRing K] [LinearOrder K] {H : Matrix n n K} {ι : K →+* R}

/-- **Inertia from the characteristic polynomial.** In any ordered real closed extension,
the two indices and nullity of a symmetric matrix are determined by the coefficients
over the original ring. This includes matrices of size zero. -/
theorem inertia_eq_signVariations_charpoly (hH : H.IsSymm) (hι : StrictMono ι) :
    sigPos (H.map ι).toQuadraticForm' = H.charpoly.signVariations ∧
      sigNeg (H.map ι).toQuadraticForm' = (H.charpoly.comp (-X)).signVariations ∧
      finrank R (LinearMap.ker (H.map ι).mulVecLin) = H.charpoly.natTrailingDegree := by
  have hs := hH.map ι
  refine ⟨?_, ?_, ?_⟩
  · rw [hs.sigPos_toQuadraticForm'_eq_signVariations_charpoly, charpoly_map,
      signVariations_map hι]
  · rw [hs.sigNeg_toQuadraticForm'_eq_signVariations_charpoly_comp_neg_X, charpoly_map]
    simpa only [Polynomial.map_comp, Polynomial.map_neg, map_X] using
      signVariations_map hι (H.charpoly.comp (-X))
  · rw [hs.finrank_ker_mulVecLin_eq_natTrailingDegree_charpoly, charpoly_map]
    simpa only [map_zero, rootMultiplicity_eq_natTrailingDegree'] using
      (eq_rootMultiplicity_map (p := H.charpoly) hι.injective 0).symm

/-- **Inertia from power traces.** Two symmetric matrices of the same size with matching
traces of powers `1` through `n` have equal inertia, even when the two matrices are
interpreted in different ordered real closed extensions. -/
theorem inertia_eq_of_trace_pow_eq {m S : Type*} [Fintype m] [DecidableEq m] [Field S]
    [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S] {G : Matrix m m K} {κ : K →+* S}
    (hH : H.IsSymm) (hG : G.IsSymm) (hι : StrictMono ι) (hκ : StrictMono κ)
    (hnm : Fintype.card n = Fintype.card m)
    (h : ∀ j, 0 < j → j ≤ Fintype.card n → (H ^ j).trace = (G ^ j).trace) :
    sigPos (H.map ι).toQuadraticForm' = sigPos (G.map κ).toQuadraticForm' ∧
      sigNeg (H.map ι).toQuadraticForm' = sigNeg (G.map κ).toQuadraticForm' ∧
      finrank R (LinearMap.ker (H.map ι).mulVecLin) =
        finrank S (LinearMap.ker (G.map κ).mulVecLin) := by
  have : IsAddTorsionFree K := hι.injective.isAddTorsionFree ι.toAddMonoidHom
  obtain ⟨hp, hn, hz⟩ := hH.inertia_eq_signVariations_charpoly hι
  rw [charpoly_eq_of_trace_pow_eq hnm h] at hp hn hz
  obtain ⟨gp, gn, gz⟩ := hG.inertia_eq_signVariations_charpoly hκ
  exact ⟨hp.trans gp.symm, hn.trans gn.symm, hz.trans gz.symm⟩

end Matrix.IsSymm

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K] [LinearOrder K]

/-- For a square matrix `M` with characteristic polynomial `p`, the number of sign variations in
the coefficients of `p(X)` minus that of `p(-X)`. For a symmetric matrix this is the positive
minus the negative index over any ordered real closed extension
(`Matrix.IsSymm.sigPos_sub_sigNeg_eq_charpolySignVariationsDiff`). -/
noncomputable def charpolySignVariationsDiff (M : Matrix n n K) : ℤ :=
  (M.charpoly.signVariations : ℤ) - (M.charpoly.comp (-X)).signVariations

theorem charpolySignVariationsDiff_def (M : Matrix n n K) :
    M.charpolySignVariationsDiff =
      (M.charpoly.signVariations : ℤ) - (M.charpoly.comp (-X)).signVariations :=
  (rfl)

/-- The zero matrix has characteristic polynomial `X ^ n`, with no sign variations. -/
@[simp]
theorem charpolySignVariationsDiff_zero : (0 : Matrix n n K).charpolySignVariationsDiff = 0 := by
  have h (m : ℕ) : (-X : K[X]) ^ m = monomial m ((-1) ^ m) := by
    rw [neg_pow, ← C_mul_X_pow_eq_monomial, C_pow, C_neg, C_1]
  simp [charpolySignVariationsDiff_def, h, X_pow_eq_monomial, signVariations_monomial]

end Matrix

namespace Matrix.IsSymm

variable {n K R : Type*} [Fintype n] [DecidableEq n] [CommRing K] [LinearOrder K] [Field R]
  [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {H : Matrix n n K} {ι : K →+* R}

/-- **Signature from the characteristic polynomial.** In any ordered real closed extension, the
positive minus the negative index of a symmetric matrix is
`Matrix.charpolySignVariationsDiff` of the matrix over the original ring. -/
theorem sigPos_sub_sigNeg_eq_charpolySignVariationsDiff (hH : H.IsSymm) (hι : StrictMono ι) :
    (sigPos (H.map ι).toQuadraticForm' : ℤ) - sigNeg (H.map ι).toQuadraticForm' =
      H.charpolySignVariationsDiff := by
  obtain ⟨hpos, hneg, -⟩ := hH.inertia_eq_signVariations_charpoly hι
  rw [hpos, hneg, charpolySignVariationsDiff_def]

end Matrix.IsSymm
