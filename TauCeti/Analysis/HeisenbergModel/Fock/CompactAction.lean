/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.ComplexLinearPart
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The sign-block action on polynomial Fock vectors

A signed unitary matrix that does not mix the two signs is unitary for the ordinary metric.
Its Weil action on polynomial Fock vectors is thus inverse substitution in the holomorphic
coordinates, times the vacuum multiplier. In particular it preserves the finite-dimensional
subspace of vectors of any fixed homogeneous degree, also for the determinant-twisted
matrix action. These subspaces are used in compact stabilizer averaging for theta integrals,
as in `New.Exchange.centreCoeff_eq_zero_of_not_representedBy` in lsernau/grh-lean (`72fead1`,
`New/Determinant/Exchange/NegativeIndices.lean`).
-/

public section

open Matrix MvPolynomial
open scoped ComplexConjugate MatrixGroups

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

omit [DecidableEq ι] in
/-- In Fock coordinates a sign-block matrix acts complex linearly: conjugate the positive
block and keep the negative block. -/
theorem holomorphicCoord_mulVec_of_signBlocks (A : Matrix ι ι ℂ)
    (hA : ∀ i j, ε i ≠ ε j → A i j = 0) (x : ι → ℂ) :
    holomorphicCoord ε (A *ᵥ x) =
      complexLinearPart ε (A.map (starRingEnd ℂ)) *ᵥ holomorphicCoord ε x := by
  ext i
  rcases Int.units_eq_one_or (ε i) with hi | hi
  · simp only [holomorphicCoord_apply_of_eq_one hi, mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Int.units_eq_one_or (ε j) with hj | hj
    · simp [hi, hj]
    · have hne : ε i ≠ ε j := by simp [hi, hj]
      simp [hne, hA i j hne]
  · simp only [holomorphicCoord_apply_of_eq_neg_one hi, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Int.units_eq_one_or (ε j) with hj | hj
    · have hne : ε i ≠ ε j := by simp [hi, hj]
      simp [hne, hA i j hne]
    · simp [hi, hj]

/-- A signed unitary matrix that does not mix signs is also unitary for the ordinary metric. -/
theorem mem_unitaryGroup_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0) :
    ((g : GL ι ℂ) : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
  let A : Matrix ι ι ℂ := (g : GL ι ℂ)
  have hcomm : signMatrix ε * A = A * signMatrix ε := by
    ext i j
    by_cases h : ε i = ε j
    · simp [signMatrix_eq_diagonal, diagonal_mul, mul_diagonal, h, mul_comm]
    · simp [signMatrix_eq_diagonal, A, diagonal_mul, mul_diagonal, hg i j h]
  have hpres := Matrix.mem_unitaryGroupOf_iff.mp g.property
  have hcancel : (star A * A) * signMatrix ε = 1 * signMatrix ε := by
    rw [Matrix.one_mul, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc]
    exact hpres
  exact Matrix.mem_unitaryGroup_iff'.mpr (isUnit_signMatrix.mul_right_cancel hcancel)

/-- The Weil operator of an element preserving the two sign blocks acts on polynomials by
inverse linear substitution and the vacuum multiplier. -/
theorem weilRep_polyVector_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (P : MvPolynomial ι ℂ) :
    weilRep ε g (polyVector ε P) =
      polyVector ε (multiplier ε g • linearSubst
        (complexLinearPart ε ((((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).map
          (starRingEnd ℂ))) P) := by
  have hunit := mem_unitaryGroup_of_signBlocks g hg
  have hinv : (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      star ((g : GL ι ℂ) : Matrix ι ι ℂ) := by
    rw [Subgroup.coe_inv]
    exact ((g : GL ι ℂ).eq_inv_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff'.mp hunit)).symm
  have hgauss (u : unitaryGroup ε) (hu : ((u : GL ι ℂ) : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ)
      (x : ι → ℂ) : gaussian ι (u • x) = gaussian ι x := by
    simp only [smul_def, gaussian_eq_exp_star_dotProduct,
      star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup hu]
  have hunitInv : (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
    rw [hinv]
    exact Unitary.star_mem hunit
  ext x
  have hp : weilRep ε g (polyVector ε P) x =
      multiplier ε g * polyVector ε P (g⁻¹ • x) :=
    ReproducingModel.weilRep_apply_of_vacuum (multiplier ε) g x (polyVector ε P)
      cocycle_multiplier (hgauss g hunit)
  have hInvBlocks (i j : ι) (hij : ε i ≠ ε j) :
      (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) i j = 0 := by
    rw [hinv, star_eq_conjTranspose, conjTranspose_apply, hg j i (Ne.symm hij), star_zero]
  rw [hp, polyVector_apply, polyVector_apply, ← C_mul', map_mul, eval_C,
    hgauss _ hunitInv, eval_linearSubst, mul_assoc, smul_def,
    holomorphicCoord_mulVec_of_signBlocks _ hInvBlocks]

variable (ε) in
/-- The subspace of Fock vectors whose polynomial is homogeneous of degree `d`. -/
noncomputable def homogeneousPolyVectors (d : ℕ) : Submodule ℂ (FockSpace ε) :=
  (homogeneousSubmodule ι ℂ d).map (polyVector ε)

/-- The homogeneous Fock subspace is the image of the corresponding polynomial subspace. -/
theorem homogeneousPolyVectors_def (d : ℕ) :
    homogeneousPolyVectors ε d = (homogeneousSubmodule ι ℂ d).map (polyVector ε) := (rfl)

/-- Membership means that the vector is the image of a homogeneous polynomial of degree `d`. -/
theorem mem_homogeneousPolyVectors_iff {d : ℕ} {v : FockSpace ε} :
    v ∈ homogeneousPolyVectors ε d ↔ ∃ P : MvPolynomial ι ℂ, P.IsHomogeneous d ∧
      polyVector ε P = v := by
  simp [homogeneousPolyVectors_def, Submodule.mem_map]

/-- A polynomial vector belongs to the homogeneous subspace exactly at its polynomial degree
(or at every degree for the zero polynomial). -/
@[simp] theorem polyVector_mem_homogeneousPolyVectors_iff (P : MvPolynomial ι ℂ) (d : ℕ) :
    polyVector ε P ∈ homogeneousPolyVectors ε d ↔ P.IsHomogeneous d := by
  rw [mem_homogeneousPolyVectors_iff]
  constructor
  · rintro ⟨Q, hQ, hQP⟩
    exact polyVector_injective hQP ▸ hQ
  · exact fun hP ↦ ⟨P, hP, rfl⟩

/-- The homogeneous polynomial subspace in the Fock model is finite-dimensional. -/
instance (d : ℕ) : FiniteDimensional ℂ (homogeneousPolyVectors ε d) := by
  rw [homogeneousPolyVectors_def]
  infer_instance

/-- The homogeneous polynomial subspace is stable under every Weil operator preserving the
sign blocks. -/
theorem weilRep_mem_homogeneousPolyVectors_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    {d : ℕ} {v : FockSpace ε} (hv : v ∈ homogeneousPolyVectors ε d) :
    weilRep ε g v ∈ homogeneousPolyVectors ε d := by
  obtain ⟨P, hP, rfl⟩ := mem_homogeneousPolyVectors_iff.mp hv
  rw [weilRep_polyVector_of_signBlocks g hg, polyVector_mem_homogeneousPolyVectors_iff]
  exact (homogeneousSubmodule ι ℂ d).smul_mem _ (hP.linearSubst _)

/-- The determinant-twisted row action on matrix Fock space preserves homogeneous degree
when the row matrix does not mix signs. This applies to compact row stabilizers with
arbitrary determinant twists. -/
theorem pairWeil_left_mem_homogeneousPolyVectors_of_signBlocks
    {κ : Type*} [Fintype κ] [DecidableEq κ] (ε' : κ → ℤˣ) (γ γ' : ℤ) (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    {d : ℕ} {v : FockSpace (pairSigns ε ε')} (hv : v ∈ homogeneousPolyVectors (pairSigns ε ε') d) :
    pairWeil ε ε' γ γ' (g, 1) v ∈ homogeneousPolyVectors (pairSigns ε ε') d := by
  rw [pairWeil_apply]
  apply Submodule.smul_mem
  refine weilRep_mem_homogeneousPolyVectors_of_signBlocks _ ?_ hv
  rintro ⟨i, c⟩ ⟨j, c'⟩ hij
  rw [pairHom_apply]
  by_cases h : c = c'
  · have hrow : ε i ≠ ε j := fun he ↦ hij (by rw [pairSigns_apply, pairSigns_apply, h, he])
    rw [hg _ _ hrow, zero_mul]
  · simp [Ne.symm h]

end TauCeti.Fock
