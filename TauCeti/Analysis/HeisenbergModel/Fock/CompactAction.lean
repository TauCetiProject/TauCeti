/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.ComplexLinearPart
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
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

## References

For the polynomial Fock model and the classical compact Weil action, see:

* M. Kashiwara, M. Vergne, *On the Segal–Shale–Weil representations and harmonic polynomials*,
  Invent. Math. 44 (1978), 1–48.
* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535–552.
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

/-- The Weil operator of an element preserving the two sign blocks acts on polynomials by
inverse linear substitution and the vacuum multiplier. -/
theorem weilRep_polyVector_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (P : MvPolynomial ι ℂ) :
    weilRep ε g (polyVector ε P) =
      polyVector ε (multiplier ε g • linearSubst
        (complexLinearPart ε ((((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).map
          (starRingEnd ℂ))) P) := by
  have hk : (g : GL ι ℂ) ∈ maxCompact ε :=
    (mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε g.property).2
      (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 hg)
  have hkInv : ((g⁻¹ : unitaryGroup ε) : GL ι ℂ) ∈ maxCompact ε :=
    (maxCompact ε).inv_mem hk
  have hInvBlocks := mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
    ((mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε (g⁻¹ : unitaryGroup ε).property).1 hkInv)
  have hgauss (u : unitaryGroup ε) (hu : (u : GL ι ℂ) ∈ maxCompact ε) (x : ι → ℂ) :
      gaussian ι (u • x) = gaussian ι x := by
    rw [smul_def]
    exact gaussian_mulVec_of_mem_matrixUnitaryGroup
      (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 ((mem_maxCompact_iff ε).1 hu).2) x
  let A : Matrix ι ι ℂ := ((g⁻¹ : unitaryGroup ε) : GL ι ℂ)
  ext x
  calc
    weilRep ε g (polyVector ε P) x = multiplier ε g * polyVector ε P (g⁻¹ • x) :=
      ReproducingModel.weilRep_apply_of_vacuum (multiplier ε) g x (polyVector ε P)
        cocycle_multiplier (hgauss g hk)
    _ = multiplier ε g * (eval (holomorphicCoord ε (g⁻¹ • x)) P * gaussian ι x) := by
      rw [polyVector_apply, hgauss _ hkInv]
    _ = polyVector ε (multiplier ε g •
          linearSubst (complexLinearPart ε (A.map (starRingEnd ℂ))) P) x := by
      rw [smul_def, holomorphicCoord_mulVec_of_signBlocks A hInvBlocks]
      simp only [polyVector_apply, smul_eval, eval_linearSubst, mul_assoc]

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
for row elements in `U(p) × U(q)` block form relative to the given signs, with arbitrary
determinant twists. -/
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

/-- The determinant-twisted action of a pair on matrix Fock space preserves homogeneous degree
when neither factor mixes its two signs, with arbitrary determinant twists. This extends
`TauCeti.Fock.pairWeil_left_mem_homogeneousPolyVectors_of_signBlocks` from `(g, 1)` to `(g, h)`. -/
theorem pairWeil_mem_homogeneousPolyVectors_of_signBlocks
    {κ : Type*} [Fintype κ] [DecidableEq κ] {ε' : κ → ℤˣ} (γ γ' : ℤ) (g : unitaryGroup ε)
    (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0)
    {d : ℕ} {v : FockSpace (pairSigns ε ε')} (hv : v ∈ homogeneousPolyVectors (pairSigns ε ε') d) :
    pairWeil ε ε' γ γ' (g, h) v ∈ homogeneousPolyVectors (pairSigns ε ε') d := by
  -- the transpose of `h⁻¹` does not mix the signs of `ε'` either
  have hinv : (((h : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ)ᵀ ∈ blockDiagonalSubalgebra ε' :=
    transpose_mem_blockDiagonalSubalgebra (by
      simpa only [Matrix.coe_units_inv] using
        Matrix.nonsing_inv_mem (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 hh))
  rw [pairWeil_apply]
  apply Submodule.smul_mem
  refine weilRep_mem_homogeneousPolyVectors_of_signBlocks _ ?_ hv
  rintro ⟨i, c⟩ ⟨j, c'⟩ hij
  rw [pairHom_apply]
  by_cases he : ε i = ε j
  · have hcol : ε' c ≠ ε' c' := fun he' ↦ hij (by rw [pairSigns_apply, pairSigns_apply, he, he'])
    -- the second factor is the `(c, c')` entry of the transpose of `h⁻¹`, up to the
    -- projections of `(g, h)`, `(i, c)`, `(j, c')`
    exact mul_eq_zero_of_right _ (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hinv c c' hcol)
  · exact mul_eq_zero_of_left (hg i j he) _

end TauCeti.Fock
