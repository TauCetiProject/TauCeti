/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.ComplexLinearPart
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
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

For a pair `(g, h)` of signed unitary matrices that do not mix their signs, the
determinant-twisted pair action on matrix Fock space (`TauCeti.Fock.pairWeil`) sends the
polynomial vector `v_P` to `c • v_{P′}`, where `c` is a product of powers of the determinants of
the sign blocks of `g` and `h` and `P′` is an explicit linear substitution of `P`
(`TauCeti.Fock.pairWeil_polyVector_of_signBlocks`). The same holds for the action of a pair of
families over a finite type of places (`TauCeti.Fock.piPairWeil_polyVector_of_signBlocks`).

## Attribution

`TauCeti.Fock.det_eq_prod_det_toSquareBlock_of_signBlocks`,
`TauCeti.Fock.multiplier_pairHom_of_signBlocks` and the two polynomial vector laws are adapted
from `New.det_eq_prod_principalMinor`, `New.Fock.realMultiplier_of_mem_blockDiagAlg`,
`New.Fock.realWeil_polyVector_of_mem_blockDiagAlg` and `New.realPairWeil_polyVector` in
`src/Lib/Weil/DualPair/WeilAction.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the multiplier of the pair is computed
through the inverse of the Kronecker product; here it is the determinant of the negative block of
a Kronecker product whose right factor does not mix signs
(`TauCeti.Fock.det_negBlock_kronecker_of_signBlocks`), and the action of a single element that
does not mix signs is `TauCeti.Fock.weilRep_polyVector_of_signBlocks`.

## References

For the polynomial Fock model and the classical compact Weil action, see:

* M. Kashiwara, M. Vergne, *On the Segal–Shale–Weil representations and harmonic polynomials*,
  Invent. Math. 44 (1978), 1–48.
* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535–552.
-/

public section

open Matrix MvPolynomial
open scoped ComplexConjugate MatrixGroups Kronecker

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

/-! ### Sign blocks -/

omit [DecidableEq ι] in
/-- If `A` does not mix the signs of `ε`, the block of sign `σ` of `A * B` is the product of the
blocks of sign `σ` of `A` and `B`. -/
theorem toSquareBlock_mul_of_signBlocks {A : Matrix ι ι ℂ} (hA : ∀ i j, ε i ≠ ε j → A i j = 0)
    (B : Matrix ι ι ℂ) (σ : ℤˣ) :
    (A * B).toSquareBlock ε σ = A.toSquareBlock ε σ * B.toSquareBlock ε σ := by
  have h_zero : A.toBlock (ε · = σ) (fun i ↦ ¬ε i = σ) = 0 := by
    ext i j
    exact hA i j fun h ↦ j.property (h ▸ i.property)
  rw [toSquareBlock_def, toSquareBlock_def, toSquareBlock_def, toBlock_mul_eq_add _ (ε · = σ),
    h_zero, Matrix.zero_mul, add_zero]

/-- A matrix that does not mix the signs of `ε` has determinant the product of the determinants
of its blocks of sign `σ`. -/
theorem det_eq_prod_det_toSquareBlock_of_signBlocks {A : Matrix ι ι ℂ}
    (hA : ∀ i j, ε i ≠ ε j → A i j = 0) :
    A.det = ∏ σ : ℤˣ, (A.toSquareBlock ε σ).det :=
  BlockTriangular.det_fintype fun i j hij ↦ hA i j hij.ne'

/-- The blocks of sign `σ` of an invertible matrix that does not mix the signs of `ε` have
nonzero determinant. -/
theorem det_toSquareBlock_ne_zero_of_signBlocks (g : GL ι ℂ)
    (hg : ∀ i j, ε i ≠ ε j → (g : Matrix ι ι ℂ) i j = 0) (σ : ℤˣ) :
    ((g : Matrix ι ι ℂ).toSquareBlock ε σ).det ≠ 0 :=
  Finset.prod_ne_zero_iff.1 (det_eq_prod_det_toSquareBlock_of_signBlocks hg ▸
    (isUnits_det_units g).ne_zero) σ (Finset.mem_univ σ)

/-- An element of `U(ε)` that does not mix the signs of `ε` is a unitary matrix. -/
theorem mem_unitarySubgroup_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0) :
    (g : GL ι ℂ) ∈ unitarySubgroup (GL ι ℂ) :=
  ((mem_maxCompact_iff ε).1 ((mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε g.property).2
    (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 hg))).2

/-- For `g ∈ U(ε)` not mixing the signs of `ε`, each block `g|_σ` of sign `σ` is a unitary
matrix, so the conjugate of its determinant is its inverse. -/
theorem conj_det_toSquareBlock_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0) (σ : ℤˣ) :
    conj (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det =
      (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det⁻¹ := by
  set G : Matrix ι ι ℂ := ((g : GL ι ℂ) : Matrix ι ι ℂ)
  have h_star : star G * G = 1 := Matrix.mem_unitaryGroup_iff'.1
    (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 (mem_unitarySubgroup_of_signBlocks g hg))
  have h_block : (star G).toSquareBlock ε σ = (G.toSquareBlock ε σ)ᴴ := by
    ext i j
    simp
  -- The block of `star G * G = 1` is the product of the blocks, as `star G` does not mix signs.
  have h_det := congrArg det (toSquareBlock_mul_of_signBlocks (ε := ε) (A := star G)
    (fun i j hij ↦ by simp [hg j i (Ne.symm hij)]) G σ)
  rw [h_star, toSquareBlock_def, toBlock_one_self, det_one, det_mul, h_block,
    det_conjTranspose] at h_det
  exact eq_inv_of_mul_eq_one_left h_det.symm

section Pair

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ε' : κ → ℤˣ}

variable (ε ε') in
/-- If `B` does not mix the signs of `ε'`, the negative block of `A ⊗ₖ B` for the signs
`(r, c) ↦ ε r * ε' c` has determinant
`∏_σ det(A|_{-σ})^{#{c : ε' c = σ}} * det(B|_σ)^{#{r : ε r = -σ}}`, where `M|_σ` is the block of
sign `σ`. -/
theorem det_negBlock_kronecker_of_signBlocks (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (hB : ∀ i j, ε' i ≠ ε' j → B i j = 0) :
    (negBlock (pairSigns ε ε') (A ⊗ₖ B)).det = ∏ σ : ℤˣ,
      (A.toSquareBlock ε (-σ)).det ^ Fintype.card {c // ε' c = σ} *
        (B.toSquareBlock ε' σ).det ^ Fintype.card {r // ε r = -σ} := by
  -- Group the negative coordinates `(r, c)` by the sign `σ = ε' c` of their column.
  let e : (Σ σ : ℤˣ, {r // ε r = -σ} × {c // ε' c = σ}) ≃
      {p : ι × κ // pairSigns ε ε' p = -1} :=
    { toFun q := ⟨(q.2.1, q.2.2), by
        rw [pairSigns_apply, q.2.1.property, q.2.2.property, neg_mul, Int.units_mul_self]⟩
      invFun := fun ⟨(r, c), hp⟩ ↦ ⟨ε' c, ⟨r, by
          rw [pairSigns_apply] at hp
          calc ε r = ε r * ε' c * ε' c := by rw [mul_assoc, Int.units_mul_self, mul_one]
            _ = -ε' c := by rw [hp, neg_one_mul]⟩, ⟨c, rfl⟩⟩
      -- both maps only regroup the same components
      left_inv := by
        rintro ⟨σ, ⟨r, hr⟩, ⟨c, rfl⟩⟩
        rfl
      right_inv := fun ⟨(r, c), hp⟩ ↦ rfl }
  have h_block : (negBlock (pairSigns ε ε') (A ⊗ₖ B)).submatrix e e =
      blockDiagonal' fun σ ↦ A.toSquareBlock ε (-σ) ⊗ₖ B.toSquareBlock ε' σ := by
    ext ⟨σ, r, c⟩ ⟨σ', r', c'⟩
    by_cases h : σ = σ'
    · subst h
      simp [e, blockDiagonal'_apply_eq]
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      simp [e, hB c c' (by rw [c.property, c'.property]; exact h)]
  rw [← det_submatrix_equiv_self e, h_block, det_blockDiagonal']
  simp [det_kronecker]

/-- If `g` and `h` do not mix their signs, neither does `x ↦ g x h⁻¹` on matrix entries. -/
theorem pairHom_apply_eq_zero_of_signBlocks (g : unitaryGroup ε) (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0) (i j : ι × κ)
    (hij : pairSigns ε ε' i ≠ pairSigns ε ε' j) :
    ((pairHom ε ε' (g, h) : GL (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ) i j = 0 := by
  -- `h⁻¹` does not mix the signs of `ε'` either
  have hinv : (((h : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) ∈ blockDiagonalSubalgebra ε' := by
    simpa only [Matrix.coe_units_inv] using
      Matrix.nonsing_inv_mem (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 hh)
  obtain ⟨i, c⟩ := i
  obtain ⟨j, c'⟩ := j
  rw [pairHom_apply]
  by_cases he : ε i = ε j
  · have hcol : ε' c ≠ ε' c' := fun he' ↦ hij (by rw [pairSigns_apply, pairSigns_apply, he, he'])
    -- the second factor is the `(c', c)` entry of `h⁻¹`
    exact mul_eq_zero_of_right _
      (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hinv c' c hcol.symm)
  · exact mul_eq_zero_of_left (hg i j he) _

end Pair

/-- The determinant-twisted action of a pair on matrix Fock space preserves homogeneous degree
when neither factor mixes its two signs, with arbitrary determinant twists. For `h = 1` it is the
statement for row elements in `U(p) × U(q)` block form. -/
theorem pairWeil_mem_homogeneousPolyVectors_of_signBlocks
    {κ : Type*} [Fintype κ] [DecidableEq κ] {ε' : κ → ℤˣ} (γ γ' : ℤ) (g : unitaryGroup ε)
    (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0)
    {d : ℕ} {v : FockSpace (pairSigns ε ε')} (hv : v ∈ homogeneousPolyVectors (pairSigns ε ε') d) :
    pairWeil ε ε' γ γ' (g, h) v ∈ homogeneousPolyVectors (pairSigns ε ε') d := by
  rw [pairWeil_apply]
  apply Submodule.smul_mem
  exact weilRep_mem_homogeneousPolyVectors_of_signBlocks _
    (pairHom_apply_eq_zero_of_signBlocks g h hg hh) hv

/-! ### Polynomial vectors under points that do not mix the signs -/

section PolyVector

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ε' : κ → ℤˣ}

/-- If `g ∈ U(ε)` and `h ∈ U(ε')` do not mix their signs, the Fock multiplier of `x ↦ g x h⁻¹`
is `∏_σ det(g|_σ)^{-#{c : ε' c = -σ}} * det(h|_σ)^{#{r : ε r = -σ}}`, where `M|_σ` is the block
of sign `σ`. -/
theorem multiplier_pairHom_of_signBlocks (g : unitaryGroup ε) (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0) :
    multiplier (pairSigns ε ε') (pairHom ε ε' (g, h)) = ∏ σ : ℤˣ,
      (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det⁻¹ ^ Fintype.card {c // ε' c = -σ} *
        (((h : GL κ ℂ) : Matrix κ κ ℂ).toSquareBlock ε' σ).det ^ Fintype.card {r // ε r = -σ} := by
  set G : Matrix ι ι ℂ := ((g : GL ι ℂ) : Matrix ι ι ℂ)
  set H : Matrix κ κ ℂ := ((h : GL κ ℂ) : Matrix κ κ ℂ)
  have h_inv : (((h : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ)ᵀ = H.map (starRingEnd ℂ) := by
    rw [coe_inv_eq_star_of_mem_unitarySubgroup (mem_unitarySubgroup_of_signBlocks h hh)]
    ext i j
    simp [H]
  rw [multiplier_apply, pairHom_val]
  rw [h_inv, det_negBlock_kronecker_of_signBlocks ε ε' _ _
    (fun i j hij ↦ by simp [hh i j hij])]
  have h_conj (σ : ℤˣ) :
      conj ((H.map (starRingEnd ℂ)).toSquareBlock ε' σ).det = (H.toSquareBlock ε' σ).det := by
    have h_map : (H.map (starRingEnd ℂ)).toSquareBlock ε' σ =
        (starRingEnd ℂ).mapMatrix (H.toSquareBlock ε' σ) := by
      ext i j
      simp
    rw [h_map, ← RingHom.map_det, Complex.conj_conj]
  simp only [map_prod, map_mul, map_pow, conj_det_toSquareBlock_of_signBlocks g hg, h_conj,
    Finset.prod_mul_distrib]
  -- Reindex the blocks of `g` by `σ ↦ -σ`.
  congr 1
  exact Fintype.prod_equiv (Equiv.neg ℤˣ) _ _ fun σ ↦ by simp [G]

/-- If `g ∈ U(ε)` and `h ∈ U(ε')` do not mix their signs, the determinant twist times the Fock
multiplier of `x ↦ g x h⁻¹` is
`∏_σ det(g|_σ)^(γ - #{c : ε' c = -σ}) * det(h|_σ)^(γ' + #{r : ε r = -σ})`. -/
theorem pairCharacter_mul_multiplier_pairHom_of_signBlocks (γ γ' : ℤ) (g : unitaryGroup ε)
    (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0) :
    (pairCharacter ε ε' γ γ' (g, h) : ℂ) * multiplier (pairSigns ε ε') (pairHom ε ε' (g, h)) =
      ∏ σ : ℤˣ, (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det ^
          (γ - Fintype.card {c // ε' c = -σ}) *
        (((h : GL κ ℂ) : Matrix κ κ ℂ).toSquareBlock ε' σ).det ^
          (γ' + Fintype.card {r // ε r = -σ}) := by
  rw [multiplier_pairHom_of_signBlocks g h hg hh, pairCharacter_apply]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply,
    det_eq_prod_det_toSquareBlock_of_signBlocks hg, det_eq_prod_det_toSquareBlock_of_signBlocks hh,
    ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [zpow_sub₀ (det_toSquareBlock_ne_zero_of_signBlocks _ hg σ),
    zpow_add₀ (det_toSquareBlock_ne_zero_of_signBlocks _ hh σ), zpow_natCast, zpow_natCast,
    inv_pow]
  ring

/-- If `g ∈ U(ε)` and `h ∈ U(ε')` do not mix their signs, the matrix of the linear substitution
by which `x ↦ g x h⁻¹` acts on polynomial vectors has entry `g_{ia} (h⁻¹)_{bj}` at
`((a, b), (i, j))` if `ε a = ε' b`, and `(g⁻¹)_{ai} h_{jb}` otherwise. -/
theorem complexLinearPart_pairHom_inv_of_signBlocks (g : unitaryGroup ε) (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0) :
    complexLinearPart (pairSigns ε ε')
        (((((pairHom ε ε' (g, h))⁻¹ : unitaryGroup (pairSigns ε ε')) : GL (ι × κ) ℂ) :
          Matrix (ι × κ) (ι × κ) ℂ).map (starRingEnd ℂ)) =
      Matrix.of fun a i : ι × κ ↦ if ε a.1 = ε' a.2 then
        ((g : GL ι ℂ) : Matrix ι ι ℂ) i.1 a.1 * (((h : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) a.2 i.2
      else (((g : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) a.1 i.1 *
        ((h : GL κ ℂ) : Matrix κ κ ℂ) i.2 a.2 := by
  have hg' := coe_inv_eq_star_of_mem_unitarySubgroup (mem_unitarySubgroup_of_signBlocks g hg)
  have hh' := coe_inv_eq_star_of_mem_unitarySubgroup (mem_unitarySubgroup_of_signBlocks h hh)
  have h_ne : (1 : ℤˣ) ≠ -1 := by decide
  ext ⟨a, b⟩ ⟨i, j⟩
  rw [← map_inv, Prod.inv_mk]
  simp only [complexLinearPart_apply, map_apply, pairHom_apply, Subgroup.coe_inv, inv_inv, hg',
    hh', star_apply, of_apply, pairSigns_apply, map_mul, Complex.conj_conj, RCLike.star_def]
  -- Compare the two sides for each of the sixteen sign patterns of `a`, `b`, `i`, `j`.
  rcases Int.units_eq_one_or (ε a) with ha | ha <;>
    rcases Int.units_eq_one_or (ε' b) with hb | hb <;>
    rcases Int.units_eq_one_or (ε i) with hi | hi <;>
    rcases Int.units_eq_one_or (ε' j) with hj | hj <;>
    simp [ha, hb, hi, hj, h_ne, h_ne.symm, hg i a, hh j b]

/-- **The action of block diagonal points on polynomial vectors.** If neither `g ∈ U(ε)` nor
`h ∈ U(ε')` mixes its signs, the determinant-twisted pair action sends the Fock vector `v_P` of
a polynomial `P` in the matrix entries to `c • v_{P′}`. Here
`c = ∏_σ det(g|_σ)^(γ - #{c : ε' c = -σ}) * det(h|_σ)^(γ' + #{r : ε r = -σ})`, with `|_σ` the
block of sign `σ`, and `P′` is `P` after the substitution `X_{a,b} ↦ ∑_{i,j} m_{a,b,i,j} X_{i,j}`
with `m = g_{ia} (h⁻¹)_{bj}` if `ε a = ε' b` and `m = (g⁻¹)_{ai} h_{jb}` otherwise. -/
theorem pairWeil_polyVector_of_signBlocks (γ γ' : ℤ) (g : unitaryGroup ε) (h : unitaryGroup ε')
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ i j, ε' i ≠ ε' j → ((h : GL κ ℂ) : Matrix κ κ ℂ) i j = 0)
    (P : MvPolynomial (ι × κ) ℂ) :
    pairWeil ε ε' γ γ' (g, h) (polyVector (pairSigns ε ε') P) =
      (∏ σ : ℤˣ, (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det ^
          (γ - Fintype.card {c // ε' c = -σ}) *
        (((h : GL κ ℂ) : Matrix κ κ ℂ).toSquareBlock ε' σ).det ^
          (γ' + Fintype.card {r // ε r = -σ})) •
      polyVector (pairSigns ε ε') (linearSubst (Matrix.of fun a i : ι × κ ↦
        if ε a.1 = ε' a.2 then
          ((g : GL ι ℂ) : Matrix ι ι ℂ) i.1 a.1 * (((h : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) a.2 i.2
        else (((g : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) a.1 i.1 *
          ((h : GL κ ℂ) : Matrix κ κ ℂ) i.2 a.2) P) := by
  rw [pairWeil_apply, weilRep_polyVector_of_signBlocks _
      (pairHom_apply_eq_zero_of_signBlocks g h hg hh),
    complexLinearPart_pairHom_inv_of_signBlocks g h hg hh, map_smul, smul_smul,
    pairCharacter_mul_multiplier_pairHom_of_signBlocks γ γ' g h hg hh]

variable (T : Type*) [Fintype T] [DecidableEq T] (γ γ' : T → ℤ)

/-- **The action of block diagonal families on polynomial vectors.** If no `p.1 τ ∈ U(ε)` and no
`p.2 τ ∈ U(ε')` mixes its signs, the action of the pair of families `p` over the finite type `T`
sends the Fock vector `v_P` of a polynomial `P` to `c • v_{P′}`: `c` is the product over `τ` of
the scalars of `TauCeti.Fock.pairWeil_polyVector_of_signBlocks`, and `P′` substitutes the
variables at each `τ` as there, by combinations of the variables at the same `τ`. -/
theorem piPairWeil_polyVector_of_signBlocks (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (hg : ∀ τ i j, ε i ≠ ε j → ((p.1 τ : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (hh : ∀ τ i j, ε' i ≠ ε' j → ((p.2 τ : GL κ ℂ) : Matrix κ κ ℂ) i j = 0)
    (P : MvPolynomial (T × ι × κ) ℂ) :
    piPairWeil ε ε' T γ γ' p (polyVector (blockSign T (pairSigns ε ε')) P) =
      (∏ τ, ∏ σ : ℤˣ, (((p.1 τ : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det ^
          (γ τ - Fintype.card {c // ε' c = -σ}) *
        (((p.2 τ : GL κ ℂ) : Matrix κ κ ℂ).toSquareBlock ε' σ).det ^
          (γ' τ + Fintype.card {r // ε r = -σ})) •
      polyVector (blockSign T (pairSigns ε ε')) (linearSubst (Matrix.of fun a i : T × ι × κ ↦
        if a.1 = i.1 then
          if ε a.2.1 = ε' a.2.2 then ((p.1 a.1 : GL ι ℂ) : Matrix ι ι ℂ) i.2.1 a.2.1 *
            (((p.2 a.1 : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) a.2.2 i.2.2
          else (((p.1 a.1 : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) a.2.1 i.2.1 *
            ((p.2 a.1 : GL κ ℂ) : Matrix κ κ ℂ) i.2.2 a.2.2
        else 0) P) := by
  have hk (a i : T × ι × κ)
      (hai : blockSign T (pairSigns ε ε') a ≠ blockSign T (pairSigns ε ε') i) :
      ((piPairHom ε ε' T p : GL (T × ι × κ) ℂ) : Matrix (T × ι × κ) (T × ι × κ) ℂ) a i = 0 := by
    rw [piPairHom_apply, val_blockDiagonalHom, reindex_apply, submatrix_apply]
    by_cases h_eq : a.1 = i.1
    · simpa [blockDiagonal_apply, h_eq] using
        pairHom_apply_eq_zero_of_signBlocks _ _ (hg i.1) (hh i.1) _ _ hai
    · simp [blockDiagonal_apply, h_eq]
  have h_subst : complexLinearPart (blockSign T (pairSigns ε ε'))
      (((((piPairHom ε ε' T p)⁻¹ : unitaryGroup _) : GL (T × ι × κ) ℂ) :
        Matrix (T × ι × κ) (T × ι × κ) ℂ).map (starRingEnd ℂ)) =
      Matrix.of fun a i : T × ι × κ ↦ if a.1 = i.1 then
          if ε a.2.1 = ε' a.2.2 then ((p.1 a.1 : GL ι ℂ) : Matrix ι ι ℂ) i.2.1 a.2.1 *
            (((p.2 a.1 : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) a.2.2 i.2.2
          else (((p.1 a.1 : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) a.2.1 i.2.1 *
            ((p.2 a.1 : GL κ ℂ) : Matrix κ κ ℂ) i.2.2 a.2.2
        else 0 := by
    ext ⟨τ, a⟩ ⟨τ', i⟩
    rw [← map_inv, piPairHom_apply, val_blockDiagonalHom]
    by_cases h_eq : τ = τ'
    · subst h_eq
      have h_place := congrFun (congrFun (complexLinearPart_pairHom_inv_of_signBlocks (p.1 τ)
        (p.2 τ) (hg τ) (hh τ)) a) i
      rw [← map_inv, Prod.inv_mk, of_apply] at h_place
      simp only [of_apply, ↓reduceIte]
      rw [← h_place]
      simp only [complexLinearPart_apply, map_apply, reindex_apply, submatrix_apply, blockSign,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, blockDiagonal_apply_eq,
        Prod.fst_inv, Prod.snd_inv, Pi.inv_apply]
    · simp [complexLinearPart_apply, blockDiagonal_apply, h_eq]
  rw [piPairWeil_def, FunLike.coe_smul, Pi.smul_apply, weilRep_polyVector_of_signBlocks _ ?_,
    h_subst, map_smul, smul_smul, piPairHom_apply, multiplier_blockDiagonalHom,
    piPairCharacter_apply, Units.coe_prod, ← Finset.prod_mul_distrib]
  · simp only [pairCharacter_mul_multiplier_pairHom_of_signBlocks _ _ _ _ (hg _) (hh _)]
  · exact hk

end PolyVector

end TauCeti.Fock
