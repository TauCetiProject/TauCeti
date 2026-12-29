/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.NumberTheory.ModularForms.Terry.DistinctResonanceFrobenius.Core
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
/-!
# Deck operator of a logarithm-cover fundamental matrix
This file constructs the deck operator of a logarithm-cover fundamental matrix and its primary
decomposition, including an invertible change to a primary basis, together with the reverse-radial
Gronwall bound and the resulting integer growth order at the principal logarithm. These are the
eigenspace and uniform-growth obligations of TauCetiRoadmap,
`PrincipalPartsOfVectorValuedModularForms/README.md`, §1.2b, "Direct log-free argument for the
semisimple branch". The residue-to-deck spectral identity, the Levelt factorization and the
construction of a normalized deck logarithm are separate targets.
-/
public noncomputable section
open Complex Matrix
open scoped Matrix Matrix.Norms.Operator
namespace TauCeti.DistinctResonanceFrobenius
variable {d : ℕ} {R : ℝ} {A : ℂ → Matrix (Fin d) (Fin d) ℂ}
/-- A constant invertible change of columns preserves a complete cover fundamental. -/
@[expose] noncomputable def CoverFundamental.changeBasis (F : CoverFundamental R A)
    (P : Matrix (Fin d) (Fin d) ℂ) (hP : P.det ≠ 0) : CoverFundamental R A where
  Y := fun z => F.Y z * P
  isSolution := fun z hz ↦ by
    simpa only [Matrix.mul_assoc] using (F.isSolution z hz).mul_const P
  det_ne_zero := by
    intro z hz
    rw [Matrix.det_mul]
    exact mul_ne_zero (F.det_ne_zero z hz) hP
  represents := by
    intro y hy
    obtain ⟨c, hc, hc_unique⟩ := F.represents y hy
    let d' : Fin d → ℂ := P⁻¹ *ᵥ c
    have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
    have hPd : P *ᵥ d' = c := Matrix.mulVec_nonsing_inv_mulVec hunit c
    refine ⟨d', fun z hz => ?_, ?_⟩
    · calc
        y z = F.Y z *ᵥ c := hc z hz
        _ = F.Y z *ᵥ (P *ᵥ d') := by rw [hPd]
        _ = (F.Y z * P) *ᵥ d' := Matrix.mulVec_mulVec _ _ _
    · intro e he
      apply Matrix.mulVec_injective_of_det_ne_zero hP
      calc
        P *ᵥ e = c := hc_unique (P *ᵥ e) (fun z hz => by
          calc
            y z = (F.Y z * P) *ᵥ e := he z hz
            _ = F.Y z *ᵥ (P *ᵥ e) := (Matrix.mulVec_mulVec _ _ _).symm)
        _ = P *ᵥ d' := hPd.symm
/-- The deck matrix selected from the unique constant-coordinate theorem. -/
noncomputable def CoverFundamental.rawDeckMatrix (F : CoverFundamental R A) :
    Matrix (Fin d) (Fin d) ℂ :=
  F.exists_deckMatrix.choose
/-- Exact right deck law for the selected matrix. -/
theorem CoverFundamental.rawDeckMatrix_law (F : CoverFundamental R A)
    (z : ℂ) (hz : z ∈ coverRegion R) :
    F.Y (z + 2 * (Real.pi : ℂ) * I) = F.Y z * F.rawDeckMatrix :=
  F.exists_deckMatrix.choose_spec z hz
/-- The selected deck matrix is nonsingular. -/
theorem CoverFundamental.det_rawDeckMatrix_ne_zero (F : CoverFundamental R A) :
    F.rawDeckMatrix.det ≠ 0 := by
  let z := coverBase R
  have hz : z ∈ coverRegion R := coverBase_mem R
  have hz' : z + 2 * (Real.pi : ℂ) * I ∈ coverRegion R := by
    simpa [z, coverRegion] using hz
  intro hM
  have hdet := congrArg Matrix.det (F.rawDeckMatrix_law z hz)
  rw [Matrix.det_mul, hM, mul_zero] at hdet
  exact F.det_ne_zero _ hz' hdet
/-- The deck matrix determined by the fundamental matrix is a unit. -/
theorem CoverFundamental.isUnit_rawDeckMatrix (F : CoverFundamental R A) :
    IsUnit F.rawDeckMatrix :=
  (Matrix.isUnit_iff_isUnit_det F.rawDeckMatrix).2
    (isUnit_iff_ne_zero.2 F.det_rawDeckMatrix_ne_zero)

/-- Every eigenvalue of the actual deck matrix is nonzero. -/
theorem CoverFundamental.rawDeckMatrix_eigenvalue_ne_zero (F : CoverFundamental R A)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue F.rawDeckMatrix.mulVecLin μ) :
    μ ≠ 0 := by
  rintro rfl
  apply ((spectrum.zero_mem_iff ℂ).mp ?_) F.isUnit_rawDeckMatrix
  rw [← Matrix.spectrum_mulVecLin]
  exact Module.End.hasEigenvalue_iff_mem_spectrum.mp hμ

/-- The actual deck operator on column vectors. -/
@[expose] noncomputable def CoverFundamental.rawDeckEnd (F : CoverFundamental R A) :
    Module.End ℂ (Fin d → ℂ) :=
  F.rawDeckMatrix.mulVecLin
/-- The actual deck endomorphism is injective because its matrix determinant is nonzero. -/
theorem CoverFundamental.rawDeckEnd_injective (F : CoverFundamental R A) :
    Function.Injective F.rawDeckEnd := by
  intro v w hvw
  apply Matrix.mulVec_injective_of_det_ne_zero F.det_rawDeckMatrix_ne_zero
  simpa [CoverFundamental.rawDeckEnd] using hvw
/-- The actual deck endomorphism restricted to its generalized `μ`-primary space. -/
@[expose] noncomputable def CoverFundamental.rawDeckPrimaryEnd (F : CoverFundamental R A) (μ : ℂ) :
    Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ) :=
  F.rawDeckEnd.restrict
    (F.rawDeckEnd.mapsTo_maxGenEigenspace_of_comm (Commute.refl F.rawDeckEnd) μ)
/-- The nilpotent part of the actual deck operator on its generalized `μ`-primary space.  This is
the existing general endomorphism construction, specialized to the monodromy produced by the
cover fundamental. -/
noncomputable def CoverFundamental.rawDeckPrimaryNilpotent (F : CoverFundamental R A) (μ : ℂ) :
    Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ) :=
  (F.rawDeckEnd - algebraMap ℂ (Module.End ℂ (Fin d → ℂ)) μ).restrict
    (F.rawDeckEnd.mapsTo_maxGenEigenspace_of_comm
      (Algebra.mul_sub_algebraMap_commutes F.rawDeckEnd μ) μ)
/-- On every primary generalized eigenspace, the actual deck operator is its scalar eigenvalue
plus a nilpotent endomorphism. -/
theorem CoverFundamental.isNilpotent_rawDeckPrimaryNilpotent
    (F : CoverFundamental R A) (μ : ℂ) :
    IsNilpotent (F.rawDeckPrimaryNilpotent μ) :=
  F.rawDeckEnd.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
/-- The restricted actual deck operator is its scalar part plus the constructed nilpotent part. -/
theorem CoverFundamental.rawDeckPrimaryEnd_eq_add_nilpotent
    (F : CoverFundamental R A) (μ : ℂ) :
    F.rawDeckPrimaryEnd μ =
      algebraMap ℂ (Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ)) μ +
        F.rawDeckPrimaryNilpotent μ := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change F.rawDeckEnd v = μ • (v : Fin d → ℂ) +
    (F.rawDeckEnd v - μ • (v : Fin d → ℂ))
  abel
/-- The actual column space is the internal direct sum of the deck primary generalized
eigenspaces. -/
noncomputable def CoverFundamental.rawDeckPrimaryDecomposition (F : CoverFundamental R A) :
    (Π₀ μ : ℂ, F.rawDeckEnd.maxGenEigenspace μ) ≃ₗ[ℂ] (Fin d → ℂ) :=
  F.rawDeckEnd.independent_maxGenEigenspace.linearEquiv F.rawDeckEnd.iSup_maxGenEigenspace_eq_top
/-- A vector `v` in the primary space at `μ` has primary decomposition supported on `{μ}`.
If `v ≠ 0`, its only nonzero coordinate is at `μ`. -/
theorem CoverFundamental.rawDeckPrimaryDecomposition_symm_apply_of_mem
    (F : CoverFundamental R A) {μ : ℂ} {v : Fin d → ℂ}
    (hv : v ∈ F.rawDeckEnd.maxGenEigenspace μ) :
    F.rawDeckPrimaryDecomposition.symm v = DFinsupp.single μ ⟨v, hv⟩ := by
  simpa [CoverFundamental.rawDeckPrimaryDecomposition] using
    F.rawDeckEnd.independent_maxGenEigenspace.linearEquiv_symm_apply
      F.rawDeckEnd.iSup_maxGenEigenspace_eq_top hv
/-- Conversely, assembling one primary coordinate is the underlying ambient vector. -/
theorem CoverFundamental.rawDeckPrimaryDecomposition_apply_single
    (F : CoverFundamental R A) (μ : ℂ)
    (v : F.rawDeckEnd.maxGenEigenspace μ) :
    F.rawDeckPrimaryDecomposition (DFinsupp.single μ v) = v := by
  apply F.rawDeckPrimaryDecomposition.symm.injective
  rw [F.rawDeckPrimaryDecomposition.symm_apply_apply]
  exact (F.rawDeckPrimaryDecomposition_symm_apply_of_mem v.property).symm
/-- Indices for the union of chosen bases of all actual deck-primary generalized eigenspaces. -/
abbrev CoverFundamental.RawDeckPrimaryBasisIndex (F : CoverFundamental R A) :=
  Σ μ : ℂ, Module.Free.ChooseBasisIndex ℂ (F.rawDeckEnd.maxGenEigenspace μ)
/-- A basis of the column space obtained by joining bases of the actual generalized deck-primary
spaces.  Unlike an arbitrary basis of the direct sum, every vector therefore belongs to one
specified primary block. -/
noncomputable def CoverFundamental.rawDeckPrimaryBasis (F : CoverFundamental R A) :
    Module.Basis F.RawDeckPrimaryBasisIndex ℂ (Fin d → ℂ) :=
  F.rawDeckEnd.isInternal_maxGenEigenspace.collectedBasis fun μ ↦
    Module.Free.chooseBasis ℂ (F.rawDeckEnd.maxGenEigenspace μ)
/-- Each vector in the joined primary basis lies in the generalized eigenspace named by its first
index. -/
theorem CoverFundamental.rawDeckPrimaryBasis_mem (F : CoverFundamental R A)
    (j : F.RawDeckPrimaryBasisIndex) :
    F.rawDeckPrimaryBasis j ∈ F.rawDeckEnd.maxGenEigenspace j.1 :=
  F.rawDeckEnd.isInternal_maxGenEigenspace.collectedBasis_mem _ j
/-- The primary-basis index has exactly `d` elements, so it can be used as the column index of a
new fundamental matrix without changing the rank. -/
noncomputable def CoverFundamental.rawDeckPrimaryIndexEquivFin (F : CoverFundamental R A) :
    F.RawDeckPrimaryBasisIndex ≃ Fin d :=
  F.rawDeckPrimaryBasis.indexEquiv (Pi.basisFun ℂ (Fin d))
/-- The joined primary basis, reindexed by the original `Fin d` column type. -/
noncomputable def CoverFundamental.rawDeckPrimaryFinBasis (F : CoverFundamental R A) :
    Module.Basis (Fin d) ℂ (Fin d → ℂ) :=
  F.rawDeckPrimaryBasis.reindex F.rawDeckPrimaryIndexEquivFin
/-- The deck eigenvalue whose generalized primary space contains a reindexed basis column. -/
noncomputable def CoverFundamental.rawDeckPrimaryEigenvalue
    (F : CoverFundamental R A) (j : Fin d) : ℂ :=
  (F.rawDeckPrimaryIndexEquivFin.symm j).1
/-- Every reindexed basis column remains in its named actual deck-primary space. -/
theorem CoverFundamental.rawDeckPrimaryFinBasis_mem (F : CoverFundamental R A) (j : Fin d) :
    F.rawDeckPrimaryFinBasis j ∈
      F.rawDeckEnd.maxGenEigenspace (F.rawDeckPrimaryEigenvalue j) := by
  simpa [CoverFundamental.rawDeckPrimaryFinBasis,
    CoverFundamental.rawDeckPrimaryEigenvalue] using
    F.rawDeckPrimaryBasis_mem (F.rawDeckPrimaryIndexEquivFin.symm j)
/-- The constant matrix whose columns are the reindexed actual primary basis. -/
noncomputable def CoverFundamental.rawDeckPrimaryBasisMatrix (F : CoverFundamental R A) :
    Matrix (Fin d) (Fin d) ℂ :=
  (Pi.basisFun ℂ (Fin d)).toMatrix F.rawDeckPrimaryFinBasis
/-- The primary-basis matrix has exactly the selected basis vectors as its columns. -/
theorem CoverFundamental.rawDeckPrimaryBasisMatrix_apply
    (F : CoverFundamental R A) (i j : Fin d) :
    F.rawDeckPrimaryBasisMatrix i j = F.rawDeckPrimaryFinBasis j i := by
  simp [CoverFundamental.rawDeckPrimaryBasisMatrix, Module.Basis.toMatrix_apply]
/-- The primary-basis column matrix is nonsingular. -/
theorem CoverFundamental.det_rawDeckPrimaryBasisMatrix_ne_zero
    (F : CoverFundamental R A) : F.rawDeckPrimaryBasisMatrix.det ≠ 0 := by
  let e := Pi.basisFun ℂ (Fin d)
  let b := F.rawDeckPrimaryFinBasis
  change (e.toMatrix b).det ≠ 0
  let := Module.Basis.invertibleToMatrix e b
  exact ((Matrix.isUnit_iff_isUnit_det (e.toMatrix b)).mp
    (isUnit_of_invertible (e.toMatrix b))).ne_zero
/-- The same complete fundamental matrix with columns aligned to actual generalized monodromy
eigenspaces. -/
@[expose] noncomputable def CoverFundamental.rawDeckPrimaryFundamental
    (F : CoverFundamental R A) :
    CoverFundamental R A :=
  F.changeBasis F.rawDeckPrimaryBasisMatrix F.det_rawDeckPrimaryBasisMatrix_ne_zero
@[simp]
theorem CoverFundamental.rawDeckPrimaryFundamental_Y (F : CoverFundamental R A) (z : ℂ) :
    F.rawDeckPrimaryFundamental.Y z = F.Y z * F.rawDeckPrimaryBasisMatrix := rfl
/-- Iterating the exact deck law gives the right action of every nonnegative deck translate. -/
theorem CoverFundamental.rawDeckMatrix_pow_law (F : CoverFundamental R A)
    (n : ℕ) (z : ℂ) (hz : z ∈ coverRegion R) :
    F.Y (z + n * (2 * (Real.pi : ℂ) * I)) = F.Y z * F.rawDeckMatrix ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      let p : ℂ := 2 * (Real.pi : ℂ) * I
      have hzn : z + n * p ∈ coverRegion R := by
        simpa [p, coverRegion] using hz
      change F.Y (z + ((n + 1 : ℕ) : ℂ) * p) =
        F.Y z * F.rawDeckMatrix ^ (n + 1)
      calc
        F.Y (z + ((n + 1 : ℕ) : ℂ) * p) = F.Y ((z + n * p) + p) := by
          congr 1
          push_cast
          ring
        _ = F.Y (z + n * p) * F.rawDeckMatrix :=
          F.rawDeckMatrix_law (z + n * p) hzn
        _ = (F.Y z * F.rawDeckMatrix ^ n) * F.rawDeckMatrix := by rw [ih]
        _ = F.Y z * F.rawDeckMatrix ^ (n + 1) := by
          rw [pow_succ, Matrix.mul_assoc]
/-- Every nonpositive deck translate acts by a power of the inverse deck matrix. -/
theorem CoverFundamental.rawDeckMatrix_inv_pow_law (F : CoverFundamental R A)
    (n : ℕ) (z : ℂ) (hz : z ∈ coverRegion R) :
    F.Y (z - n * (2 * (Real.pi : ℂ) * I)) =
      F.Y z * (F.rawDeckMatrix⁻¹) ^ n := by
  let p : ℂ := 2 * (Real.pi : ℂ) * I
  have hzn : z - n * p ∈ coverRegion R := by
    simpa [p, coverRegion] using hz
  have hunit : IsUnit F.rawDeckMatrix.det :=
    isUnit_iff_ne_zero.mpr F.det_rawDeckMatrix_ne_zero
  have hlaw : F.Y z = F.Y (z - n * p) * F.rawDeckMatrix ^ n := by
    simpa only [sub_add_cancel, p] using F.rawDeckMatrix_pow_law n (z - n * p) hzn
  have hinv := pow_mul_pow_eq_one n (Matrix.mul_nonsing_inv _ hunit)
  rw [hlaw, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- The negative generator acts by the nonsingular inverse of the deck matrix. -/
theorem CoverFundamental.rawDeckMatrix_inv_law (F : CoverFundamental R A)
    (z : ℂ) (hz : z ∈ coverRegion R) :
    F.Y (z - 2 * (Real.pi : ℂ) * I) = F.Y z * F.rawDeckMatrix⁻¹ := by
  simpa using F.rawDeckMatrix_inv_pow_law 1 z hz
/-- The right deck operator is uniquely determined by its deck law. -/
theorem CoverFundamental.rawDeckMatrix_eq_of_law (F : CoverFundamental R A)
    (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ z ∈ coverRegion R,
      F.Y (z + 2 * (Real.pi : ℂ) * I) = F.Y z * M) :
    M = F.rawDeckMatrix := by
  let z := coverBase R
  have hz : z ∈ coverRegion R := coverBase_mem R
  have hunit : IsUnit (F.Y z).det := isUnit_iff_ne_zero.mpr (F.det_ne_zero z hz)
  have hmul : F.Y z * M = F.Y z * F.rawDeckMatrix :=
    (hM z hz).symm.trans (F.rawDeckMatrix_law z hz)
  calc
    M = (F.Y z)⁻¹ * (F.Y z * M) :=
      (Matrix.nonsing_inv_mul_cancel_left (F.Y z) M hunit).symm
    _ = (F.Y z)⁻¹ * (F.Y z * F.rawDeckMatrix) := by rw [hmul]
    _ = F.rawDeckMatrix := Matrix.nonsing_inv_mul_cancel_left (F.Y z) _ hunit
/-- Every packaged exact deck operator is the selected raw deck matrix; there is no hidden second
choice of monodromy representative. -/
theorem DeckMonodromy.M_eq_rawDeckMatrix {F : CoverFundamental R A}
    (D : DeckMonodromy F) :
    D.M = F.rawDeckMatrix :=
  F.rawDeckMatrix_eq_of_law D.M D.law
/-- The deck matrix in the primary-aligned column basis is the genuine conjugate of the original
actual deck matrix. -/
theorem CoverFundamental.rawDeckPrimaryFundamental_rawDeckMatrix
    (F : CoverFundamental R A) :
    F.rawDeckPrimaryFundamental.rawDeckMatrix =
      F.rawDeckPrimaryBasisMatrix⁻¹ * F.rawDeckMatrix * F.rawDeckPrimaryBasisMatrix := by
  let P := F.rawDeckPrimaryBasisMatrix
  have hunit : IsUnit P.det :=
    isUnit_iff_ne_zero.mpr F.det_rawDeckPrimaryBasisMatrix_ne_zero
  symm
  apply F.rawDeckPrimaryFundamental.rawDeckMatrix_eq_of_law
  intro z hz
  change F.Y (z + 2 * (Real.pi : ℂ) * I) * P =
    (F.Y z * P) * (P⁻¹ * F.rawDeckMatrix * P)
  rw [F.rawDeckMatrix_law z hz]
  rw [Matrix.mul_assoc (F.Y z) F.rawDeckMatrix P]
  calc
    F.Y z * (F.rawDeckMatrix * P) =
        F.Y z * (1 * (F.rawDeckMatrix * P)) := by rw [Matrix.one_mul]
    _ = F.Y z * ((P * P⁻¹) * (F.rawDeckMatrix * P)) := by
      rw [Matrix.mul_nonsing_inv _ hunit]
    _ = (F.Y z * P) * (P⁻¹ * F.rawDeckMatrix * P) := by
      simp only [Matrix.mul_assoc]
/-- Transport the exact right deck law to the primary-aligned fundamental by conjugating its deck
matrix. -/
noncomputable def DeckMonodromy.changeToPrimaryBasis {F : CoverFundamental R A}
    (D : DeckMonodromy F) : DeckMonodromy F.rawDeckPrimaryFundamental where
  M := F.rawDeckPrimaryBasisMatrix⁻¹ * D.M * F.rawDeckPrimaryBasisMatrix
  law := by
    intro z hz
    rw [D.M_eq_rawDeckMatrix, ← F.rawDeckPrimaryFundamental_rawDeckMatrix]
    exact F.rawDeckPrimaryFundamental.rawDeckMatrix_law z hz
/-- A supplied residue-to-deck multiset equality is preserved by conjugation into the primary
column basis. -/
theorem DeckMonodromy.changeToPrimaryBasis_spectrum {F : CoverFundamental R A}
    (D : DeckMonodromy F) (hD : MonodromySpectrumMatchesResidue (A 0) D.M) :
    MonodromySpectrumMatchesResidue (A 0) D.changeToPrimaryBasis.M := by
  have hchar :
      Matrix.charpoly
          (F.rawDeckPrimaryBasisMatrix⁻¹ * D.M * F.rawDeckPrimaryBasisMatrix) =
        Matrix.charpoly D.M := by
    have hP : IsUnit F.rawDeckPrimaryBasisMatrix :=
      (Matrix.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.mpr F.det_rawDeckPrimaryBasisMatrix_ne_zero)
    simpa only [IsUnit.unit_spec] using Matrix.charpoly_units_conj' hP.unit D.M
  unfold MonodromySpectrumMatchesResidue
  change (Matrix.charpoly
    (F.rawDeckPrimaryBasisMatrix⁻¹ * D.M * F.rawDeckPrimaryBasisMatrix)).roots = _
  rw [hchar]
  exact hD
/-- The analytic input gives a cover fundamental matrix and its exact invertible right deck
operator. The conclusion is the deck law. Comparing its spectrum with the residue is a
separate step. -/
theorem AnalyticSystemInput.exists_coverFundamental_with_rawDeck
    (input : AnalyticSystemInput d) :
    ∃ F : CoverFundamental input.R input.A,
      ∃ M : Matrix (Fin d) (Fin d) ℂ,
        M.det ≠ 0 ∧
          ∀ z ∈ coverRegion input.R,
            F.Y (z + 2 * (Real.pi : ℂ) * I) = F.Y z * M := by
  let F : CoverFundamental input.R input.A := input.exists_coverFundamental.some
  exact ⟨F, F.rawDeckMatrix, F.det_rawDeckMatrix_ne_zero, F.rawDeckMatrix_law⟩
/-- The nilpotent part of the generalized `μ`-primary deck block, normalized by `μ⁻¹`.  It is
nilpotent, not unipotent: on a semisimple block it is `0`, and the unipotent factor of the block
is `1 +` this endomorphism. -/
noncomputable def CoverFundamental.rawDeckPrimaryNormalizedNilpotent
    (F : CoverFundamental R A) (μ : ℂ) :
    Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ) :=
  μ⁻¹ • F.rawDeckPrimaryNilpotent μ
/-- The normalized primary nilpotent part is nilpotent. -/
theorem CoverFundamental.isNilpotent_rawDeckPrimaryNormalizedNilpotent
    (F : CoverFundamental R A) (μ : ℂ) :
    IsNilpotent (F.rawDeckPrimaryNormalizedNilpotent μ) :=
  (F.isNilpotent_rawDeckPrimaryNilpotent μ).smul μ⁻¹
/-- On every nonzero primary block, the restricted actual deck operator is exactly its scalar
eigenvalue times `1` plus the normalized nilpotent part.  The factor `1 + ` the normalized
nilpotent part is the unipotent one. -/
theorem CoverFundamental.rawDeckPrimaryEnd_eq_smul_one_add
    (F : CoverFundamental R A) {μ : ℂ} (hμ : μ ≠ 0) :
    F.rawDeckPrimaryEnd μ = μ • (1 + F.rawDeckPrimaryNormalizedNilpotent μ) := by
  rw [F.rawDeckPrimaryEnd_eq_add_nilpotent]
  simp only [CoverFundamental.rawDeckPrimaryNormalizedNilpotent, Algebra.smul_def]
  rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hμ, map_one, one_mul]
/-- An analytic coefficient matrix is uniformly bounded on some disc about the regular singular
point.  This is the local input needed by the horizontal Gronwall estimate below. -/
theorem AnalyticSystemInput.exists_norm_A_bound_near_zero
    (input : AnalyticSystemInput d) :
    ∃ r K : ℝ, 0 < r ∧ r ≤ input.R ∧ 0 ≤ K ∧
      ∀ q : ℂ, ‖q‖ < r → ‖input.A q‖ ≤ K := by
  have hzero : (0 : ℂ) ∈ Metric.ball 0 input.R := Metric.mem_ball_self input.radius_pos
  have hcont : ContinuousAt input.A 0 := (input.analytic 0 hzero).continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  refine ⟨min input.R δ, ‖input.A 0‖ + 1, lt_min input.radius_pos hδ,
    min_le_left _ _, by positivity, ?_⟩
  intro q hq
  have hqδ : dist q 0 < δ := by
    simpa only [dist_zero_right] using hq.trans_le (min_le_right input.R δ)
  have hnorm : ‖input.A q - input.A 0‖ < 1 := by
    simpa only [dist_eq_norm] using hclose hqδ
  apply (norm_le_norm_add_norm_sub' (input.A q) (input.A 0)).trans
  simpa only [add_comm] using add_le_add_left hnorm.le ‖input.A 0‖
/-- Gronwall control of a cover fundamental along a reverse horizontal segment.  The reversal is
the direction relevant at the regular singular point: increasing the real parameter sends
`exp (-t + is)` to zero. -/
theorem CoverFundamental.norm_reverseHorizontal_le_gronwall
    (F : CoverFundamental R A) {a b s K : ℝ}
    (hregion : ∀ t ∈ Set.Icc a b,
      (-(t : ℂ) + Complex.I * s) ∈ coverRegion R)
    (hA : ∀ t ∈ Set.Ico a b,
      ‖A (exp (-(t : ℂ) + Complex.I * s))‖ ≤ K)
    (t : ℝ) (ht : t ∈ Set.Icc a b) :
    ‖F.Y (-(t : ℂ) + Complex.I * s)‖ ≤
      gronwallBound ‖F.Y (-(a : ℂ) + Complex.I * s)‖ K 0 (t - a) := by
  let y : ℝ → Matrix (Fin d) (Fin d) ℂ := fun u =>
    F.Y (-(u : ℂ) + Complex.I * s)
  let y' : ℝ → Matrix (Fin d) (Fin d) ℂ := fun u =>
    -(A (exp (-(u : ℂ) + Complex.I * s)) * F.Y (-(u : ℂ) + Complex.I * s))
  apply norm_le_gronwallBound_of_norm_deriv_right_le
      (f := y) (f' := y') (δ := ‖y a‖) (K := K) (ε := 0) (a := a) (b := b)
  · intro u hu
    have hinner : HasDerivAt (fun z : ℂ => -z + Complex.I * s) (-1) (u : ℂ) := by
      simpa using (hasDerivAt_id (u : ℂ)).neg.add_const (Complex.I * s)
    have hcomplex := (F.isSolution _ (hregion u hu)).scomp (u : ℂ) hinner
    exact ((hcomplex.hasFDerivAt.restrictScalars ℝ).comp u
      Complex.ofRealCLM.hasFDerivAt).continuousAt.continuousWithinAt
  · intro u hu
    have houter := F.isSolution (-(u : ℂ) + Complex.I * s)
      (hregion u ⟨hu.1, hu.2.le⟩)
    have hinner : HasDerivAt (fun z : ℂ => -z + Complex.I * s) (-1) (u : ℂ) := by
      simpa using (hasDerivAt_id (u : ℂ)).neg.add_const (Complex.I * s)
    have hcomplex := houter.scomp (u : ℂ) hinner
    simpa only [y, y', Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.ofRealCLM_apply,
      Complex.ofReal_one, ContinuousLinearMap.toSpanSingleton_apply, neg_smul, one_smul] using
      ((hcomplex.hasFDerivAt.restrictScalars ℝ).comp u
        Complex.ofRealCLM.hasFDerivAt).hasDerivAt.hasDerivWithinAt
  · rfl
  · intro u hu
    dsimp only [y, y']
    simp only [norm_neg]
    simpa only [add_zero] using (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hA u hu) (norm_nonneg _))
  · exact ht
/-- A coefficient bound on a small punctured disc gives the corresponding Gronwall estimate on
every sufficiently far-left horizontal cover segment. -/
theorem CoverFundamental.norm_reverseHorizontal_le_of_A_bound
    (F : CoverFundamental R A) {r K a t s : ℝ}
    (hR : 0 < R) (hrR : r ≤ R)
    (hbound : ∀ q : ℂ, ‖q‖ < r → ‖A q‖ ≤ K)
    (ha : Real.exp (-a) < r) (hat : a ≤ t) :
    ‖F.Y (-(t : ℂ) + Complex.I * s)‖ ≤
      gronwallBound ‖F.Y (-(a : ℂ) + Complex.I * s)‖ K 0 (t - a) := by
  apply F.norm_reverseHorizontal_le_gronwall (a := a) (b := t)
      (t := t) (s := s) (K := K)
  · intro u hu
    rw [coverRegion]
    simp only [Set.mem_ofPred_eq]
    have hexp : Real.exp (-u) < R :=
      (Real.exp_le_exp.mpr (neg_le_neg hu.1)).trans_lt (ha.trans_le hrR)
    rw [← Real.exp_log hR] at hexp
    simpa using Real.exp_lt_exp.mp hexp
  · intro u hu
    apply hbound
    rw [Complex.norm_exp]
    simpa using
      (Real.exp_le_exp.mpr (neg_le_neg hu.1)).trans_lt ha
  · exact ⟨hat, le_rfl⟩
/-- At one fixed horizontal coordinate in the cover, the fundamental matrix is uniformly bounded
as the imaginary coordinate ranges over a full deck period. -/
theorem CoverFundamental.exists_norm_vertical_bound
    (F : CoverFundamental R A) {a : ℝ} (hR : 0 < R)
    (ha : Real.exp (-a) < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (-Real.pi) Real.pi,
      ‖F.Y (-(a : ℂ) + Complex.I * s)‖ ≤ C := by
  have hregion (s : ℝ) : (-(a : ℂ) + Complex.I * s) ∈ coverRegion R := by
    rw [coverRegion]
    simp only [Set.mem_ofPred_eq]
    have hexp : Real.exp (-a) < Real.exp (Real.log R) := by
      simpa only [Real.exp_log hR] using ha
    simpa using Real.exp_lt_exp.mp hexp
  have hcont : ContinuousOn (fun s : ℝ => F.Y (-(a : ℂ) + Complex.I * s))
      (Set.Icc (-Real.pi) Real.pi) := by
    intro s _hs
    have hinner : ContinuousWithinAt (fun u : ℝ => -(a : ℂ) + Complex.I * u)
        (Set.Icc (-Real.pi) Real.pi) s := by fun_prop
    have hcomp := ContinuousAt.comp_continuousWithinAt
      (f := fun u : ℝ => -(a : ℂ) + Complex.I * u) (g := F.Y)
      (F.isSolution _ (hregion s)).continuousAt hinner
    simpa only [Function.comp_def] using hcomp
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont.norm
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  exact (hC ⟨s, hs, rfl⟩).trans (le_max_left _ _)
/-- The original analytic system input supplies uniform Gronwall data for a full period of cover
rays; no growth hypothesis on the fundamental matrix is assumed. -/
theorem AnalyticSystemInput.exists_coverFundamental_gronwall_data
    (input : AnalyticSystemInput d) (F : CoverFundamental input.R input.A) :
    ∃ a K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
      ∀ t : ℝ, a ≤ t → ∀ s ∈ Set.Icc (-Real.pi) Real.pi,
        ‖F.Y (-(t : ℂ) + Complex.I * s)‖ ≤
          gronwallBound C K 0 (t - a) := by
  obtain ⟨r, K, hr, hrR, hK, hbound⟩ := input.exists_norm_A_bound_near_zero
  let a : ℝ := -Real.log (r / 2)
  have hrhalf : 0 < r / 2 := half_pos hr
  have ha : Real.exp (-a) < r := by
    change Real.exp (-(-Real.log (r / 2))) < r
    rw [neg_neg, Real.exp_log hrhalf]
    linarith
  have haR : Real.exp (-a) < input.R := ha.trans_le hrR
  obtain ⟨C, hC, hvertical⟩ :=
    F.exists_norm_vertical_bound input.radius_pos haR
  refine ⟨a, K, C, hK, hC, fun t hat s hs => ?_⟩
  apply (F.norm_reverseHorizontal_le_of_A_bound input.radius_pos hrR hbound ha hat).trans
  rw [gronwallBound_ε0, gronwallBound_ε0]
  exact mul_le_mul_of_nonneg_right (hvertical s hs) (Real.exp_pos _).le
/-- The real Gronwall exponent can be enlarged to one integer exponent, uniformly on the same
full period.  This is the quantitative pole order used after passing back to the q-disc. -/
theorem AnalyticSystemInput.exists_coverFundamental_integer_growth_data
    (input : AnalyticSystemInput d) (F : CoverFundamental input.R input.A) :
    ∃ a : ℝ, ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, a ≤ t → ∀ s ∈ Set.Icc (-Real.pi) Real.pi,
        ‖F.Y (-(t : ℂ) + Complex.I * s)‖ ≤
          C * Real.exp ((N : ℝ) * (t - a)) := by
  obtain ⟨a, K, C, _hK, hC, hgrowth⟩ := input.exists_coverFundamental_gronwall_data F
  refine ⟨a, Nat.ceil K, C, hC, fun t hat s hs => ?_⟩
  apply (hgrowth t hat s hs).trans
  rw [gronwallBound_ε0]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil K) (sub_nonneg.mpr hat)
/-- Rewriting an integer horizontal-cover exponential in the punctured-disc norm variable. -/
theorem exp_integer_log_norm_sub (q : ℂ) (hq : q ≠ 0) (N : ℕ) (a : ℝ) :
    Real.exp ((N : ℝ) * (-Real.log ‖q‖ - a)) =
      Real.exp (-(N : ℝ) * a) / ‖q‖ ^ N := by
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [show (N : ℝ) * (-Real.log ‖q‖ - a) =
      (N : ℝ) * (-Real.log ‖q‖) + (-(N : ℝ) * a) by ring,
    Real.exp_add, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log hqnorm]
  simp only [inv_pow, div_eq_mul_inv]
  ring
/-- The cover fundamental constructed from the original analytic input has one polynomial q-bound
on the principal logarithm throughout a sufficiently small punctured disc. -/
theorem AnalyticSystemInput.exists_coverFundamental_principalLog_growth
    (input : AnalyticSystemInput d) (F : CoverFundamental input.R input.A) :
    ∃ r : ℝ, 0 < r ∧ r ≤ input.R ∧
      ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < r →
          ‖F.Y (Complex.log q)‖ ≤ C / ‖q‖ ^ N := by
  obtain ⟨a, N, C, hC, hgrowth⟩ := input.exists_coverFundamental_integer_growth_data F
  let r : ℝ := min input.R (Real.exp (-a))
  let C' : ℝ := C * Real.exp (-(N : ℝ) * a)
  refine ⟨r, lt_min input.radius_pos (Real.exp_pos _), min_le_left _ _,
    N, C', mul_nonneg hC (Real.exp_pos _).le, ?_⟩
  intro q hq hqr
  have hq0 : q ≠ 0 := norm_pos_iff.mp hq
  have hqexp : ‖q‖ < Real.exp (-a) := hqr.trans_le (min_le_right _ _)
  let t : ℝ := -Real.log ‖q‖
  let s : ℝ := (Complex.log q).im
  have hat : a ≤ t := by
    have hlog : Real.log ‖q‖ < -a := (Real.log_lt_iff_lt_exp hq).mpr hqexp
    dsimp only [t]
    linarith
  have hs : s ∈ Set.Icc (-Real.pi) Real.pi := by
    exact ⟨(Complex.neg_pi_lt_log_im q).le, Complex.log_im_le_pi q⟩
  have hz : Complex.log q = -(t : ℂ) + Complex.I * s := by
    apply Complex.ext
    · simp [t, Complex.log_re]
    · simp [s]
  rw [hz]
  apply (hgrowth t hat s hs).trans_eq
  rw [exp_integer_log_norm_sub q hq0 N a]
  simp only [C', mul_div_assoc]
/-- The primary eigenvalue attached to every selected primary-basis column is nonzero. -/
theorem CoverFundamental.rawDeckPrimaryEigenvalue_ne_zero
    (F : CoverFundamental R A) (j : Fin d) : F.rawDeckPrimaryEigenvalue j ≠ 0 := by
  intro hzero
  have hmem := F.rawDeckPrimaryFinBasis_mem j
  rw [hzero, Module.End.maxGenEigenspace_zero_eq_bot_of_injective F.rawDeckEnd_injective] at hmem
  exact F.rawDeckPrimaryFinBasis.ne_zero j hmem
/-- The primary-aligned deck matrix is its actual endomorphism in the joined basis. -/
theorem CoverFundamental.rawDeckPrimaryFundamental_rawDeckMatrix_eq_toMatrix
    (F : CoverFundamental R A) : F.rawDeckPrimaryFundamental.rawDeckMatrix =
      LinearMap.toMatrix F.rawDeckPrimaryFinBasis F.rawDeckPrimaryFinBasis F.rawDeckEnd := by
  let e := Pi.basisFun ℂ (Fin d)
  let b := F.rawDeckPrimaryFinBasis
  have hP : F.rawDeckPrimaryBasisMatrix = e.toMatrix b := by
    ext i j
    rw [F.rawDeckPrimaryBasisMatrix_apply]
    simp [e, b, Module.Basis.toMatrix_apply]
  have hinv : F.rawDeckPrimaryBasisMatrix⁻¹ = b.toMatrix e := by
    rw [hP]
    exact Matrix.inv_eq_right_inv (Module.Basis.toMatrix_mul_toMatrix_flip e b)
  have hM : F.rawDeckMatrix = LinearMap.toMatrix e e F.rawDeckEnd := by
    ext i j
    simp [CoverFundamental.rawDeckEnd, e]
  rw [F.rawDeckPrimaryFundamental_rawDeckMatrix, hinv, hP, hM]
  exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b e b e F.rawDeckEnd
end TauCeti.DistinctResonanceFrobenius
