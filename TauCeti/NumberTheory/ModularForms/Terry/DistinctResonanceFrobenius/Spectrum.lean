/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Basis
public import TauCeti.NumberTheory.ModularForms.Terry.DistinctResonanceFrobenius.Core
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Order
import Mathlib.RingTheory.Artinian.Module
/-!
# Deck spectrum at a distinct integral resonance
This file constructs the exact invertible right deck operator of a cover fundamental, its primary
decomposition, and the normalized logarithms of its primary blocks. A change to the primary
column basis preserves a supplied equality between the deck eigenvalue multiset and the residue
eigenvalue multiset mapped by `α ↦ exp (2πiα)`. The equality, with algebraic multiplicities, is
proved here for the forced rank-two model. Establishing it in general is a later step.
-/
public noncomputable section
open Complex Matrix
open scoped Matrix Matrix.Norms.Operator
namespace TauCeti.DistinctResonanceFrobenius
variable {d : ℕ} {R : ℝ} {A : ℂ → Matrix (Fin d) (Fin d) ℂ}
/-- The explicit eigenvector-matrix formulation used by the input implies the native statement
that every generalized residue eigenvector is already an eigenvector. -/
theorem IsDiagonalizableResidue.maxGenEigenspace_eq_eigenspace
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : IsDiagonalizableResidue A₀) (μ : ℂ) :
    Module.End.maxGenEigenspace (A₀.mulVecLin : Module.End ℂ (Fin d → ℂ)) μ =
      Module.End.eigenspace (A₀.mulVecLin : Module.End ℂ (Fin d → ℂ)) μ := by
  obtain ⟨P, D, hP, hD, hAP⟩ := hA₀.exists_eigenvectorMatrix
  have hDdiag : D = Matrix.diagonal fun i => D i i := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.diagonal, hij, hD i j hij]
  let : Invertible P := Matrix.invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hP)
  let e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := P.toLinearEquiv' inferInstance
  have hcomp : A₀.mulVecLin.comp (e : Module.End ℂ (Fin d → ℂ)) =
      (e : Module.End ℂ (Fin d → ℂ)).comp D.mulVecLin := by
    change A₀.mulVecLin.comp P.mulVecLin = P.mulVecLin.comp D.mulVecLin
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hAP]
  have hrev : D.mulVecLin.comp (e.symm : Module.End ℂ (Fin d → ℂ)) =
      (e.symm : Module.End ℂ (Fin d → ℂ)).comp A₀.mulVecLin := by
    apply LinearMap.ext
    intro x
    apply e.injective
    calc
      e (D.mulVecLin (e.symm x)) = A₀.mulVecLin (e (e.symm x)) :=
        (LinearMap.congr_fun hcomp (e.symm x)).symm
      _ = A₀.mulVecLin x := by rw [e.apply_symm_apply]
      _ = e (e.symm (A₀.mulVecLin x)) := by rw [e.apply_symm_apply]
  apply le_antisymm
  · intro x hx
    have hy : e.symm x ∈ Module.End.maxGenEigenspace
        (D.mulVecLin : Module.End ℂ (Fin d → ℂ)) μ :=
      Module.End.mapsTo_genEigenspace_of_comp (e.symm : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
        hrev μ ⊤ hx
    have hy' : e.symm x ∈ Module.End.eigenspace
        (D.mulVecLin : Module.End ℂ (Fin d → ℂ)) μ := by
      rw [hDdiag] at hy ⊢
      simpa using hy
    rw [Module.End.mem_eigenspace_iff] at hy' ⊢
    calc
      A₀.mulVecLin x = A₀.mulVecLin (e (e.symm x)) := by rw [e.apply_symm_apply]
      _ = e (D.mulVecLin (e.symm x)) := LinearMap.congr_fun hcomp (e.symm x)
      _ = e (μ • e.symm x) := by rw [hy']
      _ = μ • x := by simp
  · exact Module.End.eigenspace_le_maxGenEigenspace
/-- Adding a scalar operator translates, but does not otherwise change, the maximal generalized
eigenspaces.  This is the native bridge from the shifted residue acting on a Levelt graded piece
back to the spectrum of the original residue. -/
theorem _root_.Module.End.maxGenEigenspace_add_smul_one
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (c μ : ℂ) :
    Module.End.maxGenEigenspace (f + c • (1 : Module.End ℂ V)) μ =
      Module.End.maxGenEigenspace f (μ - c) := by
  have hshift :
      (f + c • (1 : Module.End ℂ V)) - μ • 1 =
        f - (μ - c) • 1 := by
    ext v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self]
    module
  rw [Module.End.maxGenEigenspace_eq_maxGenEigenspace_zero, hshift]
  exact (Module.End.maxGenEigenspace_eq_maxGenEigenspace_zero f (μ - c)).symm
/-- The integer shift arising from the pole-cleared vanishing filtration does not change the
corresponding deck value. -/
theorem exp_period_mul_sub_natCast_sub_natCast
    (β : ℂ) (N n : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (β - ((N : ℂ) - (n : ℂ)))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * β) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨(n : ℤ) - (N : ℤ), ?_⟩
  push_cast
  ring
/-- The period exponential is injective after choosing the half-open Levelt strip. -/
theorem exp_period_mul_injective_of_re_mem_Ico
    {β γ : ℂ} (hβ : β.re ∈ Set.Ico (0 : ℝ) 1)
    (hγ : γ.re ∈ Set.Ico (0 : ℝ) 1)
    (h : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * β) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * γ)) : β = γ := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hperiod : β = γ + (k : ℂ) := by
    apply mul_left_cancel₀ (a := 2 * (Real.pi : ℂ) * Complex.I)
      Complex.two_pi_I_ne_zero
    calc
      2 * (Real.pi : ℂ) * Complex.I * β =
          2 * (Real.pi : ℂ) * Complex.I * γ +
            k * (2 * (Real.pi : ℂ) * Complex.I) := hk
      _ = 2 * (Real.pi : ℂ) * Complex.I * (γ + (k : ℂ)) := by
        ring
  have hre : β.re = γ.re + (k : ℝ) := by
    simpa using congrArg Complex.re hperiod
  have habs : |(k : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hβ.1, hβ.2, hγ.1, hγ.2]
  have hk0 : k = 0 := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at habs
    exact Int.abs_lt_one_iff.mp habs
  simpa [hk0] using hperiod
/-- Right multiplication by a fixed matrix, as a continuous linear map for the operator norm. -/
private def matrixMulRightCLM (P : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M => M * P
      map_add' := fun M N => by simp [add_mul]
      map_smul' := fun a M => by simp }
    ‖P‖ fun M => by
      change ‖M * P‖ ≤ ‖P‖ * ‖M‖
      simpa only [mul_comm] using norm_mul_le M P
/-- A constant invertible change of columns preserves a complete cover fundamental. -/
@[expose] noncomputable def CoverFundamental.changeBasis (F : CoverFundamental R A)
    (P : Matrix (Fin d) (Fin d) ℂ) (hP : P.det ≠ 0) : CoverFundamental R A where
  Y := fun z => F.Y z * P
  isSolution := by
    intro z hz
    have h := (matrixMulRightCLM P).hasFDerivAt.comp_hasDerivAt z (F.isSolution z hz)
    change HasDerivAt (fun w => F.Y w * P) ((A (exp z) * F.Y z) * P) z at h
    rw [Matrix.mul_assoc] at h
    exact h
  det_ne_zero := by
    intro z hz
    rw [Matrix.det_mul]
    exact mul_ne_zero (F.det_ne_zero z hz) hP
  represents := by
    intro y hy
    obtain ⟨c, hc, hc_unique⟩ := F.represents y hy
    let d' : Fin d → ℂ := P⁻¹ *ᵥ c
    have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
    have hPd : P *ᵥ d' = c := by
      change P *ᵥ (P⁻¹ *ᵥ c) = c
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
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
/-- The required logarithmic rank-two consumer as an actual complete cover fundamental, not only
as a pair of displayed columns.  Coordinates are recovered at the canonical cover base point and
ODE uniqueness propagates them through the whole cover region. -/
@[expose] noncomputable def forcedCoverFundamental (R : ℝ) :
    CoverFundamental R forcedSystemMatrix where
  Y := forcedFundamental
  isSolution := fun z _ => forcedFundamental_isSolution z
  det_ne_zero := fun z _ => det_forcedFundamental_ne_zero z
  represents := by
    intro y hy
    let a := coverBase R
    let c := (forcedFundamental a)⁻¹ *ᵥ y a
    have hdet : (forcedFundamental a).det ≠ 0 := det_forcedFundamental_ne_zero a
    have hunit : IsUnit (forcedFundamental a).det := isUnit_iff_ne_zero.mpr hdet
    have hbase : y a = forcedFundamental a *ᵥ c := by
      calc
        y a = (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y a := (Matrix.one_mulVec _).symm
        _ = (forcedFundamental a * (forcedFundamental a)⁻¹) *ᵥ y a := by
          rw [Matrix.mul_nonsing_inv _ hunit]
        _ = forcedFundamental a *ᵥ ((forcedFundamental a)⁻¹ *ᵥ y a) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    have hA : ∀ i j : Fin 2,
        ContinuousOn (fun z : ℂ => forcedSystemMatrix (exp z) i j) (coverRegion R) := by
      intro i j
      rw [show (fun z : ℂ => forcedSystemMatrix (exp z) i j) =
          (fun z : ℂ => !![(0 : ℂ), 0; exp z, 1] i j) by
        funext z
        rw [forcedSystemMatrix_eq]]
      fin_cases i <;> fin_cases j
      · exact continuousOn_const
      · exact continuousOn_const
      · exact Complex.continuous_exp.continuousOn
      · exact continuousOn_const
    have hcomb : ∀ z ∈ coverRegion R,
        HasDerivAt (fun w => forcedFundamental w *ᵥ c)
          (forcedSystemMatrix (exp z) *ᵥ (forcedFundamental z *ᵥ c)) z := by
      intro z _
      convert HasDerivAt.mulVec_const (d := 2) (forcedFundamental_isSolution z) c using 1
      rw [Matrix.mulVec_mulVec]
    have heq : Set.EqOn y (fun z => forcedFundamental z *ᵥ c) (coverRegion R) :=
      (isOpen_coverRegion R).eqOn_of_hasDerivAt_mulVec
        (convex_coverRegion R).isPreconnected hA hy
        hcomb
        (coverBase_mem R) hbase
    refine ⟨c, fun z hz => heq hz, ?_⟩
    intro c' hc'
    have hmul : forcedFundamental a *ᵥ c = forcedFundamental a *ᵥ c' :=
      (heq (coverBase_mem R)).symm.trans (hc' a (coverBase_mem R))
    exact (Matrix.mulVec_injective_of_det_ne_zero hdet hmul).symm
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
/-- The selected deck matrix is a unit in the full matrix algebra.  This is the algebraic input
needed for constructing its normalized logarithm; it follows from the actual deck law rather than
being added as a hypothesis on the differential system. -/
theorem CoverFundamental.isUnit_rawDeckMatrix (F : CoverFundamental R A) :
    IsUnit F.rawDeckMatrix :=
  (Matrix.isUnit_iff_isUnit_det F.rawDeckMatrix).2
    (isUnit_iff_ne_zero.2 F.det_rawDeckMatrix_ne_zero)
/-- Every eigenvalue of the actual deck matrix is nonzero.  This is the first primary-decomposition
input for the normalized logarithm: it is derived from the constructed fundamental matrix and its
deck law, rather than imposed as an additional spectral hypothesis. -/
theorem CoverFundamental.rawDeckMatrix_eigenvalue_ne_zero (F : CoverFundamental R A)
    {μ : ℂ} (hμ : IsMatrixEigenvalue F.rawDeckMatrix μ) :
    μ ≠ 0 := by
  intro hμ0
  obtain ⟨v, hv, hMv⟩ := hμ
  subst μ
  have hMv0 : F.rawDeckMatrix *ᵥ v = F.rawDeckMatrix *ᵥ 0 := by
    simpa using hMv
  exact hv (Matrix.mulVec_injective_of_det_ne_zero F.det_rawDeckMatrix_ne_zero hMv0)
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
/-- Zero has no primary generalized block for the actual deck operator. -/
theorem CoverFundamental.rawDeckEnd_maxGenEigenspace_zero (F : CoverFundamental R A) :
    F.rawDeckEnd.maxGenEigenspace 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [F.rawDeckEnd.mem_maxGenEigenspace] at hv
  obtain ⟨k, hk⟩ := hv
  have hpow : Function.Injective (F.rawDeckEnd ^ k) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact F.rawDeckEnd_injective.iterate k
  apply hpow
  simpa using hk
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
/-- The primary generalized eigenspaces of the actual deck operator span the whole column space. -/
theorem CoverFundamental.iSup_rawDeckPrimarySpace_eq_top (F : CoverFundamental R A) :
    (⨆ μ : ℂ, F.rawDeckEnd.maxGenEigenspace μ) = ⊤ :=
  Module.End.iSup_maxGenEigenspace_eq_top F.rawDeckEnd
/-- The spanning primary generalized eigenspaces of the actual deck operator are independent. -/
theorem CoverFundamental.iSupIndep_rawDeckPrimarySpace (F : CoverFundamental R A) :
    iSupIndep F.rawDeckEnd.maxGenEigenspace :=
  F.rawDeckEnd.independent_maxGenEigenspace
/-- The actual column space is the internal direct sum of the deck primary generalized
eigenspaces.  This equivalence is the assembly map for the blockwise normalized logarithm. -/
noncomputable def CoverFundamental.rawDeckPrimaryDecomposition (F : CoverFundamental R A) :
    (Π₀ μ : ℂ, F.rawDeckEnd.maxGenEigenspace μ) ≃ₗ[ℂ] (Fin d → ℂ) :=
  F.iSupIndep_rawDeckPrimarySpace.linearEquiv F.iSup_rawDeckPrimarySpace_eq_top
/-- A vector already lying in one primary space has exactly one nonzero coordinate under the
actual primary decomposition. -/
theorem CoverFundamental.rawDeckPrimaryDecomposition_symm_apply_of_mem
    (F : CoverFundamental R A) {μ : ℂ} {v : Fin d → ℂ}
    (hv : v ∈ F.rawDeckEnd.maxGenEigenspace μ) :
    F.rawDeckPrimaryDecomposition.symm v = DFinsupp.single μ ⟨v, hv⟩ := by
  simpa [CoverFundamental.rawDeckPrimaryDecomposition] using
    F.iSupIndep_rawDeckPrimarySpace.linearEquiv_symm_apply
      F.iSup_rawDeckPrimarySpace_eq_top hv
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
  (DFinsupp.basis fun μ => Module.Free.chooseBasis ℂ
      (F.rawDeckEnd.maxGenEigenspace μ)).map F.rawDeckPrimaryDecomposition
/-- Each vector in the joined primary basis lies in the generalized eigenspace named by its first
index. -/
theorem CoverFundamental.rawDeckPrimaryBasis_mem (F : CoverFundamental R A)
    (j : F.RawDeckPrimaryBasisIndex) :
    F.rawDeckPrimaryBasis j ∈ F.rawDeckEnd.maxGenEigenspace j.1 := by
  let v := Module.Free.chooseBasis ℂ (F.rawDeckEnd.maxGenEigenspace j.1) j.2
  have hv : (v : Fin d → ℂ) ∈ F.rawDeckEnd.maxGenEigenspace j.1 := v.property
  have hsingle := F.iSupIndep_rawDeckPrimarySpace.linearEquiv_symm_apply
    F.iSup_rawDeckPrimarySpace_eq_top hv
  apply_fun F.rawDeckPrimaryDecomposition at hsingle
  simp [CoverFundamental.rawDeckPrimaryBasis, CoverFundamental.rawDeckPrimaryDecomposition,
    DFinsupp.basis]
/-- The primary-basis index has exactly `d` elements, so it can be used as the column index of a
new fundamental matrix without changing the rank. -/
noncomputable def CoverFundamental.rawDeckPrimaryIndexEquivFin (F : CoverFundamental R A) :
    F.RawDeckPrimaryBasisIndex ≃ Fin d := by
  letI : Finite F.RawDeckPrimaryBasisIndex :=
    Module.Finite.finite_basis F.rawDeckPrimaryBasis
  letI : Fintype F.RawDeckPrimaryBasisIndex := Fintype.ofFinite _
  apply Fintype.equivFinOfCardEq
  rw [← Module.finrank_eq_card_basis F.rawDeckPrimaryBasis, Module.finrank_fin_fun]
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
/-- The negative generator acts by the genuine nonsingular inverse of the selected deck matrix. -/
theorem CoverFundamental.rawDeckMatrix_inv_law (F : CoverFundamental R A)
    (z : ℂ) (hz : z ∈ coverRegion R) :
    F.Y (z - 2 * (Real.pi : ℂ) * I) = F.Y z * F.rawDeckMatrix⁻¹ := by
  let p : ℂ := 2 * (Real.pi : ℂ) * I
  have hzneg : z - p ∈ coverRegion R := by
    simpa [p, coverRegion] using hz
  have hlaw := F.rawDeckMatrix_law (z - p) hzneg
  have hunit : IsUnit F.rawDeckMatrix.det :=
    isUnit_iff_ne_zero.mpr F.det_rawDeckMatrix_ne_zero
  have hlaw' : F.Y (z - p) * F.rawDeckMatrix = F.Y z := by
    simpa [p] using hlaw.symm
  calc
    F.Y (z - p) = F.Y (z - p) * (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.mul_one]
    _ = F.Y (z - p) * (F.rawDeckMatrix * F.rawDeckMatrix⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hunit]
    _ = (F.Y (z - p) * F.rawDeckMatrix) * F.rawDeckMatrix⁻¹ := by
      rw [Matrix.mul_assoc]
    _ = F.Y z * F.rawDeckMatrix⁻¹ := by rw [hlaw']
/-- Iterating the negative generator gives every nonpositive deck translate. -/
theorem CoverFundamental.rawDeckMatrix_inv_pow_law (F : CoverFundamental R A)
    (n : ℕ) (z : ℂ) (hz : z ∈ coverRegion R) :
    F.Y (z - n * (2 * (Real.pi : ℂ) * I)) =
      F.Y z * (F.rawDeckMatrix⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      let p : ℂ := 2 * (Real.pi : ℂ) * I
      have hzn : z - n * p ∈ coverRegion R := by
        simpa [p, coverRegion] using hz
      change F.Y (z - ((n + 1 : ℕ) : ℂ) * p) =
        F.Y z * (F.rawDeckMatrix⁻¹) ^ (n + 1)
      calc
        F.Y (z - ((n + 1 : ℕ) : ℂ) * p) = F.Y ((z - n * p) - p) := by
          congr 1
          push_cast
          ring
        _ = F.Y (z - n * p) * F.rawDeckMatrix⁻¹ :=
          F.rawDeckMatrix_inv_law (z - n * p) hzn
        _ = (F.Y z * (F.rawDeckMatrix⁻¹) ^ n) * F.rawDeckMatrix⁻¹ := by rw [ih]
        _ = F.Y z * (F.rawDeckMatrix⁻¹) ^ (n + 1) := by
          rw [pow_succ, Matrix.mul_assoc]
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
    rw [F.rawDeckPrimaryFundamental_Y, F.rawDeckPrimaryFundamental_Y, D.law z hz]
    let P := F.rawDeckPrimaryBasisMatrix
    have hunit : IsUnit P.det :=
      isUnit_iff_ne_zero.mpr F.det_rawDeckPrimaryBasisMatrix_ne_zero
    rw [Matrix.mul_assoc (F.Y z) D.M P]
    calc
      F.Y z * (D.M * P) = F.Y z * (1 * (D.M * P)) := by rw [Matrix.one_mul]
      _ = F.Y z * ((P * P⁻¹) * (D.M * P)) := by
        rw [Matrix.mul_nonsing_inv _ hunit]
      _ = (F.Y z * P) * (P⁻¹ * D.M * P) := by
        simp only [Matrix.mul_assoc]
/-- A supplied residue-to-deck multiset equality is preserved by conjugation into the primary
column basis. -/
theorem DeckMonodromy.changeToPrimaryBasis_spectrum {F : CoverFundamental R A}
    (D : DeckMonodromy F) (hD : MonodromySpectrumMatchesResidue (A 0) D.M) :
    MonodromySpectrumMatchesResidue (A 0) D.changeToPrimaryBasis.M := by
  have hchar :
      Matrix.charpoly
          (F.rawDeckPrimaryBasisMatrix⁻¹ * D.M * F.rawDeckPrimaryBasisMatrix) =
        Matrix.charpoly D.M := by
    rw [Matrix.charpoly_mul_comm
      (F.rawDeckPrimaryBasisMatrix⁻¹ * D.M) F.rawDeckPrimaryBasisMatrix]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr F.det_rawDeckPrimaryBasisMatrix_ne_zero), Matrix.one_mul]
  unfold MonodromySpectrumMatchesResidue
  change (Matrix.charpoly
    (F.rawDeckPrimaryBasisMatrix⁻¹ * D.M * F.rawDeckPrimaryBasisMatrix)).roots = _
  rw [hchar]
  exact hD
/-- The analytic input gives a cover fundamental matrix and its exact invertible right deck
operator. The conclusion is the deck law. Comparing its spectrum with the residue is a
separate step. -/
theorem ResonantSystemInput.exists_coverFundamental_with_rawDeck
    (input : ResonantSystemInput d) :
    ∃ F : CoverFundamental input.R input.A,
      ∃ M : Matrix (Fin d) (Fin d) ℂ,
        M.det ≠ 0 ∧
          ∀ z ∈ coverRegion input.R,
            F.Y (z + 2 * (Real.pi : ℂ) * I) = F.Y z * M := by
  let F : CoverFundamental input.R input.A := input.exists_coverFundamental.some
  exact ⟨F, F.rawDeckMatrix, F.det_rawDeckMatrix_ne_zero, F.rawDeckMatrix_law⟩
/-! ## Spectrum of the forced logarithmic consumer -/
/-- The canonical unipotent deck matrix of the forced rank-two system has exactly the exponential
of the residue spectrum, including the collision of the two integral exponents at eigenvalue one
with algebraic multiplicity two. -/
theorem forcedMonodromySpectrumMatchesResidue :
    MonodromySpectrumMatchesResidue forcedResidue
      (unipotentDeck (2 * (Real.pi : ℂ) * I)) := by
  have hperiod : exp (2 * (Real.pi : ℂ) * I) = 1 := by
    simp
  have hdeck :
      Matrix.charpoly (unipotentDeck (2 * (Real.pi : ℂ) * I)) =
        (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    simp [unipotentDeck, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  have hresidue :
      Matrix.charpoly forcedResidue =
        Polynomial.X * (Polynomial.X - Polynomial.C 1) := by
    rw [Matrix.charpoly_fin_two]
    simp [forcedResidue, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  unfold MonodromySpectrumMatchesResidue
  rw [hdeck, hresidue]
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1)),
    Polynomial.roots_X, Polynomial.roots_X_sub_C]
  simp [hperiod]
  rfl
/-- The deck selected from the complete forced cover basis is the displayed nontrivial unipotent
matrix, so this identification does not depend on an arbitrary coordinate choice. -/
theorem forcedCoverFundamental_rawDeckMatrix (R : ℝ) :
    (forcedCoverFundamental R).rawDeckMatrix =
      unipotentDeck (2 * (Real.pi : ℂ) * I) := by
  symm
  apply CoverFundamental.rawDeckMatrix_eq_of_law
  intro z _
  exact forcedFundamental_deck z
/-- The exact right deck matrix and law for the forced cover fundamental. The separate theorem
`forcedMonodromySpectrumMatchesResidue` proves the multiset equality for this matrix. -/
@[expose]
noncomputable def forcedDeckMonodromy (R : ℝ) :
    DeckMonodromy (forcedCoverFundamental R) where
  M := unipotentDeck (2 * (Real.pi : ℂ) * I)
  law := fun z _ => forcedFundamental_deck z
/-! ## A higher-rank two-group consumer -/
/-- A four-dimensional system with two integer-resonance groups.  The `σ` group has the genuine
logarithmic coupling; the independent `ρ` group is log-free. -/
def twoGroupSystemMatrix (σ ρ q : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![σ, 0, 0, 0;
     q, σ + 1, 0, 0;
     0, 0, ρ, 0;
     0, 0, 0, ρ + 1]
/-- Explicit higher-rank fundamental matrix for the two-group system. -/
def twoGroupFundamental (σ ρ z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![exp (σ * z), 0, 0, 0;
     exp ((σ + 1) * z) * z, exp ((σ + 1) * z), 0, 0;
     0, 0, exp (ρ * z), 0;
     0, 0, 0, exp ((ρ + 1) * z)]
/-- An explicit right inverse for the higher-rank fundamental matrix. -/
def twoGroupFundamentalInv (σ ρ z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(exp (σ * z))⁻¹, 0, 0, 0;
     -z * (exp (σ * z))⁻¹, (exp ((σ + 1) * z))⁻¹, 0, 0;
     0, 0, (exp (ρ * z))⁻¹, 0;
     0, 0, 0, (exp ((ρ + 1) * z))⁻¹]
/-- The displayed inverse is a genuine right inverse. -/
theorem twoGroupFundamental_mul_inv (σ ρ z : ℂ) :
    twoGroupFundamental σ ρ z * twoGroupFundamentalInv σ ρ z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoGroupFundamental, twoGroupFundamentalInv, Matrix.mul_apply, Fin.sum_univ_four,
      Complex.exp_ne_zero]
  ring_nf
/-- Hence the higher-rank consumer is nonsingular at every cover point. -/
theorem det_twoGroupFundamental_ne_zero (σ ρ z : ℂ) :
    (twoGroupFundamental σ ρ z).det ≠ 0 := by
  intro h
  have hdet := congrArg Matrix.det (twoGroupFundamental_mul_inv σ ρ z)
  simp [Matrix.det_mul, h] at hdet
/-- The higher-rank consumer satisfies its actual logarithm-cover differential equation. -/
theorem twoGroupFundamental_isSolution (σ ρ z : ℂ) :
    HasDerivAt (twoGroupFundamental σ ρ)
      (twoGroupSystemMatrix σ ρ (exp z) * twoGroupFundamental σ ρ z) z := by
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  fin_cases i <;> fin_cases j
  all_goals try
    simpa [twoGroupFundamental, twoGroupSystemMatrix, Matrix.mul_apply, Fin.sum_univ_four] using
      hasDerivAt_const z (0 : ℂ)
  · convert hasDerivAt_exp_const_mul σ z using 1 <;>
      simp [twoGroupFundamental, twoGroupSystemMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  · convert (hasDerivAt_exp_const_mul (σ + 1) z).mul (hasDerivAt_id z) using 1
    · funext w
      simp [twoGroupFundamental]
    · simp [twoGroupFundamental, twoGroupSystemMatrix, Matrix.mul_apply, Fin.sum_univ_four,
        ← Complex.exp_add]
      ring_nf
  · convert hasDerivAt_exp_const_mul (σ + 1) z using 1 <;>
      simp [twoGroupFundamental, twoGroupSystemMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  · convert hasDerivAt_exp_const_mul ρ z using 1 <;>
      simp [twoGroupFundamental, twoGroupSystemMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  · convert hasDerivAt_exp_const_mul (ρ + 1) z using 1 <;>
      simp [twoGroupFundamental, twoGroupSystemMatrix, Matrix.mul_apply, Fin.sum_univ_four]
/-- The exact two-group right deck matrix for a period `τ` of the exponential. -/
def twoGroupDeck (σ ρ τ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![exp (σ * τ), 0, 0, 0;
     exp (σ * τ) * τ, exp (σ * τ), 0, 0;
     0, 0, exp (ρ * τ), 0;
     0, 0, 0, exp (ρ * τ)]
/-- Exact deck law for the higher-rank two-group consumer. -/
theorem twoGroupFundamental_add_of_exp_eq {σ ρ z τ : ℂ}
    (hτ : exp τ = 1) :
    twoGroupFundamental σ ρ (z + τ) =
      twoGroupFundamental σ ρ z * twoGroupDeck σ ρ τ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoGroupFundamental, twoGroupDeck, Matrix.mul_apply, Fin.sum_univ_four,
      Complex.exp_add, mul_add, add_mul, hτ]
  ring
/-- Canonical deck law for the higher-rank two-group consumer. -/
theorem twoGroupFundamental_deck (σ ρ z : ℂ) :
    twoGroupFundamental σ ρ (z + 2 * (Real.pi : ℂ) * I) =
      twoGroupFundamental σ ρ z * twoGroupDeck σ ρ (2 * (Real.pi : ℂ) * I) := by
  apply twoGroupFundamental_add_of_exp_eq
  simp
/-- On a nilpotent matrix the analytic exponential is exactly the existing finite algebraic
nilpotent exponential: every term at or above a nilpotency exponent vanishes. -/
theorem normedSpace_exp_eq_isNilpotent_exp
    {N : Matrix (Fin d) (Fin d) ℂ} (hN : IsNilpotent N) :
    NormedSpace.exp N = IsNilpotent.exp N := by
  obtain ⟨k, hk⟩ := hN
  rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum hk]
  exact tsum_eq_sum fun n hn => by
    rw [Finset.mem_range, not_lt] at hn
    rw [pow_eq_zero_of_le hn hk, smul_zero]
/-- The finite logarithm polynomial of `1 + N` for a nilpotent element `N`. -/
@[expose] noncomputable def nilpotentLog {S : Type*} [Ring S] [Module ℚ S] (N : S) : S :=
  ∑ i ∈ Finset.range (nilpotencyClass N),
    (((-1 : ℚ) ^ (i + 1)) / i) • N ^ i
/-- The finite logarithm polynomial has zero constant term, hence remains nilpotent whenever its
argument is nilpotent. -/
theorem isNilpotent_nilpotentLog {S : Type*} [Ring S] [Module ℚ S]
    {N : S} (hN : IsNilpotent N) :
    IsNilpotent (nilpotentLog N) := by
  unfold nilpotentLog
  apply Commute.isNilpotent_sum
  · intro i _
    by_cases hi : i = 0
    · subst i
      simp
    · exact (hN.pow_of_pos hi).smul _
  · intro i j _ _
    exact (((Commute.refl N).pow_pow i j).smul_left _).smul_right _
/-- The unipotent nilpotent part on the actual generalized `μ`-primary deck block. -/
noncomputable def CoverFundamental.rawDeckPrimaryUnipotentPart
    (F : CoverFundamental R A) (μ : ℂ) :
    Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ) :=
  μ⁻¹ • F.rawDeckPrimaryNilpotent μ
/-- The actual primary unipotent part is nilpotent. -/
theorem CoverFundamental.isNilpotent_rawDeckPrimaryUnipotentPart
    (F : CoverFundamental R A) (μ : ℂ) :
    IsNilpotent (F.rawDeckPrimaryUnipotentPart μ) :=
  (F.isNilpotent_rawDeckPrimaryNilpotent μ).smul μ⁻¹
/-- On every nonzero primary block, the restricted actual deck operator is exactly its scalar
eigenvalue times `1` plus the normalized nilpotent part. -/
theorem CoverFundamental.rawDeckPrimaryEnd_eq_smul_one_add
    (F : CoverFundamental R A) {μ : ℂ} (hμ : μ ≠ 0) :
    F.rawDeckPrimaryEnd μ = μ • (1 + F.rawDeckPrimaryUnipotentPart μ) := by
  rw [F.rawDeckPrimaryEnd_eq_add_nilpotent]
  simp only [CoverFundamental.rawDeckPrimaryUnipotentPart, Algebra.smul_def]
  rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hμ, map_one, one_mul]
/-- The finite logarithm of the actual primary unipotent part. -/
@[expose] noncomputable def CoverFundamental.rawDeckPrimaryNilpotentLog
    (F : CoverFundamental R A) (μ : ℂ) :
    Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ) :=
  nilpotentLog (F.rawDeckPrimaryUnipotentPart μ)
/-- The logarithm correction on every actual primary block is itself nilpotent. -/
theorem CoverFundamental.isNilpotent_rawDeckPrimaryNilpotentLog
    (F : CoverFundamental R A) (μ : ℂ) :
    IsNilpotent (F.rawDeckPrimaryNilpotentLog μ) :=
  isNilpotent_nilpotentLog (F.isNilpotent_rawDeckPrimaryUnipotentPart μ)
/-- An analytic coefficient matrix is uniformly bounded on some disc about the regular singular
point.  This is the local input needed by the horizontal Gronwall estimate below. -/
theorem ResonantSystemInput.exists_norm_A_bound_near_zero
    (input : ResonantSystemInput d) :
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
theorem ResonantSystemInput.exists_coverFundamental_gronwall_data
    (input : ResonantSystemInput d) (F : CoverFundamental input.R input.A) :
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
theorem ResonantSystemInput.exists_coverFundamental_integer_growth_data
    (input : ResonantSystemInput d) (F : CoverFundamental input.R input.A) :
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
theorem ResonantSystemInput.exists_coverFundamental_principalLog_growth
    (input : ResonantSystemInput d) (F : CoverFundamental input.R input.A) :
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
/-- Matrix exponentials along a nonnegative real ray satisfy the same native Gronwall estimate as
any constant-coefficient matrix ODE. -/
theorem norm_matrixExp_real_smul_le_gronwall
    (B : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • B)‖ ≤
      gronwallBound ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ‖B‖ 0 t := by
  let f : ℝ → Matrix (Fin d) (Fin d) ℂ := fun u =>
    NormedSpace.exp ((u : ℂ) • B)
  let f' : ℝ → Matrix (Fin d) (Fin d) ℂ := fun u => f u * B
  have hbound := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := f) (f' := f') (δ := ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖)
      (K := ‖B‖) (ε := 0) (a := 0) (b := t) (by
        intro u _hu
        have hcomplex := hasDerivAt_exp_smul_const B (u : ℂ)
        exact ((hcomplex.hasFDerivAt.restrictScalars ℝ).comp u
          Complex.ofRealCLM.hasFDerivAt).continuousAt.continuousWithinAt) (by
        intro u _hu
        have hcomplex := hasDerivAt_exp_smul_const B (u : ℂ)
        have hreal := ((hcomplex.hasFDerivAt.restrictScalars ℝ).comp u
          Complex.ofRealCLM.hasFDerivAt).hasDerivAt.hasDerivWithinAt (s := Set.Ici u)
        convert hreal using 1
        all_goals simp only [f, f', Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', Complex.ofRealCLM_apply,
          Complex.ofReal_one, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        all_goals rfl) (by
        simp [f]) (by
        intro u _hu
        dsimp only [f']
        simpa only [add_zero, mul_comm] using norm_mul_le (f u) B)
      t ⟨ht, le_rfl⟩
  simpa only [f, sub_zero] using hbound
/-- The purely imaginary matrix-exponential factor is uniformly bounded over one principal-log
period. -/
theorem exists_norm_matrixExp_imag_bound (B : Matrix (Fin d) (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (-Real.pi) Real.pi,
      ‖NormedSpace.exp ((-(Complex.I * s)) • B)‖ ≤ C := by
  have hcont : ContinuousOn
      (fun s : ℝ => NormedSpace.exp ((-(Complex.I * s)) • B))
      (Set.Icc (-Real.pi) Real.pi) := by
    intro s _hs
    have hinner : ContinuousWithinAt (fun u : ℝ => -(Complex.I * u))
        (Set.Icc (-Real.pi) Real.pi) s := by fun_prop
    have houter : ContinuousAt (fun z : ℂ => NormedSpace.exp (z • B))
        (-(Complex.I * s)) :=
      (hasFDerivAt_exp_smul_const ℂ B (-(Complex.I * s))).continuousAt
    have hcomp := ContinuousAt.comp_continuousWithinAt
      (f := fun u : ℝ => -(Complex.I * u))
      (g := fun z : ℂ => NormedSpace.exp (z • B)) houter hinner
    simpa only [Function.comp_def] using hcomp
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont.norm
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  exact (hC ⟨s, hs, rfl⟩).trans (le_max_left _ _)
/-- The normalized exponential factor evaluated on the principal logarithm has finite-order
growth.  The real ray is controlled by Gronwall and the bounded imaginary factor by compactness. -/
theorem exists_norm_matrixExp_neg_log_growth (B : Matrix (Fin d) (Fin d) ℂ) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      ‖NormedSpace.exp ((-Complex.log q) • B)‖ ≤ C / ‖q‖ ^ N := by
  obtain ⟨C₁, hC₁, himag⟩ := exists_norm_matrixExp_imag_bound B
  let N : ℕ := Nat.ceil ‖B‖
  let C : ℝ := ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * C₁
  refine ⟨N, C, mul_nonneg (norm_nonneg _) hC₁, fun q hq hq1 => ?_⟩
  let t : ℝ := -Real.log ‖q‖
  let s : ℝ := (Complex.log q).im
  have ht : 0 ≤ t := by
    dsimp only [t]
    linarith [Real.log_nonpos hq.le hq1.le]
  have hs : s ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨(Complex.neg_pi_lt_log_im q).le, Complex.log_im_le_pi q⟩
  have hz : -Complex.log q = (t : ℂ) + (-(Complex.I * s)) := by
    apply Complex.ext
    · simp [t, Complex.log_re]
    · simp [s]
  have hcomm : Commute ((t : ℂ) • B) ((-(Complex.I * s)) • B) :=
    ((Commute.refl B).smul_left (t : ℂ)).smul_right (-(Complex.I * s))
  have hreal := norm_matrixExp_real_smul_le_gronwall B ht
  have hN : ‖B‖ ≤ (N : ℝ) := by
    exact Nat.le_ceil ‖B‖
  rw [hz, add_smul, Matrix.exp_add_of_commute _ _ hcomm]
  calc
    ‖NormedSpace.exp ((t : ℂ) • B) *
        NormedSpace.exp ((-(Complex.I * s)) • B)‖ ≤
        ‖NormedSpace.exp ((t : ℂ) • B)‖ *
          ‖NormedSpace.exp ((-(Complex.I * s)) • B)‖ := norm_mul_le _ _
    _ ≤ gronwallBound ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ‖B‖ 0 t * C₁ :=
      mul_le_mul hreal (himag s hs) (norm_nonneg _) (by
        exact (gronwallBound_ε0 _ _ _).symm ▸
          mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    _ = ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * Real.exp (‖B‖ * t) * C₁ := by
      rw [gronwallBound_ε0]
    _ ≤ ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * Real.exp ((N : ℝ) * t) * C₁ := by
      gcongr
    _ = C / ‖q‖ ^ N := by
      dsimp only [C, t]
      rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log hq]
      simp only [inv_pow, div_eq_mul_inv]
      ring
/-- The exponential of a square-zero matrix truncates after its linear term. -/
theorem matrixExp_eq_one_add_of_sq_eq_zero
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X * X = 0) :
    NormedSpace.exp X = 1 + X := by
  rw [NormedSpace.exp_eq_tsum ℚ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_two, hX, zero_mul, smul_zero]
/-- The principal scalar exponent attached to a nonzero deck eigenvalue.  Its real part is the
principal argument divided by `2π`; the subsequent period correction places that real part in the
half-open Levelt strip without changing its exponential. -/
noncomputable def principalDeckExponent (μ : ℂ) : ℂ :=
  Complex.log μ / (2 * (Real.pi : ℂ) * Complex.I)
/-- Shift a negative principal exponent by one period.  This is the scalar normalization used on
each generalized eigenspace in the construction of the deck logarithm. -/
noncomputable def normalizedDeckExponent (μ : ℂ) : ℂ :=
  if 0 ≤ (principalDeckExponent μ).re then principalDeckExponent μ
  else principalDeckExponent μ + 1
/-- The real part of the principal deck exponent is the principal argument divided by `2π`. -/
theorem principalDeckExponent_re (μ : ℂ) :
    (principalDeckExponent μ).re = (Complex.log μ).im / (2 * Real.pi) := by
  simp [principalDeckExponent, Complex.div_re, Complex.normSq_apply]
  field_simp [Real.pi_ne_zero]
/-- The period correction places every scalar deck exponent in the Levelt strip. -/
theorem normalizedDeckExponent_re_mem_Ico (μ : ℂ) :
    0 ≤ (normalizedDeckExponent μ).re ∧
      (normalizedDeckExponent μ).re < 1 := by
  have hden : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have himLow : -Real.pi < (Complex.log μ).im := Complex.neg_pi_lt_log_im μ
  have himHigh : (Complex.log μ).im ≤ Real.pi := Complex.log_im_le_pi μ
  rw [normalizedDeckExponent]
  split_ifs with hnonneg
  · rw [principalDeckExponent_re] at hnonneg ⊢
    refine ⟨hnonneg, lt_of_le_of_lt ((div_le_iff₀ hden).2 ?_)
      (by norm_num : (1 / 2 : ℝ) < 1)⟩
    nlinarith
  · have _hneg : (principalDeckExponent μ).re < 0 := lt_of_not_ge hnonneg
    simp only [add_re, one_re]
    refine ⟨?_, by linarith⟩
    rw [principalDeckExponent_re]
    have hratio : -(1 : ℝ) / 2 < (Complex.log μ).im / (2 * Real.pi) := by
      apply (lt_div_iff₀ hden).2
      nlinarith
    linarith
/-- The principal scalar exponent has exactly the prescribed deck eigenvalue. -/
theorem exp_period_mul_principalDeckExponent {μ : ℂ} (hμ : μ ≠ 0) :
    Complex.exp
        ((2 * (Real.pi : ℂ) * Complex.I) * principalDeckExponent μ) = μ := by
  rw [principalDeckExponent]
  rw [mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log hμ]
/-- Adding the single normalization period does not alter the represented deck eigenvalue. -/
theorem exp_period_mul_normalizedDeckExponent {μ : ℂ} (hμ : μ ≠ 0) :
    Complex.exp
        ((2 * (Real.pi : ℂ) * Complex.I) * normalizedDeckExponent μ) = μ := by
  rw [normalizedDeckExponent]
  split_ifs with h
  · exact exp_period_mul_principalDeckExponent hμ
  · rw [mul_add, Complex.exp_add, exp_period_mul_principalDeckExponent hμ]
    simp
/-- The normalized logarithm on one actual primary deck block.  Its scalar part is the unique
representative in the Levelt strip, while its nilpotent part is the finite logarithm of the
unipotent primary factor, divided by the deck period. -/
noncomputable def CoverFundamental.rawDeckPrimaryNormalizedLog
    (F : CoverFundamental R A) (μ : ℂ) :
    Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ) :=
  algebraMap ℂ (Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ))
      (normalizedDeckExponent μ) +
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • F.rawDeckPrimaryNilpotentLog μ
/-- Removing the normalized scalar exponent leaves exactly the period-normalized canonical
nilpotent logarithm. -/
theorem CoverFundamental.rawDeckPrimaryNormalizedLog_sub_scalar_eq
    (F : CoverFundamental R A) (μ : ℂ) :
    F.rawDeckPrimaryNormalizedLog μ -
        algebraMap ℂ (Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ))
          (normalizedDeckExponent μ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • F.rawDeckPrimaryNilpotentLog μ := by
  unfold CoverFundamental.rawDeckPrimaryNormalizedLog
  abel
/-- After removing its normalized scalar exponent, every actual primary logarithm block has a
nilpotent remainder. -/
theorem CoverFundamental.isNilpotent_rawDeckPrimaryNormalizedLog_sub_scalar
    (F : CoverFundamental R A) (μ : ℂ) :
    IsNilpotent
      (F.rawDeckPrimaryNormalizedLog μ -
        algebraMap ℂ (Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ))
          (normalizedDeckExponent μ)) := by
  rw [F.rawDeckPrimaryNormalizedLog_sub_scalar_eq μ]
  exact (F.isNilpotent_rawDeckPrimaryNilpotentLog μ).smul _
/-- On an actual primary block the normalized nilpotent remainder vanishes by the ambient
dimension.  The exponent `d` is uniform across all blocks and is therefore the one needed by the
`Fin d` logarithmic-column expansion. -/
theorem CoverFundamental.rawDeckPrimaryNormalizedLog_sub_scalar_pow_dim_eq_zero
    (F : CoverFundamental R A) (μ : ℂ) :
    (F.rawDeckPrimaryNormalizedLog μ -
        algebraMap ℂ (Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ))
          (normalizedDeckExponent μ)) ^ d = 0 := by
  let N := F.rawDeckPrimaryNormalizedLog μ -
    algebraMap ℂ (Module.End ℂ (F.rawDeckEnd.maxGenEigenspace μ))
      (normalizedDeckExponent μ)
  have hN : IsNilpotent N :=
    F.isNilpotent_rawDeckPrimaryNormalizedLog_sub_scalar μ
  have hfin : N ^ Module.finrank ℂ (F.rawDeckEnd.maxGenEigenspace μ) = 0 := by
    have hchar := hN.charpoly_eq_X_pow_finrank
    simpa only [hchar, map_pow, Polynomial.aeval_X] using N.aeval_self_charpoly
  have hle : Module.finrank ℂ (F.rawDeckEnd.maxGenEigenspace μ) ≤
      Module.finrank ℂ (Fin d → ℂ) := Submodule.finrank_le _
  rw [Module.finrank_fin_fun] at hle
  exact pow_eq_zero_of_le hle hfin
/-- Every eigenvalue of an actual primary logarithm block is its normalized scalar exponent.
This follows from the existing eigenvalue-shift API and the nilpotence of the remaining block,
rather than from a choice of triangular basis. -/
theorem CoverFundamental.rawDeckPrimaryNormalizedLog_eigenvalue_eq
    (F : CoverFundamental R A) (μ : ℂ) {β : ℂ}
    (hβ : (F.rawDeckPrimaryNormalizedLog μ).HasEigenvalue β) :
    β = normalizedDeckExponent μ := by
  let E := F.rawDeckEnd.maxGenEigenspace μ
  let a := normalizedDeckExponent μ
  have hnil : IsNilpotent
      (F.rawDeckPrimaryNormalizedLog μ - a • (1 : Module.End ℂ E)) := by
    simpa only [E, a, Algebra.smul_def, mul_one] using
      F.isNilpotent_rawDeckPrimaryNormalizedLog_sub_scalar μ
  have hshift :
      (F.rawDeckPrimaryNormalizedLog μ - a • (1 : Module.End ℂ E)).HasEigenvalue
        (β - a) := by
    apply Module.End.hasEigenvalue_sub_iff.mpr
    simpa only [sub_add_cancel] using hβ
  exact sub_eq_zero.mp (hshift.isNilpotent_of_isNilpotent hnil).eq_zero
/-- The spectrum of each actual primary logarithm block lies in the required half-open Levelt
strip. -/
theorem CoverFundamental.rawDeckPrimaryNormalizedLog_eigenvalue_re_mem_Ico
    (F : CoverFundamental R A) (μ : ℂ) {β : ℂ}
    (hβ : (F.rawDeckPrimaryNormalizedLog μ).HasEigenvalue β) :
    0 ≤ β.re ∧ β.re < 1 := by
  rw [F.rawDeckPrimaryNormalizedLog_eigenvalue_eq μ hβ]
  exact normalizedDeckExponent_re_mem_Ico μ
/-- Assemble the normalized logarithms on all actual generalized deck-primary spaces and
transport the block-diagonal endomorphism back to the original column space. -/
noncomputable def CoverFundamental.rawDeckNormalizedEnd
    (F : CoverFundamental R A) : Module.End ℂ (Fin d → ℂ) :=
  F.rawDeckPrimaryDecomposition.toLinearMap ∘ₗ
    DirectSum.lmap (fun μ => F.rawDeckPrimaryNormalizedLog μ) ∘ₗ
      F.rawDeckPrimaryDecomposition.symm.toLinearMap
/-- In primary coordinates the assembled logarithm acts componentwise by the actual normalized
primary blocks. -/
theorem CoverFundamental.rawDeckNormalizedEnd_apply_decomposition
    (F : CoverFundamental R A)
    (x : Π₀ μ : ℂ, F.rawDeckEnd.maxGenEigenspace μ) :
    F.rawDeckNormalizedEnd (F.rawDeckPrimaryDecomposition x) =
      F.rawDeckPrimaryDecomposition
        (DirectSum.lmap (fun μ => F.rawDeckPrimaryNormalizedLog μ) x) := by
  simp [CoverFundamental.rawDeckNormalizedEnd]
/-- The assembled normalized endomorphism restricts to the chosen normalized logarithm on each
actual generalized deck-primary space. -/
theorem CoverFundamental.rawDeckNormalizedEnd_apply_primary
    (F : CoverFundamental R A) (μ : ℂ)
    (v : F.rawDeckEnd.maxGenEigenspace μ) :
    F.rawDeckNormalizedEnd v = F.rawDeckPrimaryNormalizedLog μ v := by
  let e := F.rawDeckPrimaryDecomposition
  rw [← e.apply_symm_apply (v : Fin d → ℂ),
    F.rawDeckNormalizedEnd_apply_decomposition]
  rw [show e.symm (v : Fin d → ℂ) = DFinsupp.single μ v by
    exact F.rawDeckPrimaryDecomposition_symm_apply_of_mem v.property]
  have hlmap :
      DirectSum.lmap (fun ν => F.rawDeckPrimaryNormalizedLog ν) (DFinsupp.single μ v) =
        DFinsupp.single μ (F.rawDeckPrimaryNormalizedLog μ v) := by
    ext ν x
    by_cases h : μ = ν
    · subst ν
      simp [DirectSum.lmap_apply]
    · simp [DirectSum.lmap_apply, h]
  rw [hlmap, F.rawDeckPrimaryDecomposition_apply_single]
/-- The primary eigenvalue attached to every selected primary-basis column is nonzero. -/
theorem CoverFundamental.rawDeckPrimaryEigenvalue_ne_zero
    (F : CoverFundamental R A) (j : Fin d) : F.rawDeckPrimaryEigenvalue j ≠ 0 := by
  intro hzero
  have hmem := F.rawDeckPrimaryFinBasis_mem j
  rw [hzero, F.rawDeckEnd_maxGenEigenspace_zero] at hmem
  have hb : F.rawDeckPrimaryFinBasis j ≠ 0 := by
    intro hz
    have hc := congrArg (fun v => F.rawDeckPrimaryFinBasis.repr v j) hz
    simp at hc
  exact hb hmem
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
