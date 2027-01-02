/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.MaximalTorus
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.ConjInvariant.Eigenflag
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.FlagManifold
import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SimpleSpectrum

/-!
# The eigenprojectors of the Gaussian orthogonal and unitary ensembles

The eigenvalues of a GOE or GUE matrix `H` are almost surely distinct, and the law of `H` is
invariant under orthogonal, respectively unitary, conjugation. Hence the orthogonal projections onto
its eigenlines, in the order of the eigenvalues, are independent of the eigenvalues. They are
distributed as the projections onto the columns of a Haar distributed orthogonal, respectively
unitary, matrix, and each of them has the mean `n⁻¹ I`.

The eigenlines are also described by the eigenflag, the class of an orthogonal or unitary matrix `V`
of eigenvectors modulo the diagonal matrices. The eigenflag is uniformly distributed and independent
of the eigenvalues, whose law is `n!` times the Hermite ensemble at `β = 1`, respectively `β = 2`,
on the strictly decreasing chamber. The matrix `V` itself is not determined by `H` and need not be
Haar distributed, but it becomes Haar distributed and independent of the eigenvalues after its
columns are multiplied by independent uniform signs, respectively phases. In the unitary case the
group of diagonal matrices is the diagonal torus `TauCeti.unitaryTorus`.

## Main results

* `ProbabilityTheory.HasLaw.indepFun_orderedEigenvalues_orderedEigenprojector_goeMeasure`,
  `ProbabilityTheory.HasLaw.indepFun_orderedEigenvalues_orderedEigenprojector_gueMeasure`: the
  eigenprojectors are independent of the eigenvalues.
* `TauCeti.Probability.map_orderedEigenprojector_goeMeasure`,
  `TauCeti.Probability.map_orderedEigenprojector_gueMeasure`: the law of the eigenprojectors.
* `TauCeti.Probability.integral_orderedEigenprojector_goeMeasure`,
  `TauCeti.Probability.integral_orderedEigenprojector_gueMeasure`: their means.
* `ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_eigenflag_goeMeasure`,
  `ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_eigenflag_gueMeasure`: the joint law of the
  eigenvalues and the eigenflag.
* `ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_mul_signs_goeMeasure`,
  `ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_mul_phases_gueMeasure`: eigenvectors with
  independent uniform signs, respectively phases, are Haar distributed.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.5.2 and Corollary 2.5.4.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory UnitaryGroup selfAdjoint
open scoped ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The orthogonal ensemble -/

/-- The eigenvalues of a GOE matrix are almost surely distinct. -/
theorem ae_strictAnti_orderedEigenvalues_goeMeasure (n : ℕ) :
    ∀ᵐ H ∂goeMeasure n, StrictAnti (orderedEigenvalues H) :=
  Measure.ae_strictAnti_orderedEigenvalues (ν := volume) _
    (goeMeasure_eq_withDensity_volume n ▸ withDensity_absolutelyContinuous _ _)

/-- **The eigenprojectors of a GOE matrix are independent of its eigenvalues**
(Anderson–Guionnet–Zeitouni, Corollary 2.5.4). -/
theorem _root_.ProbabilityTheory.HasLaw.indepFun_orderedEigenvalues_orderedEigenprojector_goeMeasure
    {H : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (hH : HasLaw H (goeMeasure n) P) :
    IndepFun (fun ω ↦ orderedEigenvalues (H ω)) (fun ω ↦ orderedEigenprojector (H ω)) P :=
  hH.indepFun_orderedEigenvalues_orderedEigenprojector (.of_forall map_symmetricConj_goeMeasure)
    (ae_strictAnti_orderedEigenvalues_goeMeasure n)

/-- The eigenprojectors of a GOE matrix are distributed as the projections onto the columns of a
Haar distributed orthogonal matrix. -/
theorem map_orderedEigenprojector_goeMeasure (n : ℕ) :
    (goeMeasure n).map orderedEigenprojector =
      (haarProb (orthogonalGroup (Fin n) ℝ)).map columnProjector :=
  map_orderedEigenprojector_eq_map_columnProjector (.of_forall map_symmetricConj_goeMeasure)
    (ae_strictAnti_orderedEigenvalues_goeMeasure n)

/-- Each eigenprojector of an `n × n` GOE matrix has the mean `n⁻¹ I`. -/
theorem integral_orderedEigenprojector_goeMeasure (i : Fin n) :
    ∫ H, orderedEigenprojector H i ∂goeMeasure n = (n : ℝ)⁻¹ • selfAdjointDiagonal 1 :=
  integral_orderedEigenprojector (.of_forall map_symmetricConj_goeMeasure)
    (ae_strictAnti_orderedEigenvalues_goeMeasure n) i

/-- **Eigenvalues and eigenflag of the GOE.** Let `V` be any choice of eigenvectors of a GOE matrix
`H`, so that `H = V diag(λ) Vᵀ` for the decreasing eigenvalue vector `λ`. Then the class of `V`
modulo the group of diagonal orthogonal matrices, that is, up to the signs of the eigenvectors, is
independent of `λ` and has the image of Haar probability as its law. The law of `λ` is `n!` times
the Hermite ensemble at `β = 1` on the strictly decreasing chamber. -/
theorem _root_.ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_eigenflag_goeMeasure
    {H : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (hH : HasLaw H (goeMeasure n) P)
    {V : Ω → orthogonalGroup (Fin n) ℝ}
    (hV : ∀ᵐ ω ∂P, H ω = selfAdjointConj (V ω) (selfAdjointDiagonal (orderedEigenvalues (H ω)))) :
    HasLaw (fun ω ↦ (orderedEigenvalues (H ω),
        (V ω : orthogonalGroup (Fin n) ℝ ⧸ (upperTriangularGroup (Fin n) ℝ).comap Unitary.toUnits)))
      (((n ! : ℝ≥0∞) • (hermiteBetaEnsemble 1 n).restrict {x | StrictAnti x}).prod
        (quotientHaarProb ((upperTriangularGroup (Fin n) ℝ).comap Unitary.toUnits))) P :=
  map_orderedEigenvalues_goeMeasure n ▸ hH.prodMk_orderedEigenvalues_eigenflag
    (.of_forall map_symmetricConj_goeMeasure) (ae_strictAnti_orderedEigenvalues_goeMeasure n) hV
    fun _ ↦ mem_comap_toUnits_upperTriangularGroup_iff

/-- **GOE eigenvectors with random signs are Haar distributed.** Let `V` be a measurable choice of
eigenvectors of a GOE matrix `H`, so that `H = V diag(λ) Vᵀ` for the decreasing eigenvalue vector
`λ`. For an independent diagonal orthogonal matrix `D` with Haar probability law, that is, for
independent uniform signs, `V D` has Haar probability law on `O(n)` and is independent of `λ`. -/
theorem _root_.ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_mul_signs_goeMeasure
    {H : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (hH : HasLaw H (goeMeasure n) P)
    {V : Ω → orthogonalGroup (Fin n) ℝ} (hVm : AEMeasurable V P)
    (hV : ∀ᵐ ω ∂P, H ω = selfAdjointConj (V ω) (selfAdjointDiagonal (orderedEigenvalues (H ω)))) :
    HasLaw (fun p : Ω × (upperTriangularGroup (Fin n) ℝ).comap Unitary.toUnits ↦
        (orderedEigenvalues (H p.1), V p.1 * p.2))
      (((n ! : ℝ≥0∞) • (hermiteBetaEnsemble 1 n).restrict {x | StrictAnti x}).prod
        (haarProb (orthogonalGroup (Fin n) ℝ)))
      (P.prod (haarProb ((upperTriangularGroup (Fin n) ℝ).comap Unitary.toUnits))) :=
  have := hH.isProbabilityMeasure
  map_orderedEigenvalues_goeMeasure n ▸ hH.prodMk_orderedEigenvalues_mul_phases
    (.of_forall map_symmetricConj_goeMeasure) (ae_strictAnti_orderedEigenvalues_goeMeasure n)
    hVm hV fun _ ↦ mem_comap_toUnits_upperTriangularGroup_iff

/-! ### The unitary ensemble -/

/-- The eigenvalues of a GUE matrix are almost surely distinct. -/
theorem ae_strictAnti_orderedEigenvalues_gueMeasure (n : ℕ) :
    ∀ᵐ H ∂gueMeasure n, StrictAnti (orderedEigenvalues H) :=
  Measure.ae_strictAnti_orderedEigenvalues (ν := volume) _
    (gueMeasure_eq_withDensity_volume n ▸ withDensity_absolutelyContinuous _ _)

/-- **The eigenprojectors of a GUE matrix are independent of its eigenvalues**
(Anderson–Guionnet–Zeitouni, Corollary 2.5.4). -/
theorem _root_.ProbabilityTheory.HasLaw.indepFun_orderedEigenvalues_orderedEigenprojector_gueMeasure
    {H : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hH : HasLaw H (gueMeasure n) P) :
    IndepFun (fun ω ↦ orderedEigenvalues (H ω)) (fun ω ↦ orderedEigenprojector (H ω)) P :=
  hH.indepFun_orderedEigenvalues_orderedEigenprojector (.of_forall map_hermitianConj_gueMeasure)
    (ae_strictAnti_orderedEigenvalues_gueMeasure n)

/-- The eigenprojectors of a GUE matrix are distributed as the projections onto the columns of a
Haar distributed unitary matrix. -/
theorem map_orderedEigenprojector_gueMeasure (n : ℕ) :
    (gueMeasure n).map orderedEigenprojector =
      (haarProb (unitaryGroup (Fin n) ℂ)).map columnProjector :=
  map_orderedEigenprojector_eq_map_columnProjector (.of_forall map_hermitianConj_gueMeasure)
    (ae_strictAnti_orderedEigenvalues_gueMeasure n)

/-- Each eigenprojector of an `n × n` GUE matrix has the mean `n⁻¹ I`. -/
theorem integral_orderedEigenprojector_gueMeasure (i : Fin n) :
    ∫ H, orderedEigenprojector H i ∂gueMeasure n = (n : ℝ)⁻¹ • selfAdjointDiagonal 1 :=
  integral_orderedEigenprojector (.of_forall map_hermitianConj_gueMeasure)
    (ae_strictAnti_orderedEigenvalues_gueMeasure n) i

/-- **Eigenvalues and eigenflag of the GUE.** Let `V` be any choice of eigenvectors of a GUE matrix
`H`, so that `H = V diag(λ) V⋆` for the decreasing eigenvalue vector `λ`. Then the class of `V` in
the flag manifold `U(n) ⧸ T` is independent of `λ` and has the image of Haar probability as its law.
The law of `λ` is `n!` times the Hermite ensemble at `β = 2` on the strictly decreasing chamber. -/
theorem _root_.ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_eigenflag_gueMeasure
    {H : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hH : HasLaw H (gueMeasure n) P)
    {V : Ω → unitaryGroup (Fin n) ℂ}
    (hV : ∀ᵐ ω ∂P, H ω = selfAdjointConj (V ω) (selfAdjointDiagonal (orderedEigenvalues (H ω)))) :
    HasLaw (fun ω ↦ (orderedEigenvalues (H ω), (V ω : unitaryGroup (Fin n) ℂ ⧸ unitaryTorus _)))
      (((n ! : ℝ≥0∞) • (hermiteBetaEnsemble 2 n).restrict {x | StrictAnti x}).prod
        (quotientHaarProb (unitaryTorus (Fin n)))) P :=
  map_orderedEigenvalues_gueMeasure n ▸ hH.prodMk_orderedEigenvalues_eigenflag
    (.of_forall map_hermitianConj_gueMeasure) (ae_strictAnti_orderedEigenvalues_gueMeasure n) hV
    fun _ ↦ mem_unitaryTorus_iff

/-- **GUE eigenvectors with random phases are Haar distributed.** Let `V` be a measurable choice of
eigenvectors of a GUE matrix `H`, so that `H = V diag(λ) V⋆` for the decreasing eigenvalue vector
`λ`. For an independent diagonal unitary matrix `D` with Haar probability law on the diagonal torus,
`V D` has Haar probability law on `U(n)` and is independent of `λ`. -/
theorem _root_.ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_mul_phases_gueMeasure
    {H : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hH : HasLaw H (gueMeasure n) P)
    {V : Ω → unitaryGroup (Fin n) ℂ} (hVm : AEMeasurable V P)
    (hV : ∀ᵐ ω ∂P, H ω = selfAdjointConj (V ω) (selfAdjointDiagonal (orderedEigenvalues (H ω)))) :
    HasLaw (fun p : Ω × unitaryTorus (Fin n) ↦ (orderedEigenvalues (H p.1), V p.1 * p.2))
      (((n ! : ℝ≥0∞) • (hermiteBetaEnsemble 2 n).restrict {x | StrictAnti x}).prod
        (haarProb (unitaryGroup (Fin n) ℂ))) (P.prod (haarProb (unitaryTorus (Fin n)))) :=
  have := hH.isProbabilityMeasure
  map_orderedEigenvalues_gueMeasure n ▸ hH.prodMk_orderedEigenvalues_mul_phases
    (.of_forall map_hermitianConj_gueMeasure) (ae_strictAnti_orderedEigenvalues_gueMeasure n)
    hVm hV fun _ ↦ mem_unitaryTorus_iff

end TauCeti.Probability
