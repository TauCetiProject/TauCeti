/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.ConjInvariant.Basic
public import TauCeti.RepresentationTheory.Compact.QuotientHaar
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Eigenflags and phases of conjugation-invariant random matrices

Let `A` be a random self-adjoint `n × n` matrix over `ℝ` or `ℂ` with almost surely distinct
eigenvalues whose law is invariant under conjugation by `U(n)`, which stands for the orthogonal
group `O(n)` in the real case. Let `V` be a random element of `U(n)` whose columns are eigenvectors,
so that `A = V diag(λ) V⋆` for the decreasing eigenvalue vector `λ` of `A`. The matrix `V` is
determined by `A` only up to the phases, or signs, of its columns. Its class in the flag manifold
`U(n) ⧸ T`, for the group `T` of diagonal matrices in `U(n)`, is the eigenflag of `A`. For every
choice of `V`, the eigenflag is independent of the eigenvalues and has the unique invariant
probability measure as its law (`ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_eigenflag`).

The matrix `V` itself need not be Haar distributed, because its phases are arbitrary. For example,
if the phases are chosen so that the first row of `V` is nonnegative, then `V` is not Haar
distributed (`TauCeti.not_hasLaw_haarProb_unitaryGroup_of_ae_re_nonneg`). The missing randomness is
exactly that of the phases: if `D` is an independent random element of `T` with Haar probability
law, then `V D` is Haar distributed on `U(n)` and independent of the eigenvalues
(`ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_mul_phases`).

## Main results

* `ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_eigenflag`: the joint law of the eigenvalues
  and the eigenflag.
* `ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_mul_phases`: independent uniform phases turn
  any matrix of eigenvectors into a Haar distributed matrix that is independent of the eigenvalues.
* `TauCeti.not_hasLaw_haarProb_unitaryGroup_of_ae_re_nonneg`: a random orthogonal or unitary matrix
  with an entry of nonnegative real part is not Haar distributed.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.5.2 and Corollary 2.5.4, where the eigenvectors are normalized
  by the sign or phase of their first coordinates.
-/

public section

noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory UnitaryGroup selfAdjoint
open scoped ENNReal TauCeti.SelfAdjointMatrix

namespace TauCeti

section Phases

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem continuous_re_coe_apply (i j : Fin n) :
    Continuous fun U : unitaryGroup (Fin n) 𝕜 ↦ RCLike.re ((U : Matrix (Fin n) (Fin n) 𝕜) i j) :=
  RCLike.continuous_re.comp (continuous_subtypeVal.matrix_elem i j)

/-- No entry of a Haar distributed orthogonal or unitary matrix has a nonnegative real part almost
surely. -/
theorem not_ae_re_nonneg_haarProb_unitaryGroup (i j : Fin n) :
    ¬ ∀ᵐ U : unitaryGroup (Fin n) 𝕜 ∂haarProb (unitaryGroup (Fin n) 𝕜),
      0 ≤ RCLike.re ((U : Matrix (Fin n) (Fin n) 𝕜) i j) := by
  intro h
  -- Haar probability is invariant under `U ↦ -U`, so the real part vanishes almost surely.
  have hneg : ∀ᵐ U : unitaryGroup (Fin n) 𝕜 ∂haarProb (unitaryGroup (Fin n) 𝕜),
      0 ≤ RCLike.re (((-1 * U : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) i j) :=
    (measurePreserving_mul_left _ (-1)).quasiMeasurePreserving.ae h
  have hzero : (fun U : unitaryGroup (Fin n) 𝕜 ↦ RCLike.re ((U : Matrix (Fin n) (Fin n) 𝕜) i j))
      =ᵐ[haarProb (unitaryGroup (Fin n) 𝕜)] fun _ ↦ 0 := by
    filter_upwards [h, hneg] with U h₁ h₂
    refine le_antisymm ?_ h₁
    simpa [Unitary.coe_neg] using h₂
  -- By continuity it vanishes identically, but a permutation matrix has the entry `1`.
  have hall := (Continuous.ae_eq_iff_eq _ (continuous_re_coe_apply i j) continuous_const).1 hzero
  have h₁ := congrFun hall (permutationUnitary (Equiv.swap i j))
  simp [coe_permutationUnitary_apply] at h₁

/-- **Eigenvectors with prescribed phases are not Haar distributed.** If some entry of a random
orthogonal or unitary matrix has a nonnegative real part almost surely, then the matrix is not Haar
distributed. This applies to a matrix of eigenvectors whose signs or phases are fixed by making the
first coordinate of every eigenvector nonnegative. -/
theorem not_hasLaw_haarProb_unitaryGroup_of_ae_re_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V : Ω → unitaryGroup (Fin n) 𝕜} (i j : Fin n)
    (hV : ∀ᵐ ω ∂P, 0 ≤ RCLike.re ((V ω : Matrix (Fin n) (Fin n) 𝕜) i j)) :
    ¬ HasLaw V (haarProb (unitaryGroup (Fin n) 𝕜)) P := fun h ↦ by
  refine not_ae_re_nonneg_haarProb_unitaryGroup (𝕜 := 𝕜) i j ?_
  rw [← h.map_eq]
  exact (ae_map_iff h.aemeasurable (isClosed_le continuous_const
    (continuous_re_coe_apply i j)).measurableSet).2 hV

end Phases

section Flag

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

local notation "Herm" => selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)
local notation "Frames" => unitaryGroup (Fin n) 𝕜
local notation "Diag" => Subgroup.comap Unitary.toUnits (upperTriangularGroup (Fin n) 𝕜)

/-- **Joint law of eigenvalues and eigenflag.** Let `X` be a random self-adjoint matrix with almost
surely distinct eigenvalues whose law is invariant under conjugation by `U(n)`, and let
`X = V diag(λ) V⋆` for its decreasing eigenvalue vector `λ` and any choice `V` of the eigenvectors.
Then the class of `V` in the flag manifold `U(n) ⧸ T`, for the subgroup `T` of diagonal matrices, is
independent of `λ` and has the image of Haar probability as its law. The choice `V` need not be
measurable. Over `ℝ` the group `U(n)` is `O(n)`, and over `ℂ` the group `T` is the diagonal torus
`TauCeti.unitaryTorus`. -/
theorem _root_.ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_eigenflag {μ : Measure Herm}
    [SFinite μ] {X : Ω → Herm} (hX : HasLaw X μ P)
    (hμ : ∀ᵐ U : Frames ∂haarProb Frames, μ.map (selfAdjointConj U) = μ)
    (hs : ∀ᵐ A : Herm ∂μ, StrictAnti (orderedEigenvalues A)) {V : Ω → Frames}
    (hV : ∀ᵐ ω ∂P, X ω = selfAdjointConj (V ω) (selfAdjointDiagonal (orderedEigenvalues (X ω))))
    {T : Subgroup Frames} (hT : ∀ U, U ∈ T ↔ (U : Matrix (Fin n) (Fin n) 𝕜).IsDiag) :
    HasLaw (fun ω ↦ (orderedEigenvalues (X ω), (V ω : Frames ⧸ T)))
      ((μ.map orderedEigenvalues).prod (quotientHaarProb T)) P := by
  obtain rfl : T = Diag :=
    Subgroup.ext fun U ↦ (hT U).trans mem_comap_toUnits_upperTriangularGroup_iff.symm
  -- The quotient σ-algebra on the flag manifold is its Borel σ-algebra, and the projections onto
  -- the lines of a flag embed the flag manifold.
  have : PolishSpace Frames := Matrix.isCompact_unitaryGroup.isClosed.polishSpace
  have : T2Space (Frames ⧸ Diag) :=
    isClosedEmbedding_flagProjector.isEmbedding.t2Space
  have hι : MeasurableEmbedding (flagProjector : Frames ⧸ Diag → Fin n → Herm) :=
    isClosedEmbedding_flagProjector.measurableEmbedding
  have hL : Measurable (orderedEigenvalues : Herm → Fin n → ℝ) :=
    continuous_orderedEigenvalues.measurable
  have hP : (fun ω ↦ flagProjector (V ω : Frames ⧸ _)) =ᵐ[P]
      fun ω ↦ orderedEigenprojector (X ω) := by
    filter_upwards [hV, ae_of_ae_map hX.aemeasurable (hX.map_eq.symm ▸ hs)] with ω hω hsω
    rw [flagProjector_mk, orderedEigenprojector_eq_columnProjector hsω hω]
  have hVm : AEMeasurable (fun ω ↦ (V ω : Frames ⧸ Diag)) P :=
    hι.aemeasurable_comp_iff.1
      ((measurable_orderedEigenprojector.comp_aemeasurable hX.aemeasurable).congr hP.symm)
  have hm : AEMeasurable (fun ω ↦ (orderedEigenvalues (X ω), (V ω : Frames ⧸ Diag))) P :=
    (hL.comp_aemeasurable hX.aemeasurable).prodMk hVm
  have he : MeasurableEmbedding (Prod.map (id : (Fin n → ℝ) → Fin n → ℝ)
      (flagProjector : Frames ⧸ Diag → Fin n → Herm)) :=
    .prodMap .id hι
  refine ⟨hm, he.map_injective ?_⟩
  have hq : (quotientHaarProb Diag).map flagProjector = (haarProb Frames).map columnProjector := by
    rw [quotientHaarProb_def, Measure.map_map hι.measurable QuotientGroup.measurable_coe]
    exact congrArg (Measure.map · _) (funext flagProjector_mk)
  rw [← Measure.map_prod_map _ _ measurable_id hι.measurable, Measure.map_id, hq,
    ← map_prodMk_orderedEigenvalues_orderedEigenprojector hμ hs, ← hX.map_eq,
    AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hm,
    AEMeasurable.map_map_of_aemeasurable
      (hL.prodMk measurable_orderedEigenprojector).aemeasurable hX.aemeasurable]
  exact Measure.map_congr (hP.mono fun ω hω ↦ Prod.ext rfl hω)

/-- **Independent uniform phases make the eigenvectors Haar distributed.** Let `X` be a random
self-adjoint matrix with almost surely distinct eigenvalues whose law is invariant under conjugation
by `U(n)`, and let `X = V diag(λ) V⋆` for its decreasing eigenvalue vector `λ` and a measurable
choice `V` of the eigenvectors. If `D` is an independent element of the subgroup `T` of diagonal
matrices with Haar probability law, then `V D` has Haar probability law on `U(n)` and is independent
of `λ`. Over `ℝ` the group `U(n)` is `O(n)`, and `D` consists of independent uniform signs. -/
theorem _root_.ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_mul_phases [SFinite P]
    {μ : Measure Herm} {X : Ω → Herm} (hX : HasLaw X μ P)
    (hμ : ∀ᵐ U : Frames ∂haarProb Frames, μ.map (selfAdjointConj U) = μ)
    (hs : ∀ᵐ A : Herm ∂μ, StrictAnti (orderedEigenvalues A)) {V : Ω → Frames}
    (hVm : AEMeasurable V P)
    (hV : ∀ᵐ ω ∂P, X ω = selfAdjointConj (V ω) (selfAdjointDiagonal (orderedEigenvalues (X ω))))
    {T : Subgroup Frames} [CompactSpace T]
    (hT : ∀ U, U ∈ T ↔ (U : Matrix (Fin n) (Fin n) 𝕜).IsDiag) :
    HasLaw (fun p : Ω × T ↦ (orderedEigenvalues (X p.1), V p.1 * p.2))
      ((μ.map orderedEigenvalues).prod (haarProb Frames)) (P.prod (haarProb T)) := by
  have : SFinite μ := hX.map_eq ▸ inferInstance
  have : PolishSpace Frames := Matrix.isCompact_unitaryGroup.isClosed.polishSpace
  exact (hX.prodMk_orderedEigenvalues_eigenflag hμ hs hV hT).prodMk_mul_haarProb _ hVm

end Flag

end TauCeti
