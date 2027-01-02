/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
distributed (`TauCeti.not_hasLaw_haarProb_unitaryGroup_of_ae_re_nonneg`, in
`TauCeti.MeasureTheory.Measure.Haar.Matrix.Unitary.EntrySign`). The missing randomness is
exactly that of the phases: if `D` is an independent random element of `T` with Haar probability
law, then `V D` is Haar distributed on `U(n)` and independent of the eigenvalues
(`ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_mul_phases`).

Both results are proved as identities of measures, for functions on a measure space with an s-finite
image measure. The statements on independence and distributions above are their consequences for
probability measures.

## Main results

* `ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_eigenflag`: the joint law of the eigenvalues
  and the eigenflag.
* `ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_mul_phases`: independent uniform phases turn
  any matrix of eigenvectors into a Haar distributed matrix that is independent of the eigenvalues.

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

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

local notation "Herm" => selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)
local notation "Frames" => unitaryGroup (Fin n) 𝕜
local notation "Diag" => Subgroup.comap Unitary.toUnits (upperTriangularGroup (Fin n) 𝕜)

/-- **Eigenvalues and eigenflag of an invariant measure.** Let `X` be a self-adjoint matrix valued
function on a measure space `(Ω, P)` whose image measure `μ` is s-finite and invariant under
conjugation by `U(n)`, with almost everywhere distinct eigenvalues. Let `X = V diag(λ) V⋆` for its
decreasing eigenvalue vector `λ` and any choice `V` of the eigenvectors, and let `V T` be the class
of `V` in the flag manifold `U(n) ⧸ T`, for the subgroup `T` of diagonal matrices. Then the image of
`P` under `(λ, V T)` is the product of the image of `μ` under the eigenvalues and the image of Haar
probability on `U(n) ⧸ T`. If `P` is a probability measure, this says that the eigenflag `V T` is
independent of `λ` and has the invariant law.

The choice `V` need not be measurable. Over `ℝ` the group `U(n)` is `O(n)`, and over `ℂ` the group
`T` is the diagonal torus `TauCeti.unitaryTorus`. -/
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
  have hP : (fun ω ↦ flagProjector (V ω : Frames ⧸ Diag)) =ᵐ[P]
      fun ω ↦ orderedEigenprojector (X ω) := by
    filter_upwards [hV, ae_of_ae_map hX.aemeasurable (hX.map_eq.symm ▸ hs)] with ω hω hsω
    rw [flagProjector_mk, orderedEigenprojector_eq_columnProjector hsω hω]
  -- The image of `P` under the eigenvalues and the lines of the flag.
  have hE : HasLaw (fun ω ↦ (orderedEigenvalues (X ω), flagProjector (V ω : Frames ⧸ Diag)))
      ((μ.map orderedEigenvalues).prod ((haarProb Frames).map columnProjector)) P := by
    have h := (hasLaw_map (P := μ)
      (hL.prodMk measurable_orderedEigenprojector).aemeasurable).comp hX
    rw [map_prodMk_orderedEigenvalues_orderedEigenprojector hμ hs] at h
    exact h.congr (hP.mono fun ω hω ↦ Prod.ext rfl hω)
  -- The same measure as the image of the product measure on the flag manifold.
  have he : MeasurableEmbedding (Prod.map (id : (Fin n → ℝ) → Fin n → ℝ)
      (flagProjector : Frames ⧸ Diag → Fin n → Herm)) :=
    .prodMap .id hι
  have hq : (quotientHaarProb Diag).map flagProjector = (haarProb Frames).map columnProjector := by
    rw [quotientHaarProb_def, Measure.map_map hι.measurable QuotientGroup.measurable_coe]
    exact congrArg (Measure.map · _) (funext flagProjector_mk)
  have hprod : ((μ.map orderedEigenvalues).prod (quotientHaarProb Diag)).map
      (Prod.map id flagProjector) =
        (μ.map orderedEigenvalues).prod ((haarProb Frames).map columnProjector) := by
    rw [← Measure.map_prod_map _ _ measurable_id hι.measurable, Measure.map_id, hq]
  have hm : AEMeasurable (fun ω ↦ (orderedEigenvalues (X ω), (V ω : Frames ⧸ Diag))) P :=
    he.aemeasurable_comp_iff.1 hE.aemeasurable
  refine ⟨hm, he.map_injective ?_⟩
  rw [hprod, ← hE.map_eq]
  exact AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hm

/-- **Independent uniform phases make the eigenvectors Haar distributed.** Let `X` be a self-adjoint
matrix valued function on a measure space `(Ω, P)` whose image measure `μ` is s-finite and invariant
under conjugation by `U(n)`, with almost everywhere distinct eigenvalues. Let `X = V diag(λ) V⋆` for
its decreasing eigenvalue vector `λ` and a measurable choice `V` of the eigenvectors. Then the image
of the product of `P` and Haar probability on the subgroup `T` of diagonal matrices under
`(ω, D) ↦ (λ ω, V ω * D)` is the product of the image of `μ` under the eigenvalues and Haar
probability on `U(n)`. If `P` is a probability measure, this says that for an independent Haar
distributed `D` in `T` the matrix `V D` is Haar distributed on `U(n)` and independent of `λ`.

Over `ℝ` the group `U(n)` is `O(n)`, and `D` consists of independent uniform signs. -/
theorem _root_.ProbabilityTheory.HasLaw.prodMk_orderedEigenvalues_mul_phases
    {μ : Measure Herm} [SFinite μ] {X : Ω → Herm} (hX : HasLaw X μ P)
    (hμ : ∀ᵐ U : Frames ∂haarProb Frames, μ.map (selfAdjointConj U) = μ)
    (hs : ∀ᵐ A : Herm ∂μ, StrictAnti (orderedEigenvalues A)) {V : Ω → Frames}
    (hVm : AEMeasurable V P)
    (hV : ∀ᵐ ω ∂P, X ω = selfAdjointConj (V ω) (selfAdjointDiagonal (orderedEigenvalues (X ω))))
    {T : Subgroup Frames} [CompactSpace T]
    (hT : ∀ U, U ∈ T ↔ (U : Matrix (Fin n) (Fin n) 𝕜).IsDiag) :
    HasLaw (fun p : Ω × T ↦ (orderedEigenvalues (X p.1), V p.1 * p.2))
      ((μ.map orderedEigenvalues).prod (haarProb Frames)) (P.prod (haarProb T)) := by
  have : PolishSpace Frames := Matrix.isCompact_unitaryGroup.isClosed.polishSpace
  exact (hX.prodMk_orderedEigenvalues_eigenflag hμ hs hV hT).prodMk_mul_haarProb _ hVm

end TauCeti
