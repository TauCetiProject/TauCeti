/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.Eigenvalues.OrderedEigenprojector
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
public import TauCeti.MeasureTheory.Measure.Haar.Matrix.Unitary.ColumnProjector
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Topology.Order.FiniteFamily

/-!
# Conjugation-invariant laws on self-adjoint matrices: independence of the eigenprojectors

Let `μ` be a probability law on the self-adjoint `n × n` matrices over `ℝ` or `ℂ` which is invariant
under conjugation by orthogonal, respectively unitary, matrices. Then `μ` is the law of
`U diag(λ) U⋆`, where `λ` has the law of the decreasing eigenvalue vector under `μ` and `U` is an
independent matrix with Haar probability law
(`TauCeti.map_prod_haarProb_eq_of_map_selfAdjointConj_eq`, in
`TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration`).

If moreover `μ`-almost every matrix has distinct eigenvalues, then the ordered family
`P₁, …, Pₙ` of its eigenprojectors (`selfAdjoint.orderedEigenprojector`) is independent of its
eigenvalues, and it has the law of the projections `uᵢ uᵢ⋆` onto the columns of a Haar distributed
matrix. This law is the same for all such `μ` and is itself invariant under conjugation
(`TauCeti.map_selfAdjointConj_map_columnProjector_haarProb`). In particular every eigenprojector
has the mean `n⁻¹ I`.

The product formula for the eigenvalues and the eigenprojectors is an identity of measures, and it
is proved for every s-finite `μ`. The statements on independence, distributions and means are its
consequences for probability measures.

Distinct eigenvalues cannot be omitted here. For `n = 2`, let `A` be `0` with probability `1 / 2`
and `U diag(1, -1) U⋆` for a Haar distributed `U` otherwise. The law of `A` is invariant, but the
eigenprojectors are `P₁ = P₂ = I` if `A = 0` and have rank one otherwise, so they determine the
eigenvalues.

## Main results

* `TauCeti.map_prodMk_orderedEigenvalues_orderedEigenprojector`: the image of an invariant measure
  under the eigenvalues and the eigenprojectors is a product measure.
* `ProbabilityTheory.HasLaw.indepFun_orderedEigenvalues_orderedEigenprojector`: the eigenvalues and
  the eigenprojectors are independent.
* `TauCeti.map_orderedEigenprojector_eq_map_columnProjector`: the law of the eigenprojectors.
* `TauCeti.integral_orderedEigenprojector`: the mean of an eigenprojector is `n⁻¹ I`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.5.2 and Corollary 2.5.4, where the independence is proved for
  the Gaussian ensembles.
-/

public section

noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory UnitaryGroup selfAdjoint
open scoped TauCeti.SelfAdjointMatrix

namespace TauCeti

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

local notation "Herm" => selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)
local notation "Frames" => unitaryGroup (Fin n) 𝕜

section Independence

/-- **Eigenvalues and eigenprojectors of an invariant measure.** Let `μ` be an invariant s-finite
measure for which almost every matrix has distinct eigenvalues. Then the image of `μ` under the
eigenvalues and the eigenprojectors is the product of the image of `μ` under the eigenvalues and the
law of the projections onto the columns of a Haar distributed matrix. If `μ` is a probability
measure, this is the joint law of the eigenvalues and the eigenprojectors, and they are
independent. -/
theorem map_prodMk_orderedEigenvalues_orderedEigenprojector {μ : Measure Herm} [SFinite μ]
    (hμ : ∀ᵐ U : Frames ∂haarProb Frames, μ.map (selfAdjointConj U) = μ)
    (hs : ∀ᵐ A : Herm ∂μ, StrictAnti (orderedEigenvalues A)) :
    μ.map (fun A ↦ (orderedEigenvalues A, orderedEigenprojector A)) =
      (μ.map orderedEigenvalues).prod ((haarProb Frames).map columnProjector) := by
  have hΦ := measurable_selfAdjointConj_selfAdjointDiagonal (n := n) (𝕜 := 𝕜)
  have hL : Measurable (orderedEigenvalues : Herm → Fin n → ℝ) :=
    continuous_orderedEigenvalues.measurable
  have hP : Measurable (columnProjector : Frames → Fin n → Herm) :=
    continuous_columnProjector.measurable
  have hs' : ∀ᵐ d ∂μ.map (orderedEigenvalues : Herm → Fin n → ℝ), StrictAnti d :=
    (ae_map_iff hL.aemeasurable isOpen_setOf_strictAnti.measurableSet).2 hs
  conv_lhs => rw [← map_prod_haarProb_eq_of_map_selfAdjointConj_eq hμ]
  rw [Measure.map_map (hL.prodMk measurable_orderedEigenprojector) hΦ,
    ← Measure.map_id (μ := μ.map orderedEigenvalues),
    Measure.map_prod_map _ _ measurable_id hP, Measure.map_id]
  refine Measure.map_congr ((quasiMeasurePreserving_fst.ae hs').mono fun ⟨d, U⟩ hd ↦ ?_)
  simp only [Function.comp_apply, Prod.map_apply, id_eq, orderedEigenvalues_selfAdjointConj,
    orderedEigenvalues_selfAdjointDiagonal hd.antitone,
    orderedEigenprojector_selfAdjointConj_selfAdjointDiagonal hd]

/-- **Law of the eigenprojectors.** Under an invariant probability law with almost surely distinct
eigenvalues, the eigenprojectors are distributed as the projections onto the columns of a Haar
distributed matrix. The law does not depend on the law of the eigenvalues. -/
theorem map_orderedEigenprojector_eq_map_columnProjector {μ : Measure Herm}
    [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ U : Frames ∂haarProb Frames, μ.map (selfAdjointConj U) = μ)
    (hs : ∀ᵐ A : Herm ∂μ, StrictAnti (orderedEigenvalues A)) :
    μ.map orderedEigenprojector = (haarProb Frames).map columnProjector := by
  have hL : Measurable (orderedEigenvalues : Herm → Fin n → ℝ) :=
    continuous_orderedEigenvalues.measurable
  have : IsProbabilityMeasure (μ.map orderedEigenvalues) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 inferInstance
  have h := congrArg Measure.snd (map_prodMk_orderedEigenvalues_orderedEigenprojector hμ hs)
  rwa [Measure.snd_map_prodMk hL measurable_orderedEigenprojector, Measure.snd_prod] at h

/-- **The eigenprojectors are independent of the eigenvalues** for a random self-adjoint matrix with
almost surely distinct eigenvalues whose law is invariant under conjugation by orthogonal,
respectively unitary, matrices. -/
theorem _root_.ProbabilityTheory.HasLaw.indepFun_orderedEigenvalues_orderedEigenprojector
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure Herm} [IsProbabilityMeasure μ]
    {X : Ω → Herm} (hX : HasLaw X μ P)
    (hμ : ∀ᵐ U : Frames ∂haarProb Frames, μ.map (selfAdjointConj U) = μ)
    (hs : ∀ᵐ A : Herm ∂μ, StrictAnti (orderedEigenvalues A)) :
    IndepFun (fun ω ↦ orderedEigenvalues (X ω)) (fun ω ↦ orderedEigenprojector (X ω)) P := by
  have := hX.isProbabilityMeasure
  have hL : Measurable (orderedEigenvalues : Herm → Fin n → ℝ) :=
    continuous_orderedEigenvalues.measurable
  have hE := measurable_orderedEigenprojector (n := n) (𝕜 := 𝕜)
  refine (indepFun_iff_hasLaw_prodMk_prod ((hasLaw_map hL.aemeasurable).comp hX)
    ((hasLaw_map hE.aemeasurable).comp hX)).2 ?_
  rw [map_orderedEigenprojector_eq_map_columnProjector hμ hs,
    ← map_prodMk_orderedEigenvalues_orderedEigenprojector hμ hs]
  exact (hasLaw_map (hL.prodMk hE).aemeasurable).comp hX

end Independence

section Mean

/-- **Mean of the eigenprojectors.** Under an invariant probability law with almost surely distinct
eigenvalues, each eigenprojector has the mean `n⁻¹ I`, so an eigenvector for the `i`-th largest
eigenvalue has no preferred direction on average. -/
theorem integral_orderedEigenprojector {μ : Measure Herm} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ U : Frames ∂haarProb Frames, μ.map (selfAdjointConj U) = μ)
    (hs : ∀ᵐ A : Herm ∂μ, StrictAnti (orderedEigenvalues A)) (i : Fin n) :
    ∫ A, orderedEigenprojector A i ∂μ = (n : ℝ)⁻¹ • selfAdjointDiagonal 1 := by
  have hm (ν : Measure (Fin n → Herm)) : AEStronglyMeasurable (fun P ↦ P i) ν :=
    (measurable_pi_apply i).aestronglyMeasurable
  rw [← integral_columnProjector_haarProb (𝕜 := 𝕜) i,
    ← integral_map (φ := orderedEigenprojector) (f := fun P ↦ P i)
      measurable_orderedEigenprojector.aemeasurable (hm _),
    map_orderedEigenprojector_eq_map_columnProjector hμ hs,
    integral_map continuous_columnProjector.measurable.aemeasurable (hm _)]

end Mean

end TauCeti
