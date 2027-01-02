/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.Eigenvalues.OrderedEigenprojector
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Topology.Order.FiniteFamily

/-!
# Conjugation-invariant laws on self-adjoint matrices: independence of the eigenprojectors

Let `μ` be a law on the self-adjoint `n × n` matrices over `ℝ` or `ℂ` which is invariant under
conjugation by orthogonal, respectively unitary, matrices. Averaging over the conjugations shows
that `μ` is the law of `U diag(λ) U⋆`, where `λ` has the law of the decreasing eigenvalue vector
under `μ` and `U` is an independent matrix with Haar probability law
(`TauCeti.map_prod_haarProb_eq_of_map_selfAdjointConj_eq`). Conversely every law of this form is
invariant (`TauCeti.forall_map_selfAdjointConj_eq_iff`). No density and no assumption on the
multiplicities of the eigenvalues is needed.

If moreover `μ`-almost every matrix has distinct eigenvalues, then the ordered family
`P₁, …, Pₙ` of its eigenprojectors (`selfAdjoint.orderedEigenprojector`) is independent of its
eigenvalues, and it has the law of the projections `uᵢ uᵢ⋆` onto the columns of a Haar distributed
matrix. This law is the same for all such `μ` and is itself invariant under conjugation. In
particular every eigenprojector has the mean `n⁻¹ I`.

Distinct eigenvalues cannot be omitted here. For `n = 2`, let `A` be `0` with probability `1 / 2`
and `U diag(1, -1) U⋆` for a Haar distributed `U` otherwise. The law of `A` is invariant, but the
eigenprojectors are `P₁ = P₂ = I` if `A = 0` and have rank one otherwise, so they determine the
eigenvalues.

## Main results

* `TauCeti.map_prod_haarProb_eq_of_map_selfAdjointConj_eq`: an invariant law is the law of
  `U diag(λ) U⋆` for independent eigenvalues `λ` and a Haar distributed `U`.
* `TauCeti.forall_map_selfAdjointConj_eq_iff`: this property characterizes the invariant laws.
* `TauCeti.map_prodMk_orderedEigenvalues_orderedEigenprojector`: the joint law of the eigenvalues
  and the eigenprojectors is a product.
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
open scoped ENNReal TauCeti.SelfAdjointMatrix

namespace TauCeti

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

local notation "Herm" => selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)
local notation "Frames" => unitaryGroup (Fin n) 𝕜

section Disintegration

/-- Integration against the law of `U diag(x) U⋆`, for a random real vector `x` and an independent
Haar distributed matrix `U`. -/
private theorem lintegral_map_prod_haarProb (ν : Measure (Fin n → ℝ)) {f : Herm → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ A, f A ∂(ν.prod (haarProb Frames)).map
        (fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1)) =
      ∫⁻ d, ∫⁻ U : Frames, f (selfAdjointConj U (selfAdjointDiagonal d)) ∂haarProb Frames ∂ν := by
  have hΦ := measurable_selfAdjointConj_selfAdjointDiagonal (n := n) (𝕜 := 𝕜)
  have hfΦ : Measurable fun p : (Fin n → ℝ) × Frames ↦
      f (selfAdjointConj p.2 (selfAdjointDiagonal p.1)) := hf.comp hΦ
  rw [lintegral_map hf hΦ, lintegral_prod _ hfΦ.aemeasurable]

/-- **An invariant law in spectral coordinates.** A law on self-adjoint matrices that is invariant
under conjugation by almost every orthogonal, respectively unitary, matrix is the law of
`U diag(λ) U⋆`, where `λ` is distributed as the decreasing eigenvalue vector and `U` is independent
of `λ` with Haar probability law. -/
theorem map_prod_haarProb_eq_of_map_selfAdjointConj_eq {μ : Measure Herm} [SFinite μ]
    (hμ : ∀ᵐ U : Frames ∂haarProb Frames, μ.map (selfAdjointConj U) = μ) :
    ((μ.map orderedEigenvalues).prod (haarProb Frames)).map
      (fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1)) = μ := by
  have hΦ := measurable_selfAdjointConj_selfAdjointDiagonal (n := n) (𝕜 := 𝕜)
  have hL : Measurable (orderedEigenvalues : Herm → Fin n → ℝ) :=
    continuous_orderedEigenvalues.measurable
  have hconj : Measurable fun q : Herm × Frames ↦ selfAdjointConj q.2 q.1 :=
    continuous_selfAdjointConj.measurable
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hfΦ : Measurable fun p : (Fin n → ℝ) × Frames ↦
      f (selfAdjointConj p.2 (selfAdjointDiagonal p.1)) := hf.comp hΦ
  calc
    _ = ∫⁻ A, ∫⁻ U, f (selfAdjointConj U (selfAdjointDiagonal (orderedEigenvalues A)))
          ∂haarProb Frames ∂μ := by
        rw [lintegral_map_prod_haarProb _ hf, lintegral_map hfΦ.lintegral_prod_right' hL]
    _ = ∫⁻ A, ∫⁻ U, f (selfAdjointConj U A) ∂haarProb Frames ∂μ := by
        refine lintegral_congr fun A ↦ ?_
        -- Haar probability absorbs the unitary matrix that diagonalizes `A`.
        obtain ⟨V, hV⟩ := exists_selfAdjointConj_diagonal A
        have hm : Measurable fun U : Frames ↦
            f (selfAdjointConj U (selfAdjointDiagonal (orderedEigenvalues A))) :=
          hfΦ.comp measurable_prodMk_left
        have h := (measurePreserving_mul_right (haarProb Frames) V).lintegral_comp hm
        simpa only [selfAdjointConj_mul_apply, ← hV] using h.symm
    _ = ∫⁻ U, ∫⁻ A, f (selfAdjointConj U A) ∂μ ∂haarProb Frames :=
        lintegral_lintegral_swap (hf.comp hconj).aemeasurable
    _ = ∫⁻ _ : Frames, ∫⁻ A, f A ∂μ ∂haarProb Frames := by
        refine lintegral_congr_ae (hμ.mono fun U hU ↦ ?_)
        simp only
        conv_rhs => rw [← hU, lintegral_map hf (selfAdjointConj U).continuous.measurable]
    _ = ∫⁻ A, f A ∂μ := by rw [lintegral_const, measure_univ, mul_one]

/-- The law of `U diag(x) U⋆`, for a random real vector `x` with any law and an independent Haar
distributed matrix `U`, is invariant under conjugation. -/
theorem map_selfAdjointConj_map_prod_haarProb (ν : Measure (Fin n → ℝ)) (W : Frames) :
    ((ν.prod (haarProb Frames)).map
      fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal (𝕜 := 𝕜) p.1)).map (selfAdjointConj W) =
      (ν.prod (haarProb Frames)).map fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1) := by
  have hW := (selfAdjointConj (𝕜 := 𝕜) W).continuous.measurable
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf hW, lintegral_map_prod_haarProb ν hf,
    lintegral_map_prod_haarProb ν (f := fun A ↦ f (selfAdjointConj W A)) (hf.comp hW)]
  refine lintegral_congr fun d ↦ ?_
  simpa only [selfAdjointConj_mul_apply] using lintegral_mul_left_eq_self
    (μ := haarProb Frames) (fun U ↦ f (selfAdjointConj U (selfAdjointDiagonal d))) W

/-- **Characterization of the invariant laws.** A law on self-adjoint matrices is invariant under
conjugation exactly when it is the law of `U diag(λ) U⋆`, where `λ` is distributed as the
decreasing eigenvalue vector and `U` is independent of `λ` with Haar probability law. -/
theorem forall_map_selfAdjointConj_eq_iff {μ : Measure Herm} [SFinite μ] :
    (∀ U : Frames, μ.map (selfAdjointConj U) = μ) ↔
      ((μ.map orderedEigenvalues).prod (haarProb Frames)).map
        (fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1)) = μ := by
  refine ⟨fun h ↦ map_prod_haarProb_eq_of_map_selfAdjointConj_eq (.of_forall h), fun h U ↦ ?_⟩
  have := map_selfAdjointConj_map_prod_haarProb (𝕜 := 𝕜) (μ.map orderedEigenvalues) U
  rwa [h] at this

end Disintegration

section Independence

/-- **Joint law of eigenvalues and eigenprojectors.** Under an invariant law with almost surely
distinct eigenvalues, the joint law of the eigenvalues and the eigenprojectors is the product of the
law of the eigenvalues and the law of the projections onto the columns of a Haar distributed
matrix. -/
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

/-- The law of the projections onto the columns of a Haar distributed matrix is invariant under
simultaneous conjugation. -/
theorem map_selfAdjointConj_map_columnProjector_haarProb (W : Frames) :
    ((haarProb Frames).map columnProjector).map (fun P i ↦ selfAdjointConj W (P i)) =
      (haarProb Frames).map (columnProjector : Frames → Fin n → Herm) := by
  have hP : Measurable (columnProjector : Frames → Fin n → Herm) :=
    continuous_columnProjector.measurable
  have hW : Measurable fun (P : Fin n → Herm) i ↦ selfAdjointConj W (P i) :=
    .of_eval fun i ↦ (selfAdjointConj W).continuous.measurable.comp (measurable_pi_apply i)
  rw [Measure.map_map hW hP]
  conv_rhs => rw [← (measurePreserving_mul_left (haarProb Frames) W).map_eq,
    Measure.map_map hP (measurable_const_mul W)]
  exact congrArg (Measure.map · _) (funext fun U ↦ funext fun i ↦ (columnProjector_mul W U i).symm)

/-- The projection onto a column of a Haar distributed `n × n` matrix has the mean `n⁻¹ I`. In terms
of entries, `E[Uₐᵢ conj(U_bᵢ)]` is `n⁻¹` if `a = b` and `0` otherwise. -/
theorem integral_columnProjector_haarProb (i : Fin n) :
    ∫ U, columnProjector U i ∂haarProb Frames = (n : ℝ)⁻¹ • selfAdjointDiagonal 1 := by
  have hint (j : Fin n) : Integrable (columnProjector · j) (haarProb Frames) :=
    ((continuous_apply j).comp continuous_columnProjector).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  -- Permuting the columns shows that the mean does not depend on `i`.
  have hperm (j : Fin n) :
      ∫ U, columnProjector U j ∂haarProb Frames = ∫ U, columnProjector U i ∂haarProb Frames := by
    rw [← integral_mul_right_eq_self _ (permutationUnitary (Equiv.swap i j))]
    simp_rw [columnProjector_mul_permutationUnitary, Equiv.swap_apply_right]
  have hsum : ∑ j, ∫ U, columnProjector U j ∂haarProb Frames =
      selfAdjointDiagonal (𝕜 := 𝕜) 1 := by
    have h (U : Frames) : ∑ j, columnProjector U j = selfAdjointDiagonal (𝕜 := 𝕜) 1 := by
      ext1
      rw [AddSubmonoidClass.coe_finsetSum, sum_coe_columnProjector]
      simp
    rw [← integral_finsetSum _ fun j _ ↦ hint j]
    simp [h]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  rw [← hsum, Finset.sum_congr rfl fun j _ ↦ hperm j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn]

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
