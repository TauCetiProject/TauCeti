/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Matrix
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Compact

/-!
# The compact operators form a nuclear C⋆-algebra

For every Hilbert space `H`, separable or not, the C⋆-algebra `K(H)` of compact operators
(`TauCeti.compactOperatorIdeal ℂ H`) is nuclear
(`TauCeti.CStarAlgebra.isNuclear_compactOperatorIdeal`).

Let `U` be a finite-dimensional subspace of `H` with orthogonal projection `P`. An orthonormal
basis of `U` gives an isometry `V : ℂⁿ → H` with `V V† = P`. The compression `a ↦ V† a V` from
`K(H)` to `M_n(ℂ)` and the star homomorphism `x ↦ V x V†` from `M_n(ℂ)` to `K(H)` are completely
positive contractions, and their composite is `a ↦ P a P`. The projections onto the spans of the
finite subsets of `H`, directed by inclusion, converge strongly to the identity, so
`P a P → a` in norm for compact `a` (`IsCompactOperator.tendsto_starProjection_comp_comp`).
-/

public section

open Filter Topology ContinuousLinearMap
open scoped CStarAlgebra ComplexOrder

namespace TauCeti.CStarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For an isometry `V : ℂⁿ → H`, the star homomorphism `x ↦ V x V†` from `M_n(ℂ)` to the compact
operators on `H`: extension by zero along `V`, which has finite rank. -/
private noncomputable def conjIsometry {n : ℕ} (V : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H) :
    CStarMatrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] compactOperatorIdeal ℂ H :=
  let ψ := V.cornerNonUnitalStarAlgHom.comp CStarMatrix.toEuclideanCLM.toNonUnitalStarAlgHom
  (compactOperatorIdeal ℂ H).toNonUnitalStarSubalgebraEquiv.symm.toNonUnitalStarAlgHom.comp <|
    NonUnitalStarAlgHom.codRestrict ψ _ fun x ↦
      TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _ |>.2 <| mem_compactOperatorIdeal.2 <| by
        have hψ : ψ x = V.toContinuousLinearMap ∘L
            (CStarMatrix.toEuclideanCLM x ∘L V.toContinuousLinearMap.adjoint) := by
          simp [ψ, LinearIsometry.cornerEmbedding_apply, compression_def]
        rw [hψ]
        exact ((isCompactOperator_of_locallyCompactSpace_dom _).comp_clm _).clm_comp _

private theorem coe_conjIsometry_apply {n : ℕ} (V : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H)
    (x : CStarMatrix (Fin n) (Fin n) ℂ) :
    (conjIsometry V x : H →L[ℂ] H) = V.cornerEmbedding (CStarMatrix.toEuclideanCLM x) := by
  simp [conjIsometry]

/-- **The compact operators on a Hilbert space form a nuclear C⋆-algebra**: the identity of `K(H)`
is the point-norm limit of the compressions `a ↦ P a P` to finite-dimensional subspaces, which
factor through matrix algebras. -/
instance isNuclear_compactOperatorIdeal [PartialOrder (compactOperatorIdeal ℂ H)]
    [StarOrderedRing (compactOperatorIdeal ℂ H)] : IsNuclear (compactOperatorIdeal ℂ H) := by
  let U (s : Finset H) : Submodule ℂ H := Submodule.span ℂ (s : Set H)
  -- an isometry from `ℂⁿ` onto the span of each finite set
  let V (s : Finset H) : EuclideanSpace ℂ (Fin (Module.finrank ℂ (U s))) →ₗᵢ[ℂ] H :=
    (U s).subtypeₗᵢ.comp (stdOrthonormalBasis ℂ (U s)).repr.symm.toLinearIsometry
  have hV (s : Finset H) :
      (V s).toContinuousLinearMap ∘L (V s).toContinuousLinearMap.adjoint =
        (U s).starProjection := by
    let e := (stdOrthonormalBasis ℂ (U s)).repr.symm
    have h : (V s).toContinuousLinearMap = (U s).subtypeL ∘L (e : _ →L[ℂ] U s) := by
      ext ξ
      simp [V, e]
    rw [h, adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm, Submodule.adjoint_subtypeL]
    ext ξ
    simp [e]
  -- `V s` carries the coordinate vectors to an orthonormal family, whose compression is `V† a V`
  have he (s : Finset H) : Orthonormal ℂ fun i ↦ V s (EuclideanSpace.single i 1) :=
    EuclideanSpace.orthonormal_single.comp_linearIsometry (V s)
  refine ⟨.of_tendsto (l := atTop)
    (fun s ↦ (CompletelyPositiveMap.compression fun i ↦ V s (EuclideanSpace.single i 1)).comp
      (.ofClass (compactOperatorIdeal ℂ H).starAlgHom))
    (fun s ↦ .ofClass (conjIsometry (V s)))
    (fun s a ↦ CompletelyPositiveMap.norm_compression_apply_le (he s) _)
    (fun s ↦ NonUnitalStarAlgHom.norm_apply_le (conjIsometry (V s))) fun a ↦ ?_⟩
  rw [CompletelyPositiveMap.id_apply, tendsto_subtype_rng]
  refine ((mem_compactOperatorIdeal.1 a.property).tendsto_starProjection_comp_comp
    tendsto_starProjection_span_finset_atTop tendsto_starProjection_span_finset_atTop).congr
      fun s ↦ ?_
  have hcomp := CompletelyPositiveMap.toEuclideanCLM_compression (V s).toContinuousLinearMap
    (a : H →L[ℂ] H)
  simp only [LinearIsometry.coe_toContinuousLinearMap] at hcomp
  rw [CompletelyPositiveMap.coe_ofClass, coe_conjIsometry_apply, CompletelyPositiveMap.comp_apply,
    CompletelyPositiveMap.coe_ofClass, TwoSidedIdeal.starAlgHom_apply, hcomp,
    LinearIsometry.cornerEmbedding_compression, hV, compression_def,
    (isSelfAdjoint_starProjection (U s)).adjoint_eq]

end TauCeti.CStarAlgebra
