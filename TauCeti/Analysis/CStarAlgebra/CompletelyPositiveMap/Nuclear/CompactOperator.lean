/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
public import TauCeti.Analysis.CStarAlgebra.Ideal.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Matrix
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Compact
import TauCeti.LinearAlgebra.Basis.Basic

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
  (compactOperatorIdeal ℂ H).toNonUnitalStarSubalgebraEquiv.symm.toNonUnitalStarAlgHom.comp <|
    NonUnitalStarAlgHom.codRestrict
      (V.cornerNonUnitalStarAlgHom.comp CStarMatrix.toEuclideanCLM.toNonUnitalStarAlgHom)
      (compactOperatorIdeal ℂ H).toNonUnitalStarSubalgebra fun x ↦
        (compactOperatorIdeal ℂ H).mem_toNonUnitalStarSubalgebra.2
          (by simpa [LinearIsometry.cornerEmbedding_apply] using
            (isCompactOperator_of_locallyCompactSpace_dom
              (CStarMatrix.toEuclideanCLM x)).compression V.toContinuousLinearMap.adjoint)

private theorem coe_conjIsometry_apply {n : ℕ} (V : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H)
    (x : CStarMatrix (Fin n) (Fin n) ℂ) :
    (conjIsometry V x : H →L[ℂ] H) = V.cornerEmbedding (CStarMatrix.toEuclideanCLM x) := by
  simp [conjIsometry]

/-- Compressing a compact operator along an isometry `V` and extending by zero multiplies it on both
sides by the projection `V V†`. -/
private theorem coe_conjIsometry_compression {n : ℕ} (V : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H)
    (T : H →L[ℂ] H) :
    (conjIsometry V
        (CompletelyPositiveMap.compression (fun i ↦ V (EuclideanSpace.single i 1)) T) :
      H →L[ℂ] H) =
      T.compression (V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint) := by
  have h := CompletelyPositiveMap.toEuclideanCLM_compression V.toContinuousLinearMap T
  simp only [LinearIsometry.coe_toContinuousLinearMap] at h
  rw [coe_conjIsometry_apply, h, LinearIsometry.cornerEmbedding_compression]

/-- **The compact operators on a Hilbert space form a nuclear C⋆-algebra**: the identity of `K(H)`
is the point-norm limit of the compressions `a ↦ P a P` to finite-dimensional subspaces, which
factor through matrix algebras. -/
instance isNuclear_compactOperatorIdeal [PartialOrder (compactOperatorIdeal ℂ H)]
    [StarOrderedRing (compactOperatorIdeal ℂ H)] : IsNuclear (compactOperatorIdeal ℂ H) := by
  -- an isometry from `ℂⁿ` onto the span of each finite set, given by an orthonormal basis
  let b (s : Finset H) := stdOrthonormalBasis ℂ (Submodule.span ℂ (s : Set H))
  have hb (s : Finset H) : Orthonormal ℂ fun i ↦ (b s i : H) :=
    (b s).orthonormal.comp_linearIsometry (Submodule.span ℂ (s : Set H)).subtypeₗᵢ
  let V (s : Finset H) := (hb s).synthesisMapIsometry
  have he (s : Finset H) : Orthonormal ℂ fun i ↦ V s (EuclideanSpace.single i 1) :=
    EuclideanSpace.orthonormal_single.comp_linearIsometry (V s)
  let φ (s : Finset H) := (CompletelyPositiveMap.compression fun i ↦
    V s (EuclideanSpace.single i 1)).comp (.ofClass (compactOperatorIdeal ℂ H).starAlgHom)
  have hφ (s : Finset H) (a : compactOperatorIdeal ℂ H) : φ s a =
      CompletelyPositiveMap.compression (fun i ↦ V s (EuclideanSpace.single i 1))
        (a : H →L[ℂ] H) := by
    simp only [φ, CompletelyPositiveMap.comp_apply, CompletelyPositiveMap.coe_ofClass,
      TwoSidedIdeal.starAlgHom_apply]
  refine ⟨.of_tendsto (l := atTop) φ (fun s ↦ .ofClass (conjIsometry (V s)))
    (fun s a ↦ hφ s a ▸ CompletelyPositiveMap.norm_compression_apply_le (he s) (a : H →L[ℂ] H))
    (fun s x ↦ NonUnitalStarAlgHom.norm_apply_le (conjIsometry (V s)) x) fun a ↦ ?_⟩
  rw [CompletelyPositiveMap.id_apply, tendsto_subtype_rng]
  refine ((mem_compactOperatorIdeal.1 a.property).tendsto_starProjection_comp_comp
    tendsto_starProjection_span_finset_atTop tendsto_starProjection_span_finset_atTop).congr
      fun s ↦ ?_
  rw [hφ, CompletelyPositiveMap.coe_ofClass, coe_conjIsometry_compression,
    (hb s).synthesisMapIsometry_comp_adjoint (by simpa using (b s).toBasis.span_range_coe),
    compression_def,
    (isSelfAdjoint_starProjection _).adjoint_eq]

end TauCeti.CStarAlgebra
