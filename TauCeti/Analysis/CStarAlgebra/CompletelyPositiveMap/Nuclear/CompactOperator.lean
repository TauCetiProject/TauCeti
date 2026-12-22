/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# The compact operators form a nuclear C⋆-algebra

For every Hilbert space `H`, separable or not, the C⋆-algebra `K(H)` of compact operators
(`TauCeti.compactOperatorIdeal ℂ H`) is nuclear (`TauCeti.CStarAlgebra.isNuclear_compactOperator`).

Let `U` be a finite-dimensional subspace of `H` with orthogonal projection `P`. An orthonormal
basis of `U` gives an isometry `V : ℂⁿ → H` with `V V† = P`. The compression `a ↦ V† a V` from
`K(H)` to `M_n(ℂ)` and the star homomorphism `x ↦ V x V†` from `M_n(ℂ)` to `K(H)` are completely
positive contractions, and their composite is `a ↦ P a P`. The projections onto the spans of the
finite subsets of `H`, directed by inclusion, converge strongly to the identity, so
`P a P → a` in norm for compact `a`
(`TauCeti.tendsto_starProjection_span_comp_comp_of_isCompactOperator`).
-/

public section

open Filter Topology ContinuousLinearMap
open scoped CStarAlgebra ComplexOrder

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a compact operator `T` on a Hilbert space, the compressions `P T P` to the spans of the
finite subsets of the space, directed by inclusion, converge to `T` in norm. -/
theorem tendsto_starProjection_span_comp_comp_of_isCompactOperator {T : H →L[ℂ] H}
    (hT : IsCompactOperator T) :
    Tendsto (fun s : Finset H ↦ (Submodule.span ℂ (s : Set H)).starProjection ∘L T ∘L
      (Submodule.span ℂ (s : Set H)).starProjection) atTop (𝓝 T) := by
  let P (s : Finset H) : H →L[ℂ] H := (Submodule.span ℂ (s : Set H)).starProjection
  have hP (s : Finset H) : ‖P s‖ ≤ 1 := Submodule.starProjection_norm_le _
  have hPs (s : Finset H) : star (P s) = P s :=
    (isSelfAdjoint_starProjection _).star_eq
  -- `P S → S` in norm for compact `S`.
  have key {S : H →L[ℂ] H} (hS : IsCompactOperator S) :
      Tendsto (fun s ↦ ‖P s * S - S‖) atTop (𝓝 0) := by
    have h := tendsto_comp_zero_of_isCompactOperator (l := atTop) (A := fun s ↦ P s - 1) (C := 2)
      (fun s ↦ (norm_sub_le _ _).trans <|
        (add_le_add (hP s) ContinuousLinearMap.norm_id_le).trans_eq one_add_one_eq_two)
      (fun x ↦ by
        simpa using (tendsto_starProjection_span_finset_atTop (𝕜 := ℂ) x).sub_const x) S hS
    simpa [← mul_def, sub_mul] using h.norm
  have hT' : IsCompactOperator (star T : H →L[ℂ] H) := mem_compactOperatorIdeal.1
    ((compactOperatorIdeal ℂ H).star_mem_of_isClosed (mem_compactOperatorIdeal.2 hT))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
    (by simpa using (key hT').add (key hT))
  have hsplit : P s ∘L T ∘L P s - T = P s * star (P s * star T - star T) + (P s * T - T) := by
    rw [star_sub, star_mul, star_star, hPs, mul_sub]
    simp [mul_def]
  calc ‖P s ∘L T ∘L P s - T‖ ≤ ‖P s‖ * ‖P s * star T - star T‖ + ‖P s * T - T‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact (norm_mul_le _ _).trans_eq (by rw [norm_star])
    _ ≤ ‖P s * star T - star T‖ + ‖P s * T - T‖ := by
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) (hP s)

namespace CStarAlgebra

/-- For an isometry `V : ℂⁿ → H`, the star homomorphism `x ↦ V x V†` from `M_n(ℂ)` to the compact
operators on `H`. -/
private noncomputable def conjIsometry {n : ℕ} (V : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H) :
    CStarMatrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] compactOperatorIdeal ℂ H where
  toFun x := ⟨V.toContinuousLinearMap ∘L CStarMatrix.toEuclideanCLM x ∘L
    V.toContinuousLinearMap.adjoint, mem_compactOperatorIdeal.2 <|
      ((isCompactOperator_of_locallyCompactSpace_dom _).comp_clm _).clm_comp _⟩
  map_smul' c x := Subtype.ext <| by simp
  map_zero' := Subtype.ext <| by simp
  map_add' x y := Subtype.ext <| by simp
  map_mul' x y := Subtype.ext <| by
    have hV (η : EuclideanSpace ℂ (Fin n)) : V.toContinuousLinearMap.adjoint (V η) = η :=
      congrArg (fun T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) ↦ T η)
        (V.toContinuousLinearMap.isometry_iff_adjoint_comp_self.1 V.isometry)
    ext ξ
    simp [hV]
  map_star' x := Subtype.ext <| by
    simp only [TwoSidedIdeal.coe_star, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]
    rw [map_star, star_eq_adjoint]

/-- For an isometry `V : ℂⁿ → H`, the compression `a ↦ V† a V` from the compact operators on `H` to
`M_n(ℂ)`. -/
private noncomputable def compressIsometry [PartialOrder (compactOperatorIdeal ℂ H)]
    [StarOrderedRing (compactOperatorIdeal ℂ H)] {n : ℕ}
    (V : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H) :
    compactOperatorIdeal ℂ H →CP CStarMatrix (Fin n) (Fin n) ℂ :=
  (CompletelyPositiveMap.ofClass (CStarMatrix.toEuclideanCLM (n := Fin n)).symm).comp
    (V.toContinuousLinearMap.conjAdjoint.comp
      (CompletelyPositiveMap.ofClass (compactOperatorIdeal ℂ H).starAlgHom))

private theorem toEuclideanCLM_compressIsometry [PartialOrder (compactOperatorIdeal ℂ H)]
    [StarOrderedRing (compactOperatorIdeal ℂ H)] {n : ℕ}
    (V : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H) (a : compactOperatorIdeal ℂ H) :
    CStarMatrix.toEuclideanCLM (compressIsometry V a) =
      V.toContinuousLinearMap.adjoint ∘L (a : H →L[ℂ] H) ∘L V.toContinuousLinearMap := by
  simp [compressIsometry]

private theorem norm_compressIsometry_le [PartialOrder (compactOperatorIdeal ℂ H)]
    [StarOrderedRing (compactOperatorIdeal ℂ H)] {n : ℕ}
    (V : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H) (a : compactOperatorIdeal ℂ H) :
    ‖compressIsometry V a‖ ≤ ‖a‖ := by
  have hV : ‖V.toContinuousLinearMap‖ ≤ 1 := V.norm_toContinuousLinearMap_le
  rw [← CStarMatrix.norm_toEuclideanCLM, toEuclideanCLM_compressIsometry]
  calc _ ≤ ‖V.toContinuousLinearMap.adjoint‖ *
        (‖(a : H →L[ℂ] H)‖ * ‖V.toContinuousLinearMap‖) := by
        refine (opNorm_comp_le _ _).trans ?_
        gcongr
        exact opNorm_comp_le _ _
    _ ≤ 1 * (‖(a : H →L[ℂ] H)‖ * 1) := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
    _ = ‖a‖ := by simp

private theorem coe_conjIsometry_compressIsometry [PartialOrder (compactOperatorIdeal ℂ H)]
    [StarOrderedRing (compactOperatorIdeal ℂ H)] {n : ℕ}
    (V : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H) (a : compactOperatorIdeal ℂ H) :
    (conjIsometry V (compressIsometry V a) : H →L[ℂ] H) =
      (V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint) ∘L (a : H →L[ℂ] H) ∘L
        (V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint) := by
  change V.toContinuousLinearMap ∘L CStarMatrix.toEuclideanCLM (compressIsometry V a) ∘L
    V.toContinuousLinearMap.adjoint = _
  rw [toEuclideanCLM_compressIsometry]
  simp only [comp_assoc]

/-- **The compact operators on a Hilbert space form a nuclear C⋆-algebra**: the identity of `K(H)`
is the point-norm limit of the compressions `a ↦ P a P` to finite-dimensional subspaces, which
factor through matrix algebras. -/
instance isNuclear_compactOperator [PartialOrder (compactOperatorIdeal ℂ H)]
    [StarOrderedRing (compactOperatorIdeal ℂ H)] : IsNuclear (compactOperatorIdeal ℂ H) := by
  refine ⟨CompletelyPositiveMap.isNuclearContraction_iff.2 fun F ε hε ↦ ?_⟩
  have hev : ∀ᶠ s : Finset H in atTop, ∀ a ∈ F,
      ‖(Submodule.span ℂ (s : Set H)).starProjection ∘L (a : H →L[ℂ] H) ∘L
        (Submodule.span ℂ (s : Set H)).starProjection - a‖ < ε := by
    refine (Finset.eventually_all F).2 fun a _ ↦ ?_
    have h := tendsto_starProjection_span_comp_comp_of_isCompactOperator
      (mem_compactOperatorIdeal.1 a.property)
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 h ε hε
  obtain ⟨s, hs⟩ := hev.exists
  let U : Submodule ℂ H := Submodule.span ℂ (s : Set H)
  let V : EuclideanSpace ℂ (Fin (Module.finrank ℂ U)) →ₗᵢ[ℂ] H :=
    U.subtypeₗᵢ.comp (stdOrthonormalBasis ℂ U).repr.symm.toLinearIsometry
  have hV : V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint = U.starProjection := by
    let e := (stdOrthonormalBasis ℂ U).repr.symm
    have h : V.toContinuousLinearMap = U.subtypeL ∘L (e : _ →L[ℂ] U) := rfl
    rw [h, adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm, Submodule.adjoint_subtypeL]
    ext ξ
    simp [e]
  refine ⟨_, compressIsometry V, CompletelyPositiveMap.ofClass (conjIsometry V),
    norm_compressIsometry_le V, NonUnitalStarAlgHom.norm_apply_le (conjIsometry V),
    fun a ha ↦ ?_⟩
  refine lt_of_eq_of_lt ?_ (hs a ha)
  rw [CompletelyPositiveMap.id_apply, ← hV, ← coe_conjIsometry_compressIsometry]
  rfl

end CStarAlgebra

end TauCeti
