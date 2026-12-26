/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.InnerProductSpace.Projection.EuclideanSpace
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density

/-!
# Schatten classes along isometries, and their finite-dimensional corners

Isometries `V : F → F'` and `W : E → E'` of Hilbert spaces embed the Schatten class `S_p(E, F)`
isometrically into `S_p(E', F')` by `X ↦ V X W†`, the operator with corner `X` that vanishes on the
orthogonal complement of the range of `W`
(`TauCeti.SchattenClass.mapLinearIsometry`). For `E` and `F` Euclidean spaces these are the
finite-dimensional corners of `S_p(E', F')`, and every finite tuple in `S_p(E', F')` is a limit of
tuples that lie in a common corner
(`TauCeti.SchattenClass.dense_setOf_exists_mapLinearIsometry`). Hence an inequality between
continuous functions of finitely many elements of `S_p` follows from the case of matrices.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public section

noncomputable section

open ContinuousLinearMap Filter
open scoped ENNReal InnerProduct Topology

namespace TauCeti.SchattenClass

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E F E' F' E'' F'' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
  [NormedAddCommGroup E''] [InnerProductSpace 𝕜 E''] [CompleteSpace E'']
  [NormedAddCommGroup F''] [InnerProductSpace 𝕜 F''] [CompleteSpace F'']

/-- Isometries `V : F → F'` and `W : E → E'` embed `S_p(E, F)` isometrically into `S_p(E', F')` by
`X ↦ V X W†`. -/
def mapLinearIsometry (V : F →ₗᵢ[𝕜] F') (W : E →ₗᵢ[𝕜] E') :
    SchattenClass 𝕜 p E F →ₗᵢ[𝕜] SchattenClass 𝕜 p E' F' where
  toLinearMap := compCompₗ V.toContinuousLinearMap (W.toContinuousLinearMap†)
  norm_map' X := by
    rw [← toReal_eNorm, ← toReal_eNorm X, enorm_eq_schattenGauge, enorm_eq_schattenGauge,
      toContinuousLinearMap_compCompₗ]
    exact congrArg ENNReal.toReal
      (schattenGauge_linearIsometry_comp_comp_adjoint p V X.toContinuousLinearMap W)

/-- The operator underlying the image of `X` is `V X W†`. -/
@[simp]
theorem toContinuousLinearMap_mapLinearIsometry (V : F →ₗᵢ[𝕜] F') (W : E →ₗᵢ[𝕜] E')
    (X : SchattenClass 𝕜 p E F) :
    (mapLinearIsometry V W X).toContinuousLinearMap =
      V.toContinuousLinearMap ∘L X.toContinuousLinearMap ∘L W.toContinuousLinearMap† :=
  toContinuousLinearMap_compCompₗ _ _ X

/-- The identities of `E` and `F` induce the identity of `S_p(E, F)`. -/
@[simp]
theorem mapLinearIsometry_id :
    mapLinearIsometry (p := p) (LinearIsometry.id : F →ₗᵢ[𝕜] F) (LinearIsometry.id : E →ₗᵢ[𝕜] E) =
      LinearIsometry.id :=
  LinearIsometry.ext fun X ↦ OperatorGauge.Carrier.ext <| by
    ext
    simp [adjoint_id]

/-- The embeddings of Schatten classes along isometries compose. -/
theorem mapLinearIsometry_comp (V' : F' →ₗᵢ[𝕜] F'') (V : F →ₗᵢ[𝕜] F') (W' : E' →ₗᵢ[𝕜] E'')
    (W : E →ₗᵢ[𝕜] E') :
    mapLinearIsometry (p := p) (V'.comp V) (W'.comp W) =
      (mapLinearIsometry V' W').comp (mapLinearIsometry V W) :=
  LinearIsometry.ext fun X ↦ OperatorGauge.Carrier.ext <| by
    have h : (W'.comp W).toContinuousLinearMap† =
        W.toContinuousLinearMap† ∘L W'.toContinuousLinearMap† := by
      rw [← adjoint_comp]
      -- The operator of a composition of isometries is by definition the composition.
      rfl
    ext
    simp [h]

/-- **Finite tuples in `S_p` are limits of tuples of matrices.** The finite tuples in `S_p(E, F)`
whose members all have the form `V Yᵢ W†`, for operators `Yᵢ` between Euclidean spaces and
isometries `V` and `W` that do not depend on `i`, are dense. -/
theorem dense_setOf_exists_mapLinearIsometry (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} :
    Dense {X : ι → SchattenClass 𝕜 p E F | ∃ (m n : ℕ) (V : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] F)
      (W : EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] E)
      (Y : ι → SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin m)) (EuclideanSpace 𝕜 (Fin n))),
        X = fun i ↦ mapLinearIsometry V W (Y i)} := by
  classical
  intro X
  -- Compress to the spans of finite sets of vectors.
  let U : Finset E × Finset F → Submodule 𝕜 E := fun s ↦ Submodule.span 𝕜 (s.1 : Set E)
  let U' : Finset E × Finset F → Submodule 𝕜 F := fun s ↦ Submodule.span 𝕜 (s.2 : Set F)
  choose m W hW using fun s ↦ (U s).exists_linearIsometry_comp_adjoint_eq_starProjection
  choose n V hV using fun s ↦ (U' s).exists_linearIsometry_comp_adjoint_eq_starProjection
  let Y (s : Finset E × Finset F) (i : ι) :
      SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin (m s))) (EuclideanSpace 𝕜 (Fin (n s))) :=
    ⟨(V s).toContinuousLinearMap† ∘L (X i).toContinuousLinearMap ∘L (W s).toContinuousLinearMap,
      mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional p _⟩
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun s i ↦ mapLinearIsometry (V s) (W s) (Y s i))
    (tendsto_pi_nhds.2 fun i ↦ ?_) (.of_forall fun s ↦ ⟨m s, n s, V s, W s, Y s, rfl⟩)
  have hfst : Tendsto (Prod.fst : Finset E × Finset F → Finset E) atTop atTop :=
    tendsto_atTop_atTop_of_monotone monotone_fst fun s ↦ ⟨(s, ∅), le_rfl⟩
  have hsnd : Tendsto (Prod.snd : Finset E × Finset F → Finset F) atTop atTop :=
    tendsto_atTop_atTop_of_monotone monotone_snd fun s ↦ ⟨(∅, s), le_rfl⟩
  have h := tendsto_schattenGauge_sub_starProjection_comp_comp p
    (X := (X i).toContinuousLinearMap) (by simpa using (X i).gauge_lt_top)
    (fun x ↦ (tendsto_starProjection_span_finset_atTop (𝕜 := 𝕜) x).comp hfst)
    (fun y ↦ (tendsto_starProjection_span_finset_atTop (𝕜 := 𝕜) y).comp hsnd)
  refine (tendsto_iff_tendsto_schattenGauge_sub p).2 (h.congr fun s ↦ ?_)
  have hcorner : (mapLinearIsometry (V s) (W s) (Y s i)).toContinuousLinearMap =
      (U' s).starProjection ∘L (X i).toContinuousLinearMap ∘L (U s).starProjection := by
    simp only [toContinuousLinearMap_mapLinearIsometry, ← hW, ← hV, Y, comp_assoc]
  rw [hcorner, ← neg_sub, ← schattenOperatorGauge_apply, OperatorGauge.map_neg,
    schattenOperatorGauge_apply]

end TauCeti.SchattenClass
