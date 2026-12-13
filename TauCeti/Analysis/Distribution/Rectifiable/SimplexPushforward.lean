/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
public import TauCeti.Analysis.Distribution.Flat.Simplex.Pushforward
public import TauCeti.Analysis.Distribution.TestFunction.CubicalGrid
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Analysis.Distribution.Rectifiable.CubicalGrid
import TauCeti.Analysis.Distribution.Flat.Simplex.Boundary
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Integrality of Lipschitz simplex currents in low and top dimension

For a Lipschitz map in equal Euclidean dimensions, the signed area formula identifies
the simplex current with a frame current in the fixed oriented orthonormal basis.
The integer weight counts the positive regular preimages minus the negative regular
preimages. This is the equal-dimensional case of the pushforward construction of
Federer and Fleming, *Normal and integral currents*.

In degree zero the pushforward is the point current at the image of the parameter point, and on
the Euclidean line an edge together with its two point faces is integral.

## Main results

* `Distribution.lipschitzPushforward_simplexCurrent_top_eq_frameCurrent`: the pushforward of the
  top-dimensional parameter simplex along a map Lipschitz on it is the frame current of its signed
  fibre count.
* `Distribution.isIntegerRectifiable_lipschitzPushforward_simplexCurrent_top`: such a pushforward
  is integer rectifiable.
* `Distribution.lipschitzPushforward_simplexCurrent_zero_eq_coordBoxCurrent`: a degree-zero
  pushforward is the point current at the image point.
* `Distribution.isIntegerRectifiable_lipschitzPushforward_simplexCurrent_zero`: it is integer
  rectifiable.
* `Distribution.isLocallyIntegral_lipschitzPushforward_simplexCurrent_one`: a Lipschitz edge in a
  Euclidean line is locally integral.
* `Distribution.isCompactlySupportedIntegralCurrent_lipschitzPushforward_simplexCurrent_one`: such
  an edge is a compactly supported integral current when its image lies in the target open set.
-/

public noncomputable section

open MeasureTheory Filter Set TopologicalSpace TauCeti TestFunction Module ContinuousLinearMap
open scoped ENNReal NNReal Distributions BoundedContinuousFunction

namespace Distribution

variable {p : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin p))}
  {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {K : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin p)

/-- The frame-current formula of
`Distribution.lipschitzPushforward_simplexCurrent_top_eq_frameCurrent` for a globally Lipschitz
map. -/
private theorem lipschitzPushforward_simplexCurrent_top_eq_frameCurrent_of_lipschitzWith
    (hf : LipschitzWith K f) :
    (lipschitzPushforward (simplexCurrent p ⊤) f : 𝓓(Ω, E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      frameCurrent (fun y ↦ (signedFiberCount f (fullSimplex p) y : ℝ))
        (fun _ ↦ EuclideanSpace.basisFun (Fin p) ℝ) := by
  have hs := (isCompact_fullSimplex p).measurableSet.nullMeasurableSet (μ := volume)
  have hvol := (isCompact_fullSimplex p).measure_lt_top (μ := volume)
  have hμp := EuclideanSpace.euclideanHausdorffMeasure_eq_volume p
  let b := EuclideanSpace.basisFun (Fin p) ℝ
  have hθ : LocallyIntegrableOn (fun y ↦ (signedFiberCount f (fullSimplex p) y : ℝ)) Ω μHE[p] := by
    rw [hμp]
    exact (hf.lipschitzOnWith.integrable_signedFiberCount hs hvol
      ).locallyIntegrable.locallyIntegrableOn _
  ext ω
  let g : E → ℝ := fun y ↦ ω y b
  have hg : Continuous g := ω.continuous.eval continuous_const
  have hB (x : E) : ‖g x‖ ≤ ‖ω.toBoundedContinuousFunction‖ := by
    have hω := ω.toBoundedContinuousFunction.norm_coe_le_norm x
    rw [TestFunction.coe_toBoundedContinuousFunction] at hω
    refine ((ω x).le_opNorm_mul_prod_of_le (b := fun _ ↦ (1 : ℝ))
      (fun i ↦ (b.orthonormal.norm_eq_one i).le)).trans ?_
    rwa [Finset.prod_const_one, mul_one]
  rw [lipschitzPushforward_simplexCurrent_apply hf, frameCurrent_apply hθ measurable_const
    (fun _ _ ↦ b.orthonormal), hμp]
  -- Evaluating a top-degree form on the image of a basis multiplies by the determinant;
  -- `ContinuousLinearMap.det` abbreviates the determinant of the underlying linear map.
  have heq (x : E) : ω (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin p) ℝ) =
      (fderiv ℝ f x).det • g (f x) := by
    have h := ContinuousAlternatingMap.compContinuousLinearMap_apply_basis (ω (f x)) b.toBasis
      (fderiv ℝ f x)
    rwa [ContinuousAlternatingMap.compContinuousLinearMap_apply, OrthonormalBasis.coe_toBasis,
      ← smul_eq_mul] at h
  simp_rw [heq]
  exact setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul hs
    hg.aestronglyMeasurable (hf.lipschitzOnWith.integrableOn_det_fderiv_smul_comp_of_bound
      isOpen_univ (subset_univ _) hvol.ne (hg.comp hf.continuous).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hB (f x)))

/-- **Signed multiplicity of a top-dimensional Lipschitz simplex.** For a map in equal Euclidean
dimensions that is Lipschitz on the parameter simplex, the pushforward of the oriented parameter
simplex is the frame current, in the standard oriented orthonormal basis, of the signed fibre count
of the simplex: the number of positive regular preimages in the simplex minus the number of negative
regular preimages. -/
theorem lipschitzPushforward_simplexCurrent_top_eq_frameCurrent
    (hf : LipschitzOnWith K f (fullSimplex p)) :
    (lipschitzPushforward (simplexCurrent p ⊤) f : 𝓓(Ω, E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      frameCurrent (fun y ↦ (signedFiberCount f (fullSimplex p) y : ℝ))
        (fun _ ↦ EuclideanSpace.basisFun (Fin p) ℝ) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_finite_dimension
  have hs := (isCompact_fullSimplex p).measurableSet.nullMeasurableSet (μ := volume)
  have hvol := (isCompact_fullSimplex p).measure_lt_top (μ := volume)
  have hμp := EuclideanSpace.euclideanHausdorffMeasure_eq_volume p
  have hb := (EuclideanSpace.basisFun (Fin p) ℝ).orthonormal
  -- The signed fibre counts of `f` and of its Lipschitz extension `g` agree almost everywhere.
  have hae := signedFiberCount_ae_eq_of_eqOn (volume_fullSimplex_diff_interior p) hfg
  have hgi := hg.lipschitzOnWith.integrable_signedFiberCount hs hvol
  rw [lipschitzPushforward_congr (hfg.mono (dsupport_simplexCurrent_subset _)),
    lipschitzPushforward_simplexCurrent_top_eq_frameCurrent_of_lipschitzWith hg]
  refine frameCurrent_eq_of_ae ?_ measurable_const (fun _ _ ↦ hb) ?_ measurable_const
    (fun _ _ ↦ hb) ?_ <;> rw [hμp]
  · exact hgi.locallyIntegrable.locallyIntegrableOn _
  · exact (hgi.congr (hae.mono fun _ hy ↦ congrArg (Int.cast : ℤ → ℝ) hy.symm)
      ).locallyIntegrable.locallyIntegrableOn _
  · exact hae.mono fun y hy _ _ ↦ by rw [hy]

/-- A top-dimensional Lipschitz simplex in Euclidean space defines an integer-rectifiable
current by pushing forward the current of the oriented parameter simplex. -/
theorem isIntegerRectifiable_lipschitzPushforward_simplexCurrent_top
    (hf : LipschitzOnWith K f (fullSimplex p)) :
    IsIntegerRectifiable (lipschitzPushforward (simplexCurrent p ⊤) f :
      𝓓(Ω, E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  have hs := (isCompact_fullSimplex p).measurableSet
  rw [lipschitzPushforward_simplexCurrent_top_eq_frameCurrent hf]
  refine isIntegerRectifiable_frameCurrent_of_sub_mem_span
    (EuclideanSpace.basisFun (Fin p) ℝ).orthonormal 0 (measurable_signedFiberCount hs)
      ((EuclideanSpace.euclideanHausdorffMeasure_eq_volume p).symm ▸
        (hf.integrable_signedFiberCount hs.nullMeasurableSet
          (isCompact_fullSimplex p).measure_lt_top).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ ?_)
  rw [← OrthonormalBasis.coe_toBasis, Basis.span_eq]
  exact Submodule.mem_top

/-- The pushforward of a zero-dimensional simplex along any map is the point current at the image
of the unique parameter point. -/
@[simp]
theorem lipschitzPushforward_simplexCurrent_zero_eq_coordBoxCurrent {n : ℕ}
    {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (u : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin n)) :
    (lipschitzPushforward (simplexCurrent 0 ⊤) u :
      𝓓(Ω', EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      coordBoxCurrent Function.Embedding.ofIsEmpty (u 0) 0 Ω' := by
  have hu : LipschitzWith 0 u := fun x y ↦ by
    rw [Subsingleton.elim y x, edist_self]
    simp
  ext ω
  rw [lipschitzPushforward_simplexCurrent_apply hu, coordBoxCurrent_apply_finZero,
    fullSimplex_zero_eq_univ, Measure.restrict_univ, volume_euclideanSpace_eq_dirac]
  simp [Subsingleton.elim (fderiv ℝ u 0 ∘ EuclideanSpace.basisFun (Fin 0) ℝ) ![]]

/-- The pushforward of a zero-dimensional simplex is an integer-rectifiable point current. -/
theorem isIntegerRectifiable_lipschitzPushforward_simplexCurrent_zero {n : ℕ}
    {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (u : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin n)) :
    IsIntegerRectifiable
      (lipschitzPushforward (simplexCurrent 0 ⊤) u :
        𝓓(Ω', EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  rw [lipschitzPushforward_simplexCurrent_zero_eq_coordBoxCurrent]
  exact isIntegerRectifiable_coordBoxCurrent _ _ _ _

/-- On a Euclidean line a Lipschitz edge and its two signed point faces are locally integral. -/
theorem isLocallyIntegral_lipschitzPushforward_simplexCurrent_one
    {Ω' : Opens (EuclideanSpace ℝ (Fin 1))}
    {u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (fullSimplex 1)) :
    IsLocallyIntegral
      (lipschitzPushforward (simplexCurrent 1 ⊤) u :
        𝓓(Ω', EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  rw [isLocallyIntegral_succ_iff]
  refine ⟨isIntegerRectifiable_lipschitzPushforward_simplexCurrent_top hu, ?_⟩
  -- The boundary is the first vertex minus the second.
  rw [lipschitzPushforward_simplexCurrent_comp_extDerivCLM hu, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul ℝ (M := 𝓓(Ω', EuclideanSpace ℝ (Fin 1) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ)]
  exact (isIntegerRectifiable_lipschitzPushforward_simplexCurrent_zero _).add
    (isIntegerRectifiable_lipschitzPushforward_simplexCurrent_zero _).neg

/-- A Lipschitz edge in a Euclidean line has compact integral pushforward when its image is
contained in the target open set. -/
theorem isCompactlySupportedIntegralCurrent_lipschitzPushforward_simplexCurrent_one
    {Ω' : Opens (EuclideanSpace ℝ (Fin 1))}
    {u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (fullSimplex 1)) (huΩ : MapsTo u (fullSimplex 1) Ω') :
    IsCompactlySupportedIntegralCurrent
      (lipschitzPushforward (simplexCurrent 1 ⊤) u :
        𝓓(Ω', EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  -- The support lies in the image of the simplex, bounded through a Lipschitz extension `g`.
  obtain ⟨g, hg, hgu⟩ := hu.extend_finite_dimension
  have hsub := (dsupport_lipschitzPushforward_subset (Ω' := Ω')
    (isNormal_simplexCurrent 1 ⊤) (isCompact_dsupport_simplexCurrent 1)
    (by simp) hg.lipschitzOnWith univ_mem).trans
      (image_mono (dsupport_simplexCurrent_subset _))
  rw [← lipschitzPushforward_congr (hgu.mono (dsupport_simplexCurrent_subset _))] at hsub
  refine (isLocallyIntegral_lipschitzPushforward_simplexCurrent_one
    (Ω' := Ω') hu).isCompactlySupportedIntegralCurrent ?_ ?_
  · exact IsCompact.of_isClosed_subset
      ((isCompact_fullSimplex 1).image_of_continuousOn hg.continuous.continuousOn)
      isClosed_dsupport hsub
  · exact hsub.trans (image_subset_iff.2 (huΩ.congr hgu))

end Distribution
