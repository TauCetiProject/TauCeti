/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
public import TauCeti.Analysis.Distribution.Flat.Simplex.Pushforward
public import TauCeti.Analysis.Distribution.Flat.Simplex.Subdivision.AffineChain
public import TauCeti.Analysis.Distribution.TestFunction.CubicalGrid
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Analysis.Distribution.Rectifiable.Integer.Parametrized
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Integrality of the currents of Lipschitz simplices and chains

The current of a Lipschitz simplex in a finite-dimensional inner product space, the pushforward of
the oriented parameter simplex, is integer-rectifiable in every codimension: it is a current
parametrized by one patch. Since its boundary is the alternating sum of the currents of its faces,
it is locally integral.

By linearity, the image of an integral affine chain under a Lipschitz map is integer-rectifiable. An
affine cycle of positive dimension in the parameter simplex bounds its cone, so its image has an
integer-rectifiable primitive with compact support, in every codimension.

For a Lipschitz map in equal Euclidean dimensions, the signed area formula identifies
the simplex current with a frame current in the fixed oriented orthonormal basis.
The integer weight counts the positive regular preimages minus the negative regular
preimages. This is the equal-dimensional case of the pushforward construction of
Federer and Fleming, *Normal and integral currents*.

In degree zero the pushforward is the point current at the image of the parameter point.

## Main results

* `Distribution.lipschitzPushforward_simplexCurrent_top_eq_frameCurrent`: the pushforward of the
  top-dimensional parameter simplex along a map Lipschitz on it is the frame current of its signed
  fibre count.
* `Distribution.lipschitzPushforward_simplexCurrent_zero_eq_coordBoxCurrent`: a degree-zero
  pushforward is the point current at the image point.
* `Distribution.isIntegerRectifiable_lipschitzPushforward_simplexCurrent`,
  `Distribution.isLocallyIntegral_lipschitzPushforward_simplexCurrent`: the current of a Lipschitz
  simplex is integer-rectifiable and locally integral.
* `Distribution.isCompactlySupportedIntegralCurrent_lipschitzPushforward_simplexCurrent`: it is a
  compactly supported integral current on every open set containing the image of the simplex.
* `TauCeti.AffineChain.isIntegerRectifiable_lipschitzPushforward_coordinateCurrent`: a Lipschitz
  image of an integral affine chain is integer-rectifiable.
* In the namespace `TauCeti.AffineChain`, a Lipschitz image of an affine cycle has a compactly
  supported integer-rectifiable primitive
  (`exists_isIntegerRectifiable_primitive_lipschitzPushforward_coordinateCurrent`) and a locally
  integral primitive on every open set
  (`exists_isLocallyIntegral_primitive_lipschitzPushforward_coordinateCurrent_comp_monoCLM`).

## References

* H. Federer, *Geometric Measure Theory*, §§4.1.15, 4.1.30.
* H. Federer and W. H. Fleming, *Normal and integral currents*, Ann. of Math. **72** (1960),
  458–520.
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

section Integrality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → V}
  {K : ℝ≥0}

/-- **The current of a Lipschitz simplex is integer-rectifiable**, in every codimension: for `f`
Lipschitz on the standard `k`-simplex, the pushforward `f_# [[Δᵏ]]` is integer-rectifiable. -/
theorem isIntegerRectifiable_lipschitzPushforward_simplexCurrent
    (hf : LipschitzOnWith K f (fullSimplex k)) :
    IsIntegerRectifiable (lipschitzPushforward (simplexCurrent k ⊤) f :
      𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  obtain ⟨g, hg, hgf⟩ := hf.extend_finite_dimension
  rw [lipschitzPushforward_congr (f' := g)
    fun x hx ↦ hgf (dsupport_simplexCurrent_subset ⊤ hx)]
  refine .of_hasSum_integral (ι := Unit) (B := fun _ ↦ fullSimplex k) (m := fun _ _ ↦ 1)
    (g := fun _ ↦ g) (fun _ ↦ (isCompact_fullSimplex k).measurableSet)
    (fun _ ↦ measurable_const) ?_ fun ω ↦ ?_
  · have hle (u : EuclideanSpace ℝ (Fin k)) : (fderiv ℝ g u).normDet ≤ _ :=
      LinearMap.normDet_le_pow_finrank_of_norm_le _ fun v ↦
        (fderiv ℝ g u).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hg) v
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, Int.cast_one, eNorm_one,
      mul_one]
    refine ne_top_of_le_ne_top ?_
      (lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (hle u))
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_fullSimplex k).measure_ne_top
  · rw [lipschitzPushforward_simplexCurrent_apply hg]
    simp

/-- **The current of a Lipschitz simplex is locally integral**, in every codimension: its boundary
is the alternating sum of the currents of its faces. -/
theorem isLocallyIntegral_lipschitzPushforward_simplexCurrent
    (hf : LipschitzOnWith K f (fullSimplex k)) :
    IsLocallyIntegral (lipschitzPushforward (simplexCurrent k ⊤) f :
      𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  cases k with
  | zero =>
    exact isLocallyIntegral_finZero_iff.2
      (isIntegerRectifiable_lipschitzPushforward_simplexCurrent hf)
  | succ k =>
    refine isLocallyIntegral_succ_iff.2
      ⟨isIntegerRectifiable_lipschitzPushforward_simplexCurrent hf, ?_⟩
    rw [lipschitzPushforward_simplexCurrent_comp_extDerivCLM hf]
    refine mem_integerRectifiableCurrents.1
      ((integerRectifiableCurrents Ω ⊤ k).sum_mem fun i _ ↦ mem_integerRectifiableCurrents.2 ?_)
    obtain ⟨L, hL⟩ :=
      (simplexMapAmbient (Fin.succAbove i)).toAffineMap.lipschitzWith_of_finiteDimensional
    have h := (isIntegerRectifiable_lipschitzPushforward_simplexCurrent (Ω := Ω)
      (hf.comp hL.lipschitzOnWith (mapsTo_simplexMapAmbient i.succAbove))).zsmul ((-1) ^ (i : ℕ))
    rw [← Int.cast_smul_eq_zsmul ℝ] at h
    simpa using h

/-- The current of a Lipschitz simplex is a compactly supported integral current on every open set
containing the image of the simplex. -/
theorem isCompactlySupportedIntegralCurrent_lipschitzPushforward_simplexCurrent
    (hf : LipschitzOnWith K f (fullSimplex k)) (hfΩ : MapsTo f (fullSimplex k) Ω) :
    IsCompactlySupportedIntegralCurrent (lipschitzPushforward (simplexCurrent k ⊤) f :
      𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  -- The support lies in the compact image of the simplex.
  have hsub := dsupport_lipschitzPushforward_simplexCurrent_subset (Ω := Ω) hf
  refine (isLocallyIntegral_lipschitzPushforward_simplexCurrent
    hf).isCompactlySupportedIntegralCurrent
    (((isCompact_fullSimplex k).image_of_continuousOn hf.continuousOn).of_isClosed_subset
      isClosed_dsupport hsub) (hsub.trans (image_subset_iff.2 hfΩ))

end Integrality

end Distribution

namespace TauCeti.AffineChain

open _root_.Convexity Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {k m : ℕ} {g : EuclideanSpace ℝ (Fin m) → V}
  {L : ℝ≥0}

local notation "B[" p "]" => StdSimplex ℝ (Fin (p + 1))
local notation "C[" p ", " q "]" => (Fin (p + 1) → B[q]) →₀ ℤ
local notation "Cur[" p "]" => 𝓓((⊤ : Opens V), V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ

/-- A Lipschitz image of an integral affine chain is integer rectifiable, in every dimension and
codimension. The map only needs to be Lipschitz on the parameter simplex. -/
theorem isIntegerRectifiable_lipschitzPushforward_coordinateCurrent
    (c : C[k, m]) (hg : LipschitzOnWith L g (fullSimplex m)) :
    IsIntegerRectifiable (lipschitzPushforward (coordinateCurrent k m c) g :
      𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  obtain ⟨f, hf, heq⟩ := hg.extend_finite_dimension
  rw [lipschitzPushforward_congr (heq.mono (dsupport_coordinateCurrent_subset c))]
  induction c using Finsupp.induction_linear with
  | zero => simp [isIntegerRectifiable_zero]
  | add c d hc hd =>
    rw [map_add, lipschitzPushforward_add (isNormal_coordinateCurrent c)
      (isNormal_coordinateCurrent d)
      (isCompact_dsupport_coordinateCurrent c) (isCompact_dsupport_coordinateCurrent d)
      (subset_univ _) (subset_univ _) hf.lipschitzOnWith univ_mem univ_mem]
    exact hc.add hd
  | single v a =>
    rw [coordinateCurrent_single, ← Int.cast_smul_eq_zsmul ℝ a, lipschitzPushforward_smul,
      lipschitzPushforward_vertexCurrent v hf.lipschitzOnWith]
    obtain ⟨K, hK⟩ := exists_lipschitzWith_coordinateAffineMap v
    convert (isIntegerRectifiable_lipschitzPushforward_simplexCurrent
      (hf.comp hK).lipschitzOnWith).zsmul a using 1
    ext ω
    simp

/-- A positive-dimensional affine cycle, mapped by a Lipschitz parametrization into a
finite-dimensional inner product space, has a compactly supported, integer-rectifiable primitive
supported in the parametrized simplex. -/
theorem exists_isIntegerRectifiable_primitive_lipschitzPushforward_coordinateCurrent
    (c : C[k + 1, m]) (hc : boundary B[m] k c = 0)
    (hg : LipschitzOnWith L g (fullSimplex m)) :
    ∃ Q : Cur[k + 2], IsIntegerRectifiable Q ∧ IsCompact (dsupport Q) ∧
      dsupport Q ⊆ g '' fullSimplex m ∧
      Q ∘L extDerivCLM = (lipschitzPushforward (coordinateCurrent (k + 1) m c) g :
        Cur[k + 1]) := by
  obtain ⟨f, hf, heq⟩ := hg.extend_finite_dimension
  let b : B[m] := StdSimplex.single (0 : Fin (m + 1))
  let c' := AffineChain.cone b (k + 1) c
  let P := coordinateCurrent (k + 2) m c'
  have hsub : dsupport (lipschitzPushforward P f : Cur[k + 2]) ⊆ f '' dsupport P :=
    dsupport_lipschitzPushforward_subset
      (isNormal_coordinateCurrent c') (isCompact_dsupport_coordinateCurrent c') (subset_univ _)
      hf.lipschitzOnWith univ_mem
  refine ⟨lipschitzPushforward P f,
    isIntegerRectifiable_lipschitzPushforward_coordinateCurrent c' hf.lipschitzOnWith,
    ((isCompact_dsupport_coordinateCurrent c').image hf.continuous).of_isClosed_subset
      isClosed_dsupport hsub, hsub.trans ?_, ?_⟩
  · rw [image_congr heq]
    exact image_mono (dsupport_coordinateCurrent_subset c')
  · rw [lipschitzPushforward_comp_extDerivCLM (isNormal_coordinateCurrent c')
      (isCompact_dsupport_coordinateCurrent c') (subset_univ _) hf.lipschitzOnWith univ_mem]
    have hP : P ∘L extDerivCLM = coordinateCurrent (k + 1) m c := by
      simp only [P, c', coordinateCurrent_comp_extDerivCLM, boundary_cone, hc, map_zero, sub_zero]
    rw [hP]
    exact (lipschitzPushforward_congr (heq.mono (dsupport_coordinateCurrent_subset c))).symm

/-- The restriction to an open set of a Lipschitz-parametrized affine cycle of positive dimension
has a locally integral primitive on that open set. -/
theorem exists_isLocallyIntegral_primitive_lipschitzPushforward_coordinateCurrent_comp_monoCLM
    (c : C[k + 1, m]) (hc : boundary B[m] k c = 0)
    (hg : LipschitzOnWith L g (fullSimplex m))
    {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : T = (lipschitzPushforward (coordinateCurrent (k + 1) m c) g :
      Cur[k + 1]) ∘L monoCLM ℝ) :
    ∃ Q : 𝓓(Ω, V [⋀^Fin (k + 2)]→L[ℝ] ℝ) →L[ℝ] ℝ,
      IsLocallyIntegral Q ∧ Q ∘L extDerivCLM = T := by
  obtain ⟨Q, hQR, -, -, hQT⟩ :=
    exists_isIntegerRectifiable_primitive_lipschitzPushforward_coordinateCurrent c hc hg
  have hd : (Q ∘L monoCLM ℝ) ∘L extDerivCLM = T := by
    rw [ContinuousLinearMap.comp_monoCLM_comp_extDerivCLM, hQT, ← hT]
  have hR : IsIntegerRectifiable T :=
    hT ▸ (isIntegerRectifiable_lipschitzPushforward_coordinateCurrent c hg).comp_monoCLM le_top
  exact ⟨Q ∘L monoCLM ℝ, isLocallyIntegral_succ_iff.mpr ⟨hQR.comp_monoCLM le_top, hd.symm ▸ hR⟩, hd⟩

end TauCeti.AffineChain
