/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.GL2.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.KType
public import TauCeti.Geometry.Lie.Adjoint.Units.GeneralLinear
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal
public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.GKModule
public import TauCeti.RepresentationTheory.GKModule.Globalization
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.GL2.Derivative
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.GL2.KType
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Exponential.Matrix.Basic
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo.Circle
import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal.FinTwo
import TauCeti.RepresentationTheory.Compact.GFiniteDensity
import TauCeti.RepresentationTheory.Continuous.RotationWeight.Finite
import TauCeti.RepresentationTheory.Continuous.RotationWeight.Smooth
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.Topology.Algebra.Matrix.OrthogonalGroup.GeneralLinearGroup
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The representation `D_n(μ)` of `GL(2, ℝ)` globalizes the `(𝔤, K)`-module `D_n(μ)`

For `n ≥ 2` and `μ : ℂ` there are two models of the discrete series `D_n(μ)`: the representation
`TauCeti.gl2DiscreteSeries n μ` of `GL(2, ℝ)` on a Hilbert space, induced from the holomorphic
discrete series on the weighted Bergman space `A²_n`, and the irreducible `(𝔤𝔩₂(ℂ), O(2))`-module
`TauCeti.discreteSeriesGKModule n μ`, spanned by weight vectors `v_ℓ` with `|ℓ| ≥ n` and
`ℓ ≡ n mod 2`. This file identifies the module with the space of `O(2)`-finite vectors of the
representation, with the derived action of the Lie algebra `𝔤𝔩₂(ℝ)`.

## Main definitions

* `TauCeti.discreteSeriesGlobalizationMap hn μ`: the `O(2)`-equivariant map from the module
  `D_n(μ)` to the space of the representation `D_n(μ)`. A vector of the induced representation is
  determined by its values at `1` and `J = diag(-1, 1)`; the vector `v_{-(n + 2 j)}` goes to the one
  with values `e_j = (z - i) ^ j / (z + i) ^ (n + j)` and `0`, and equivariance under `J` gives the
  image of `v_{n + 2 j}`.

## Main results

* `TauCeti.isGlobalization_discreteSeriesGKModule`: **the representation `D_n(μ)` is a globalization
  of the `(𝔤, K)`-module `D_n(μ)`**, for every `n ≥ 2` and every `μ`.

## Implementation notes

The Lie group structure on `GL(2, ℝ)` is the one of the units of the normed algebra of matrices, for
the `ℓ²` operator norm, as in `TauCeti.Lie.groupLieAlgebraGLInclusion`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §§1 and 4.1.
-/

public section

noncomputable section

open Complex ContRepresentation
open Matrix hiding J det_J
open UpperHalfPlane (J J_notMem_glPos J_sq det_J val_J)
open Matrix.SpecialLinearGroup (mapGL rotation)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open CompactWeightModule

variable {n : ℕ} {μ : ℂ}

/-! ### The component on the upper half-plane -/

open scoped Classical in
/-- The value at `1` of the globalization map: `v_{-(n + 2 j)}` goes to `e_j`, and the other weight
vectors go to `0`. -/
private def holomorphicPart (hn : 2 ≤ n) (μ : ℂ) :
    CompactWeightModule (n : ℂ) μ →ₗ[ℂ] discreteSeriesSpace n :=
  (weightBasis (n : ℂ) μ).constr ℂ fun ℓ ↦
    if ℓ ∈ negativeDiscreteSeriesWeights n then
      discreteSeriesWeightVector hn ((-ℓ - n) / 2).toNat else 0

private theorem holomorphicPart_weightVector_neg (hn : 2 ≤ n) (j : ℕ) :
    holomorphicPart hn μ (weightVector (n : ℂ) μ (-(n + 2 * j))) =
      discreteSeriesWeightVector hn j := by
  rw [holomorphicPart, constr_weightVector,
    ite_eq_left (mem_negativeDiscreteSeriesWeights_iff_exists.2 ⟨j, rfl⟩)]
  congr 1
  omega

private theorem holomorphicPart_weightVector_of_notMem (hn : 2 ≤ n) {ℓ : ℤ}
    (hℓ : ℓ ∉ negativeDiscreteSeriesWeights n) :
    holomorphicPart hn μ (weightVector (n : ℂ) μ ℓ) = 0 := by
  rw [holomorphicPart, constr_weightVector, ite_eq_right hℓ]

/-- The value at `1` is equivariant under the rotations. -/
private theorem holomorphicPart_orthogonalRep_orthogonalRotation (hn : 2 ≤ n) (θ : ℝ)
    (v : CompactWeightModule (n : ℂ) μ) :
    holomorphicPart hn μ (orthogonalRep (n : ℂ) μ (orthogonalRotation θ) v) =
      holomorphicDiscreteSeries n (rotation θ) (holomorphicPart hn μ v) := by
  have h : holomorphicPart hn μ ∘ₗ orthogonalRep (n : ℂ) μ (orthogonalRotation θ) =
      (holomorphicDiscreteSeries n (rotation θ)).toLinearEquiv.toLinearMap ∘ₗ
        holomorphicPart hn μ := by
    refine (weightBasis (n : ℂ) μ).ext fun ℓ ↦ ?_
    have hrep : orthogonalRep (n : ℂ) μ (orthogonalRotation θ) (weightVector (n : ℂ) μ ℓ) =
        exp (θ * I) ^ ℓ • weightVector (n : ℂ) μ ℓ := by
      simp [orthogonalSign_of_det_eq_one (det_orthogonalRotation θ)]
    simp only [weightBasis_apply, LinearMap.coe_comp, Function.comp_apply, hrep, map_smul]
    by_cases hℓ : ℓ ∈ negativeDiscreteSeriesWeights n
    · obtain ⟨j, rfl⟩ := mem_negativeDiscreteSeriesWeights_iff_exists.1 hℓ
      rw [holomorphicPart_weightVector_neg]
      refine Eq.trans ?_
        (holomorphicDiscreteSeries_rotation_discreteSeriesWeightVector hn j θ).symm
      rw [← exp_intCast_mul]
      congr 2
      push_cast
      ring
    · rw [holomorphicPart_weightVector_of_notMem hn hℓ, smul_zero, map_zero]
  exact congr($h v)

/-- **The derivative of the value at `1`.** For a curve `m` in `GL(2, ℝ)⁺` with `m 0 = 1` and
derivative `X` at `0`, and a vector `v` of the module `D_n(μ)` with value `u` at `1`, the derivative
of `det(m t) ^ (μ / 2) (m t • u)` at `0` is the value at `1` of `⁅X, v⁆`. -/
private theorem hasDerivAt_representative_holomorphicPart (hn : 2 ≤ n)
    {m : ℝ → GL(2, ℝ)⁺} (h0 : m 0 = 1) {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hm : ∀ i k, HasDerivAt (fun t ↦ (m t : GL (Fin 2) ℝ) i k) (X i k) 0) (τ : UpperHalfPlane)
    {v : CompactWeightModule (n : ℂ) μ} (hv : v ∈ discreteSeries n μ) :
    HasDerivAt (fun t ↦ (((m t : GL (Fin 2) ℝ).det : ℝ) : ℂ) ^ (μ / 2) *
        WeightedBergmanSpace.representative
          (gl2PosDiscreteSeries n (m t) (holomorphicPart hn μ v)) τ)
      (WeightedBergmanSpace.representative
        (holomorphicPart hn μ ⁅X.map (algebraMap ℝ ℂ), v⁆) τ) 0 := by
  have hτ := mem_upperHalfPlaneOpens.2 τ.im_pos
  simp only [← WeightedBergmanSpace.evalCLM_apply hτ]
  -- it suffices to treat the weight vectors
  suffices H : ∀ ℓ ∈ discreteSeriesWeights n,
      HasDerivAt (fun t ↦ (((m t : GL (Fin 2) ℝ).det : ℝ) : ℂ) ^ (μ / 2) *
        WeightedBergmanSpace.evalCLM hτ
          (gl2PosDiscreteSeries n (m t) (holomorphicPart hn μ (weightVector (n : ℂ) μ ℓ))))
        (WeightedBergmanSpace.evalCLM hτ
          (holomorphicPart hn μ ⁅X.map (algebraMap ℝ ℂ), weightVector (n : ℂ) μ ℓ⁆)) 0 by
    rw [← sum_smul_weightVector v]
    simp only [lie_sum, lie_smul, map_sum, map_smul, Finset.mul_sum, smul_eq_mul]
    refine HasDerivAt.fun_sum fun ℓ hℓ ↦ ?_
    refine ((H ℓ (mem_discreteSeriesWeights_of_equivFinsupp_ne_zero hv
      (Finsupp.mem_support_iff.1 hℓ))).const_mul (equivFinsupp (n : ℂ) μ v ℓ)).congr_of_eventuallyEq
      (.of_forall fun t ↦ ?_)
    ring
  intro ℓ hℓ
  rw [discreteSeriesWeights_eq_union, Set.mem_union, or_comm] at hℓ
  rcases hℓ with hℓ | hℓ
  · obtain ⟨j, rfl⟩ := mem_negativeDiscreteSeriesWeights_iff_exists.1 hℓ
    have hdown : ((-(n + 2 * j) : ℤ) : ℤ) - 2 = -(n + 2 * (j + 1 : ℕ)) := by push_cast; ring
    have h := hasDerivAt_cpow_det_mul_representative_gl2PosDiscreteSeries_discreteSeriesWeightVector
      hn j μ h0 hm τ
    simp only [← WeightedBergmanSpace.evalCLM_apply hτ] at h
    rw [holomorphicPart_weightVector_neg]
    refine h.congr_deriv ?_
    rw [lie_weightVector, hdown]
    simp only [map_add, map_smul, smul_eq_mul, holomorphicPart_weightVector_neg]
    rcases j with - | j
    · push_cast
      simp only [mul_zero, add_zero, zero_mul, add_neg_cancel, zero_div,
        sub_zero]
      ring
    · have hup : ((-(n + 2 * (j + 1 : ℕ)) : ℤ) : ℤ) + 2 = -(n + 2 * j) := by push_cast; ring
      rw [hup, holomorphicPart_weightVector_neg, Nat.add_sub_cancel]
      push_cast
      ring
  · -- all the weights that occur are greater than `-n`
    have hnot {l : ℤ} (hl : ℓ - 2 ≤ l) : l ∉ negativeDiscreteSeriesWeights n := by
      simp only [mem_positiveDiscreteSeriesWeights, mem_negativeDiscreteSeriesWeights] at hℓ ⊢
      omega
    rw [lie_weightVector]
    simp only [map_add, map_smul, holomorphicPart_weightVector_of_notMem hn (hnot le_rfl),
      holomorphicPart_weightVector_of_notMem hn (hnot (l := ℓ) (by omega)),
      holomorphicPart_weightVector_of_notMem hn (hnot (l := ℓ + 2) (by omega)), map_zero,
      smul_zero, add_zero, mul_zero]
    exact hasDerivAt_const _ _

/-! ### The globalization map -/

/-- `J` exchanges the weights `n + 2 j` and `-(n + 2 j)`, with the sign `(-1) ^ n`. -/
private theorem orthogonalRep_weightVector_pos (j : ℕ) :
    orthogonalRep (n : ℂ) μ (orthogonalDiagonalReflection ℝ 0)
        (weightVector (n : ℂ) μ (n + 2 * j)) =
      (-1 : ℂ) ^ n • weightVector (n : ℂ) μ (-(n + 2 * j)) := by
  have hphase : orthogonalPhase (orthogonalDiagonalReflection ℝ 0) = -1 := by
    simp [orthogonalPhase_def]
  have hpow : (-1 : ℂ) ^ (-(n + 2 * j) : ℤ) = (-1) ^ n := by
    rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_neg_one]
    exact_mod_cast (by rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] :
      (-1 : ℂ) ^ (n + 2 * j) = (-1) ^ n)
  rw [orthogonalRep_weightVector,
    orthogonalSign_of_det_eq_neg_one (det_orthogonalDiagonalReflection ℝ 0), neg_one_mul, hphase,
    hpow]

/-- The globalization map on the module of all compact weights: the image of `v` has the values
`holomorphicPart v` at `1` and `holomorphicPart (J • v)` at `J`. -/
private def globalizationAux (hn : 2 ≤ n) (μ : ℂ) :
    CompactWeightModule (n : ℂ) μ →ₗ[ℂ] gl2DiscreteSeriesSpace n :=
  (inducedEquivProd (gl2PosDiscreteSeries n) (GLPos.index_eq_two (Fin 2) ℝ)
      J_notMem_glPos).symm.toLinearMap ∘ₗ
    (holomorphicPart hn μ).prod
      (holomorphicPart hn μ ∘ₗ orthogonalRep (n : ℂ) μ (orthogonalDiagonalReflection ℝ 0))

private theorem inducedEval_one_globalizationAux (hn : 2 ≤ n)
    (v : CompactWeightModule (n : ℂ) μ) :
    inducedEval (gl2PosDiscreteSeries n) 1 (globalizationAux hn μ v) = holomorphicPart hn μ v :=
  inducedEval_one_inducedEquivProd_symm _ _ _ _

private theorem inducedEval_J_globalizationAux (hn : 2 ≤ n)
    (v : CompactWeightModule (n : ℂ) μ) :
    inducedEval (gl2PosDiscreteSeries n) J (globalizationAux hn μ v) =
      holomorphicPart hn μ (orthogonalRep (n : ℂ) μ (orthogonalDiagonalReflection ℝ 0) v) :=
  inducedEval_inducedEquivProd_symm _ _ _ _

private theorem ext_inducedEval {f f' : gl2DiscreteSeriesSpace n}
    (h1 : inducedEval (gl2PosDiscreteSeries n) 1 f = inducedEval (gl2PosDiscreteSeries n) 1 f')
    (hJ : inducedEval (gl2PosDiscreteSeries n) J f = inducedEval (gl2PosDiscreteSeries n) J f') :
    f = f' :=
  ext_inducedEval_of_index_two _ (GLPos.index_eq_two (Fin 2) ℝ) J_notMem_glPos h1 hJ

/-- The value at `J` is the value at `1` after the action of `J`. -/
private theorem inducedEval_J_eq (f : gl2DiscreteSeriesSpace n) :
    inducedEval (gl2PosDiscreteSeries n) J f =
      inducedEval (gl2PosDiscreteSeries n) 1 (gl2DiscreteSeries n μ J f) := by
  have hJ : J⁻¹ * 1 = (J : GL (Fin 2) ℝ) := by
    rw [mul_one, inv_eq_iff_mul_eq_one, ← sq, J_sq]
  rw [inducedEval_gl2DiscreteSeries, hJ, det_J]
  simp

private theorem gl2DiscreteSeries_J_globalizationAux (hn : 2 ≤ n)
    (v : CompactWeightModule (n : ℂ) μ) :
    gl2DiscreteSeries n μ J (globalizationAux hn μ v) =
      globalizationAux hn μ (orthogonalRep (n : ℂ) μ (orthogonalDiagonalReflection ℝ 0) v) := by
  refine ext_inducedEval ?_ ?_
  · rw [← inducedEval_J_eq, inducedEval_J_globalizationAux, inducedEval_one_globalizationAux]
  · rw [inducedEval_J_eq (μ := μ), ← mul_apply_eq_comp, ← map_mul, ← sq, J_sq, map_one,
      one_apply_eq_self, inducedEval_one_globalizationAux, inducedEval_J_globalizationAux,
      ← mul_apply_eq_comp, ← map_mul, orthogonalDiagonalReflection_mul_self, map_one,
      one_apply_eq_self]

private theorem gl2DiscreteSeries_rotation_globalizationAux (hn : 2 ≤ n) (θ : ℝ)
    (v : CompactWeightModule (n : ℂ) μ) :
    gl2DiscreteSeries n μ (mapGL ℝ (rotation θ)) (globalizationAux hn μ v) =
      globalizationAux hn μ (orthogonalRep (n : ℂ) μ (orthogonalRotation θ) v) := by
  have hcomm : orthogonalDiagonalReflection ℝ 0 * orthogonalRotation θ =
      orthogonalRotation (-θ) * orthogonalDiagonalReflection ℝ 0 := by
    refine Subtype.ext ?_
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ext_inducedEval ?_ ?_
  · rw [inducedEval_one_gl2DiscreteSeries_rotation, inducedEval_one_globalizationAux,
      inducedEval_one_globalizationAux, holomorphicPart_orthogonalRep_orthogonalRotation]
  · rw [inducedEval_J_gl2DiscreteSeries_rotation, inducedEval_J_globalizationAux,
      inducedEval_J_globalizationAux, ← holomorphicPart_orthogonalRep_orthogonalRotation,
      ← mul_apply_eq_comp, ← map_mul, ← hcomm, map_mul, mul_apply_eq_comp]

/-- The globalization map is equivariant under `O(2)`. -/
private theorem gl2DiscreteSeries_orthogonalGroupToGL_globalizationAux (hn : 2 ≤ n)
    (g : orthogonalGroup (Fin 2) ℝ) (v : CompactWeightModule (n : ℂ) μ) :
    gl2DiscreteSeries n μ (orthogonalGroupToGL ℝ 2 g) (globalizationAux hn μ v) =
      globalizationAux hn μ (orthogonalRep (n : ℂ) μ g v) := by
  have hrot {r : orthogonalGroup (Fin 2) ℝ} (hr : (r : Matrix (Fin 2) (Fin 2) ℝ).det = 1)
      (v : CompactWeightModule (n : ℂ) μ) :
      gl2DiscreteSeries n μ (orthogonalGroupToGL ℝ 2 r) (globalizationAux hn μ v) =
        globalizationAux hn μ (orthogonalRep (n : ℂ) μ r v) := by
    obtain ⟨z, -, rfl⟩ := exists_circleRotation_eq hr
    rw [circleRotation_apply, orthogonalGroupToGL_orthogonalRotation,
      gl2DiscreteSeries_rotation_globalizationAux]
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup g.property with hg | hg
  · exact hrot hg v
  obtain ⟨r, hr, rfl⟩ := exists_eq_mul_orthogonalDiagonalReflection hg 0
  rw [map_mul, map_mul, mul_apply_eq_comp, orthogonalGroupToGL_orthogonalDiagonalReflection_zero,
    gl2DiscreteSeries_J_globalizationAux, hrot hr, map_mul, mul_apply_eq_comp]

/-- **The map from the `(𝔤, K)`-module `D_n(μ)` to the representation `D_n(μ)`** of `GL(2, ℝ)`, for
`n ≥ 2`: the `O(2)`-equivariant map that sends `v_{-(n + 2 j)}` to the vector of the induced
representation with values `e_j` at `1` and `0` at `J = diag(-1, 1)`. It is injective with image
the `O(2)`-finite vectors, by `TauCeti.isGlobalization_discreteSeriesGKModule`. -/
def discreteSeriesGlobalizationMap (hn : 2 ≤ n) (μ : ℂ) :
    (discreteSeriesGKModule n μ).ρ.IntertwiningMap
      ((gl2DiscreteSeries n μ).restrict (orthogonalGroupToGL ℝ 2)).toRepresentation :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (globalizationAux hn μ ∘ₗ (discreteSeries n μ).incl.toLinearMap) fun g v ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LieModuleHom.coe_toLinearMap,
        LieSubmodule.incl_apply, LieSubmodule.incl_apply, discreteSeriesGKModule_ρ_apply_coe,
        toRepresentation_apply, restrict_apply,
        gl2DiscreteSeries_orthogonalGroupToGL_globalizationAux]

private theorem discreteSeriesGlobalizationMap_apply (hn : 2 ≤ n) (v : discreteSeries n μ) :
    discreteSeriesGlobalizationMap hn μ v = globalizationAux hn μ v :=
  rfl

/-- The value at `1` of the image of `v_{-(n + 2 j)}` is `e_j`. -/
theorem inducedEval_one_discreteSeriesGlobalizationMap_weightVector_neg (hn : 2 ≤ n) (j : ℕ)
    (h : weightVector (n : ℂ) μ (-(n + 2 * j)) ∈ discreteSeries n μ) :
    inducedEval (gl2PosDiscreteSeries n) 1 (discreteSeriesGlobalizationMap hn μ ⟨_, h⟩) =
      discreteSeriesWeightVector hn j := by
  rw [discreteSeriesGlobalizationMap_apply, inducedEval_one_globalizationAux,
    holomorphicPart_weightVector_neg]

/-- The value at `J = diag(-1, 1)` of the image of `v_{-(n + 2 j)}` is zero. -/
theorem inducedEval_J_discreteSeriesGlobalizationMap_weightVector_neg (hn : 2 ≤ n) (j : ℕ)
    (h : weightVector (n : ℂ) μ (-(n + 2 * j)) ∈ discreteSeries n μ) :
    inducedEval (gl2PosDiscreteSeries n) J (discreteSeriesGlobalizationMap hn μ ⟨_, h⟩) = 0 := by
  have hsign : orthogonalSign (orthogonalDiagonalReflection ℝ 0) = -1 :=
    orthogonalSign_of_det_eq_neg_one (det_orthogonalDiagonalReflection ℝ 0)
  rw [discreteSeriesGlobalizationMap_apply, inducedEval_J_globalizationAux,
    orthogonalRep_weightVector, map_smul, hsign, holomorphicPart_weightVector_of_notMem hn,
    smul_zero]
  simp only [mem_negativeDiscreteSeriesWeights]
  omega

/-- The value at `1` of the image of `v_{n + 2 j}` is zero. -/
theorem inducedEval_one_discreteSeriesGlobalizationMap_weightVector_pos (hn : 2 ≤ n) (j : ℕ)
    (h : weightVector (n : ℂ) μ (n + 2 * j) ∈ discreteSeries n μ) :
    inducedEval (gl2PosDiscreteSeries n) 1 (discreteSeriesGlobalizationMap hn μ ⟨_, h⟩) = 0 := by
  rw [discreteSeriesGlobalizationMap_apply, inducedEval_one_globalizationAux,
    holomorphicPart_weightVector_of_notMem hn]
  simp only [mem_negativeDiscreteSeriesWeights]
  omega

/-- The value at `J = diag(-1, 1)` of the image of `v_{n + 2 j}` is `(-1) ^ n e_j`. -/
theorem inducedEval_J_discreteSeriesGlobalizationMap_weightVector_pos (hn : 2 ≤ n) (j : ℕ)
    (h : weightVector (n : ℂ) μ (n + 2 * j) ∈ discreteSeries n μ) :
    inducedEval (gl2PosDiscreteSeries n) J (discreteSeriesGlobalizationMap hn μ ⟨_, h⟩) =
      (-1 : ℂ) ^ n • discreteSeriesWeightVector hn j := by
  rw [discreteSeriesGlobalizationMap_apply, inducedEval_J_globalizationAux,
    orthogonalRep_weightVector_pos, map_smul, holomorphicPart_weightVector_neg]

/-! ### Weights, injectivity and exhaustion -/

private theorem globalizationAux_weightVector_mem (hn : 2 ≤ n) (ℓ : ℤ) :
    globalizationAux hn μ (weightVector (n : ℂ) μ ℓ) ∈
      ((gl2DiscreteSeries n μ).restrict (mapGL ℝ)).rotationWeightSpace ℓ := by
  refine mem_rotationWeightSpace.2 fun θ ↦ ?_
  rw [restrict_apply, gl2DiscreteSeries_rotation_globalizationAux]
  have hrep : orthogonalRep (n : ℂ) μ (orthogonalRotation θ) (weightVector (n : ℂ) μ ℓ) =
      exp (ℓ * θ * I) • weightVector (n : ℂ) μ ℓ := by
    simp [orthogonalSign_of_det_eq_one (det_orthogonalRotation θ), ← exp_intCast_mul, mul_assoc]
  rw [hrep, map_smul]

private theorem globalizationAux_weightVector_ne_zero (hn : 2 ≤ n) {ℓ : ℤ}
    (hℓ : ℓ ∈ discreteSeriesWeights n) :
    globalizationAux hn μ (weightVector (n : ℂ) μ ℓ) ≠ 0 := by
  intro h
  rw [discreteSeriesWeights_eq_union, Set.mem_union, or_comm] at hℓ
  rcases hℓ with hℓ | hℓ
  · obtain ⟨j, rfl⟩ := mem_negativeDiscreteSeriesWeights_iff_exists.1 hℓ
    refine discreteSeriesWeightVector_ne_zero hn j ?_
    rw [← holomorphicPart_weightVector_neg (μ := μ), ← inducedEval_one_globalizationAux, h,
      map_zero]
  · obtain ⟨j, hj⟩ := mem_negativeDiscreteSeriesWeights_iff_exists.1
      (neg_mem_negativeDiscreteSeriesWeights_iff.2 hℓ)
    obtain rfl : ℓ = n + 2 * j := by omega
    have h' := inducedEval_J_globalizationAux hn (weightVector (n : ℂ) μ (n + 2 * j))
    rw [h, map_zero, orthogonalRep_weightVector_pos, map_smul,
      holomorphicPart_weightVector_neg] at h'
    exact smul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (discreteSeriesWeightVector_ne_zero hn j) h'.symm

private theorem injective_discreteSeriesGlobalizationMap (hn : 2 ≤ n) :
    Function.Injective (discreteSeriesGlobalizationMap hn μ) := by
  have hli : LinearIndepOn ℂ (fun ℓ : ℤ ↦ globalizationAux hn μ (weightVector (n : ℂ) μ ℓ))
      (discreteSeriesWeights n) :=
    iSupIndep.linearIndependent _
      ((iSupIndep_rotationWeightSpace ((gl2DiscreteSeries n μ).restrict (mapGL ℝ))).comp
        Subtype.val_injective)
      (fun ℓ ↦ globalizationAux_weightVector_mem hn ℓ)
      fun ℓ ↦ globalizationAux_weightVector_ne_zero hn ℓ.property
  refine (injective_iff_map_eq_zero (discreteSeriesGlobalizationMap hn μ)).2 fun v hv ↦ ?_
  have h0 := linearIndepOn_iff.1 hli (equivFinsupp (n : ℂ) μ v)
    (mem_discreteSeries_iff.1 v.property) (by
    rw [discreteSeriesGlobalizationMap_apply,
      ← sum_smul_weightVector (v : CompactWeightModule (n : ℂ) μ), map_sum] at hv
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_smul] using hv)
  exact Subtype.ext ((equivFinsupp (n : ℂ) μ).map_eq_zero_iff.1 h0)

/-- The weight spaces of the representation lie in the image of the module. -/
private theorem rotationWeightSpace_le_range (hn : 2 ≤ n) (ℓ : ℤ) :
    ((gl2DiscreteSeries n μ).restrict (mapGL ℝ)).rotationWeightSpace ℓ ≤
      LinearMap.range (discreteSeriesGlobalizationMap hn μ).toLinearMap := by
  have hrank := finrank_rotationWeightSpace_gl2DiscreteSeries (μ := μ) hn ℓ
  have _ := Module.Free.of_divisionRing ℂ
    (((gl2DiscreteSeries n μ).restrict (mapGL ℝ)).rotationWeightSpace ℓ)
  split_ifs at hrank with hℓ
  · intro w hw
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
      (⟨_, globalizationAux_weightVector_mem hn ℓ⟩ :
        ((gl2DiscreteSeries n μ).restrict (mapGL ℝ)).rotationWeightSpace ℓ)
      fun h ↦ globalizationAux_weightVector_ne_zero hn hℓ (congrArg Subtype.val h)).1 hrank
        ⟨w, hw⟩
    refine ⟨c • ⟨weightVector (n : ℂ) μ ℓ, weightVector_mem_discreteSeries hℓ⟩, ?_⟩
    rw [map_smul]
    exact congrArg Subtype.val hc
  · rw [Submodule.finrank_eq_zero.1 hrank]
    exact bot_le

private theorem exists_discreteSeriesGlobalizationMap_eq (hn : 2 ≤ n)
    {w : gl2DiscreteSeriesSpace n}
    (hw : ((gl2DiscreteSeries n μ).restrict (orthogonalGroupToGL ℝ 2)).toRepresentation.IsGFinite
      w) : ∃ v, discreteSeriesGlobalizationMap hn μ v = w :=
  iSup_le (rotationWeightSpace_le_range hn) <|
    mem_iSup_rotationWeightSpace_of_isGFinite_orthogonalGroupToGL
      continuous_gl2DiscreteSeries_apply hw

/-! ### Smoothness and the derived action -/

private theorem isLieSmoothVector_globalizationAux (hn : 2 ≤ n)
    (v : CompactWeightModule (n : ℂ) μ) :
    IsLieSmoothVector 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (gl2DiscreteSeries n μ)
      (globalizationAux hn μ v) := by
  rw [← mem_lieSmoothVectors, ← sum_smul_weightVector v, map_sum]
  refine Submodule.sum_mem _ fun ℓ _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ <| rotationWeightSpace_restrict_le_lieSmoothVectors
    continuous_gl2DiscreteSeries_apply SpecialLinearGroup.continuous_mapGL ℓ
    (globalizationAux_weightVector_mem hn ℓ)

/-- The value at `1` of the derivative of the orbit of a vector of the module along a curve in
`GL(2, ℝ)⁺` is the value at `1` of the derived action. -/
private theorem hasDerivAt_inducedEval_one_gl2DiscreteSeries (hn : 2 ≤ n)
    {m : ℝ → GL(2, ℝ)⁺} (h0 : m 0 = 1) {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hm : ∀ i k, HasDerivAt (fun t ↦ (m t : GL (Fin 2) ℝ) i k) (X i k) 0) (τ : UpperHalfPlane)
    {v : CompactWeightModule (n : ℂ) μ} (hv : v ∈ discreteSeries n μ) :
    HasDerivAt (fun t ↦ WeightedBergmanSpace.representative
        (inducedEval (gl2PosDiscreteSeries n) 1
          (gl2DiscreteSeries n μ (m t : GL (Fin 2) ℝ) (globalizationAux hn μ v))) τ)
      (WeightedBergmanSpace.representative
        (holomorphicPart hn μ ⁅X.map (algebraMap ℝ ℂ), v⁆) τ) 0 := by
  refine (hasDerivAt_representative_holomorphicPart hn h0 hm τ hv).congr_of_eventuallyEq
    (.of_forall fun t ↦ ?_)
  beta_reduce
  rw [gl2DiscreteSeries_apply, map_smul, inducedEval_one_induced,
    inducedEval_one_globalizationAux, abs_of_pos ((mem_glpos _).1 (m t).property),
    WeightedBergmanSpace.representative_smul _ _ (mem_upperHalfPlaneOpens.2 τ.im_pos),
    smul_eq_mul]

/-- The values of the differential of an orbit in a direction `X` are derivatives along
`t ↦ exp(t X)`. -/
private theorem hasDerivAt_representative_inducedEval_expUnit {w : gl2DiscreteSeriesSpace n}
    (hw : IsLieSmoothVector 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (gl2DiscreteSeries n μ) w)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (a : GL (Fin 2) ℝ) (τ : UpperHalfPlane) :
    HasDerivAt (fun t : ℝ ↦ WeightedBergmanSpace.representative
        (inducedEval (gl2PosDiscreteSeries n) a (gl2DiscreteSeries n μ (expUnit (t • X)) w)) τ)
      (WeightedBergmanSpace.representative (inducedEval (gl2PosDiscreteSeries n) a
        (mfderiv 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, gl2DiscreteSeriesSpace n)
          (fun g ↦ gl2DiscreteSeries n μ g w) 1
          (X : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ)))) τ) 0 := by
  -- the Lie algebra of `GL(2, ℝ)` is definitionally the space of real matrices
  let Y : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ) := X
  have hd := (((isLieSmoothVector_iff _ _).1 hw).mdifferentiableAt (by simp)
    (x := (1 : GL (Fin 2) ℝ))).hasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero Y
  rw [mulInvariantVectorField_one] at hd
  let ev : gl2DiscreteSeriesSpace n →L[ℂ] ℂ :=
    (WeightedBergmanSpace.evalCLM (mem_upperHalfPlaneOpens.2 τ.im_pos)).comp
      (inducedEval (gl2PosDiscreteSeries n) a)
  have hev (f : gl2DiscreteSeriesSpace n) : ev f = WeightedBergmanSpace.representative
      (inducedEval (gl2PosDiscreteSeries n) a f) τ :=
    WeightedBergmanSpace.evalCLM_apply _ _
  refine (((ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).congr_of_eventuallyEq
    (.of_forall fun t ↦ ?_)).congr_deriv (hev _)
  have hexp : mulInvariantExp (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := GL (Fin 2) ℝ) (t • Y) = expUnit (t • X) := mulInvariantExp_eq_expUnit (t • X)
  rw [Function.comp_apply, one_mul, hexp]
  exact (hev _).symm

/-- Conjugation by `J = diag(-1, 1)` changes the signs of the off-diagonal entries. -/
private theorem val_J_mul_mul_val_J (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (J : Matrix (Fin 2) (Fin 2) ℝ) * M * J = !![M 0 0, -M 0 1; -M 1 0, M 1 1] := by
  rw [val_J, eta_fin_two M]
  simp

/-- **The derived action.** The differential at `1` of the orbit of the image of `v` in the
direction of a real matrix `X` is the image of `⁅X, v⁆`. -/
private theorem mfderiv_gl2DiscreteSeries_globalizationAux (hn : 2 ≤ n)
    (X : Matrix (Fin 2) (Fin 2) ℝ) {v : CompactWeightModule (n : ℂ) μ}
    (hv : v ∈ discreteSeries n μ) :
    mfderiv 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, gl2DiscreteSeriesSpace n)
        (fun g ↦ gl2DiscreteSeries n μ g (globalizationAux hn μ v)) 1
        (X : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ)) =
      globalizationAux hn μ ⁅X.map (algebraMap ℝ ℂ), v⁆ := by
  have hsm := isLieSmoothVector_globalizationAux hn v
  refine ext_inducedEval (WeightedBergmanSpace.ext_upperHalfPlane fun τ ↦ ?_)
    (WeightedBergmanSpace.ext_upperHalfPlane fun τ ↦ ?_)
  · rw [inducedEval_one_globalizationAux]
    exact (hasDerivAt_representative_inducedEval_expUnit hsm X 1 τ).unique
      (hasDerivAt_inducedEval_one_gl2DiscreteSeries hn
        (m := fun t ↦ ⟨expUnit (t • X), expUnit_mem_GLPos _⟩)
        (Subtype.ext (Units.ext (by simp))) (hasDerivAt_expUnit_smul_entry X) τ hv)
  · -- conjugate by `J`, which exchanges the values at `1` and `J`
    have hJJ : (J : GL (Fin 2) ℝ) * J = 1 := by rw [← sq, J_sq]
    have hmem (t : ℝ) : J * expUnit (t • X) * J ∈ GL(2, ℝ)⁺ := by
      have := (mem_glpos _).1 (expUnit_mem_GLPos (t • X))
      rw [mem_glpos, map_mul, map_mul, det_J]
      simpa using this
    have hAd : orthogonalAd (Fin 2) (orthogonalDiagonalReflection ℝ 0) (X.map (algebraMap ℝ ℂ)) =
        ((J : Matrix (Fin 2) (Fin 2) ℝ) * X * J).map (algebraMap ℝ ℂ) := by
      rw [orthogonalAd_apply, val_J_mul_mul_val_J, eta_fin_two (X.map (algebraMap ℝ ℂ))]
      ext i k
      fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hentry (i k : Fin 2) : HasDerivAt
        (fun t : ℝ ↦ (J * expUnit (t • X) * J : GL (Fin 2) ℝ) i k)
        (((J : Matrix (Fin 2) (Fin 2) ℝ) * X * J) i k) 0 := by
      have h := hasDerivAt_expUnit_smul_entry X
      simp only [Units.val_mul, val_J_mul_mul_val_J]
      fin_cases i <;> fin_cases k
      exacts [h 0 0, (h 0 1).fun_neg, (h 1 0).fun_neg, h 1 1]
    have hv' : orthogonalRep (n : ℂ) μ (orthogonalDiagonalReflection ℝ 0) v ∈
        discreteSeries n μ :=
      discreteSeriesGKModule_ρ_apply_coe n μ _ ⟨v, hv⟩ ▸ Subtype.property _
    have hd := hasDerivAt_inducedEval_one_gl2DiscreteSeries hn (μ := μ)
      (m := fun t ↦ ⟨J * expUnit (t • X) * J, hmem t⟩) (Subtype.ext (by simp [expUnit_zero, hJJ]))
      hentry τ hv'
    rw [inducedEval_J_globalizationAux, orthogonalRep_lie, hAd]
    refine (hasDerivAt_representative_inducedEval_expUnit hsm X J τ).unique
      (hd.congr_of_eventuallyEq (.of_forall fun t ↦ ?_))
    beta_reduce
    rw [inducedEval_J_eq (μ := μ), ← gl2DiscreteSeries_J_globalizationAux]
    simp only [← mul_apply_eq_comp, ← map_mul]
    rw [mul_assoc (J * _), hJJ, mul_one]

private theorem mfderiv_discreteSeriesGlobalizationMap (hn : 2 ≤ n)
    (X : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ)) (v : discreteSeries n μ) :
    mfderiv 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, gl2DiscreteSeriesSpace n)
        (fun g ↦ gl2DiscreteSeries n μ g (discreteSeriesGlobalizationMap hn μ v)) 1 X =
      discreteSeriesGlobalizationMap hn μ
        ⁅(Lie.groupLieAlgebraGLInclusion (Fin 2) : _ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) X, v⁆ := by
  -- `GroupLieAlgebra 𝓘(ℝ, Matrix _ _ ℝ) (GL _ ℝ)` is definitionally `Matrix _ _ ℝ`
  have h : (Lie.groupLieAlgebraGLInclusion (Fin 2) : _ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) X =
      (show Matrix (Fin 2) (Fin 2) ℝ from X).map (algebraMap ℝ ℂ) :=
    Lie.groupLieAlgebraGLInclusion_apply _
  rw [h, discreteSeriesGlobalizationMap_apply, discreteSeriesGlobalizationMap_apply,
    LieSubmodule.coe_bracket]
  exact mfderiv_gl2DiscreteSeries_globalizationAux hn X v.property

/-! ### The globalization -/

/-- **The representation `D_n(μ)` of `GL(2, ℝ)` is a globalization of the `(𝔤, K)`-module
`D_n(μ)`**, for `n ≥ 2` and every `μ`: the group `GL(2, ℝ)` acts continuously, the module is
identified, `O(2)`-equivariantly, with the dense space of `O(2)`-finite vectors, these vectors are
smooth, and the derivative of their orbits is the action of `𝔤𝔩₂(ℝ) ⊆ 𝔤𝔩₂(ℂ)` on the module. -/
theorem isGlobalization_discreteSeriesGKModule (hn : 2 ≤ n) (μ : ℂ) :
    (discreteSeriesGKModule n μ).IsGlobalization
      (Lie.groupLieAlgebraGLInclusion (Fin 2)).toLinearMap (gl2DiscreteSeries n μ)
      (discreteSeriesGlobalizationMap hn μ) where
  continuous := continuous_apply_prod continuous_gl2DiscreteSeries_apply
  injective := injective_discreteSeriesGlobalizationMap hn
  dense := Dense.mono
    (fun _ hw ↦ exists_discreteSeriesGlobalizationMap_eq hn
      ((Representation.mem_gFiniteSubmodule _).1 hw))
    (dense_gFiniteSubmodule ((gl2DiscreteSeries n μ).restrict (orthogonalGroupToGL ℝ 2))
      fun w ↦ (continuous_gl2DiscreteSeries_apply w).comp (continuous_orthogonalGroupToGL ℝ 2))
  exists_eq_of_isGFinite _ hw := exists_discreteSeriesGlobalizationMap_eq hn hw
  smooth v := isLieSmoothVector_globalizationAux (μ := μ) hn v
  mfderiv_orbit_eq := mfderiv_discreteSeriesGlobalizationMap hn

end TauCeti
