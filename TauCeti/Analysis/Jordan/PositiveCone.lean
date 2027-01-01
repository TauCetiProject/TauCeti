/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.PositiveCone
public import TauCeti.Analysis.InnerProductSpace.PairingSpace
import Mathlib.Analysis.Convex.Cone.Dual
import TauCeti.Algebra.Order.Group.Finite
import TauCeti.Analysis.LocallyConvex.Normable

/-!
# Topology of the positive cone and the cone of squares

In a finite-dimensional formally real unital commutative Jordan algebra `J` over `ℝ`, the
multiplication trace form `traceForm ℝ` is positive definite (`isPosDef_traceForm`), giving the
inner product `LinearMap.PairingSpace (traceForm ℝ)` used to place open balls inside `posCone ℝ J`.
The positive cone and the set of invertible elements are open and the cone of squares is closed in
every Hausdorff real vector space topology (`isOpen_posCone`, `isClosed_squareCone`,
`isOpen_setOf_zero_notMem_spectralEigenvalues`). The positive cone is star-convex at `1` and hence
preconnected in every real vector space topology (`isPreconnected_posCone`).

## Main results

* `TauCeti.Jordan.isPosDef_traceForm`: `traceForm ℝ` is positive definite as a real bilinear
  pairing, equipping `LinearMap.PairingSpace (traceForm ℝ)` with its inner product.
* `TauCeti.Jordan.isOpen_posCone`, `TauCeti.Jordan.isClosed_squareCone`, and
  `TauCeti.Jordan.isOpen_setOf_zero_notMem_spectralEigenvalues`: openness of the positive cone and
  of invertible elements, and closedness of the cone of squares.
* `TauCeti.Jordan.isPreconnected_posCone`: preconnectedness of the positive cone.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Section III.2.
-/

public section

noncomputable section

open Topology

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

section ConeTopology

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [Module.Finite ℝ J] [IsFormallyReal J]

/-- The multiplication trace form `traceForm ℝ` is positive definite as a real bilinear pairing,
giving the inner product on `LinearMap.PairingSpace (traceForm ℝ)`. -/
theorem isPosDef_traceForm : (traceForm ℝ (A := J)).IsPosDef where
  isSymm := LinearMap.isSymm_def.2 (traceForm_comm ℝ)
  re_apply_self_pos x hx := by
    simpa only [RCLike.re_to_real, LinearMap.BilinMap.toQuadraticMap_apply] using
      posDef_traceForm ℝ x hx

private theorem mem_posCone_of_ball [(traceForm ℝ (A := J)).IsPosDef]
    {x y : LinearMap.PairingSpace (traceForm ℝ (A := J))} {ε : ℝ}
    (hx : (LinearMap.PairingSpace.equiv (traceForm ℝ (A := J))).symm x - ε • (1 : J) ∈
      squareCone J)
    (hxy : ‖y - x‖ < ε) :
    (LinearMap.PairingSpace.equiv (traceForm ℝ (A := J))).symm y ∈ posCone ℝ J := by
  let e := LinearMap.PairingSpace.equiv (traceForm ℝ (A := J))
  obtain ⟨m, q, b, hq, -, hyrep⟩ := spectralResolution ℝ (e.symm y)
  refine (mem_posCone_iff_pos_of_spectral hq hyrep).mpr fun j ↦ ?_
  have hμ : 1 ≤ mulTrace ℝ (q j) :=
    one_le_mulTrace_of_isIdempotentElem ℝ (hq.isIdempotentElem j) (hq.nonzero j)
  have hx' := associativeForm_nonneg_of_mem_squareCone (traceForm_assoc ℝ)
    (posDef_traceForm ℝ).nonneg (hq.isIdempotentElem j).mem_squareCone hx
  rw [map_sub, map_smul, traceForm_apply ℝ (q j) 1, mul_one, smul_eq_mul] at hx'
  have hq_norm : ‖e (q j)‖ ≤ mulTrace ℝ (q j) := by
    rw [norm_eq_sqrt_real_inner, LinearMap.PairingSpace.inner_def, traceForm_apply,
      (hq.isIdempotentElem j).eq]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hdiff : |traceForm ℝ (q j) (e.symm (y - x))| < mulTrace ℝ (q j) * ε := by
    have hin := abs_real_inner_le_norm (e (q j)) (y - x)
    have hinner : inner ℝ (e (q j)) (y - x) = traceForm ℝ (q j) (e.symm (y - x)) := by
      conv_lhs => rw [← e.apply_symm_apply (y - x)]
      exact LinearMap.PairingSpace.inner_def (traceForm ℝ (A := J)) (q j) (e.symm (y - x))
    rw [hinner] at hin
    calc _ ≤ ‖e (q j)‖ * ‖y - x‖ := hin
      _ ≤ mulTrace ℝ (q j) * ‖y - x‖ := by gcongr
      _ < mulTrace ℝ (q j) * ε := by gcongr
  have hy : traceForm ℝ (q j) (e.symm y) = b j * mulTrace ℝ (q j) := by
    rw [hyrep, traceForm_apply, hq.mul_sum_smul, map_smul, smul_eq_mul]
  rw [map_sub, map_sub, hy] at hdiff
  have hpos : 0 < b j * mulTrace ℝ (q j) := by linarith [(abs_lt.mp hdiff).1]
  exact pos_of_mul_pos_left hpos (by linarith)

/-- The positive cone is open in every Hausdorff real vector space topology. -/
theorem isOpen_posCone [TopologicalSpace J] [ContinuousAdd J] [ContinuousSMul ℝ J] [T0Space J] :
    IsOpen (posCone ℝ J) := by
  let : (traceForm ℝ (A := J)).IsPosDef := isPosDef_traceForm
  let e := LinearMap.PairingSpace.equiv (traceForm ℝ (A := J))
  have : ContinuousNeg J := ContinuousNeg.of_continuousConstSMul ℝ J
  have : IsTopologicalAddGroup J := {}
  have hopen : IsOpen (e.symm ⁻¹' posCone ℝ J) := by
    refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ (e.symm x)
    obtain ⟨ε, hε, hle⟩ := TauCeti.exists_pos_forall_add_le_of_forall_lt (f := fun _ ↦ 0)
      (g := a) ((mem_posCone_iff_pos_of_spectral hp hrep).mp hx)
    simp only [zero_add] at hle
    refine ⟨ε, hε, fun y hy ↦ mem_posCone_of_ball ?_ (mem_ball_iff_norm.mp hy)⟩
    rw [hrep, sub_eq_add_neg, ← neg_smul, hp.sum_smul_add_smul_one]
    exact (hp.sum_smul_mem_squareCone_iff _).mpr fun i ↦ by linarith [hle i]
  have hpre : posCone ℝ J = e ⁻¹' (e.symm ⁻¹' posCone ℝ J) := by ext x; simp
  rw [hpre]
  exact hopen.preimage e.toLinearMap.continuous_of_finiteDimensional

/-- The cone of squares is closed in every Hausdorff real vector space topology. -/
theorem isClosed_squareCone [TopologicalSpace J] [ContinuousAdd J] [ContinuousSMul ℝ J]
    [T0Space J] : IsClosed (squareCone J) := by
  have : ContinuousNeg J := ContinuousNeg.of_continuousConstSMul ℝ J
  have : IsTopologicalAddGroup J := {}
  rw [← coe_dual_squareCone (traceForm_assoc ℝ (J := J)) (posDef_traceForm ℝ)]
  exact PointedCone.isClosed_dual fun z ↦ (traceForm ℝ z).continuous_of_finiteDimensional

/-- The set of invertible elements is open in every Hausdorff real vector space topology. -/
theorem isOpen_setOf_zero_notMem_spectralEigenvalues [TopologicalSpace J] [ContinuousAdd J]
    [ContinuousSMul ℝ J] [T0Space J] :
    IsOpen {x : J | (0 : ℝ) ∉ spectralEigenvalues ℝ x} := by
  have : ContinuousNeg J := ContinuousNeg.of_continuousConstSMul ℝ J
  have : IsTopologicalAddGroup J := {}
  have : IsNormableSpace ℝ J := isNormableSpace_of_finiteDimensional
  let : NormedAddCommGroup J := IsNormableSpace.toNormedAddCommGroup ℝ J
  let : NormedSpace ℝ J := IsNormableSpace.toNormedSpace ℝ J
  let mulCLM : J →L[ℝ] J →L[ℝ] J :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mul ℝ J)
  have hEq : {x : J | (0 : ℝ) ∉ spectralEigenvalues ℝ x} =
      (fun x : J ↦ mulCLM x x) ⁻¹' posCone ℝ J := by
    ext x
    simpa [mulCLM] using (mul_self_mem_posCone_iff (K := ℝ) (y := x)).symm
  rw [hEq]
  exact isOpen_posCone.preimage (by fun_prop)

/-- The positive cone is preconnected in every real vector space topology. -/
theorem isPreconnected_posCone [TopologicalSpace J] [ContinuousAdd J] [ContinuousSMul ℝ J] :
    IsPreconnected (posCone ℝ J) := by
  suffices h : StarConvex ℝ (1 : J) (posCone ℝ J) from
    (h.isPathConnected (one_mem_posCone ℝ J)).isConnected.isPreconnected
  intro y hy a b ha hb hab
  obtain ⟨n, p, c, hp, -, hrep⟩ := spectralResolution ℝ y
  have hc := (mem_posCone_iff_pos_of_spectral hp hrep).mp hy
  have hsum : a • (1 : J) + b • y = ∑ i, (b * c i + a) • p i := by
    rw [← hp.sum_smul_add_smul_one]
    simp [hrep, Finset.smul_sum, smul_smul, add_comm]
  refine (mem_posCone_iff_pos_of_spectral hp hsum).mpr fun i ↦ ?_
  rcases hb.eq_or_lt with rfl | hb
  · linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos hb (hc i)) ha

end ConeTopology

end TauCeti.Jordan
