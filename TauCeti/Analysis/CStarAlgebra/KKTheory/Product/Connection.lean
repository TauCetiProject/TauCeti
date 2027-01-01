/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Graded
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Hereditary.Ideal
import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.Frame
import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Column
import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Map
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Connections on interior tensor products

Let `E` be a graded right Hilbert `D`-module, `F` a graded right Hilbert `B`-module with a graded
left action `φ` of `D`, and `F₂` an adjointable operator on `F`. Write `T_x : F → E ⊗_D F` for the
creation operator `y ↦ x ⊗ y`. An adjointable operator `G` on `E ⊗_D F` is an
*`F₂`-connection* (Blackadar, Definition 18.3.1) if for every homogeneous `x` of degree `∂x`
both `T_x F₂ - (-1)^∂x G T_x` and `F₂ T_x* - (-1)^∂x T_x* G` are module-compact. Writing `S` for
the grading operator of `E`, the two conditions are stated for all `x` at once as compactness of
`T_x F₂ - G T_{S x}` and `F₂ T_x* - T_{S x}* G`.

Connections exist when `E` is countably generated and the graded commutators of
`F₂` with `φ` are module-compact: with a countable Parseval frame `ξ` of `E` one takes
`G = ∑ i, T_{ξ i} F₂ T_{S (ξ i)}*`.

## Main declarations

* `TauCeti.InteriorTensorProduct.IsConnection`: connections.
* `TauCeti.InteriorTensorProduct.exists_isConnection`: connections exist, and can be chosen odd,
  and self-adjoint when `F₂` is.
* `TauCeti.InteriorTensorProduct.IsConnection.rTensor_comp_sub_mem`: a connection graded commutes
  with `k ⊗ 1` modulo compact operators, for `k` module-compact.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Section 18.3.
-/

public section

open CStarModule MulOpposite Filter Topology TensorProduct
open TauCeti.AdjointableMap

namespace TauCeti.InteriorTensorProduct

variable {D B E F : Type*}
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Dᵐᵒᵖ E] [CStarModule Dᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  (φ : D →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ F F)

/-! ### The maps `y ↦ x ⊗ y` -/

theorem tmulLeft_sub (x y : E) : tmulLeft φ (x - y) = tmulLeft φ x - tmulLeft φ y :=
  AdjointableMap.ext fun z ↦ by simp [sub_tmul]

theorem tmulLeft_zero : tmulLeft φ (0 : E) = 0 :=
  AdjointableMap.ext fun z ↦ by simp

theorem tmulLeft_sum {ι : Type*} (s : Finset ι) (x : ι → E) :
    tmulLeft φ (∑ i ∈ s, x i) = ∑ i ∈ s, tmulLeft φ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tmulLeft_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tmulLeft_add, ih]

theorem continuous_tmulLeft : Continuous fun x : E ↦ tmulLeft φ x :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [dist_eq_norm, ← tmulLeft_sub] using norm_tmulLeft_le (φ := φ) (x - y)).continuous

variable [CompleteSpace E]

/-- `θ_{x,y} ⊗ 1 = T_x T_y*`. -/
theorem rTensor_rankOne (x y : E) :
    rTensor φ (rankOne Dᵐᵒᵖ x y) = (tmulLeft φ x).comp (tmulLeft φ y).adjoint := by
  refine AdjointableMap.toContinuousLinearMap_injective (ext fun w z ↦ ?_)
  simp only [toContinuousLinearMap_apply, rTensor_tmul, rankOne_apply, comp_apply,
    adjoint_tmulLeft_tmul, tmulLeft_apply]
  rw [← op_smul_tmul, op_unop]

omit [CompleteSpace F] in
private theorem norm_sum_rankOne_le_one_of_hasSum {ι : Type*} {ξ : ι → E}
    (hsum : ∀ x, HasSum (fun i ↦ rankOne Dᵐᵒᵖ (ξ i) (ξ i) x) x) (s : Finset ι) :
    ‖∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i)‖ ≤ 1 := by
  refine (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (Finset.sum_nonneg fun i _ ↦ rankOne_self_nonneg (ξ i))).mpr
    (le_iff_forall_inner_le.mpr fun x ↦ ?_)
  rw [one_apply_eq_self, sum_apply, inner_sum_right]
  have h := (hsum x).map (CStarModule.innerSL (A := Dᵐᵒᵖ) x)
    (CStarModule.innerSL (A := Dᵐᵒᵖ) x).continuous
  exact sum_le_hasSum s
    (fun i _ ↦ nonneg_iff_forall_inner_nonneg.mp (rankOne_self_nonneg (ξ i)) x) h

omit [CompleteSpace F] in
/-- If `∑ i, θ_{ξ i, ξ i}` converges strongly to the identity of `E`, then
`∑ i, θ_{ξ i, ξ i} ⊗ 1` converges strongly to the identity of `E ⊗_D F`. -/
theorem hasSum_rTensor_rankOne_apply {ι : Type*} {ξ : ι → E}
    (hsum : ∀ x, HasSum (fun i ↦ rankOne Dᵐᵒᵖ (ξ i) (ξ i) x) x)
    (z : InteriorTensorProduct E φ) :
    HasSum (fun i ↦ rTensor φ (rankOne Dᵐᵒᵖ (ξ i) (ξ i)) z) z := by
  have hξ := norm_sum_rankOne_le_one_of_hasSum hsum
  set P : Finset ι → AdjointableMap Bᵐᵒᵖ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) :=
    fun s ↦ rTensor φ (∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i)) with hP
  have hPsum (s : Finset ι) (z : InteriorTensorProduct E φ) :
      ∑ i ∈ s, rTensor φ (rankOne Dᵐᵒᵖ (ξ i) (ξ i)) z = P s z := by
    have h := map_sum (rTensorStarAlgHom E φ) (fun i ↦ rankOne Dᵐᵒᵖ (ξ i) (ξ i)) s
    simp only [rTensorStarAlgHom_apply] at h
    rw [hP]
    dsimp only
    rw [h, sum_apply]
  change Tendsto (fun s ↦ ∑ i ∈ s, rTensor φ (rankOne Dᵐᵒᵖ (ξ i) (ξ i)) z) atTop (𝓝 z)
  simp only [hPsum]
  have heq : Equicontinuous fun s z ↦ P s z :=
    (LipschitzWith.uniformEquicontinuous _ 1 fun s ↦
      ContinuousLinearMap.lipschitzWith_of_opNorm_le (f := (P s).toContinuousLinearMap)
        ((norm_rTensor_le _).trans (hξ s))).equicontinuous
  induction z using induction_on with
  | hp => exact heq.isClosed_setOfPred_tendsto continuous_id
  | h t =>
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simpa only [map_add] using h₁.add h₂
    | tmul x y =>
      have h : Tendsto (fun s ↦ ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x) atTop (𝓝 x) := hsum x
      have hc : Continuous fun x : E ↦ tmul E φ x y :=
        (continuous_tmul (E := E) (φ := φ)).comp (continuous_id.prodMk continuous_const)
      rw [ofTensor_tmul]
      refine ((hc.tendsto x).comp h).congr fun s ↦ ?_
      rw [Function.comp_apply, hP, rTensor_tmul, sum_apply]

/-! ### Connections -/

variable {γD : StarGrading D} (S : CStarModuleGrading γD.op E)

/-- An adjointable operator `G` on `E ⊗_D F` is an **`F₂`-connection** (Blackadar, Definition
18.3.1) if `T_x F₂ - G T_{S x}` and `F₂ T_x* - T_{S x}* G` are module-compact for every `x : E`,
where `T_x` is the creation operator and `S` the grading operator of `E`. -/
structure IsConnection (F₂ : AdjointableMap Bᵐᵒᵖ F F)
    (G : AdjointableMap Bᵐᵒᵖ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)) : Prop where
  /-- `T_x F₂ - G T_{S x}` is module-compact. -/
  tmulLeft_mem : ∀ x : E, (tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x)) ∈
    compactOperator Bᵐᵒᵖ F (InteriorTensorProduct E φ)
  /-- `F₂ T_x* - T_{S x}* G` is module-compact. -/
  adjoint_mem : ∀ x : E, F₂.comp (tmulLeft φ x).adjoint - (tmulLeft φ (S x)).adjoint.comp G ∈
    compactOperator Bᵐᵒᵖ (InteriorTensorProduct E φ) F

omit [CompleteSpace E] in
/-- `T_x K` is module-compact when `φ(d) K` is for every `d`. -/
theorem tmulLeft_comp_mem (x : E) (K : AdjointableMap Bᵐᵒᵖ F F)
    (h : ∀ d, φ d * K ∈ compactOperator Bᵐᵒᵖ F F) :
    (tmulLeft φ x).comp K ∈ compactOperator Bᵐᵒᵖ F (InteriorTensorProduct E φ) := by
  have hu := CStarAlgebra.increasingApproximateUnit Dᵐᵒᵖ
  have := hu.neBot
  have hx : Tendsto (fun a : Dᵐᵒᵖ ↦ a • x) (CStarAlgebra.approximateUnit Dᵐᵒᵖ) (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp only [CStarModule.norm_smul_sub_self]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      (hu.tendsto_mul_right (CFC.sqrt (inner Dᵐᵒᵖ x x)))
  have hc : Continuous fun y : E ↦ (tmulLeft φ y).comp K :=
    AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun y ↦ (tmulLeft φ y).comp K
         map_zero' := by rw [tmulLeft_zero, zero_comp]
         map_add' := fun y z ↦ by rw [tmulLeft_add, add_comp] } :
        E →+ AdjointableMap Bᵐᵒᵖ F (InteriorTensorProduct E φ)) ‖K‖ fun y ↦ by
      refine (AdjointableMap.opNorm_comp_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_tmulLeft_le (φ := φ) y) (norm_nonneg _)
  refine isClosed_compactOperator.mem_of_tendsto ((hc.tendsto x).comp hx)
    (Eventually.of_forall fun a ↦ ?_)
  have e : (tmulLeft φ (a • x)).comp K = (tmulLeft φ x).comp (φ (unop a) * K) := by
    rw [show a • x = op (unop a) • x by rw [op_unop], tmulLeft_op_smul]
    exact AdjointableMap.ext fun z ↦ by simp only [comp_apply, mul_apply_eq_comp]
  change (tmulLeft φ (a • x)).comp K ∈ compactOperator Bᵐᵒᵖ F (InteriorTensorProduct E φ)
  rw [e]
  exact comp_mem_compactOperator_left _ (h _)

namespace IsConnection

variable {φ S} {F₂ : AdjointableMap Bᵐᵒᵖ F F}
  {G G' : AdjointableMap Bᵐᵒᵖ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)}

omit [CompleteSpace E] in
/-- A connection may be described by the two creation conditions for `(F₂, G)` and
`(F₂*, G*)`. -/
theorem of_tmulLeft_mem
    (h : ∀ x : E, (tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x)) ∈
      compactOperator Bᵐᵒᵖ F (InteriorTensorProduct E φ))
    (h' : ∀ x : E, (tmulLeft φ x).comp F₂.adjoint - G.adjoint.comp (tmulLeft φ (S x)) ∈
      compactOperator Bᵐᵒᵖ F (InteriorTensorProduct E φ)) :
    IsConnection φ S F₂ G :=
  ⟨h, fun x ↦ by
    simpa only [adjoint_sub, adjoint_comp, adjoint_adjoint] using
      adjoint_mem_compactOperator (h' x)⟩

omit [CompleteSpace E] in
protected theorem adjoint (hG : IsConnection φ S F₂ G) :
    IsConnection φ S F₂.adjoint G.adjoint := by
  refine of_tmulLeft_mem (fun x ↦ ?_) fun x ↦ ?_
  · simpa only [adjoint_sub, adjoint_comp, adjoint_adjoint] using
      adjoint_mem_compactOperator (hG.adjoint_mem x)
  · simpa only [adjoint_adjoint] using hG.tmulLeft_mem x

omit [CompleteSpace E] in
/-- The mean of two `F₂`-connections is an `F₂`-connection. -/
theorem midpoint (hG : IsConnection φ S F₂ G) (hG' : IsConnection φ S F₂ G') :
    IsConnection φ S F₂ ((2⁻¹ : ℂ) • (G + G')) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have h : (tmulLeft φ x).comp F₂ - ((2⁻¹ : ℂ) • (G + G')).comp (tmulLeft φ (S x)) =
        (2⁻¹ : ℂ) • (((tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x))) +
          ((tmulLeft φ x).comp F₂ - G'.comp (tmulLeft φ (S x)))) := by
      refine AdjointableMap.ext fun y ↦ ?_
      simp only [sub_apply, comp_apply, smul_apply, add_apply]
      module
    exact h ▸ Submodule.smul_mem _ _ (add_mem (hG.tmulLeft_mem x) (hG'.tmulLeft_mem x))
  · have h : F₂.comp (tmulLeft φ x).adjoint -
          (tmulLeft φ (S x)).adjoint.comp ((2⁻¹ : ℂ) • (G + G')) =
        (2⁻¹ : ℂ) • ((F₂.comp (tmulLeft φ x).adjoint - (tmulLeft φ (S x)).adjoint.comp G) +
          (F₂.comp (tmulLeft φ x).adjoint - (tmulLeft φ (S x)).adjoint.comp G')) := by
      refine AdjointableMap.ext fun y ↦ ?_
      simp only [sub_apply, comp_apply, smul_apply, add_apply, map_smul, map_add]
      module
    exact h ▸ Submodule.smul_mem _ _ (add_mem (hG.adjoint_mem x) (hG'.adjoint_mem x))

/-- A connection graded commutes with `k ⊗ 1` modulo module-compact operators, for every
module-compact `k`: `(k ⊗ 1) G - G (γ k ⊗ 1)` is module-compact. -/
theorem rTensor_comp_sub_mem (hG : IsConnection φ S F₂ G) {k : AdjointableMap Dᵐᵒᵖ E E}
    (hk : k ∈ compactOperator Dᵐᵒᵖ E E) :
    rTensor φ k * G - G * rTensor φ (S.operatorGrading k) ∈
      compactOperator Bᵐᵒᵖ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) := by
  let Φ : AdjointableMap Dᵐᵒᵖ E E →ₗ[ℂ]
      AdjointableMap Bᵐᵒᵖ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) :=
    { toFun k := rTensor φ k * G - G * rTensor φ (S.operatorGrading k)
      map_add' k k' := by
        rw [map_add, rTensor_add, rTensor_add, add_mul, mul_add, add_sub_add_comm]
      map_smul' c k := by
        rw [map_smul, rTensor_smul, rTensor_smul, smul_mul_assoc, mul_smul_comm, smul_sub,
          RingHom.id_apply] }
  have hΦ : Continuous Φ := by
    refine AddMonoidHomClass.continuous_of_bound Φ (2 * ‖G‖) fun k ↦ ?_
    have h₁ : ‖rTensor φ k‖ ≤ ‖k‖ := norm_rTensor_le k
    have h₂ : ‖rTensor φ (S.operatorGrading k)‖ ≤ ‖k‖ :=
      (norm_rTensor_le _).trans_eq (StarAlgEquiv.norm_map S.operatorGrading.toStarAlgEquiv k)
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))).trans_eq ?_
    ring
  have hle : compactOperator Dᵐᵒᵖ E E ≤ (compactOperator Bᵐᵒᵖ (InteriorTensorProduct E φ)
      (InteriorTensorProduct E φ)).comap Φ := by
    refine (compactOperator_le_iff (isClosed_compactOperator.preimage hΦ)).mpr fun x y ↦ ?_
    have h : Φ (rankOne Dᵐᵒᵖ x y) =
        (tmulLeft φ x).comp ((tmulLeft φ y).adjoint.comp G -
            F₂.comp (tmulLeft φ (S y)).adjoint) +
          ((tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x))).comp
            (tmulLeft φ (S y)).adjoint := by
      change rTensor φ (rankOne Dᵐᵒᵖ x y) * G -
        G * rTensor φ (S.operatorGrading (rankOne Dᵐᵒᵖ x y)) = _
      rw [CStarModuleGrading.operatorGrading_rankOne, rTensor_rankOne, rTensor_rankOne]
      refine AdjointableMap.ext fun z ↦ ?_
      simp only [sub_apply, mul_apply_eq_comp, comp_apply, add_apply, map_sub]
      abel
    rw [Submodule.mem_comap, h]
    have h₂ := hG.adjoint_mem (S y)
    rw [S.apply_apply] at h₂
    refine add_mem (comp_mem_compactOperator_left _ ?_)
      (comp_mem_compactOperator_right (hG.tmulLeft_mem x) _)
    rw [← neg_sub]
    exact neg_mem h₂
  exact hle hk

omit [CompleteSpace E] in
/-- A connection for `F₂` is a connection for every `F₂'` differing from `F₂` by a locally compact
operator. -/
theorem of_sub_mem (hG : IsConnection φ S F₂ G) {F₂' : AdjointableMap Bᵐᵒᵖ F F}
    (h₁ : ∀ d, (F₂' - F₂) * φ d ∈ compactOperator Bᵐᵒᵖ F F)
    (h₂ : ∀ d, φ d * (F₂' - F₂) ∈ compactOperator Bᵐᵒᵖ F F) : IsConnection φ S F₂' G := by
  have key (x : E) : (tmulLeft φ x).comp (F₂' - F₂) ∈
      compactOperator Bᵐᵒᵖ F (InteriorTensorProduct E φ) ∧
      (F₂' - F₂).comp (tmulLeft φ x).adjoint ∈
        compactOperator Bᵐᵒᵖ (InteriorTensorProduct E φ) F := by
    have h₃ : (tmulLeft φ x).comp (F₂' - F₂) ∈
        compactOperator Bᵐᵒᵖ F (InteriorTensorProduct E φ) :=
      tmulLeft_comp_mem φ x (F₂' - F₂) h₂
    have h₄ : (tmulLeft φ x).comp (F₂' - F₂).adjoint ∈
        compactOperator Bᵐᵒᵖ F (InteriorTensorProduct E φ) := by
      refine tmulLeft_comp_mem φ x (F₂' - F₂).adjoint fun d ↦ ?_
      have h := adjoint_mem_compactOperator (h₁ (star d))
      have e : φ d * (F₂' - F₂).adjoint = ((F₂' - F₂) * φ (star d)).adjoint := by
        rw [← star_eq_adjoint, ← star_eq_adjoint, star_mul, ← map_star φ, star_star]
      exact e ▸ h
    refine ⟨h₃, ?_⟩
    have h := adjoint_mem_compactOperator h₄
    rwa [adjoint_comp, adjoint_adjoint] at h
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have e : (tmulLeft φ x).comp F₂' - G.comp (tmulLeft φ (S x)) =
        ((tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x))) +
          (tmulLeft φ x).comp (F₂' - F₂) := by
      refine AdjointableMap.ext fun z ↦ ?_
      simp only [comp_apply, sub_apply, add_apply, map_sub]
      abel
    exact e ▸ add_mem (hG.tmulLeft_mem x) (key x).1
  · have e : F₂'.comp (tmulLeft φ x).adjoint - (tmulLeft φ (S x)).adjoint.comp G =
        (F₂.comp (tmulLeft φ x).adjoint - (tmulLeft φ (S x)).adjoint.comp G) +
          (F₂' - F₂).comp (tmulLeft φ x).adjoint := by
      refine AdjointableMap.ext fun z ↦ ?_
      simp only [comp_apply, sub_apply, add_apply]
      abel
    exact e ▸ add_mem (hG.adjoint_mem x) (key x).2

/-- Two `F₂`-connections differ by an operator which is compact after composition with `k ⊗ 1`,
for every module-compact `k`. -/
theorem sub_mul_rTensor_mem (hG : IsConnection φ S F₂ G) (hG' : IsConnection φ S F₂ G')
    {k : AdjointableMap Dᵐᵒᵖ E E} (hk : k ∈ compactOperator Dᵐᵒᵖ E E) :
    (G - G') * rTensor φ k ∈
      compactOperator Bᵐᵒᵖ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) := by
  let Φ : AdjointableMap Dᵐᵒᵖ E E →ₗ[ℂ]
      AdjointableMap Bᵐᵒᵖ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) :=
    { toFun k := (G - G') * rTensor φ k
      map_add' k k' := by rw [rTensor_add, mul_add]
      map_smul' c k := by rw [rTensor_smul, mul_smul_comm, RingHom.id_apply] }
  have hΦ : Continuous Φ := AddMonoidHomClass.continuous_of_bound Φ ‖G - G'‖ fun k ↦ by
    change ‖(G - G') * rTensor φ k‖ ≤ _
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_rTensor_le k) (norm_nonneg _))
  have hle : compactOperator Dᵐᵒᵖ E E ≤ (compactOperator Bᵐᵒᵖ (InteriorTensorProduct E φ)
      (InteriorTensorProduct E φ)).comap Φ := by
    refine (compactOperator_le_iff (isClosed_compactOperator.preimage hΦ)).mpr fun x y ↦ ?_
    have hx : (G - G').comp (tmulLeft φ x) ∈
        compactOperator Bᵐᵒᵖ F (InteriorTensorProduct E φ) := by
      have h := sub_mem (hG'.tmulLeft_mem (S x)) (hG.tmulLeft_mem (S x))
      rw [S.apply_apply] at h
      have e : (G - G').comp (tmulLeft φ x) =
          ((tmulLeft φ (S x)).comp F₂ - G'.comp (tmulLeft φ x)) -
            ((tmulLeft φ (S x)).comp F₂ - G.comp (tmulLeft φ x)) := by
        refine AdjointableMap.ext fun z ↦ ?_
        simp only [comp_apply, sub_apply]
        abel
      exact e ▸ h
    have e : Φ (rankOne Dᵐᵒᵖ x y) = ((G - G').comp (tmulLeft φ x)).comp
        (tmulLeft φ y).adjoint := by
      change (G - G') * rTensor φ (rankOne Dᵐᵒᵖ x y) = _
      rw [rTensor_rankOne]
      exact AdjointableMap.ext fun z ↦ by simp only [mul_apply_eq_comp, comp_apply]
    rw [Submodule.mem_comap, e]
    exact comp_mem_compactOperator_right hx _
  exact hle hk

theorem rTensor_mul_sub_mem (hG : IsConnection φ S F₂ G) (hG' : IsConnection φ S F₂ G')
    {k : AdjointableMap Dᵐᵒᵖ E E} (hk : k ∈ compactOperator Dᵐᵒᵖ E E) :
    rTensor φ k * (G - G') ∈
      compactOperator Bᵐᵒᵖ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) := by
  have h := adjoint_mem_compactOperator
    (hG.adjoint.sub_mul_rTensor_mem hG'.adjoint (adjoint_mem_compactOperator hk))
  have e : rTensor φ k * (G - G') =
      ((G.adjoint - G'.adjoint) * rTensor φ k.adjoint).adjoint := by
    simp only [← star_eq_adjoint, ← rTensorStarAlgHom_apply, ← map_star, star_mul, star_sub,
      star_star]
  exact e ▸ h

end IsConnection

/-! ### Existence of connections -/

variable {φ} {F₂ : AdjointableMap Bᵐᵒᵖ F F} {ι : Type*} {ξ : ι → E}

/-- The operator `∑ i, T_i F₂ T'_i*` assembled from two families `T, T'` of adjointable maps
with `∑ i, T_i T_i* = 1`. -/
private noncomputable def frameSum (F₂ : AdjointableMap Bᵐᵒᵖ F F)
    {T T' : ι → AdjointableMap Bᵐᵒᵖ F (InteriorTensorProduct E φ)}
    (h : ∀ z, HasSum (fun i ↦ T i ((T i).adjoint z)) z)
    (h' : ∀ z, HasSum (fun i ↦ T' i ((T' i).adjoint z)) z) :
    AdjointableMap Bᵐᵒᵖ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) :=
  (hilbertSum.column T h).adjoint.comp
    ((hilbertSum.map (A := Bᵐᵒᵖ) (fun _ : ι ↦ F₂) (C := ‖F₂‖) fun _ ↦ le_rfl).comp
      (hilbertSum.column T' h'))

omit [CompleteSpace E] in
private theorem inner_sub_truncation_eq
    {V' : AdjointableMap Bᵐᵒᵖ (InteriorTensorProduct E φ) (hilbertSum Bᵐᵒᵖ fun _ : ι ↦ F)}
    (hcol' : ∀ z, HasSum (fun i ↦ (tmulLeft φ (S (ξ i))) ((tmulLeft φ (S (ξ i))).adjoint z)) z)
    (hV' : V' = hilbertSum.column (fun i ↦ tmulLeft φ (S (ξ i))) hcol')
    (x : E) (y : F) (s : Finset ι) [DecidableEq ι]
    {w ws : hilbertSum Bᵐᵒᵖ fun _ : ι ↦ F} (hw : w = V' (tmulLeft φ (S x) y))
    (hws : ws = ∑ i ∈ s, hilbertSum.single Bᵐᵒᵖ (fun _ : ι ↦ F) i (w i))
    (hcoord : ∀ i, w i = φ (γD (unop (inner Dᵐᵒᵖ (ξ i) x))) y) :
    inner Bᵐᵒᵖ (w - ws) (w - ws) = inner Bᵐᵒᵖ y (φ (γD (unop (inner Dᵐᵒᵖ x
      (x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x)))) y) := by
  have hsq (d : D) : inner Bᵐᵒᵖ (φ (γD d) y) (φ (γD d) y) =
      inner Bᵐᵒᵖ y (φ (γD (star d * d)) y) := by
    rw [map_mul γD, map_star γD, map_mul φ, map_star φ, mul_apply_eq_comp, star_eq_adjoint,
      adjoint_inner_right]
  have hws' (i : ι) : ws i = if i ∈ s then w i else 0 := by
    rw [hws, hilbertSum.sum_apply]
    simp only [hilbertSum.single_apply_apply, Pi.single_apply, Finset.sum_ite_eq]
  have hfin : HasSum (fun i ↦ if i ∈ s then inner Bᵐᵒᵖ (w i) (w i) else 0)
      (∑ i ∈ s, inner Bᵐᵒᵖ (w i) (w i)) := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι)
      (f := fun i ↦ if i ∈ s then inner Bᵐᵒᵖ (w i) (w i) else 0) (s := s)
      fun i hi ↦ ite_eq_right hi
    rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi] at h
  have h : inner Bᵐᵒᵖ (w - ws) (w - ws) =
      inner Bᵐᵒᵖ w w - ∑ i ∈ s, inner Bᵐᵒᵖ (w i) (w i) := by
    refine (hilbertSum.hasSum_inner (w - ws) (w - ws)).unique
      (((hilbertSum.hasSum_inner w w).sub hfin).congr_fun fun i ↦ ?_)
    rw [hilbertSum.sub_apply, hws']
    split_ifs <;> simp
  have hww : inner Bᵐᵒᵖ w w = inner Bᵐᵒᵖ y (φ (γD (unop (inner Dᵐᵒᵖ x x))) y) := by
    have hiso (z z' : InteriorTensorProduct E φ) : inner Bᵐᵒᵖ (V' z) (V' z') =
        inner Bᵐᵒᵖ z z' := by
      rw [← adjoint_inner_right, ← comp_apply, hV', hilbertSum.adjoint_column_comp_column,
        id_apply]
    rw [hw, hiso, tmulLeft_apply, inner_tmul_tmul, S.inner_map_map, StarGrading.op_apply, unop_op]
  have hd : unop (inner Dᵐᵒᵖ x (x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x)) =
      unop (inner Dᵐᵒᵖ x x) - ∑ i ∈ s,
        star (unop (inner Dᵐᵒᵖ (ξ i) x)) * unop (inner Dᵐᵒᵖ (ξ i) x) := by
    rw [CStarModule.inner_sub_right, inner_sum_right, unop_sub, Finset.unop_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [rankOne_apply, CStarModule.inner_smul_right, unop_mul, ← unop_star, star_inner]
  rw [h, hww, hd]
  simp only [map_sub, map_sum, sub_apply, sum_apply, CStarModule.inner_sub_right,
    inner_sum_right]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [hcoord, hsq])

omit [CompleteSpace E] in
private theorem norm_sum_tmulLeft_le
    (hcol : ∀ z, HasSum (fun i ↦ (tmulLeft φ (ξ i)) ((tmulLeft φ (ξ i)).adjoint z)) z)
    (hcol' : ∀ z, HasSum (fun i ↦ (tmulLeft φ (S (ξ i))) ((tmulLeft φ (S (ξ i))).adjoint z)) z)
    (x : E) (s : Finset ι) :
    ‖(frameSum F₂ hcol hcol').comp (tmulLeft φ (S x)) -
        ∑ i ∈ s, (tmulLeft φ (ξ i)).comp
          (F₂.comp (φ (γD (unop (inner Dᵐᵒᵖ (ξ i) x)))))‖ ≤
      ‖F₂‖ * √(‖x‖ * ‖x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x‖) := by
  classical
  refine AdjointableMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  set V := hilbertSum.column (fun i ↦ tmulLeft φ (ξ i)) hcol with hV
  set V' := hilbertSum.column (fun i ↦ tmulLeft φ (S (ξ i))) hcol' with hV'
  set M := hilbertSum.map (A := Bᵐᵒᵖ) (fun _ : ι ↦ F₂) (C := ‖F₂‖) fun _ ↦ le_rfl with hM
  set w := V' (tmulLeft φ (S x) y) with hw
  set ws := ∑ i ∈ s, hilbertSum.single Bᵐᵒᵖ (fun _ : ι ↦ F) i (w i) with hws
  have hcoord (i : ι) : w i = φ (γD (unop (inner Dᵐᵒᵖ (ξ i) x))) y := by
    have h : (tmulLeft φ (S (ξ i))).adjoint.comp (tmulLeft φ (S x)) =
        φ (γD (unop (inner Dᵐᵒᵖ (ξ i) x))) := by
      rw [adjoint_tmulLeft_comp_tmulLeft, S.inner_map_map, StarGrading.op_apply, unop_op]
    rw [hw, hV', hilbertSum.column_apply, ← comp_apply, h]
  have hVs (v : F) (i : ι) : V.adjoint (hilbertSum.single Bᵐᵒᵖ (fun _ : ι ↦ F) i v) =
      tmulLeft φ (ξ i) v := by
    rw [← comp_apply, hV, hilbertSum.adjoint_column_comp_single]
  have hMs (i : ι) (v : F) : M (hilbertSum.single Bᵐᵒᵖ (fun _ : ι ↦ F) i v) =
      hilbertSum.single Bᵐᵒᵖ (fun _ : ι ↦ F) i (F₂ v) := by
    rw [hM, hilbertSum.map_single]
  have hsplit : ((V.adjoint.comp (M.comp V')).comp (tmulLeft φ (S x)) -
        ∑ i ∈ s, (tmulLeft φ (ξ i)).comp
          (F₂.comp (φ (γD (unop (inner Dᵐᵒᵖ (ξ i) x)))))) y = V.adjoint (M (w - ws)) := by
    rw [map_sub, map_sub, hws, map_sum, map_sum, sub_apply, sum_apply]
    simp only [comp_apply, ← hw]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [hMs, hVs, hcoord])
  have htail : ‖w - ws‖ ^ 2 ≤
      ‖x‖ * ‖x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x‖ * ‖y‖ ^ 2 := by
    set d := unop (inner Dᵐᵒᵖ x (x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x)) with hd
    have h : inner Bᵐᵒᵖ (w - ws) (w - ws) = inner Bᵐᵒᵖ y (φ (γD d) y) := by
      refine inner_sub_truncation_eq S hcol' hV' x y s (w := w) (ws := ws) hw hws hcoord
    rw [norm_sq_eq Bᵐᵒᵖ (x := w - ws), h]
    have h₁ : ‖φ (γD d)‖ ≤ ‖x‖ * ‖x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x‖ := by
      refine (NonUnitalStarAlgHom.norm_apply_le φ _).trans ?_
      rw [← StarGrading.coe_toStarAlgEquiv, StarAlgEquiv.norm_map, hd, norm_unop]
      exact norm_inner_le (A := Dᵐᵒᵖ) E
    refine (norm_inner_le (A := Bᵐᵒᵖ) F).trans ?_
    refine (mul_le_mul_of_nonneg_left (((φ (γD d)).toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
    ring
  rw [frameSum, ← hV, ← hV', ← hM, hsplit]
  refine (hilbertSum.norm_adjoint_column_apply_le _ hcol _).trans
    ((M.toContinuousLinearMap.le_opNorm _).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul (hilbertSum.norm_map_le _ (norm_nonneg _)) ?_ (norm_nonneg _)
    (norm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le htail

omit [CompleteSpace E] [CompleteSpace F] in
private theorem adjoint_frameSum
    {T T' : ι → AdjointableMap Bᵐᵒᵖ F (InteriorTensorProduct E φ)}
    (h : ∀ z, HasSum (fun i ↦ T i ((T i).adjoint z)) z)
    (h' : ∀ z, HasSum (fun i ↦ T' i ((T' i).adjoint z)) z) :
    (frameSum F₂ h h').adjoint = frameSum F₂.adjoint h' h := by
  have hM : (hilbertSum.map (A := Bᵐᵒᵖ) (fun _ : ι ↦ F₂) (C := ‖F₂‖) fun _ ↦ le_rfl).adjoint =
      hilbertSum.map (A := Bᵐᵒᵖ) (fun _ : ι ↦ F₂.adjoint) (C := ‖F₂.adjoint‖) fun _ ↦ le_rfl := by
    refine AdjointableMap.ext fun x ↦ hilbertSum.ext fun i ↦ ?_
    rw [hilbertSum.adjoint_map_apply, hilbertSum.map_apply]
  refine AdjointableMap.ext fun z ↦ ?_
  simp only [frameSum, adjoint_comp, adjoint_adjoint, comp_apply, hM]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem hasSum_frameSum (F₂ : AdjointableMap Bᵐᵒᵖ F F)
    {T T' : ι → AdjointableMap Bᵐᵒᵖ F (InteriorTensorProduct E φ)}
    (h : ∀ z, HasSum (fun i ↦ T i ((T i).adjoint z)) z)
    (h' : ∀ z, HasSum (fun i ↦ T' i ((T' i).adjoint z)) z) (z : InteriorTensorProduct E φ) :
    HasSum (fun i ↦ T i (F₂ ((T' i).adjoint z))) (frameSum F₂ h h' z) := by
  rw [frameSum, comp_apply, comp_apply]
  refine (hilbertSum.hasSum_adjoint_column T h
    (hilbertSum.map (A := Bᵐᵒᵖ) (fun _ : ι ↦ F₂) (C := ‖F₂‖) (fun _ ↦ le_rfl)
      (hilbertSum.column T' h' z))).congr_fun fun i ↦ ?_
  rw [hilbertSum.map_apply, hilbertSum.column_apply]

omit [CompleteSpace E] in
private theorem tmulLeft_comp_sub_frameSum_mem
    (hF : ∀ d, F₂ * φ d - φ (γD d) * F₂ ∈ compactOperator Bᵐᵒᵖ F F)
    (hsum : ∀ x, HasSum (fun i ↦ rankOne Dᵐᵒᵖ (ξ i) (ξ i) x) x)
    (hcol : ∀ z, HasSum (fun i ↦ (tmulLeft φ (ξ i)) ((tmulLeft φ (ξ i)).adjoint z)) z)
    (hcol' : ∀ z, HasSum (fun i ↦ (tmulLeft φ (S (ξ i))) ((tmulLeft φ (S (ξ i))).adjoint z)) z)
    (x : E) :
    (tmulLeft φ x).comp F₂ - (frameSum F₂ hcol hcol').comp (tmulLeft φ (S x)) ∈
      compactOperator Bᵐᵒᵖ F (InteriorTensorProduct E φ) := by
  set a : ι → D := fun i ↦ unop (inner Dᵐᵒᵖ (ξ i) x) with ha
  set y : Finset ι → E := fun s ↦ ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x with hy
  have hylim : Tendsto y atTop (𝓝 x) := hsum x
  set P : Finset ι → AdjointableMap Bᵐᵒᵖ F (InteriorTensorProduct E φ) := fun s ↦
    ∑ i ∈ s, (tmulLeft φ (ξ i)).comp (φ (a i) * F₂ - F₂ * φ (γD (a i))) with hP
  set Q : Finset ι → AdjointableMap Bᵐᵒᵖ F (InteriorTensorProduct E φ) := fun s ↦
    ∑ i ∈ s, (tmulLeft φ (ξ i)).comp (F₂.comp (φ (γD (a i)))) with hQ
  have hPmem (s : Finset ι) : P s ∈ compactOperator Bᵐᵒᵖ F (InteriorTensorProduct E φ) := by
    refine sum_mem fun i _ ↦ comp_mem_compactOperator_left _ ?_
    have h := neg_mem (hF (γD (a i)))
    rwa [γD.apply_apply, neg_sub] at h
  have hPeq (s : Finset ι) : P s = (tmulLeft φ (y s)).comp F₂ - Q s := by
    have h : tmulLeft φ (y s) = ∑ i ∈ s, (tmulLeft φ (ξ i)).comp (φ (a i)) := by
      rw [hy]
      dsimp only
      rw [tmulLeft_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← tmulLeft_op_smul, ha, rankOne_apply]
      dsimp only
      rw [op_unop]
    refine AdjointableMap.ext fun z ↦ ?_
    simp only [hP, hQ, h, sum_apply, sub_apply, comp_apply, mul_apply_eq_comp, map_sub,
      Finset.sum_sub_distrib]
  have h₁ : Tendsto (fun s ↦ (tmulLeft φ (y s)).comp F₂) atTop (𝓝 ((tmulLeft φ x).comp F₂)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun s ↦ ‖y s - x‖ * ‖F₂‖) (fun s ↦ ?_) ?_)
    · have h : (tmulLeft φ (y s)).comp F₂ - (tmulLeft φ x).comp F₂ =
          (tmulLeft φ (y s - x)).comp F₂ :=
        AdjointableMap.ext fun z ↦ by simp [tmulLeft_sub]
      rw [h]
      exact (AdjointableMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_tmulLeft_le (φ := φ) _) (norm_nonneg _))
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hylim).mul_const ‖F₂‖
  have h₂ : Tendsto Q atTop (𝓝 ((frameSum F₂ hcol hcol').comp (tmulLeft φ (S x)))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun s ↦ ‖F₂‖ * √(‖x‖ * ‖x - y s‖)) (fun s ↦ ?_) ?_)
    · rw [norm_sub_rev]
      exact norm_sum_tmulLeft_le S hcol hcol' x s
    · have h : Tendsto (fun s ↦ ‖x - y s‖) atTop (𝓝 0) := by
        simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hylim
      simpa using ((h.const_mul ‖x‖).sqrt).const_mul ‖F₂‖
  refine isClosed_compactOperator.mem_of_tendsto (h₁.sub h₂) (Eventually.of_forall fun s ↦ ?_)
  exact hPeq s ▸ hPmem s

omit [CompleteSpace E] in
/-- The maps `y ↦ x ⊗ y` are graded: `S (x ⊗ y) = S x ⊗ S y`. -/
theorem grading_comp_tmulLeft {γB : StarGrading B} {SF : CStarModuleGrading γB.op F}
    (hφ' : ∀ b y, SF (φ b y) = φ (γD b) (SF y)) (x : E) (y : F) :
    grading S SF hφ' (tmulLeft φ x y) = tmulLeft φ (S x) (SF y) := by
  rw [tmulLeft_apply, tmulLeft_apply, grading_tmul]

omit [CompleteSpace E] in
theorem adjoint_tmulLeft_grading {γB : StarGrading B} {SF : CStarModuleGrading γB.op F}
    (hφ' : ∀ b y, SF (φ b y) = φ (γD b) (SF y)) (x : E) (z : InteriorTensorProduct E φ) :
    (tmulLeft φ x).adjoint (grading S SF hφ' z) =
      SF ((tmulLeft φ (S x)).adjoint z) := by
  set T := grading S SF hφ' with hT
  refine CStarModule.ext_inner_left (A := Bᵐᵒᵖ) fun w ↦ ?_
  have h : T (tmulLeft φ (S x) (SF w)) = tmulLeft φ x w := by
    rw [hT, grading_comp_tmulLeft S hφ', S.apply_apply, SF.apply_apply]
  have h' := SF.inner_map_map (SF w) ((tmulLeft φ (S x)).adjoint z)
  rw [SF.apply_apply] at h'
  rw [adjoint_inner_right, h', adjoint_inner_right, ← h, T.inner_map_map]

omit [CompleteSpace E] in
private theorem hasSum_rankOne_grading
    (hsum : ∀ x, HasSum (fun i ↦ rankOne Dᵐᵒᵖ (ξ i) (ξ i) x) x) (x : E) :
    HasSum (fun i ↦ rankOne Dᵐᵒᵖ (S (ξ i)) (S (ξ i)) x) x := by
  have h := (hsum (S x)).map S.toLinearIsometryEquiv S.toLinearIsometryEquiv.continuous
  simp only [CStarModuleGrading.coe_toLinearIsometryEquiv, S.apply_apply] at h
  refine h.congr_fun fun i ↦ ?_
  rw [Function.comp_apply, ← CStarModuleGrading.operatorGrading_rankOne,
    CStarModuleGrading.operatorGrading_apply]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem adjoint_mul_sub_mem
    (hF : ∀ d, F₂ * φ d - φ (γD d) * F₂ ∈ compactOperator Bᵐᵒᵖ F F) (d : D) :
    F₂.adjoint * φ d - φ (γD d) * F₂.adjoint ∈ compactOperator Bᵐᵒᵖ F F := by
  have h := adjoint_mem_compactOperator (hF (γD (star d)))
  have h' : star (F₂ * φ (γD (star d)) - φ (γD (γD (star d))) * F₂) =
      -(F₂.adjoint * φ d - φ (γD d) * F₂.adjoint) := by
    rw [γD.apply_apply, star_sub, star_mul, star_mul, ← map_star φ, ← map_star φ,
      ← map_star γD, star_star, neg_sub, star_eq_adjoint]
  rw [← star_eq_adjoint, h'] at h
  simpa only [neg_neg] using neg_mem h

omit [CompleteSpace E] in
private theorem isConnection_frameSum
    (hF : ∀ d, F₂ * φ d - φ (γD d) * F₂ ∈ compactOperator Bᵐᵒᵖ F F)
    (hsum : ∀ x, HasSum (fun i ↦ rankOne Dᵐᵒᵖ (ξ i) (ξ i) x) x)
    (h₁ : ∀ z, HasSum (fun i ↦ (tmulLeft φ (ξ i)) ((tmulLeft φ (ξ i)).adjoint z)) z)
    (h₂ : ∀ z, HasSum (fun i ↦ (tmulLeft φ (S (ξ i))) ((tmulLeft φ (S (ξ i))).adjoint z)) z) :
    IsConnection φ S F₂ (frameSum F₂ h₁ h₂) := by
  refine IsConnection.of_tmulLeft_mem
    (fun x ↦ tmulLeft_comp_sub_frameSum_mem S hF hsum h₁ h₂ x) fun x ↦ ?_
  have h₁' (z : InteriorTensorProduct E φ) : HasSum (fun i ↦ (tmulLeft φ (S (S (ξ i))))
      ((tmulLeft φ (S (S (ξ i)))).adjoint z)) z := by
    simpa only [S.apply_apply] using h₁ z
  have h := tmulLeft_comp_sub_frameSum_mem (ξ := fun i ↦ S (ξ i)) S
    (adjoint_mul_sub_mem hF) (hasSum_rankOne_grading S hsum) h₂ h₁' x
  have hG : frameSum F₂.adjoint h₂ h₁' = frameSum F₂.adjoint h₂ h₁ :=
    AdjointableMap.ext fun u ↦ (hasSum_frameSum F₂.adjoint h₂ h₁' u).unique
      ((hasSum_frameSum F₂.adjoint h₂ h₁ u).congr_fun fun i ↦ by simp only [S.apply_apply])
  rw [adjoint_frameSum, ← hG]
  exact h

omit [CompleteSpace E] in
private theorem grading_frameSum_grading {γB : StarGrading B} {SF : CStarModuleGrading γB.op F}
    (hφ' : ∀ b y, SF (φ b y) = φ (γD b) (SF y)) (hodd : F₂ ∈ SF.operatorGrading.odd)
    {η : ι → E}
    (h : ∀ z : InteriorTensorProduct E φ,
      HasSum (fun i ↦ (tmulLeft φ (η i)) ((tmulLeft φ (η i)).adjoint z)) z)
    (h' : ∀ z : InteriorTensorProduct E φ,
      HasSum (fun i ↦ (tmulLeft φ (S (η i))) ((tmulLeft φ (S (η i))).adjoint z)) z)
    (z : InteriorTensorProduct E φ) :
    grading S SF hφ' (frameSum F₂ h h' (grading S SF hφ' z)) = -frameSum F₂ h' h z := by
  have hFodd (y : F) : F₂ (SF y) = -SF (F₂ y) :=
    CStarModuleGrading.mem_odd_operatorGrading_iff.mp hodd y
  set T := grading S SF hφ'
  have h₃ := (hasSum_frameSum F₂ h h' (T z)).map T.toLinearIsometryEquiv
    T.toLinearIsometryEquiv.continuous
  rw [CStarModuleGrading.coe_toLinearIsometryEquiv] at h₃
  refine h₃.unique (((hasSum_frameSum F₂ h' h z).neg).congr_fun fun i ↦ ?_)
  rw [Function.comp_apply, adjoint_tmulLeft_grading S hφ', hFodd, map_neg, map_neg,
    grading_comp_tmulLeft S hφ', SF.apply_apply, S.apply_apply]

/-- **Existence of connections.** Let `E` be a countably generated graded Hilbert module over a
graded C⋆-algebra `D`, let `φ` be a graded left action of `D` on a graded Hilbert module
`F`, and let `F₂` be an odd adjointable operator on `F` whose graded commutators with `φ` are
module-compact. Then there is an odd `F₂`-connection on `E ⊗_D F`, which is self-adjoint when
`F₂` is. -/
theorem exists_isConnection {γB : StarGrading B} {SF : CStarModuleGrading γB.op F}
    (hE : IsCountablyGenerated Dᵐᵒᵖ E)
    (hodd : F₂ ∈ SF.operatorGrading.odd)
    (hF : ∀ d, F₂ * φ d - φ (γD d) * F₂ ∈ compactOperator Bᵐᵒᵖ F F)
    (hφ' : ∀ b y, SF (φ b y) = φ (γD b) (SF y)) :
    ∃ G, IsConnection φ S F₂ G ∧ G ∈ (grading S SF hφ').operatorGrading.odd ∧
      (IsSelfAdjoint F₂ → IsSelfAdjoint G) := by
  obtain ⟨ξ, -, hsum⟩ := hE.exists_hasSum_rankOne_self
  have hS (x : E) : S (S x) = x := S.apply_apply x
  have hsum' := hasSum_rankOne_grading S hsum
  have hcol (η : ℕ → E)
      (hs : ∀ x, HasSum (fun i ↦ rankOne Dᵐᵒᵖ (η i) (η i) x) x)
      (z : InteriorTensorProduct E φ) :
      HasSum (fun i ↦ (tmulLeft φ (η i)) ((tmulLeft φ (η i)).adjoint z)) z :=
    (hasSum_rTensor_rankOne_apply φ hs z).congr_fun fun i ↦ by
      rw [rTensor_rankOne, comp_apply]
  have h₁ := hcol ξ hsum
  have h₂ := hcol (fun i ↦ S (ξ i)) hsum'
  have h₁' (z : InteriorTensorProduct E φ) : HasSum (fun i ↦ (tmulLeft φ (S (S (ξ i))))
      ((tmulLeft φ (S (S (ξ i)))).adjoint z)) z := by
    simpa only [hS] using h₁ z
  set G₀ := frameSum F₂ h₁ h₂ with hG₀
  set G₁ := frameSum F₂ h₂ h₁ with hG₁
  have hG₀c : IsConnection φ S F₂ G₀ := isConnection_frameSum S hF hsum h₁ h₂
  have hG₁c : IsConnection φ S F₂ G₁ := by
    have h := isConnection_frameSum (ξ := fun i ↦ S (ξ i)) S hF hsum' h₂ h₁'
    have hG : frameSum F₂ h₂ h₁' = G₁ :=
      AdjointableMap.ext fun u ↦ (hasSum_frameSum F₂ h₂ h₁' u).unique
        ((hasSum_frameSum F₂ h₂ h₁ u).congr_fun fun i ↦ by simp only [hS])
    rwa [hG] at h
  refine ⟨(2⁻¹ : ℂ) • (G₀ + G₁), hG₀c.midpoint hG₁c, ?_, fun hsa ↦ ?_⟩
  · have hG : frameSum F₂ h₁' h₂ = G₀ :=
      AdjointableMap.ext fun u ↦ (hasSum_frameSum F₂ h₁' h₂ u).unique
        ((hasSum_frameSum F₂ h₁ h₂ u).congr_fun fun i ↦ by simp only [hS])
    have hG' : frameSum F₂ h₂ h₁' = G₁ :=
      AdjointableMap.ext fun u ↦ (hasSum_frameSum F₂ h₂ h₁' u).unique
        ((hasSum_frameSum F₂ h₂ h₁ u).congr_fun fun i ↦ by simp only [hS])
    have h₀ := grading_frameSum_grading S hφ' hodd h₁ h₂
    have h₀' := grading_frameSum_grading S hφ' hodd h₂ h₁'
    rw [hG, hG'] at h₀'
    refine CStarModuleGrading.mem_odd_operatorGrading_iff.mpr fun z ↦ ?_
    set T := grading S SF hφ'
    have e₀ : G₀ (T z) = -T (G₁ z) := by
      have h := congrArg T (h₀ z)
      rwa [T.apply_apply, map_neg] at h
    have e₁ : G₁ (T z) = -T (G₀ z) := by
      have h := congrArg T (h₀' z)
      rwa [T.apply_apply, map_neg] at h
    rw [smul_apply, smul_apply, add_apply, add_apply, e₀, e₁, map_smul, map_add]
    module
  · have hsa' : F₂.adjoint = F₂ := by rw [← star_eq_adjoint, hsa.star_eq]
    have h : G₀.adjoint = G₁ := by rw [hG₀, hG₁, adjoint_frameSum, hsa']
    rw [isSelfAdjoint_iff, star_smul, star_add, star_eq_adjoint, star_eq_adjoint, ← h,
      adjoint_adjoint, add_comm]
    simp

end TauCeti.InteriorTensorProduct
