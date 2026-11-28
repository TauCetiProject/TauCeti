/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
public import TauCeti.Analysis.CStarAlgebra.MinTensor.CompletelyPositive
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Matrix
import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Nuclear C*-algebras are exact

Tensoring a closed-ideal sequence with a full matrix algebra preserves exactness entrywise.
The completely positive factorizations of the identity on a nuclear C*-algebra through matrix
algebras still converge pointwise in norm after tensoring with a C*-algebra. They therefore
approximate each element of the kernel of the tensored quotient map by elements of the closed
image of the tensored inclusion.
-/

public section

noncomputable section

open Filter TensorProduct
open scoped CStarAlgebra ComplexOrder Topology

universe w

namespace TauCeti.CStarAlgebra

open MinTensorProduct TwoSidedIdeal.Quotient

/-- Tensoring a closed-ideal sequence with a full matrix algebra preserves exactness. -/
instance isExact_cstarMatrix (n : Type*) [Fintype n] : IsExact.{w} (CStarMatrix n n ℂ) := by
  classical
  refine isExact_iff.2 fun B _ J _ x hx ↦ ?_
  let := _root_.CStarAlgebra.spectralOrder B
  let := _root_.CStarAlgebra.spectralOrderedRing B
  let := _root_.CStarAlgebra.spectralOrder (B ⧸ J)
  let := _root_.CStarAlgebra.spectralOrderedRing (B ⧸ J)
  let y := cstarMatrixEquiv n B x
  have hy : CStarMatrix.mapₙₐ (mkStarAlgHom J) y = 0 := by
    rw [← cstarMatrixEquiv_map, hx, map_zero]
  have hmem (i j : n) : y i j ∈ J := by
    apply (TwoSidedIdeal.Quotient.eq_zero_iff_mem).1
    have hentry := congrArg (fun z : CStarMatrix n n (B ⧸ J) ↦ z i j) hy
    simpa only [CStarMatrix.mapₙₐ_apply, CStarMatrix.mapₗ_apply, CStarMatrix.map_apply,
      LinearMap.coe_ofClass, mkStarAlgHom_apply, CStarMatrix.zero_apply] using hentry
  let z : CStarMatrix n n J := CStarMatrix.ofMatrix fun i j ↦ ⟨y i j, hmem i j⟩
  refine ⟨(cstarMatrixEquiv n J).symm z, (cstarMatrixEquiv n B).injective ?_⟩
  change cstarMatrixEquiv n B (map (.id ℂ _) J.starAlgHom ((cstarMatrixEquiv n J).symm z)) = y
  rw [cstarMatrixEquiv_map, StarAlgEquiv.apply_symm_apply]
  refine CStarMatrix.ext fun i j ↦ ?_
  simp only [CStarMatrix.mapₙₐ_apply, CStarMatrix.mapₗ_apply, CStarMatrix.map_apply,
    LinearMap.coe_ofClass, TwoSidedIdeal.starAlgHom_apply, z]
  rfl

end TauCeti.CStarAlgebra

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable {A A' B B' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B']

private theorem map_rTensorCP_apply (φ : A →CP A') (f : B →⋆ₙₐ[ℂ] B')
    (x : MinTensorProduct A B) :
    map (.id ℂ A') f (rTensorCP B φ x) = rTensorCP B' φ (map (.id ℂ A) f x) := by
  let left : MinTensorProduct A B →L[ℂ] MinTensorProduct A' B' :=
    (map (.id ℂ A') f).toContinuousLinearMap ∘L rTensorCP B φ
  let right : MinTensorProduct A B →L[ℂ] MinTensorProduct A' B' :=
    rTensorCP B' φ ∘L (map (.id ℂ A) f).toContinuousLinearMap
  have h : left = right := continuousLinearMap_ext fun a b ↦ by
    simp [left, right]
  simpa [left, right] using congrArg (fun F : MinTensorProduct A B →L[ℂ] _ ↦ F x) h

private theorem tendsto_rTensorCP_apply_of_contracting {ι : Type*} {l : Filter ι}
    {φ : ι → A →CP A} (hbound : ∀ i a, ‖φ i a‖ ≤ ‖a‖)
    (hφ : ∀ a, Tendsto (fun i ↦ φ i a) l (𝓝 a)) (x : MinTensorProduct A B) :
    Tendsto (fun i ↦ rTensorCP B (φ i) x) l (𝓝 x) := by
  refine ContinuousLinearMap.tendsto_apply_of_dense denseRange_of (g := .id ℂ _) (C := 1)
    (Eventually.of_forall fun i ↦ (norm_rTensorCP_le _).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simpa using hbound i))) ?_ x
  rintro _ ⟨z, rfl⟩
  simp only [ContinuousLinearMap.id_apply]
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [rTensorCP_of_tmul]
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hb : 0 < ‖b‖ + 1 := by positivity
    filter_upwards [Metric.tendsto_nhds.1 (hφ a) (ε / (‖b‖ + 1)) (div_pos hε hb)]
      with i hi
    rw [dist_eq_norm, ← map_sub, ← sub_tmul, norm_of_tmul]
    rw [dist_eq_norm, lt_div_iff₀ hb] at hi
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)).trans_lt hi
  | add z₁ z₂ h₁ h₂ =>
    simpa only [map_add] using h₁.add h₂

end TauCeti.MinTensorProduct

namespace TauCeti.CStarAlgebra

open CompletelyPositiveMap MinTensorProduct TwoSidedIdeal.Quotient

/-- A possibly nonunital nuclear C*-algebra is exact. -/
theorem IsNuclear.isExact {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [IsNuclear A] : IsExact.{w} A := by
  classical
  obtain ⟨n, α, β, hα, hβ, ht⟩ := (IsNuclear.isNuclearContraction_id (A := A)).exists_tendsto
  refine isExact_iff.2 fun B _ J _ x hx ↦ ?_
  have hlim : Tendsto (fun i ↦ rTensorCP B ((β i).comp (α i)) x) atTop (𝓝 x) :=
    tendsto_rTensorCP_apply_of_contracting
      (fun i a ↦ by simpa [comp_apply] using (hβ i _).trans (hα i a))
      (by simpa using ht) x
  refine (NonUnitalStarAlgHom.isClosed_setRange _).mem_of_tendsto hlim
    (Eventually.of_forall fun i ↦ ?_)
  let M := CStarMatrix (Fin (n i)) (Fin (n i)) ℂ
  have hker : map (.id ℂ M) (mkStarAlgHom J) (rTensorCP B (α i) x) = 0 := by
    rw [map_rTensorCP_apply, hx, map_zero]
  obtain ⟨z, hz⟩ := (IsExact.exact_map (A := M) B J _).1 hker
  refine ⟨rTensorCP J (β i) z, ?_⟩
  rw [map_rTensorCP_apply, hz, rTensorCP_comp, ContinuousLinearMap.comp_apply]

end TauCeti.CStarAlgebra
