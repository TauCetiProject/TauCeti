/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Full
public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Full
import TauCeti.Analysis.CStarAlgebra.Action.Covariant.Ideal
import TauCeti.Analysis.CStarAlgebra.Action.Covariant.Subrepresentation

/-!
# The full crossed product of the trivial central cocycle

The compact-support isomorphism at the trivial cocycle extends to the full crossed products.
For the untwisted universal norm, it suffices to use nondegenerate covariant pairs. The
integrated form of a degenerate pair is the extension by zero of its restriction to the
essential subspace of the coefficient representation.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.CStarAction.CentralCocycle.FullCrossedProduct

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  (α : CStarAction G A) (μ : Measure G) [μ.IsHaarMeasure]

private theorem norm_untwisted_integratedStarAlgHom_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : CovariantRepresentation α H)
    (f : (1 : CentralCocycle α).ConvolutionAlgebra μ) :
    ‖P.integratedStarAlgHom μ (ConvolutionAlgebra.oneStarAlgEquiv α μ f)‖ ≤ ‖of 1 μ f‖ := by
  let W := P.coefficient.essentialSubspace
  let V := W.subtypeₗᵢ
  have hV : Set.range V = (W : Set H) := Subtype.range_coe_subtype
  have hπ (a : A) : Set.MapsTo (P.coefficient a) (Set.range V) (Set.range V) := by
    rw [hV]
    exact fun x _ ↦ P.coefficient.apply_mem_essentialSubspace a x
  have hU (s : G) : Set.MapsTo (P.group s) (Set.range V) (Set.range V) := by
    rw [hV]
    exact fun _ hx ↦ P.group_apply_mem_essentialSubspace s hx
  let Q := CovariantRepresentation.restrict (P := P) hπ hU
  have hQ : Q.coefficient.IsNondegenerate := by
    have heq : Q.coefficient = P.coefficient.restrictEssentialSubspace := by
      ext a x
      rw [P.coefficient.coe_restrictEssentialSubspace_apply]
      exact CovariantRepresentation.restrict_coefficient_apply hπ hU a x
    rw [heq]
    exact P.coefficient.isNondegenerate_restrictEssentialSubspace
  have hQnorm := norm_integratedStarAlgHom_le_norm_of (Q.toCentralCovariantPair hQ) f
  simp only [CentralCovariantPair.integratedStarAlgHom_apply,
    CovariantRepresentation.toCentralCovariantPair_integratedOperator] at hQnorm
  rw [CovariantRepresentation.integratedStarAlgHom_apply, ConvolutionAlgebra.oneStarAlgEquiv_apply,
    ConvolutionAlgebra.ofConv_untwistLinearEquiv]
  let T := P.integratedOperator μ f.ofConv
  refine T.opNorm_le_bound (norm_nonneg _) fun ξ ↦ ?_
  let η := W.orthogonalProjectionOnto ξ
  have hη : V η = W.starProjection ξ := W.coe_orthogonalProjectionOnto_apply ξ
  have heq : T (V η) = T ξ := by
    rw [hη]
    simp only [T, CovariantRepresentation.integratedOperator_apply]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have hcomm := DFunLike.congr_fun (P.commute_starProjection_essentialSubspace_group s).eq ξ
    simp only [mul_apply_eq_comp] at hcomm
    simp only [W, ← hcomm, P.coefficient.apply_starProjection_essentialSubspace]
  rw [← heq, ← CovariantRepresentation.restrict_integratedOperator_apply hπ hU, V.norm_map]
  exact ((Q.integratedOperator μ f.ofConv).le_of_opNorm_le hQnorm η).trans
    (mul_le_mul_of_nonneg_left (W.norm_orthogonalProjectionOnto_apply_le ξ) (norm_nonneg _))

/-- For the trivial cocycle, the identity on compactly supported functions preserves the full
crossed-product norm. -/
theorem norm_untwist_of (f : (1 : CentralCocycle α).ConvolutionAlgebra μ) :
    ‖CStarAction.FullCrossedProduct.of α μ (ConvolutionAlgebra.oneStarAlgEquiv α μ f)‖ =
      ‖of 1 μ f‖ := by
  refine le_antisymm ?_ ?_
  · rw [CStarAction.FullCrossedProduct.norm_of, CStarAction.ConvolutionAlgebra.fullSeminorm_le_iff]
    exact fun H _ _ _ P ↦ norm_untwisted_integratedStarAlgHom_le α μ (H := H) P f
  · refine norm_le_iff.2 fun H _ _ _ P ↦ ?_
    rw [CentralCovariantPair.integratedFull_of,
      ← DFunLike.congr_fun (P.integratedStarAlgHom_comp_oneStarAlgEquiv μ) f,
      NonUnitalStarAlgHom.comp_apply, ← CovariantRepresentation.integratedFull_of]
    exact NonUnitalStarAlgHom.norm_apply_le _ _

private def toUntwisted :
    (1 : CentralCocycle α).FullCrossedProduct μ →⋆ₙₐ[ℂ] CStarAction.FullCrossedProduct α μ :=
  lift ((CStarAction.FullCrossedProduct.of α μ).comp
    (ConvolutionAlgebra.oneStarAlgEquiv α μ).toNonUnitalStarAlgHom)
    (fun f ↦ (norm_untwist_of α μ f).le)

private def fromUntwisted :
    CStarAction.FullCrossedProduct α μ →⋆ₙₐ[ℂ] (1 : CentralCocycle α).FullCrossedProduct μ :=
  CStarAction.FullCrossedProduct.lift ((of 1 μ).comp
    (ConvolutionAlgebra.oneStarAlgEquiv α μ).symm.toNonUnitalStarAlgHom) fun f ↦ by
      rw [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
        ← norm_untwist_of α μ, StarAlgEquiv.apply_symm_apply,
        CStarAction.FullCrossedProduct.norm_of]

private theorem toUntwisted_of (f : (1 : CentralCocycle α).ConvolutionAlgebra μ) :
    toUntwisted α μ (of 1 μ f) =
      CStarAction.FullCrossedProduct.of α μ (ConvolutionAlgebra.oneStarAlgEquiv α μ f) :=
  lift_of _ _ _

private theorem fromUntwisted_of (f : α.ConvolutionAlgebra μ) :
    fromUntwisted α μ (CStarAction.FullCrossedProduct.of α μ f) =
      of 1 μ ((ConvolutionAlgebra.oneStarAlgEquiv α μ).symm f) :=
  CStarAction.FullCrossedProduct.lift_of _ _ _

/-- The full crossed product for the trivial central cocycle is canonically ⋆-isomorphic to the
ordinary full crossed product. -/
def oneStarAlgEquiv :
    (1 : CentralCocycle α).FullCrossedProduct μ ≃⋆ₐ[ℂ] CStarAction.FullCrossedProduct α μ :=
  .ofNonUnitalStarAlgHom (toUntwisted α μ) (fromUntwisted α μ)
    (starAlgHom_ext 1 μ (NonUnitalStarAlgHom.ext fun f ↦ by
      simp only [NonUnitalStarAlgHom.comp_apply, toUntwisted_of, fromUntwisted_of,
        StarAlgEquiv.symm_apply_apply, NonUnitalStarAlgHom.coe_id, id_eq]))
    (CStarAction.FullCrossedProduct.starAlgHom_ext (NonUnitalStarAlgHom.ext fun f ↦ by
      simp only [NonUnitalStarAlgHom.comp_apply, toUntwisted_of, fromUntwisted_of,
        StarAlgEquiv.apply_symm_apply, NonUnitalStarAlgHom.coe_id, id_eq]))

/-- On compactly supported coefficients, the trivial-cocycle isomorphism is the identity of the
underlying functions. -/
@[simp]
theorem oneStarAlgEquiv_of (f : (1 : CentralCocycle α).ConvolutionAlgebra μ) :
    oneStarAlgEquiv α μ (of 1 μ f) =
      CStarAction.FullCrossedProduct.of α μ (ConvolutionAlgebra.oneStarAlgEquiv α μ f) :=
  toUntwisted_of α μ f

end TauCeti.CStarAction.CentralCocycle.FullCrossedProduct
