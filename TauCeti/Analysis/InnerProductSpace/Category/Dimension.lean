/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.Analysis.CStarAlgebra.Category.Functor
public import TauCeti.Analysis.CStarAlgebra.Category.Standard
public import TauCeti.Analysis.InnerProductSpace.Category.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.LinearAlgebra.Trace.Coevaluation

/-!
# Hilbert dimension and solutions of the conjugate equations

Let `X` and `Y` be finite-dimensional Hilbert spaces with an exact pairing, so that
`η : 𝕜 ⟶ X ⊗ Y` and `ε : Y ⊗ X ⟶ 𝕜` satisfy the zigzag equations. Writing `η 1 = ∑ xᵢ ⊗ yᵢ`,
the zigzag equation says that the identity of `X` is the finite rank operator
`x ↦ ∑ ε (yᵢ ⊗ x) • xᵢ`, whose trace is `∑ ε (yᵢ ⊗ xᵢ)`. Hence the Hilbert dimension of `X` is
`ε` applied to the flip of `η 1` (`LinearMap.finrank_eq_apply_comm_of_zigzag`). Since the flip is
an isometry, the dimension of `X` is at most the product `‖η‖ ‖ε‖` of the operator norms.

A complex-linear dagger functor `F` from a C*-category `C` to `FDHilbertCat ℂ` with a unitary
monoidal structure, such as a unitary fiber functor, is contractive on Hom spaces and carries an
exact pairing of `X` and `Y` to one of `F X` and `F Y` whose cups are the images of the original
cups up to unitary comparisons. So the Hilbert dimension of `F X` is at most `‖η‖ ‖ε‖` for every
solution of the conjugate equations for `X`; for a standard solution this is `‖η‖ ^ 2`, which is
the intrinsic dimension of `X` when `X` has scalar endomorphisms. The Hilbert dimension can be
strictly smaller: a fiber functor need not carry standard solutions to standard solutions.

## Main declarations

* `ContinuousLinearMap.finrank_le_norm_mul_norm_of_zigzag`: the dimension bound for continuous
  linear maps satisfying the zigzag equation.
* `TauCeti.FDHilbertCat.finrank_le_norm_coevaluation_mul_norm_evaluation`: the dimension bound for
  an exact pairing in `FDHilbertCat 𝕜`.
* `CategoryTheory.Functor.finrank_obj_le_norm_coevaluation_mul_norm_evaluation`,
  `CategoryTheory.Functor.finrank_obj_le_norm_coevaluation_sq_of_isStandard`: a unitary fiber
  functor bounds Hilbert dimensions by the norm products of conjugate solutions.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, K-Theory 11 (1997), 103–159, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Cours Spécialisés 20, Société Mathématique de France (2013), §2.2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Module TauCeti

universe u v₁ u₁

/-- The Hilbert dimension of a finite-dimensional inner product space `E` is at most `‖c‖ ‖e‖`
when `c : 𝕜 →L[𝕜] E ⊗ F` and `e : F ⊗ E →L[𝕜] 𝕜` satisfy the zigzag equation
`(E ◁ e) ∘ α ∘ (c ▷ E) = ρ⁻¹ ∘ λ`. -/
theorem ContinuousLinearMap.finrank_le_norm_mul_norm_of_zigzag {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (c : 𝕜 →L[𝕜] E ⊗[𝕜] F) (e : F ⊗[𝕜] E →L[𝕜] 𝕜)
    (h : ∀ x : E, TensorProduct.rid 𝕜 E
      (e.lTensor E (assocIsometry 𝕜 E F E (c.rTensor E (1 ⊗ₜ x)))) = x) :
    (finrank 𝕜 E : ℝ) ≤ ‖c‖ * ‖e‖ := by
  by_cases hE : FiniteDimensional 𝕜 E
  swap
  · rw [finrank_of_not_finite hE, Nat.cast_zero]
    positivity
  have hz : ∀ x : E, TensorProduct.rid 𝕜 E
      ((e : F ⊗[𝕜] E →ₗ[𝕜] 𝕜).lTensor E (TensorProduct.assoc 𝕜 E F E (c 1 ⊗ₜ x))) = x := by
    simpa [ContinuousLinearMap.rTensor_tmul] using h
  have hdim := LinearMap.finrank_eq_apply_comm_of_zigzag (c 1) (e : F ⊗[𝕜] E →ₗ[𝕜] 𝕜) hz
  calc (finrank 𝕜 E : ℝ) = ‖e (TensorProduct.comm 𝕜 E F (c 1))‖ := by
        rw [← RCLike.norm_natCast (K := 𝕜), hdim, coe_coe]
    _ ≤ ‖e‖ * ‖c 1‖ := by
        simpa using e.le_opNorm (TensorProduct.comm 𝕜 E F (c 1))
    _ ≤ ‖e‖ * ‖c‖ := by
        gcongr
        simpa using c.le_opNorm 1
    _ = ‖c‖ * ‖e‖ := mul_comm _ _

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] {X Y : FDHilbertCat.{u, u} 𝕜} [ExactPairing X Y]

/-- The zigzag equation of an exact pairing in `FDHilbertCat 𝕜`, evaluated at a vector. -/
private theorem rid_lTensor_assocIsometry_rTensor (x : X) :
    TensorProduct.rid 𝕜 X (((ε_ X Y).hom : Y ⊗[𝕜] X →L[𝕜] 𝕜).lTensor X
      (assocIsometry 𝕜 X Y X (((η_ X Y).hom : 𝕜 →L[𝕜] X ⊗[𝕜] Y).rTensor X (1 ⊗ₜ x)))) = x := by
  have h : ((η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y).hom : 𝕜 ⊗[𝕜] X →L[𝕜] X ⊗[𝕜] 𝕜) =
      ((λ_ X).hom ≫ (ρ_ X).inv).hom := by
    rw [ExactPairing.evaluation_coevaluation]
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, whiskerRight_hom,
    whiskerLeft_hom, associator_hom_hom, leftUnitor_hom_hom, rightUnitor_inv_hom] at h
  have h' := congrArg (fun g : 𝕜 ⊗[𝕜] X →L[𝕜] X ⊗[𝕜] 𝕜 ↦ TensorProduct.rid 𝕜 X (g (1 ⊗ₜ x))) h
  exact h'.trans (by simp)

variable (X Y) in
/-- The Hilbert dimension of a finite-dimensional Hilbert space is at most the product of the norms
of the coevaluation and evaluation of any exact pairing. -/
theorem finrank_le_norm_coevaluation_mul_norm_evaluation :
    (finrank 𝕜 X : ℝ) ≤ ‖η_ X Y‖ * ‖ε_ X Y‖ :=
  ContinuousLinearMap.finrank_le_norm_mul_norm_of_zigzag _ _ rid_lTensor_assocIsometry_rTensor

end TauCeti.FDHilbertCat

namespace CategoryTheory.Functor

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] [MonoidalCategory C]
  (F : C ⥤ FDHilbertCat.{0, 0} ℂ) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  [F.IsUnitaryMonoidal]

/-- A complex-linear dagger functor to finite-dimensional Hilbert spaces with a unitary monoidal
structure, such as a unitary fiber functor, bounds the Hilbert dimension of the image of `X` by
the norm product `‖η‖ ‖ε‖` of every solution of the conjugate equations for `X`. -/
theorem finrank_obj_le_norm_coevaluation_mul_norm_evaluation (X Y : C) [ExactPairing X Y] :
    (finrank ℂ (F.obj X) : ℝ) ≤ ‖η_ X Y‖ * ‖ε_ X Y‖ := by
  let := F.mapExactPairing X Y
  have hδ : IsUnitary (δ F X Y) := by simpa using (isUnitary_μ F X Y).dagger
  have hη' : IsUnitary (η F) := by simpa using (isUnitary_ε F).dagger
  -- The cups of the image pairing are the images of the cups up to unitary comparisons.
  have hη : ‖η_ (F.obj X) (F.obj Y)‖ = ‖F.map (η_ X Y)‖ := by
    rw [mapExactPairing_coevaluation, (isUnitary_ε F).norm_comp_left, hδ.norm_comp_right]
  have hε : ‖ε_ (F.obj X) (F.obj Y)‖ = ‖F.map (ε_ X Y)‖ := by
    rw [mapExactPairing_evaluation, (isUnitary_μ F Y X).norm_comp_left, hη'.norm_comp_right]
  calc (finrank ℂ (F.obj X) : ℝ) ≤ ‖η_ (F.obj X) (F.obj Y)‖ * ‖ε_ (F.obj X) (F.obj Y)‖ :=
        FDHilbertCat.finrank_le_norm_coevaluation_mul_norm_evaluation _ _
    _ ≤ ‖η_ X Y‖ * ‖ε_ X Y‖ := by
        rw [hη, hε]
        exact mul_le_mul (F.norm_map_le _) (F.norm_map_le _) (norm_nonneg _)
          (CStarCategory.norm_nonneg _)

/-- A complex-linear dagger functor to finite-dimensional Hilbert spaces with a unitary monoidal
structure, such as a unitary fiber functor, bounds the Hilbert dimension of the image of `X` by the
squared cup norm `‖η‖ ^ 2` of a standard solution of the conjugate equations for `X`. When `X` has
scalar endomorphisms, this is the intrinsic dimension of `X`. -/
theorem finrank_obj_le_norm_coevaluation_sq_of_isStandard {X Y : C} {P : ExactPairing X Y}
    (hP : P.IsStandard) : (finrank ℂ (F.obj X) : ℝ) ≤ ‖η_ X Y‖ ^ 2 := by
  rw [sq]
  nth_rw 2 [hP.norm_coevaluation_eq_norm_evaluation]
  exact F.finrank_obj_le_norm_coevaluation_mul_norm_evaluation X Y

end CategoryTheory.Functor
