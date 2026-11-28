/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Presentation
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Defect
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

/-!
# The transpose of a length-one projective resolution as Ext¹

For a short exact sequence with projective middle term and finite projective kernel,
`auslanderReitenTransposeTensorEquivExt` computes Ext¹ by tensoring the transpose.
With regular coefficients, `auslanderReitenTransposeEquivExtRegular` identifies the transpose
with Ext¹ as a right module over the algebra. Its right action is pushforward along right
multiplication. These comparisons support the hereditary inverse Auslander–Reiten translate.

The construction uses `LinearMap.auslanderReitenTransposeTensorEquivCokernel`,
`ModuleCat.covariantDefectEquivHomQuotient`, and `TauCeti.homCokernelEquivExt`.
The coefficient equivalence keeps native and bundled ground-ring actions distinct.

## References

* J. Grant, *The Nakayama automorphism of a self-injective preprojective algebra*, Proposition 2.5.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian MulOpposite TauCeti
open scoped ModuleCat.Algebra

namespace ModuleCat

universe u v

variable (k : Type v) {A : Type u} [CommRing k] [Ring A] [Algebra k A]

/-- Right multiplication in the coefficient module gives a right `A`-action on `Extⁿ_A(M,A)`. -/
scoped instance extRegularModule (M : ModuleCat.{u} A) (n : ℕ) :
    Module Aᵐᵒᵖ (Ext M (of A A) n) :=
  Module.compHom _
    ((RingEquiv.moduleEndSelf A).trans (endRingEquiv (of A A)).symm).toRingHom

/-- The right action on `Extⁿ_A(M,A)` pushes forward along right multiplication. -/
theorem op_smul_extRegular {M : ModuleCat.{u} A} {n : ℕ} (a : A) (x : Ext M (of A A) n) :
    op a • x = x.comp (Ext.mk₀ (ofHom (LinearMap.toSpanSingleton A A a))) (add_zero n) := by
  let e := (RingEquiv.moduleEndSelf A).trans (endRingEquiv (of A A)).symm
  -- Display the endomorphism used by the restricted scalar action.
  change e (op a) • x = _
  have he : (e (op a)).asHom = ofHom (LinearMap.toSpanSingleton A A a) := by
    exact hom_ext (LinearMap.ext fun _ ↦ rfl)
  rw [Ext.smul_end_def, he]

/-- The regular right action on Ext is compatible with the ground-ring action. -/
scoped instance extRegularIsScalarTower (M : ModuleCat.{u} A) (n : ℕ) :
    IsScalarTower k Aᵐᵒᵖ (Ext M (of A A) n) where
  smul_assoc r a x := by
    -- Express the opposite scalar through its underlying algebra element.
    change op (r • unop a) • x = r • (op (unop a) • x)
    rw [op_smul_extRegular, op_smul_extRegular, ← Ext.comp_smul, ← Ext.mk₀_smul]
    apply congrArg (fun f : of A A ⟶ of A A ↦ x.comp (Ext.mk₀ f) (add_zero n))
    have h := (homLinearEquivOfLinearEquiv k (W := A) (B := of A A)
      (LinearEquiv.refl A A : A ≃ₗ[A] of A A) (of A A)).symm.map_smul r
        (LinearMap.toSpanSingleton A A (unop a))
    simpa only [homLinearEquivOfLinearEquiv_symm_apply k (W := A) (B := of A A)
      (LinearEquiv.refl A A : A ≃ₗ[A] of A A), LinearEquiv.refl_toLinearMap,
      LinearMap.id_comp, ← LinearMap.toSpanSingleton_smul (R := A) (M := A) r (unop a)] using h

variable {Y Z : ModuleCat.{u} A}

variable {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    [Module.Finite A S.X₁] [Module.Projective A S.X₁]
    [Module.Projective A S.X₂]

variable {W : Type u} [AddCommGroup W] [Module A W] [Module k W] [IsScalarTower k A W]

/-- Tensoring the transpose of a projective presentation with finite kernel computes Ext¹.
The coefficient equivalence compares its native ground-ring action with the bundled module. -/
noncomputable def auslanderReitenTransposeTensorEquivExt (eW : W ≃ₗ[A] Y) :
    BalancedTensorProduct k A (AuslanderReitenTranspose S.f.hom) W ≃ₗ[k] Ext S.X₃ Y 1 :=
  (LinearMap.auslanderReitenTransposeTensorEquivCokernel S.f.hom).trans
    ((covariantDefectEquivHomQuotient k eW S.f).trans (homCokernelEquivExt k hS Y))

/-- A functional representative tensored with a coefficient gives its pushout extension. -/
@[simp]
theorem auslanderReitenTransposeTensorEquivExt_mk (eW : W ≃ₗ[A] Y)
    (φ : Module.Dual A S.X₁) (w : W) :
    auslanderReitenTransposeTensorEquivExt k hS eW
        (BalancedTensorProduct.tmul k A (AuslanderReitenTranspose.mk S.f.hom φ) w) =
      hS.extClass.comp (Ext.mk₀ (ofHom (eW.toLinearMap.comp (φ.smulRight w)))) (add_zero 1) := by
  simp only [auslanderReitenTransposeTensorEquivExt, LinearEquiv.trans_apply,
    LinearMap.auslanderReitenTransposeTensorEquivCokernel_tmul, covariantDefectEquivHomQuotient_mk]
  rw [homCokernelEquivExt_mk k hS Y]
  apply congrArg (fun f : S.X₁ ⟶ Y ↦ hS.extClass.comp (Ext.mk₀ f) (add_zero 1))
  apply hom_ext
  ext b
  simp

/-- The transpose–Ext comparison commutes with maps between coefficient modules. -/
theorem auslanderReitenTransposeTensorEquivExt_naturality
    {W' : Type u} [AddCommGroup W'] [Module A W'] [Module k W'] [IsScalarTower k A W']
    (eW : W ≃ₗ[A] Y) (eW' : W' ≃ₗ[A] Z) (g : W →ₗ[A] W')
    (t : AuslanderReitenTranspose S.f.hom) (w : W) :
    auslanderReitenTransposeTensorEquivExt k hS eW' (BalancedTensorProduct.tmul k A t (g w)) =
      (auslanderReitenTransposeTensorEquivExt k hS eW (BalancedTensorProduct.tmul k A t w)).comp
        (Ext.mk₀ (ofHom (eW'.toLinearMap.comp (g.comp eW.symm.toLinearMap)))) (add_zero 1) := by
  have hmap := LinearMap.auslanderReitenTransposeTensorEquivCokernel_map S.f.hom g
    (BalancedTensorProduct.tmul k A t w)
  simp only [BalancedTensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.restrictScalars_apply] at hmap
  simp only [auslanderReitenTransposeTensorEquivExt, LinearEquiv.trans_apply]
  rw [hmap, ← homCokernelEquivExt_naturality]
  apply congrArg (homCokernelEquivExt k hS Z)
  generalize LinearMap.auslanderReitenTransposeTensorEquivCokernel S.f.hom
    (BalancedTensorProduct.tmul k A t w) = c
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  simp only [LinearMap.homCokernelMap_mk, covariantDefectEquivHomQuotient_mk, HomCokernel.map_mk]
  apply congrArg Submodule.Quotient.mk
  apply hom_ext
  ext b
  simp

private noncomputable def transposeEquivExtRegular :
    AuslanderReitenTranspose S.f.hom ≃ₗ[k] Ext S.X₃ (of A A) 1 :=
  (BalancedTensorProduct.rid k A _).symm.trans
    (auslanderReitenTransposeTensorEquivExt k hS (LinearEquiv.refl A A : A ≃ₗ[A] of A A))

private theorem transposeEquivExtRegular_op_smul (a : A)
    (t : AuslanderReitenTranspose S.f.hom) :
    transposeEquivExtRegular k hS (op a • t) = op a • transposeEquivExtRegular k hS t := by
  have h := auslanderReitenTransposeTensorEquivExt_naturality k hS
    (W := A) (W' := A) (Y := of A A) (Z := of A A)
    (LinearEquiv.refl A A : A ≃ₗ[A] of A A)
    (LinearEquiv.refl A A : A ≃ₗ[A] of A A)
    (LinearMap.toSpanSingleton A A a) t 1
  have hb : BalancedTensorProduct.tmul k A (op a • t) (1 : A) =
      BalancedTensorProduct.tmul k A t a := by
    simpa only [smul_eq_mul, mul_one] using BalancedTensorProduct.balance k A a t (1 : A)
  simpa only [LinearMap.toSpanSingleton_apply, one_smul, hb,
    transposeEquivExtRegular, LinearEquiv.trans_apply, BalancedTensorProduct.rid_symm_apply,
    op_smul_extRegular, LinearEquiv.refl_toLinearMap, LinearMap.id_comp,
    LinearEquiv.refl_symm, LinearMap.comp_id] using h

end ModuleCat

namespace CategoryTheory.ShortComplex.ShortExact

open ModuleCat

universe u v

variable {A : Type u} [Ring A] {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
  [Module.Finite A S.X₁] [Module.Projective A S.X₁] [Module.Projective A S.X₂]

/-- The transpose of a length-one projective resolution with finite kernel is Ext¹ with
regular coefficients, as a right module over the algebra. No ground algebra is required. -/
noncomputable def auslanderReitenTransposeEquivExtRegular :
    AuslanderReitenTranspose S.f.hom ≃ₗ[Aᵐᵒᵖ] Ext S.X₃ (of A A) 1 :=
  { toFun := ModuleCat.transposeEquivExtRegular ℤ hS
    invFun := (ModuleCat.transposeEquivExtRegular ℤ hS).symm
    left_inv := (ModuleCat.transposeEquivExtRegular ℤ hS).toEquiv.left_inv
    right_inv := (ModuleCat.transposeEquivExtRegular ℤ hS).toEquiv.right_inv
    map_add' := (ModuleCat.transposeEquivExtRegular ℤ hS).map_add
    map_smul' := fun a t ↦ by
      simpa only [op_unop, RingHom.id_apply] using
        ModuleCat.transposeEquivExtRegular_op_smul ℤ hS (MulOpposite.unop a) t }

/-- A functional represents the pushout of the projective resolution along that functional. -/
@[simp]
theorem auslanderReitenTransposeEquivExtRegular_mk (φ : Module.Dual A S.X₁) :
    hS.auslanderReitenTransposeEquivExtRegular (AuslanderReitenTranspose.mk S.f.hom φ) =
      hS.extClass.comp (Ext.mk₀ (ofHom φ)) (add_zero 1) := by
  -- Forget the right-linear packaging before applying the tensor-unit evaluation law.
  change ModuleCat.transposeEquivExtRegular ℤ hS _ = _
  rw [ModuleCat.transposeEquivExtRegular, LinearEquiv.trans_apply,
    BalancedTensorProduct.rid_symm_apply, auslanderReitenTransposeTensorEquivExt_mk]
  apply congrArg (fun f : S.X₁ ⟶ of A A ↦ hS.extClass.comp (Ext.mk₀ f) (add_zero 1))
  apply ModuleCat.hom_ext
  ext b
  simp

/-- Over any ground algebra, the regular comparison inserts `1` in the tensor comparison. -/
theorem auslanderReitenTransposeEquivExtRegular_apply (k : Type v) [CommRing k] [Algebra k A]
    (t : AuslanderReitenTranspose S.f.hom) :
    hS.auslanderReitenTransposeEquivExtRegular t =
      auslanderReitenTransposeTensorEquivExt k hS
        (LinearEquiv.refl A A : A ≃ₗ[A] of A A) (BalancedTensorProduct.tmul k A t 1) := by
  obtain ⟨φ, rfl⟩ := AuslanderReitenTranspose.mk_surjective S.f.hom t
  rw [auslanderReitenTransposeEquivExtRegular_mk, auslanderReitenTransposeTensorEquivExt_mk]
  apply congrArg (fun f : S.X₁ ⟶ of A A ↦ hS.extClass.comp (Ext.mk₀ f) (add_zero 1))
  apply ModuleCat.hom_ext
  ext b
  simp

end CategoryTheory.ShortComplex.ShortExact
