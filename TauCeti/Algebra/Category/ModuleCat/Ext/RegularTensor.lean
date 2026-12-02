/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Ext
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton

/-!
# Tensor description of Ext from a finite projective resolution of length one

Let `A` be an algebra over a commutative ring `k`. Right multiplication on the regular left module
acts covariantly on `Extⁿ_A(M,A)`. Pushforward along `a ↦ a • y` gives the balanced map
`Extⁿ_A(M,A) ⊗_A Y → Extⁿ_A(M,Y)`, natural in `Y`. In degree one this is an
isomorphism when `M` has a resolution of length one by finite projectives. The map itself is
independent of the resolution.

The comparison uses `LinearMap.auslanderReitenTransposeTensorEquivCokernel`,
`ModuleCat.covariantDefectEquivHomQuotient`, and `TauCeti.homCokernelEquivExt`.
For finite acyclic quivers this tensor description is used with
`M = D(kQ)` in the hereditary description of the inverse Auslander–Reiten translate.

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

variable {M Y Z : ModuleCat.{u} A} {n : ℕ}

/-- The canonical balanced evaluation map from extensions by the regular module to extensions
by `Y`, induced by pushout along `a ↦ a • y` on a simple tensor with `y`. -/
noncomputable def extRegularTensor (M Y : ModuleCat.{u} A) (n : ℕ) :
    BalancedTensorProduct k A (Ext M (of A A) n) Y →ₗ[k] Ext M Y n :=
  BalancedTensorProduct.lift
    ((Ext.bilinearCompOfLinear k M (of A A) Y n 0 n (add_zero n)).compl₂
      ((Ext.linearEquiv₀ (R := k)).symm.toLinearMap.comp
        (homSelfLinearEquiv k Y).symm.toLinearMap)) (by
    intro a x y
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
      Ext.linearEquiv₀_symm_apply, Ext.bilinearCompOfLinear_apply_apply,
      homSelfLinearEquiv_symm_apply, op_smul_extRegular, Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀]
    exact congrArg (fun f : of A A ⟶ Y ↦ x.comp (Ext.mk₀ f) (add_zero n))
      (hom_ext (LinearMap.toSpanSingleton_comp_toSpanSingleton y a)))

/-- On a simple tensor the evaluation pushes forward along `a ↦ a • y`. -/
@[simp]
theorem extRegularTensor_tmul (x : Ext M (of A A) n) (y : Y) :
    extRegularTensor k M Y n (BalancedTensorProduct.tmul k A x y) =
      x.comp (Ext.mk₀ (ofHom (LinearMap.toSpanSingleton A Y y))) (add_zero n) := by
  simp [extRegularTensor]

/-- Balanced evaluation commutes with pushforward in the coefficient module. -/
theorem extRegularTensor_naturality (g : Y ⟶ Z)
    (t : BalancedTensorProduct k A (Ext M (of A A) n) Y) :
    extRegularTensor k M Z n (BalancedTensorProduct.lTensor k _ g.hom t) =
      (extRegularTensor k M Y n t).comp (Ext.mk₀ g) (add_zero n) := by
  induction t using BalancedTensorProduct.induction_on with
  | ht x y =>
    simp only [BalancedTensorProduct.lTensor_tmul, extRegularTensor_tmul,
      Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    rw [ofHom_toSpanSingleton_comp]
  | ha t s ht hs => simp [ht, hs]

/-- With regular coefficients, evaluation is the balanced tensor right unit after identifying
the bundled regular module with the native algebra. The explicit module arguments distinguish
the bundled ground-ring action from the native one on their definitionally equal carriers. -/
theorem extRegularTensor_eq_rid :
    extRegularTensor k M (of A A) n =
      (BalancedTensorProduct.rid k A (Ext M (of A A) n)).toLinearMap.comp
        (@BalancedTensorProduct.lTensor k A (Ext M (of A A) n) (of A A)
          _ _ _ _ _ (of A A).isAddCommGroup
          (Algebra.instModuleCarrier (S₀ := k) (M := of A A)) (of A A).isModule
          A _ Algebra.toModule Semiring.toModule Algebra.toModule
          (Algebra.instIsScalarTowerCarrier (S₀ := k) (M := of A A)) _ LinearMap.id) := by
  refine @BalancedTensorProduct.hom_ext k A (Ext M (of A A) n) (of A A)
    _ _ _ _ _ (of A A).isAddCommGroup
    (Algebra.instModuleCarrier (S₀ := k) (M := of A A)) (of A A).isModule _ _ _ _ _ ?_
  intro x a
  have ht := @BalancedTensorProduct.lTensor_tmul k A (Ext M (of A A) n) (of A A)
    _ _ _ _ _ (of A A).isAddCommGroup
    (Algebra.instModuleCarrier (S₀ := k) (M := of A A)) (of A A).isModule
    A _ Algebra.toModule Semiring.toModule Algebra.toModule
    (Algebra.instIsScalarTowerCarrier (S₀ := k) (M := of A A)) _ LinearMap.id x a
  rw [LinearMap.comp_apply, extRegularTensor_tmul, ht, LinearMap.id_apply, LinearEquiv.coe_coe,
    BalancedTensorProduct.rid_tmul k A (Ext M (of A A) n) x (a : A), op_smul_extRegular]

variable {S : ShortComplex (ModuleCat.{u} A)}
    [Module.Finite A S.X₁] [Module.Projective A S.X₁] [Module.Projective A S.X₂]

/-- A length-one projective resolution of `M` with finitely generated kernel makes the evaluation
`Ext¹_A(M,A) ⊗_A Y → Ext¹_A(M,Y)` bijective. -/
theorem extRegularTensor_bijective_of_shortExact (hS : S.ShortExact) (Y : ModuleCat.{u} A) :
    Function.Bijective (extRegularTensor k S.X₃ Y 1) := by
  let e := BalancedTensorProduct.congr
    ((hS.auslanderReitenTransposeEquivExtRegular).restrictScalars k) (LinearEquiv.refl k Y)
    (fun a t ↦ (hS.auslanderReitenTransposeEquivExtRegular).map_smul (op a) t)
    (fun _ _ ↦ by simp only [LinearEquiv.refl_apply])
  have htmul (t : AuslanderReitenTranspose S.f.hom) (y : Y) :
      e (BalancedTensorProduct.tmul k A t y) =
        BalancedTensorProduct.tmul k A (hS.auslanderReitenTransposeEquivExtRegular t) y :=
    BalancedTensorProduct.congr_tmul _ _ _ _ t y
  have he : (extRegularTensor k S.X₃ Y 1).comp e.toLinearMap =
      (auslanderReitenTransposeTensorEquivExt k hS (LinearEquiv.refl A Y)).toLinearMap := by
    apply BalancedTensorProduct.hom_ext
    intro t y
    have h := auslanderReitenTransposeTensorEquivExt_naturality k hS
      (W := A) (W' := Y) (Y := of A A) (Z := Y)
      (LinearEquiv.refl A A : A ≃ₗ[A] of A A) (LinearEquiv.refl A Y)
      (LinearMap.toSpanSingleton A Y y) t 1
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, htmul, extRegularTensor_tmul,
      LinearMap.toSpanSingleton_apply, one_smul, hS.auslanderReitenTransposeEquivExtRegular_apply k,
      LinearEquiv.refl_toLinearMap, LinearMap.id_comp,
      LinearEquiv.refl_symm, LinearMap.comp_id] using h.symm
  have hb : Function.Bijective ((extRegularTensor k S.X₃ Y 1).comp e.toLinearMap) :=
    he ▸ (auslanderReitenTransposeTensorEquivExt k hS (LinearEquiv.refl A Y)).bijective
  exact (Function.Bijective.of_comp_iff _ e.bijective).mp hb

/-- A finitely presented module of projective dimension at most one satisfies the tensor formula
for `Ext¹` with every coefficient module. -/
theorem extRegularTensor_bijective (M Y : ModuleCat.{u} A)
    [Module.FinitePresentation A M] [HasProjectiveDimensionLT M 2] :
    Function.Bijective (extRegularTensor k M Y 1) := by
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' A M
  have : Module.Finite A (LinearMap.ker f) := .of_fg (Module.FinitePresentation.fg_ker f hf)
  have hker := (f.hasProjectiveDimensionLE_succ_iff_ker hf 0).mp
    (inferInstanceAs (HasProjectiveDimensionLT M 2))
  have : HasProjectiveDimensionLT (of A (LinearMap.ker f)) 1 := hker
  have : Module.Projective A (LinearMap.ker f) :=
    (of A (LinearMap.ker f)).projective_of_module_projective
  exact extRegularTensor_bijective_of_shortExact k (LinearMap.shortExact_shortComplexKer hf) Y

/-- The canonical `Ext¹_A(M,A) ⊗_A Y ≃ Ext¹_A(M,Y)` for a finitely presented module of projective
dimension at most one. -/
noncomputable def extRegularTensorEquiv (M Y : ModuleCat.{u} A)
    [Module.FinitePresentation A M] [HasProjectiveDimensionLT M 2] :
    BalancedTensorProduct k A (Ext M (of A A) 1) Y ≃ₗ[k] Ext M Y 1 :=
  LinearEquiv.ofBijective _ (extRegularTensor_bijective k M Y)

/-- The tensor equivalence evaluates by the canonical pushforward map. -/
@[simp]
theorem extRegularTensorEquiv_apply [Module.FinitePresentation A M]
    [HasProjectiveDimensionLT M 2] (t : BalancedTensorProduct k A (Ext M (of A A) 1) Y) :
    extRegularTensorEquiv k M Y t = extRegularTensor k M Y 1 t := (rfl)

end ModuleCat
