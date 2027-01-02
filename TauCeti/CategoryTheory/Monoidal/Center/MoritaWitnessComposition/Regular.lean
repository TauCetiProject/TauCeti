/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Units
import all TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.ProductAction
import all TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.ProductAction
public import TauCeti.CategoryTheory.Monoidal.Action.RegularModuleFunctor
import all TauCeti.CategoryTheory.Monoidal.Action.RegularModuleFunctor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import all Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Data.Rat.Defs
import all Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Prod
import all Mathlib.LinearAlgebra.Prod
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import all Mathlib.CategoryTheory.Monoidal.Braided.Opposite

/-!
# Regular bimodule import consumer

The native tensor generator computes the actual half-braiding and detects an omitted crossing.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite

namespace CategoryTheory.Center.MoritaWitnessComposition.Regular

-- Native regular bimodule action, with both unit corrections preserved.
/-- The native product actor on the rational regular bimodule. -/
public noncomputable abbrev regularActor :
    ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ ⥤
      ModuleCat ℚ × TauCeti.ModuleFunctor ℚ (ModuleCat ℚ) (ModuleCat ℚ) (ModuleCat ℚ) :=
  (𝟭 (ModuleCat ℚ)).prod (TauCeti.ModuleFunctor.regularEquivalence ℚ (ModuleCat ℚ)).functor

/-- The full native regular product action. -/
public noncomputable instance regularProductAction :
    MonoidalLeftAction (ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ) (ModuleCat ℚ) :=
  regularActor.restrictMonoidalLeftAction (ModuleCat ℚ)

/-- Identify the actual regular left action with left tensoring. -/
@[expose]
public noncomputable def leftEndpoint (z : Center (ModuleCat ℚ)) :
    actionLeft (ModuleCat ℚ)
      ((z.1, mop (𝟙_ (ModuleCat ℚ))) : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ) ≅
        tensorLeft z.1 :=
  Functor.isoWhiskerRight (rightUnitorNatIso (ModuleCat ℚ)) (tensorLeft z.1)

/-- Identify the actual regular right action with right tensoring. -/
@[expose]
public noncomputable def rightEndpoint (z : Center (ModuleCat ℚ)) :
    actionLeft (ModuleCat ℚ)
      (((𝟙_ (ModuleCat ℚ)), mop z.1) : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ) ≅
        tensorRight z.1 :=
  Functor.isoWhiskerLeft (tensorRight z.1) (leftUnitorNatIso (ModuleCat ℚ))

private theorem regularComparison_component (z : Center (ModuleCat ℚ)) (m : ModuleCat ℚ) :
    (CanonicalUnits.regularComparison z (leftEndpoint z) (rightEndpoint z)).hom.app m =
      z.1 ◁ (ρ_ m).hom ≫ (z.2.β m).hom ≫ (λ_ (m ⊗ z.1)).inv := by
  rfl

-- q is native tensor and the balance is native associator, conjugated only
-- by the unit comparisons forced by the separated product action.
/-- The native associator balance with the regular endpoint unit corrections. -/
@[expose]
public noncomputable def regularBalance (m d n : ModuleCat ℚ) :
    (𝟙_ (ModuleCat ℚ) ⊗ (m ⊗ d)) ⊗ n ≅ m ⊗ (d ⊗ (n ⊗ 𝟙_ (ModuleCat ℚ))) :=
  (tensorRight n).mapIso (λ_ (m ⊗ d)) ≪≫ α_ m d n ≪≫
    (tensorLeft m).mapIso ((tensorLeft d).mapIso (ρ_ n).symm)

/-- The left exterior identification for the native tensor generator. -/
@[expose]
public noncomputable def regularLeftExterior (z : Center (ModuleCat ℚ)) (m n : ModuleCat ℚ) :
    z.1 ⊗ ((m ⊗ n) ⊗ 𝟙_ (ModuleCat ℚ)) ≅ (z.1 ⊗ (m ⊗ 𝟙_ (ModuleCat ℚ))) ⊗ n :=
  (tensorLeft z.1).mapIso (ρ_ (m ⊗ n)) ≪≫ (α_ z.1 m n).symm ≪≫
    (tensorRight n).mapIso ((tensorLeft z.1).mapIso (ρ_ m).symm)

/-- The right exterior identification for the native tensor generator. -/
@[expose]
public noncomputable def regularRightExterior (z : Center (ModuleCat ℚ)) (m n : ModuleCat ℚ) :
    𝟙_ (ModuleCat ℚ) ⊗ ((m ⊗ n) ⊗ z.1) ≅ m ⊗ (𝟙_ (ModuleCat ℚ) ⊗ (n ⊗ z.1)) :=
  λ_ ((m ⊗ n) ⊗ z.1) ≪≫ α_ m n z.1 ≪≫
    (tensorLeft m).mapIso (λ_ (n ⊗ z.1)).symm

/-- The actual regular tensor generator with exactly one middle crossing. -/
@[expose]
public noncomputable def regularGenerator (z : Center (ModuleCat ℚ)) (m n : ModuleCat ℚ) :
    z.1 ⊗ ((m ⊗ n) ⊗ 𝟙_ (ModuleCat ℚ)) ⟶ 𝟙_ (ModuleCat ℚ) ⊗ ((m ⊗ n) ⊗ z.1) :=
  (regularLeftExterior z m n).hom ≫
    (tensor (ModuleCat ℚ)).map (Prod.mkHom ((CanonicalUnits.regularComparison z (leftEndpoint z)
      (rightEndpoint z)).hom.app m) (𝟙 n)) ≫
    (regularBalance m z.1 n).hom ≫
    (tensor (ModuleCat ℚ)).map (Prod.mkHom (𝟙 m) ((CanonicalUnits.regularComparison z (leftEndpoint
      z) (rightEndpoint z)).hom.app n)) ≫
    (regularRightExterior z m n).inv

/-- The native regular generator is the actual half-braiding at the tensor product. -/
public theorem regularGenerator_comparison (z : Center (ModuleCat ℚ)) (m n : ModuleCat ℚ) :
    regularGenerator z m n = (CanonicalUnits.regularComparison z (leftEndpoint z) (rightEndpoint
      z)).hom.app (m ⊗ n) := by
  simp only [regularGenerator, regularLeftExterior, regularRightExterior, regularBalance,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, regularComparison_component]
  rw [z.2.monoidal]
  change z.1 ◁ (ρ_ (m ⊗ n)).hom ≫ (α_ z.1 m n).inv ≫
      (z.1 ◁ (ρ_ m).inv) ▷ n ≫
      ((z.1 ◁ (ρ_ m).hom ≫ (z.2.β m).hom ≫ (λ_ (m ⊗ z.1)).inv) ⊗ₘ 𝟙 n) ≫
      ((λ_ (m ⊗ z.1)).hom ▷ n ≫ (α_ m z.1 n).hom ≫ m ◁ z.1 ◁ (ρ_ n).inv) ≫
      (𝟙 m ⊗ₘ (z.1 ◁ (ρ_ n).hom ≫ (z.2.β n).hom ≫ (λ_ (n ⊗ z.1)).inv)) ≫
      m ◁ (λ_ (n ⊗ z.1)).hom ≫ (α_ m n z.1).inv ≫
      (λ_ ((m ⊗ n) ⊗ z.1)).inv =
    z.1 ◁ (ρ_ (m ⊗ n)).hom ≫ (α_ z.1 m n).inv ≫
      (z.2.β m).hom ▷ n ≫ (α_ m z.1 n).hom ≫ m ◁ (z.2.β n).hom ≫
      (α_ m n z.1).inv ≫ (λ_ ((m ⊗ n) ⊗ z.1)).inv
  rw [tensorHom_def, tensorHom_def]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  simp only [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]

private instance : ∀ a : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ,
    (actionLeft (ModuleCat ℚ) a).Additive := by
  intro a
  change (tensorRight a.2.unmop ⋙ tensorLeft a.1).Additive
  infer_instance

private instance : ∀ a : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ,
    (actionLeft (ModuleCat ℚ) a).Linear ℚ := by
  intro a
  change (tensorRight a.2.unmop ⋙ tensorLeft a.1).Linear ℚ
  infer_instance

/-- The two-dimensional rational module used to detect an omitted crossing. -/
public abbrev V : ModuleCat ℚ := ModuleCat.of ℚ (ℚ × ℚ)
/-- The central object used in the concrete nonidentity crossing example. -/
public abbrev z : Center (ModuleCat ℚ) := Center.ofBraidedObj V

private noncomputable def nativeLeft :
    TauCeti.ModuleFunctor ℚ (ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ)
      (ModuleCat ℚ) (ModuleCat ℚ) :=
  Center.actionModuleFunctor ℚ (ModuleCat ℚ)
    (Center.ofBraidedObj ((V, mop (𝟙_ (ModuleCat ℚ))) :
      ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ))

private noncomputable def nativeRight :
    TauCeti.ModuleFunctor ℚ (ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ)
      (ModuleCat ℚ) (ModuleCat ℚ) :=
  Center.actionModuleFunctor ℚ (ModuleCat ℚ)
    (Center.ofBraidedObj (((𝟙_ (ModuleCat ℚ)), mop V) :
      ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ))

private theorem regular_associator_hom (a b : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ)
    (m : ModuleCat ℚ) :
    (αₗ a b m).hom =
      (a.1 ⊗ b.1) ◁ (α_ m b.2.unmop a.2.unmop).inv ≫
      (α_ a.1 b.1 ((m ⊗ b.2.unmop) ⊗ a.2.unmop)).hom ≫
      a.1 ◁ (α_ b.1 (m ⊗ b.2.unmop) a.2.unmop).inv := by
  rw [Functor.restrictMonoidalLeftAction_actionAssocIso_hom]
  change (𝟙 (a.1 ⊗ b.1) ▷ (m ⊗ (b.2.unmop ⊗ a.2.unmop)) ≫
    (a.1 ⊗ b.1) ◁
      (Functor.OplaxMonoidal.δ
        (TauCeti.ModuleFunctor.regularEquivalence ℚ (ModuleCat ℚ)).functor a.2 b.2).val.app m) ≫
      (α_ a.1 b.1 ((m ⊗ b.2.unmop) ⊗ a.2.unmop)).hom ≫
      a.1 ◁ Functor.LaxLeftLinear.μₗ
        (TauCeti.actionRightModuleFunctor ℚ (ModuleCat ℚ) a.2.unmop).toFunctor
        b.1 (m ⊗ b.2.unmop) = _
  simp only [TauCeti.ModuleFunctor.regularEquivalence_functor_δ_val_app,
    TauCeti.actionRightModuleFunctor_μₗ, id_whiskerRight, Category.id_comp]
  rfl

private theorem regular_associator_inv (a b : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ)
    (m : ModuleCat ℚ) :
    (αₗ a b m).inv =
      a.1 ◁ (α_ b.1 (m ⊗ b.2.unmop) a.2.unmop).hom ≫
      (α_ a.1 b.1 ((m ⊗ b.2.unmop) ⊗ a.2.unmop)).inv ≫
      (a.1 ⊗ b.1) ◁ (α_ m b.2.unmop a.2.unmop).hom := by
  rw [Functor.restrictMonoidalLeftAction_actionAssocIso_inv]
  change (a.1 ◁ Functor.OplaxLeftLinear.δₗ
      (TauCeti.actionRightModuleFunctor ℚ (ModuleCat ℚ) a.2.unmop).toFunctor
      b.1 (m ⊗ b.2.unmop) ≫
      (α_ a.1 b.1 ((m ⊗ b.2.unmop) ⊗ a.2.unmop)).inv) ≫
      (𝟙 (a.1 ⊗ b.1) ▷ ((m ⊗ b.2.unmop) ⊗ a.2.unmop) ≫
        (a.1 ⊗ b.1) ◁
          (Functor.LaxMonoidal.μ
            (TauCeti.ModuleFunctor.regularEquivalence ℚ (ModuleCat ℚ)).functor a.2 b.2).val.app m)
              = _
  simp only [TauCeti.ModuleFunctor.regularEquivalence_functor_μ_val_app,
    TauCeti.actionRightModuleFunctor_δₗ, id_whiskerRight, Category.id_comp]
  exact Category.assoc _ _ _

private theorem regular_actor_hom {a b : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ}
    (f : a ⟶ b) (m : ModuleCat ℚ) :
    f ⊵ₗ m = f.1 ▷ (m ⊗ a.2.unmop) ≫ b.1 ◁ (m ◁ f.2.unmop) := by
  rfl

private theorem regular_actor_map (a : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ)
    {m n : ModuleCat ℚ} (f : m ⟶ n) : a ⊴ₗ f = a.1 ◁ (f ▷ a.2.unmop) := by
  rfl

private noncomputable def regularLeftLineator
    (a : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ) (m : ModuleCat ℚ) :
    a.1 ⊗ ((V ⊗ (m ⊗ 𝟙_ (ModuleCat ℚ))) ⊗ a.2.unmop) ⟶
      V ⊗ ((a.1 ⊗ (m ⊗ a.2.unmop)) ⊗ 𝟙_ (ModuleCat ℚ)) :=
  a.1 ◁ (α_ V (m ⊗ 𝟙_ (ModuleCat ℚ)) a.2.unmop).hom ≫
    (α_ a.1 V ((m ⊗ 𝟙_ (ModuleCat ℚ)) ⊗ a.2.unmop)).inv ≫
    (a.1 ⊗ V) ◁ (α_ m (𝟙_ (ModuleCat ℚ)) a.2.unmop).hom ≫
    (β_ V a.1).inv ▷ (m ⊗ (𝟙_ (ModuleCat ℚ) ⊗ a.2.unmop)) ≫
    (V ⊗ a.1) ◁ (m ◁ (β_ a.2.unmop (𝟙_ (ModuleCat ℚ))).inv) ≫
    (V ⊗ a.1) ◁ (α_ m a.2.unmop (𝟙_ (ModuleCat ℚ))).inv ≫
    (α_ V a.1 ((m ⊗ a.2.unmop) ⊗ 𝟙_ (ModuleCat ℚ))).hom ≫
    V ◁ (α_ a.1 (m ⊗ a.2.unmop) (𝟙_ (ModuleCat ℚ))).inv

private noncomputable def regularRightLineator
    (a : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ) (m : ModuleCat ℚ) :
    a.1 ⊗ ((𝟙_ (ModuleCat ℚ) ⊗ (m ⊗ V)) ⊗ a.2.unmop) ⟶
      𝟙_ (ModuleCat ℚ) ⊗ ((a.1 ⊗ (m ⊗ a.2.unmop)) ⊗ V) :=
  a.1 ◁ (α_ (𝟙_ (ModuleCat ℚ)) (m ⊗ V) a.2.unmop).hom ≫
    (α_ a.1 (𝟙_ (ModuleCat ℚ)) ((m ⊗ V) ⊗ a.2.unmop)).inv ≫
    (a.1 ⊗ 𝟙_ (ModuleCat ℚ)) ◁ (α_ m V a.2.unmop).hom ≫
    (β_ (𝟙_ (ModuleCat ℚ)) a.1).inv ▷ (m ⊗ (V ⊗ a.2.unmop)) ≫
    (𝟙_ (ModuleCat ℚ) ⊗ a.1) ◁ (m ◁ (β_ a.2.unmop V).inv) ≫
    (𝟙_ (ModuleCat ℚ) ⊗ a.1) ◁ (α_ m a.2.unmop V).inv ≫
    (α_ (𝟙_ (ModuleCat ℚ)) a.1 ((m ⊗ a.2.unmop) ⊗ V)).hom ≫
    𝟙_ (ModuleCat ℚ) ◁ (α_ a.1 (m ⊗ a.2.unmop) V).inv

private theorem nativeLeft_lineator (a : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ)
    (m : ModuleCat ℚ) :
    Functor.LaxLeftLinear.μₗ nativeLeft.toFunctor a m = regularLeftLineator a m := by
  unfold nativeLeft
  rw [Center.actionModuleFunctor_μₗ]
  simp only [regular_associator_hom, regular_associator_inv, regular_actor_hom]
  rfl

private theorem nativeRight_lineator (a : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ)
    (m : ModuleCat ℚ) :
    Functor.LaxLeftLinear.μₗ nativeRight.toFunctor a m = regularRightLineator a m := by
  unfold nativeRight
  rw [Center.actionModuleFunctor_μₗ]
  simp only [regular_associator_hom, regular_associator_inv, regular_actor_hom]
  rfl

private noncomputable def regularBetaWord (m : ModuleCat ℚ) :
    V ⊗ (m ⊗ 𝟙_ (ModuleCat ℚ)) ⟶ 𝟙_ (ModuleCat ℚ) ⊗ (m ⊗ V) :=
  V ◁ (ρ_ m).hom ≫ (β_ V m).hom ≫ (λ_ (m ⊗ V)).inv

attribute [local ext high] TensorProduct.ext

private theorem regularLineator_comparison
    (a : ModuleCat ℚ × (ModuleCat ℚ)ᴹᵒᵖ) (m : ModuleCat ℚ) :
    regularLeftLineator a m ≫ (CanonicalUnits.regularComparison z (leftEndpoint z) (rightEndpoint
      z)).hom.app (a.1 ⊗ (m ⊗ a.2.unmop)) =
      a.1 ◁ ((CanonicalUnits.regularComparison z (leftEndpoint z) (rightEndpoint z)).hom.app m ▷
        a.2.unmop) ≫ regularRightLineator a m := by
  change regularLeftLineator a m ≫ regularBetaWord (a.1 ⊗ (m ⊗ a.2.unmop)) =
    a.1 ◁ (regularBetaWord m ▷ a.2.unmop) ≫ regularRightLineator a m
  simp only [regularLeftLineator, regularRightLineator, regularBetaWord]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro c
  apply TensorProduct.ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro v
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro r
  apply LinearMap.ext
  intro d
  change (regularLeftLineator a m ≫ regularBetaWord (a.1 ⊗ (m ⊗ a.2.unmop)))
    (c ⊗ₜ[ℚ] ((v ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] r)) ⊗ₜ[ℚ] d)) =
    (a.1 ◁ (regularBetaWord m ▷ a.2.unmop) ≫ regularRightLineator a m)
      (c ⊗ₜ[ℚ] ((v ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] r)) ⊗ₜ[ℚ] d))
  change (1 : ℚ) ⊗ₜ[ℚ] ((r • (c ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] d))) ⊗ₜ[ℚ] v) =
    (1 : ℚ) ⊗ₜ[ℚ] ((c ⊗ₜ[ℚ] ((r • x) ⊗ₜ[ℚ] d)) ⊗ₜ[ℚ] v)
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul]

private noncomputable def nativeComparison : nativeLeft ≅ nativeRight :=
  TauCeti.ModuleFunctor.isoMk (CanonicalUnits.regularComparison z (leftEndpoint z) (rightEndpoint
    z)) ⟨fun a m => by
    change Functor.LaxLeftLinear.μₗ nativeLeft.toFunctor a m ≫
      (CanonicalUnits.regularComparison z (leftEndpoint z) (rightEndpoint z)).hom.app (a ⊙ₗ m) =
      a ⊴ₗ (CanonicalUnits.regularComparison z (leftEndpoint z) (rightEndpoint z)).hom.app m ≫
        Functor.LaxLeftLinear.μₗ nativeRight.toFunctor a m
    rw [nativeLeft_lineator, nativeRight_lineator, regular_actor_map]
    exact regularLineator_comparison a m⟩

/-- The rational tensor unit used in the crossing counterexample. -/
public abbrev U : ModuleCat ℚ := ModuleCat.of ℚ ℚ

/-- The same generator with the first half-braiding crossing omitted. -/
@[expose]
public noncomputable def omittedRegularFirst :
    V ⊗ ((V ⊗ U) ⊗ 𝟙_ (ModuleCat ℚ)) ⟶ 𝟙_ (ModuleCat ℚ) ⊗ ((V ⊗ U) ⊗ V) :=
  (regularLeftExterior z V U).hom ≫
    (tensor (ModuleCat ℚ)).map (Prod.mkHom
      (V ◁ (ρ_ V).hom ≫ (λ_ (V ⊗ V)).inv) (𝟙 U)) ≫
    (regularBalance V V U).hom ≫
    (tensor (ModuleCat ℚ)).map (Prod.mkHom (𝟙 V) ((CanonicalUnits.regularComparison z (leftEndpoint
      z) (rightEndpoint z)).hom.app U)) ≫
    (regularRightExterior z V U).inv

private theorem omittedRegularFirst_formula : omittedRegularFirst =
    V ◁ (ρ_ (V ⊗ U)).hom ≫ V ◁ (β_ V U).hom ≫ (α_ V U V).inv ≫
      (λ_ ((V ⊗ U) ⊗ V)).inv := by
  simp only [omittedRegularFirst, regularLeftExterior, regularRightExterior, regularBalance,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, regularComparison_component]
  change V ◁ (ρ_ (V ⊗ U)).hom ≫ (α_ V V U).inv ≫
      (V ◁ (ρ_ V).inv) ▷ U ≫
      ((V ◁ (ρ_ V).hom ≫ (λ_ (V ⊗ V)).inv) ⊗ₘ 𝟙 U) ≫
      ((λ_ (V ⊗ V)).hom ▷ U ≫ (α_ V V U).hom ≫ V ◁ V ◁ (ρ_ U).inv) ≫
      (𝟙 V ⊗ₘ (V ◁ (ρ_ U).hom ≫ (β_ V U).hom ≫ (λ_ (U ⊗ V)).inv)) ≫
      V ◁ (λ_ (U ⊗ V)).hom ≫ (α_ V U V).inv ≫
      (λ_ ((V ⊗ U) ⊗ V)).inv = _
  rw [tensorHom_def, tensorHom_def]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  simp only [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
  rw [← whiskerLeft_comp, Iso.inv_hom_id]
  simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id_assoc, whiskerLeft_comp, Category.assoc]

private def e₀ : V := (1, 0)
private def e₁ : V := (0, 1)

private theorem regularGenerator_value :
    regularGenerator z V U (e₀ ⊗ₜ[ℚ] ((e₁ ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ))) =
      (1 : ℚ) ⊗ₜ[ℚ] ((e₁ ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] e₀) := by
  rw [regularGenerator_comparison]
  change (1 : ℚ) ⊗ₜ[ℚ] (((1 : ℚ) • (e₁ ⊗ₜ[ℚ] (1 : ℚ))) ⊗ₜ[ℚ] e₀) = _
  simp only [one_smul]

private theorem omittedRegularFirst_value :
    omittedRegularFirst (e₀ ⊗ₜ[ℚ] ((e₁ ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ))) =
      (1 : ℚ) ⊗ₜ[ℚ] ((e₀ ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] e₁) := by
  rw [omittedRegularFirst_formula]
  change (1 : ℚ) ⊗ₜ[ℚ]
    ((α_ V U V).inv (e₀ ⊗ₜ[ℚ]
      ((β_ V U).hom ((1 : ℚ) • (e₁ ⊗ₜ[ℚ] (1 : ℚ)))))) = _
  rw [one_smul]
  rfl

open TensorProduct in
private def observeRegular : ℚ ⊗[ℚ] (((ℚ × ℚ) ⊗[ℚ] ℚ) ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℚ] ℚ :=
  ((TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (TensorProduct.map
      ((TensorProduct.rid ℚ ℚ).toLinearMap.comp
        (TensorProduct.map (LinearMap.snd ℚ ℚ ℚ) (LinearMap.id : ℚ →ₗ[ℚ] ℚ)))
      (LinearMap.fst ℚ ℚ ℚ))).comp
    (TensorProduct.lid ℚ (((ℚ × ℚ) ⊗[ℚ] ℚ) ⊗[ℚ] (ℚ × ℚ))).toLinearMap

/-- Omitting the first crossing changes the concrete rational regular comparison. -/
public theorem regular_omission_detected : regularGenerator z V U ≠ omittedRegularFirst := by
  intro h
  have hv := congrArg (fun f : V ⊗ ((V ⊗ U) ⊗ 𝟙_ (ModuleCat ℚ)) ⟶
    𝟙_ (ModuleCat ℚ) ⊗ ((V ⊗ U) ⊗ V) => observeRegular
      (f (e₀ ⊗ₜ[ℚ] ((e₁ ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ))))) h
  have hvalues := (congrArg observeRegular regularGenerator_value).symm.trans
    (hv.trans (congrArg observeRegular omittedRegularFirst_value))
  norm_num [observeRegular, Function.comp_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, e₀, e₁] at hvalues

private theorem nativeComparison_omission_detected :
    nativeComparison.hom.val.app (V ⊗ U) ≠ omittedRegularFirst := by
  change (CanonicalUnits.regularComparison z (leftEndpoint z) (rightEndpoint z)).hom.app (V ⊗ U) ≠ _
  rw [← regularGenerator_comparison]
  exact regular_omission_detected

-- Ordinary-import consumer of the actual full product-action comparison.
-- The original representing data are supplied with the native tensor q and b.
section Core

open CategoryTheory.Center.MoritaWitnessComposition.Internal
open CategoryTheory.Center.MoritaWitnessComposition

variable {T : Type*} [Category T]
  (A : CentreActions (K := ℚ) (C := ModuleCat ℚ) (D := ModuleCat ℚ) (M := ModuleCat ℚ))
  (d : GivenProduct (T := T) A A A)
  (q_is_tensor : d.q = tensor (ModuleCat ℚ))
  (θ η : (A.left.obj z).obj ≅ (A.right.obj z).obj)
  (hθ : A.underlyingComparison z z θ =
    CanonicalUnits.regularComparison z (leftEndpoint z) (rightEndpoint z))
  (hη : A.underlyingComparison z z η =
    CanonicalUnits.regularComparison z (leftEndpoint z) (rightEndpoint z))
  (original_qL : ∀ m n : ModuleCat ℚ,
    HEq ((d.qL z).hom.app (m, n)) ((regularLeftExterior z m n).hom))
  (original_qR : ∀ m n : ModuleCat ℚ,
    HEq ((d.qR z).inv.app (m, n)) ((regularRightExterior z m n).inv))
  (original_b : ∀ m n : ModuleCat ℚ,
    HEq (d.b m z.1 n).hom (regularBalance m z.1 n).hom)

include q_is_tensor hθ hη original_qL original_qR original_b

/-- The given composite comparison specializes to the regular half-braiding. -/
public theorem core_regular_generator (m n : ModuleCat ℚ) :
    (d.underlying z z z θ η).hom.app (m ⊗ n) =
      (CanonicalUnits.regularComparison z (leftEndpoint z) (rightEndpoint z)).hom.app (m ⊗ n) := by
  have h := d.generator z z z θ η m n
  rcases d with ⟨R, hR, lP, rP, eL, sB, eR, q, fB, vw, lv, rv, qL, qR, b, oL, oM, oR⟩
  dsimp only at q_is_tensor
  subst q
  rw [hθ, hη, eq_of_heq (original_qL m n), eq_of_heq (original_qR m n),
    eq_of_heq (original_b m n)] at h
  exact h.trans (regularGenerator_comparison z m n)

/-- The actual composite on the regular bimodules detects the omitted crossing. -/
public theorem core_regular_omission_detected :
    (d.underlying z z z θ η).hom.app (V ⊗ U) ≠ omittedRegularFirst := by
  intro h
  apply nativeComparison_omission_detected
  exact (core_regular_generator A d q_is_tensor θ η hθ hη
    original_qL original_qR original_b V U).symm.trans h

end Core

end CategoryTheory.Center.MoritaWitnessComposition.Regular
