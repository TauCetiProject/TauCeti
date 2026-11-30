/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.Algebra.Homology.Ext.Total
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Homology.Ext.Anticomm

/-!
# Dimension-shifting induction and sign commutation for Ext connecting classes

In an abelian category 𝒜 with enough injectives (or enough projectives), every class in
Extⁿ(X, Y) is built from degree-zero morphisms by repeated Yoneda composition with Ext¹
connecting classes. Combining this with 3 × 3 anticommutativity
(ShortComplex.ShortExact.extClass_anticomm) gives the sign commutation rule for an objectwise
short exact sequence of functors S : ShortComplex (𝒜 ⥤ ℬ) (with S.X₁, S.X₃ exact):
for x ∈ Extᵃ(X, Y), S.X₃(x) followed by (hS Y).extClass equals (-1)^a times
(hS X).extClass followed by S.X₁(x), both in Ext and in TotalExt.

## Main results

* CategoryTheory.Abelian.Ext.induction_of_enoughInjectives,
  CategoryTheory.Abelian.Ext.induction_of_enoughProjectives: dimension-shifting induction on
  Ext X Y n.
* CategoryTheory.Abelian.Ext.extClass_sign_comm_of_enoughInjectives,
  CategoryTheory.Abelian.Ext.extClass_sign_comm_of_enoughProjectives: sign commutation in Ext.
* CategoryTheory.Abelian.TotalExt.extClass_sign_comm_of_enoughInjectives,
  CategoryTheory.Abelian.TotalExt.extClass_sign_comm_of_enoughProjectives: sign commutation in
  TotalExt.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), files src/Lib/Cohomology/Etale/Basic.lean
(H.dimension_shift_induction) and src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean
(TotalH.extClass_sign_comm).
-/

public section

open CategoryTheory Limits

universe w w' v₁ u₁ v₂ u₂

namespace CategoryTheory.Abelian

section Induction

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]

/-- Dimension-shifting induction on Ext X Y n using enough injectives. -/
theorem Ext.induction_of_enoughInjectives [EnoughInjectives 𝒜]
    {X : 𝒜} {P : ∀ {Y : 𝒜} {n : ℕ}, Ext.{w} X Y n → Prop}
    (h₀ : ∀ (Y : 𝒜) (f : X ⟶ Y), P (Ext.mk₀ f))
    (h : ∀ (S : ShortComplex 𝒜) (hS : S.ShortExact) (n : ℕ) (y : Ext.{w} X S.X₃ n),
      P y → P (y.comp hS.extClass rfl))
    {Y : 𝒜} {n : ℕ} (x : Ext.{w} X Y n) : P x := by
  induction n generalizing Y with
  | zero => obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).surjective x; exact h₀ Y f
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
    have hS : S.ShortExact := ⟨ShortComplex.exact_cokernel (Injective.ι Y)⟩
    obtain ⟨y, rfl⟩ := x.covariant_sequence_exact₁ X hS (Ext.eq_zero_of_injective _) rfl
    exact h S hS n y (ih y)

/-- Dual dimension-shifting induction on Ext X Y n using enough projectives. -/
theorem Ext.induction_of_enoughProjectives [EnoughProjectives 𝒜]
    {Y : 𝒜} {P : ∀ {X : 𝒜} {n : ℕ}, Ext.{w} X Y n → Prop}
    (h₀ : ∀ (X : 𝒜) (f : X ⟶ Y), P (Ext.mk₀ f))
    (h : ∀ (S : ShortComplex 𝒜) (hS : S.ShortExact) (n : ℕ) (y : Ext.{w} S.X₁ Y n),
      P y → P (hS.extClass.comp y (add_comm 1 n)))
    {X : 𝒜} {n : ℕ} (x : Ext.{w} X Y n) : P x := by
  induction n generalizing X with
  | zero => obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).surjective x; exact h₀ X f
  | succ n ih =>
    let S := ShortComplex.mk (kernel.ι (Projective.π X)) (Projective.π X) (kernel.condition _)
    have hS : S.ShortExact := ⟨ShortComplex.exact_kernel (Projective.π X)⟩
    obtain ⟨y, rfl⟩ :=
      Ext.contravariant_sequence_exact₃ hS Y x (Ext.eq_zero_of_projective _) (add_comm 1 n)
    exact h S hS n y (ih y)

end Induction

section SignComm

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ]
  (S : ShortComplex (𝒜 ⥤ ℬ))
  [S.X₁.Additive] [PreservesFiniteLimits S.X₁] [PreservesFiniteColimits S.X₁]
  [S.X₃.Additive] [PreservesFiniteLimits S.X₃] [PreservesFiniteColimits S.X₃]
  (hS : ∀ K : 𝒜, (S.map ((evaluation 𝒜 ℬ).obj K)).ShortExact)

/-- Sign commutation of Extᵃ classes with the Ext¹ connecting classes of an objectwise short
exact sequence of functors S, assuming 𝒜 has enough injectives. -/
theorem Ext.extClass_sign_comm_of_enoughInjectives [EnoughInjectives 𝒜]
    {X Y : 𝒜} {a : ℕ} (x : Ext.{w} X Y a) :
    (x.mapExactFunctor S.X₃).comp (hS Y).extClass rfl =
      (-1 : ℤ) ^ a • (hS X).extClass.comp (x.mapExactFunctor S.X₁) (add_comm 1 a) := by
  induction x using Ext.induction_of_enoughInjectives with
  | h₀ Y f =>
    rw [pow_zero, one_zsmul, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
    exact ((hS X).extClass_naturality (hS Y) (S.mapNatTrans ((evaluation 𝒜 ℬ).map f))).symm
  | h T hT n y ih =>
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_extClass,
      Ext.comp_assoc (y.mapExactFunctor S.X₃) _ (hS T.X₁).extClass rfl rfl rfl,
      hT.extClass_anticomm S hS, Ext.comp_neg,
      ← Ext.comp_assoc (y.mapExactFunctor S.X₃) (hS T.X₃).extClass _ rfl rfl (by omega), ih,
      ← Ext.bilinearComp_apply_apply, map_zsmul, AddMonoidHom.zsmul_apply,
      Ext.bilinearComp_apply_apply, ← neg_smul, ← neg_one_mul, ← pow_succ',
      Ext.comp_assoc (hS X).extClass (y.mapExactFunctor S.X₁) _ (add_comm 1 n) rfl (by omega)]

/-- Dual sign commutation of Extᵃ classes with the Ext¹ connecting classes of an objectwise
short exact sequence of functors S, assuming 𝒜 has enough projectives. -/
theorem Ext.extClass_sign_comm_of_enoughProjectives [EnoughProjectives 𝒜]
    {X Y : 𝒜} {a : ℕ} (x : Ext.{w} X Y a) :
    (x.mapExactFunctor S.X₃).comp (hS Y).extClass rfl =
      (-1 : ℤ) ^ a • (hS X).extClass.comp (x.mapExactFunctor S.X₁) (add_comm 1 a) := by
  induction x using Ext.induction_of_enoughProjectives with
  | h₀ X f =>
    rw [pow_zero, one_zsmul, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
    exact ((hS X).extClass_naturality (hS Y) (S.mapNatTrans ((evaluation 𝒜 ℬ).map f))).symm
  | h T hT n y ih =>
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_extClass,
      Ext.comp_assoc (hT.map_of_exact S.X₃).extClass (y.mapExactFunctor S.X₃) (hS Y).extClass
        (add_comm 1 n) rfl (by omega), ih,
      ← Ext.bilinearComp_apply_apply, map_zsmul, Ext.bilinearComp_apply_apply,
      ← Ext.comp_assoc (hT.map_of_exact S.X₃).extClass (hS T.X₁).extClass _ rfl (add_comm 1 n)
        (by omega),
      hT.extClass_anticomm S hS, Ext.neg_comp, smul_neg, ← neg_smul, ← neg_one_mul, ← pow_succ',
      Ext.comp_assoc (hS T.X₃).extClass (hT.map_of_exact S.X₁).extClass _ rfl (add_comm 1 n)
        (by omega)]

/-- Sign commutation in TotalExt for S, assuming 𝒜 has enough injectives. -/
theorem TotalExt.extClass_sign_comm_of_enoughInjectives [EnoughInjectives 𝒜]
    {X Y : 𝒜} {a : ℕ} (x : Ext.{w} X Y a) :
    TotalExt.comp (TotalExt.map S.X₃ (DirectSum.of _ a x)) (DirectSum.of _ 1 (hS Y).extClass) =
      (-1 : ℤ) ^ a • TotalExt.comp (DirectSum.of _ 1 (hS X).extClass)
        (TotalExt.map S.X₁ (DirectSum.of _ a x)) := by
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃, evaluation_obj_obj]
  rw [TotalExt.map_of, TotalExt.map_of, TotalExt.comp_of_of _ _ rfl,
    TotalExt.comp_of_of _ _ (add_comm 1 a), Ext.extClass_sign_comm_of_enoughInjectives S hS x,
    map_zsmul]

/-- Dual sign commutation in TotalExt for S, assuming 𝒜 has enough projectives. -/
theorem TotalExt.extClass_sign_comm_of_enoughProjectives [EnoughProjectives 𝒜]
    {X Y : 𝒜} {a : ℕ} (x : Ext.{w} X Y a) :
    TotalExt.comp (TotalExt.map S.X₃ (DirectSum.of _ a x)) (DirectSum.of _ 1 (hS Y).extClass) =
      (-1 : ℤ) ^ a • TotalExt.comp (DirectSum.of _ 1 (hS X).extClass)
        (TotalExt.map S.X₁ (DirectSum.of _ a x)) := by
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃, evaluation_obj_obj]
  rw [TotalExt.map_of, TotalExt.map_of, TotalExt.comp_of_of _ _ rfl,
    TotalExt.comp_of_of _ _ (add_comm 1 a), Ext.extClass_sign_comm_of_enoughProjectives S hS x,
    map_zsmul]

end SignComm

end CategoryTheory.Abelian
