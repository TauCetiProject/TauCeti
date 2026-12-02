/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Homology.Ext.Total
import TauCeti.Algebra.Homology.Ext.Anticomm

/-!
# Sign commutation for `Ext` connecting classes of a short exact sequence of functors

Combining dimension-shifting induction (`CategoryTheory.Abelian.Ext.induction_of_enoughInjectives`
and `CategoryTheory.Abelian.Ext.induction_of_enoughProjectives`) with 3 × 3 anticommutativity
(`CategoryTheory.ShortComplex.ShortExact.extClass_anticomm`) gives the sign commutation rule for
an objectwise short exact sequence of functors `S : ShortComplex (𝒜 ⥤ ℬ)` (with `S.X₁`, `S.X₃`
exact): for `x ∈ Extᵃ(X, Y)`, `S.X₃(x)` followed by `(hS Y).extClass` equals `(-1)^a` times
`(hS X).extClass` followed by `S.X₁(x)`, both in `Ext` and in `TotalExt`.

## Main results

* `CategoryTheory.Abelian.Ext.extClass_sign_comm_mk₀`: degree-zero base case for `Ext.mk₀ f`.
* `CategoryTheory.Abelian.Ext.extClass_sign_comm_of_enoughInjectives`,
  `CategoryTheory.Abelian.Ext.extClass_sign_comm_of_enoughProjectives`: sign commutation in `Ext`.
* `CategoryTheory.Abelian.TotalExt.extClass_sign_comm_of_ext`,
  `CategoryTheory.Abelian.TotalExt.extClass_sign_comm_of_enoughInjectives`,
  `CategoryTheory.Abelian.TotalExt.extClass_sign_comm_of_enoughProjectives`: corresponding sign
  commutation formulas in `TotalExt`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean`
(`TotalH.extClass_sign_comm`).
-/

public section

open CategoryTheory Limits

universe w w' v₁ u₁ v₂ u₂

namespace CategoryTheory.Abelian

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ]
  (S : ShortComplex (𝒜 ⥤ ℬ))
  [S.X₁.Additive] [PreservesFiniteLimits S.X₁] [PreservesFiniteColimits S.X₁]
  [S.X₃.Additive] [PreservesFiniteLimits S.X₃] [PreservesFiniteColimits S.X₃]
  (hS : ∀ K : 𝒜, (S.map ((evaluation 𝒜 ℬ).obj K)).ShortExact)

/-- Degree-zero sign commutation: naturality of the connecting classes `(hS _).extClass` along a
morphism `f : X ⟶ Y`. -/
theorem Ext.extClass_sign_comm_mk₀ {X Y : 𝒜} (f : X ⟶ Y) :
    ((Ext.mk₀ f).mapExactFunctor S.X₃).comp (hS Y).extClass (zero_add 1) =
      (hS X).extClass.comp ((Ext.mk₀ f).mapExactFunctor S.X₁) (add_zero 1) := by
  rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
  exact ((hS X).extClass_naturality (hS Y) (S.mapNatTrans ((evaluation 𝒜 ℬ).map f))).symm

/-- Sign commutation of `Extᵃ` classes with the `Ext¹` connecting classes of an objectwise short
exact sequence of functors `S`, assuming `𝒜` has enough injectives. -/
theorem Ext.extClass_sign_comm_of_enoughInjectives [EnoughInjectives 𝒜]
    {X Y : 𝒜} {a : ℕ} (x : Ext.{w} X Y a) :
    (x.mapExactFunctor S.X₃).comp (hS Y).extClass rfl =
      (-1 : ℤ) ^ a • (hS X).extClass.comp (x.mapExactFunctor S.X₁) (add_comm 1 a) := by
  induction x using Ext.induction_of_enoughInjectives with
  | h₀ Y f => rw [pow_zero, one_zsmul]; exact Ext.extClass_sign_comm_mk₀ S hS f
  | h T hT n y ih =>
    -- Expand functoriality, reassociate, commute past `hT` with a sign, and apply `ih`.
    calc ((y.comp hT.extClass rfl).mapExactFunctor S.X₃).comp (hS T.X₁).extClass rfl
      _ = ((y.mapExactFunctor S.X₃).comp (hT.map_of_exact S.X₃).extClass rfl).comp
            (hS T.X₁).extClass rfl := by
          rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
      _ = (y.mapExactFunctor S.X₃).comp
            ((hT.map_of_exact S.X₃).extClass.comp (hS T.X₁).extClass rfl) rfl :=
          Ext.comp_assoc _ _ _ rfl rfl rfl
      _ = -(((y.mapExactFunctor S.X₃).comp (hS T.X₃).extClass rfl).comp
            (hT.map_of_exact S.X₁).extClass (by omega)) := by
          rw [hT.extClass_anticomm S hS, Ext.comp_neg, Ext.comp_assoc _ _ _ rfl rfl (by omega)]
      _ = (-1 : ℤ) ^ (n + 1) • ((hS X).extClass.comp (y.mapExactFunctor S.X₁) (add_comm 1 n)).comp
            (hT.map_of_exact S.X₁).extClass (by omega) := by
          rw [ih, Ext.zsmul_comp, ← neg_smul, ← neg_one_mul, ← pow_succ']
      _ = (-1 : ℤ) ^ (n + 1) • (hS X).extClass.comp
            ((y.comp hT.extClass rfl).mapExactFunctor S.X₁) (add_comm 1 (n + 1)) := by
          rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
            Ext.comp_assoc _ _ _ (add_comm 1 n) rfl (by omega)]

/-- Dual sign commutation of `Extᵃ` classes with the `Ext¹` connecting classes of an objectwise
short exact sequence of functors `S`, assuming `𝒜` has enough projectives. -/
theorem Ext.extClass_sign_comm_of_enoughProjectives [EnoughProjectives 𝒜]
    {X Y : 𝒜} {a : ℕ} (x : Ext.{w} X Y a) :
    (x.mapExactFunctor S.X₃).comp (hS Y).extClass rfl =
      (-1 : ℤ) ^ a • (hS X).extClass.comp (x.mapExactFunctor S.X₁) (add_comm 1 a) := by
  induction x using Ext.induction_of_enoughProjectives with
  | h₀ X f => rw [pow_zero, one_zsmul]; exact Ext.extClass_sign_comm_mk₀ S hS f
  | h T hT n y ih =>
    -- Expand functoriality, apply `ih`, reassociate, and commute past `hT` with a sign.
    calc ((hT.extClass.comp y (add_comm 1 n)).mapExactFunctor S.X₃).comp (hS Y).extClass rfl
      _ = (hT.map_of_exact S.X₃).extClass.comp
            ((y.mapExactFunctor S.X₃).comp (hS Y).extClass rfl) (by omega) := by
          rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
            Ext.comp_assoc _ _ _ (add_comm 1 n) rfl (by omega)]
      _ = (-1 : ℤ) ^ n • ((hT.map_of_exact S.X₃).extClass.comp (hS T.X₁).extClass rfl).comp
            (y.mapExactFunctor S.X₁) (by omega) := by
          rw [ih, Ext.comp_zsmul, Ext.comp_assoc _ _ _ rfl (add_comm 1 n) (by omega)]
      _ = (-1 : ℤ) ^ (n + 1) • ((hS T.X₃).extClass.comp (hT.map_of_exact S.X₁).extClass rfl).comp
            (y.mapExactFunctor S.X₁) (by omega) := by
          rw [hT.extClass_anticomm S hS, Ext.neg_comp, smul_neg, ← neg_smul, ← neg_one_mul,
            ← pow_succ']
      _ = (-1 : ℤ) ^ (n + 1) • (hS T.X₃).extClass.comp
            ((hT.extClass.comp y (add_comm 1 n)).mapExactFunctor S.X₁) (add_comm 1 (n + 1)) := by
          rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
            Ext.comp_assoc _ _ _ rfl (add_comm 1 n) (by omega)]

/-- Transport a homogeneous `Ext` sign commutation identity for `x` to `TotalExt`. -/
theorem TotalExt.extClass_sign_comm_of_ext {X Y : 𝒜} {a : ℕ} (x : Ext.{w} X Y a)
    (hx : (x.mapExactFunctor S.X₃).comp (hS Y).extClass rfl =
      (-1 : ℤ) ^ a • (hS X).extClass.comp (x.mapExactFunctor S.X₁) (add_comm 1 a)) :
    TotalExt.comp (TotalExt.map S.X₃ (DirectSum.of _ a x)) (DirectSum.of _ 1 (hS Y).extClass) =
      (-1 : ℤ) ^ a • TotalExt.comp (DirectSum.of _ 1 (hS X).extClass)
        (TotalExt.map S.X₁ (DirectSum.of _ a x)) := by
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃, evaluation_obj_obj]
  rw [TotalExt.map_of, TotalExt.map_of, TotalExt.comp_of_of _ _ rfl,
    TotalExt.comp_of_of _ _ (add_comm 1 a), hx, map_zsmul]

/-- Sign commutation in `TotalExt` for `S`, assuming `𝒜` has enough injectives. -/
theorem TotalExt.extClass_sign_comm_of_enoughInjectives [EnoughInjectives 𝒜]
    {X Y : 𝒜} {a : ℕ} (x : Ext.{w} X Y a) :
    TotalExt.comp (TotalExt.map S.X₃ (DirectSum.of _ a x)) (DirectSum.of _ 1 (hS Y).extClass) =
      (-1 : ℤ) ^ a • TotalExt.comp (DirectSum.of _ 1 (hS X).extClass)
        (TotalExt.map S.X₁ (DirectSum.of _ a x)) :=
  TotalExt.extClass_sign_comm_of_ext S hS x (Ext.extClass_sign_comm_of_enoughInjectives S hS x)

/-- Dual sign commutation in `TotalExt` for `S`, assuming `𝒜` has enough projectives. -/
theorem TotalExt.extClass_sign_comm_of_enoughProjectives [EnoughProjectives 𝒜]
    {X Y : 𝒜} {a : ℕ} (x : Ext.{w} X Y a) :
    TotalExt.comp (TotalExt.map S.X₃ (DirectSum.of _ a x)) (DirectSum.of _ 1 (hS Y).extClass) =
      (-1 : ℤ) ^ a • TotalExt.comp (DirectSum.of _ 1 (hS X).extClass)
        (TotalExt.map S.X₁ (DirectSum.of _ a x)) :=
  TotalExt.extClass_sign_comm_of_ext S hS x (Ext.extClass_sign_comm_of_enoughProjectives S hS x)

end CategoryTheory.Abelian
