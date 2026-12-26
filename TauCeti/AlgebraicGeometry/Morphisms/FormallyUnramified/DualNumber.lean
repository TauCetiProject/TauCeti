/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.TangentSpace.SplitSquareZero
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.Unramified.DualNumber

/-!
# Formal unramifiedness detected by tangent vectors

For a morphism whose source is locally of finite type over an algebraically closed field,
it suffices that every dual-number point with constant image is itself constant.
Injectivity on dual-number lifts of each rational point implies this condition. On affine
charts the relative dual-number criterion shows that the module of differentials vanishes.
-/

public section

open CategoryTheory
open TauCeti.AlgebraicGeometry (tangentTest tangentTestReduction tangentTestReduction_left)

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (f : X ⟶ Y)
  (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType (f ≫ π)]

/-- A morphism whose source is locally of finite type over an algebraically closed field is
formally unramified if a dual-number point mapping to a constant point is itself constant. -/
theorem FormallyUnramified.of_constant_tangent
    (h : ∀ x : (tangentTest k k).left ⟶ X,
      x ≫ f ≫ π = (tangentTest k k).hom →
      x ≫ f = (tangentTest k k).hom ≫ (tangentTestReduction k k).left ≫ x ≫ f →
      x = (tangentTest k k).hom ≫ (tangentTestReduction k k).left ≫ x) : FormallyUnramified f := by
  rw [formallyUnramified_iff]
  intro U hU V hV e
  let : Algebra k Γ(Y, U) := π.sectionsAlgebra U
  let : Algebra k Γ(X, V) := (f ≫ π).sectionsAlgebra V
  let φ := f.appLEₐ (π := π) (π' := f ≫ π) rfl e
  let : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  have : IsScalarTower k Γ(Y, U) Γ(X, V) := by
    -- Expose the induced scalar action so the ring-map equality rewrites its defining map.
    change @IsScalarTower k Γ(Y, U) Γ(X, V) _ (f.appLE U V e).hom.toAlgebra.toSMul _
    rw [← f.appLEₐ_toRingHom (π := π) (π' := f ≫ π) rfl e]
    exact .of_algHom φ
  have : Algebra.FiniteType k Γ(X, V) := by
    rw [← RingHom.finiteType_algebraMap, Scheme.Hom.algebraMap_sections]
    exact (f ≫ π).finiteType_ΓSpecIso_inv_comp_appLE hV
  apply Algebra.FormallyUnramified.of_constant_tangent (k := k)
  intro a ha
  let lift (c : Γ(X, V) →ₐ[k] DualNumber k) : (tangentTest k k).left ⟶ X :=
    Spec.map (CommRingCat.ofHom c.toRingHom) ≫ hV.fromSpec
  have lift_over (c : Γ(X, V) →ₐ[k] DualNumber k) :
      lift c ≫ f ≫ π = (tangentTest k k).hom := by
    dsimp only [lift, tangentTest, Over.mk_hom]
    rw [Category.assoc, Scheme.Hom.fromSpec_toSpec (f ≫ π) hV, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext c.comp_algebraMap
  have comp_lift (c : Γ(X, V) →ₐ[k] DualNumber k) :
      lift c ≫ f =
        Spec.map (CommRingCat.ofHom (c.comp (IsScalarTower.toAlgHom k Γ(Y, U) Γ(X, V))).toRingHom) ≫
          hU.fromSpec := by
    dsimp only [lift]
    rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec f hV e, ← Spec.map_comp_assoc]
    simp only [AlgHom.comp_toRingHom, AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom,
      RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom]
  let b := (Algebra.ofId k (DualNumber k)).comp ((TrivSqZeroExt.fstHom k k k).comp a)
  have hb : (tangentTest k k).hom ≫ (tangentTestReduction k k).left ≫ lift a = lift b := by
    dsimp only [lift, b, tangentTest, Over.mk_hom]
    rw [tangentTestReduction_left, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    simp only [AlgHom.comp_toRingHom, AlgHom.toRingHom_eq_coe, CommRingCat.ofHom_comp,
      Category.assoc, Algebra.toRingHom_ofId]
  have heq : lift a = lift b := (h _ (lift_over a) (by
    have hb' := congrArg (· ≫ f) hb
    simp only [Category.assoc] at hb'
    rw [hb', comp_lift, comp_lift]
    exact congrArg (fun c : Γ(Y, U) →ₐ[k] DualNumber k ↦
      Spec.map (CommRingCat.ofHom c.toRingHom) ≫ hU.fromSpec) ha)).trans hb
  have hmaps := Spec.map_injective ((cancel_mono hV.fromSpec).mp heq)
  exact AlgHom.ext fun x ↦ congrArg (fun c : Γ(X, V) ⟶ .of (DualNumber k) ↦ c x) hmaps

/-- A morphism whose source is locally of finite type over an algebraically closed field is
formally unramified if its map on dual-number lifts of every rational point is injective. -/
theorem FormallyUnramified.of_injective_tangent
    (h : ∀ x y : (tangentTest k k).left ⟶ X,
      x ≫ f ≫ π = (tangentTest k k).hom → y ≫ f ≫ π = (tangentTest k k).hom →
      (tangentTestReduction k k).left ≫ x = (tangentTestReduction k k).left ≫ y →
      x ≫ f = y ≫ f → x = y) : FormallyUnramified f := by
  apply FormallyUnramified.of_constant_tangent f π
  intro x hx heq
  have hred : (tangentTestReduction k k).left ≫ (tangentTest k k).hom = 𝟙 (Spec (.of k)) :=
    Over.w (tangentTestReduction k k)
  exact h _ _ hx (by simp only [Category.assoc, hx, hred, Category.comp_id])
    (by
      rw [← Category.assoc, hred]
      -- The reduction has source `Over.mk (𝟙 _)`, whose underlying scheme is `Spec k`.
      exact (Category.id_comp
        (show Spec (.of k) ⟶ X from (tangentTestReduction k k).left ≫ x)).symm)
    (by simpa only [Category.assoc] using heq)

end AlgebraicGeometry
