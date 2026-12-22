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

For a morphism locally of finite type over an algebraically closed field, injectivity on
the dual-number lifts of each rational point implies formal unramifiedness. On affine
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
formally unramified if its map on dual-number lifts of every rational point is injective. -/
theorem FormallyUnramified.of_injective_tangent
    (h : ∀ x y : (tangentTest k k).left ⟶ X,
      x ≫ f ≫ π = (tangentTest k k).hom → y ≫ f ≫ π = (tangentTest k k).hom →
      (tangentTestReduction k k).left ≫ x = (tangentTestReduction k k).left ≫ y →
      x ≫ f = y ≫ f → x = y) : FormallyUnramified f := by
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
  apply Algebra.FormallyUnramified.of_injective_tangent (k := k)
  intro a b hred hab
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
  have lift_red (c : Γ(X, V) →ₐ[k] DualNumber k) :
      (tangentTestReduction k k).left ≫ lift c =
        Spec.map (CommRingCat.ofHom (((TrivSqZeroExt.fstHom k k k).comp c).toRingHom)) ≫
          hV.fromSpec := by
    dsimp only [lift]
    rw [tangentTestReduction_left, ← Spec.map_comp_assoc]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, CommRingCat.ofHom_comp]
  have hlift_red : (tangentTestReduction k k).left ≫ lift a =
      (tangentTestReduction k k).left ≫ lift b := by
    rw [lift_red, lift_red, hred]
  have heq : lift a = lift b := h _ _ (lift_over a) (lift_over b) hlift_red (by
    rw [comp_lift, comp_lift]
    exact congrArg (fun c : Γ(Y, U) →ₐ[k] DualNumber k ↦
      Spec.map (CommRingCat.ofHom c.toRingHom) ≫ hU.fromSpec) hab)
  have hmaps := Spec.map_injective ((cancel_mono hV.fromSpec).mp heq)
  exact AlgHom.ext fun x ↦ congrArg (fun c : Γ(X, V) ⟶ .of (DualNumber k) ↦ c x) hmaps

end AlgebraicGeometry
