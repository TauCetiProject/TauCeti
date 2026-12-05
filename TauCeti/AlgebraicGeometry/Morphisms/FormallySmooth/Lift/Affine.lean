/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Torsor

/-!
# Affine operations on first-order lifts

Postcomposition over the base preserves subtraction of one lift followed by translation of
another. Derivations into the ideal of the thickening also carry scalar multiplication by
global sections of the thickened scheme.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace TauCeti.AlgebraicGeometry

namespace ThickeningLift

/-- A lift over `S` is a point over the thickened test scheme with prescribed restriction. -/
def equivOverHom {T T' S : Scheme.{u}} (i : T ⟶ T') (h : T' ⟶ S) {X : Over S}
    (a : Over.mk (i ≫ h) ⟶ X) : ThickeningLift i a.left X.hom h ≃
      {x : Over.mk h ⟶ X // (Over.homMk i : Over.mk (i ≫ h) ⟶ Over.mk h) ≫ x = a} where
  toFun b := ⟨Over.homMk b.hom b.hom_comp, Over.OverMorphism.ext b.comp_hom⟩
  invFun x := ⟨x.val.left, congrArg Over.Hom.left x.property, Over.w x.val⟩
  left_inv _ := ThickeningLift.ext rfl
  right_inv _ := Subtype.ext (Over.OverMorphism.ext rfl)

/-- The point associated to a lift has the same underlying scheme morphism. -/
@[simp]
theorem equivOverHom_apply_val_left {T T' S : Scheme.{u}} {i : T ⟶ T'} {h : T' ⟶ S}
    {X : Over S} {a : Over.mk (i ≫ h) ⟶ X} (b : ThickeningLift i a.left X.hom h) :
    ((equivOverHom i h a b).val).left = b.hom := by
  simp only [equivOverHom, Equiv.coe_fn_mk, Over.homMk_left]

/-- Restricting the point associated to a lift gives the prescribed point. -/
@[simp]
theorem equivOverHom_apply_restrict {T T' S : Scheme.{u}} {i : T ⟶ T'} {h : T' ⟶ S}
    {X : Over S} {a : Over.mk (i ≫ h) ⟶ X} (b : ThickeningLift i a.left X.hom h) :
    (Over.homMk i : Over.mk (i ≫ h) ⟶ Over.mk h) ≫ (equivOverHom i h a b).val = a :=
  (equivOverHom i h a b).property

/-- The lift associated to a point has the same underlying scheme morphism. -/
@[simp]
theorem equivOverHom_symm_apply_hom {T T' S : Scheme.{u}} {i : T ⟶ T'} {h : T' ⟶ S}
    {X : Over S} {a : Over.mk (i ≫ h) ⟶ X}
    (x : {x : Over.mk h ⟶ X // (Over.homMk i : Over.mk (i ≫ h) ⟶ Over.mk h) ≫ x = a}) :
    ((equivOverHom i h a).symm x).hom = x.val.left := by
  -- The inverse uses the underlying arrow as the first field of the lift itself.
  rfl

variable {T T' X Y S : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ X}
  {a' : T ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} {h : T' ⟶ S}

/-- Compose a lift with a morphism over the base. -/
def postcomp (b : ThickeningLift i a f h) (q : X ⟶ Y) (hq : q ≫ g = f)
    (ha : a ≫ q = a') : ThickeningLift i a' g h where
  hom := b.hom ≫ q
  comp_hom := by rw [← Category.assoc, b.comp_hom, ha]
  hom_comp := by rw [Category.assoc, hq, b.hom_comp]

/-- The morphism underlying the postcomposition of a lift. -/
@[simp]
theorem postcomp_hom (b : ThickeningLift i a f h) (q : X ⟶ Y) (hq : q ≫ g = f) :
    ∀ ha : a ≫ q = a', (b.postcomp q hq ha).hom = b.hom ≫ q := by
  intro ha
  rw [postcomp]

/-- The lift associated to a composite point is the postcomposition of the original lift. -/
theorem equivOverHom_symm_apply_postcomp {G H : Over S}
    {x₀ : Over.mk (i ≫ h) ⟶ G} {y₀ : Over.mk (i ≫ h) ⟶ H}
    (x : {x : Over.mk h ⟶ G //
      (Over.homMk i : Over.mk (i ≫ h) ⟶ Over.mk h) ≫ x = x₀})
    (q : G ⟶ H) (hq : x₀ ≫ q = y₀) :
    ((equivOverHom i h x₀).symm x).postcomp q.left (Over.w q)
        (congrArg Over.Hom.left hq) =
      (equivOverHom i h y₀).symm ⟨x.val ≫ q, by rw [← Category.assoc, x.property, hq]⟩ := by
  apply ThickeningLift.ext
  rw [postcomp_hom, equivOverHom_symm_apply_hom, equivOverHom_symm_apply_hom, Over.comp_left]

/-- An affine combination of three lifts sends a section to the corresponding
alternating sum of its three pullbacks. -/
theorem hom_vsub_vadd_appLE [IsFirstOrderThickening i]
    (b₁ b₂ b₃ : ThickeningLift i a f h) {V : X.Opens} {U : T'.Opens}
    (e₁ : U ≤ b₁.hom ⁻¹ᵁ V) (e₂ : U ≤ b₂.hom ⁻¹ᵁ V)
    (e₃ : U ≤ b₃.hom ⁻¹ᵁ V) (e : U ≤ ((b₁ -ᵥ b₂ : LiftDerivation i a f) +ᵥ b₃).hom ⁻¹ᵁ V)
    (x : Γ(X, V)) :
    ((b₁ -ᵥ b₂ : LiftDerivation i a f) +ᵥ b₃).hom.appLE V U e x =
      b₁.hom.appLE V U e₁ x - b₂.hom.appLE V U e₂ x + b₃.hom.appLE V U e₃ x := by
  rw [hom_vadd_appLE _ _ e₃, coe_vsub_apply, add_comm]

/-- Postcomposition over the base preserves the affine combination of three first-order lifts. -/
theorem postcomp_vsub_vadd [IsFirstOrderThickening i] (b₁ b₂ b₃ : ThickeningLift i a f h)
    (q : X ⟶ Y) (hq : q ≫ g = f) (ha : a ≫ q = a') :
    ((b₁ -ᵥ b₂ : LiftDerivation i a f) +ᵥ b₃).postcomp q hq ha =
      ((b₁.postcomp q hq ha -ᵥ b₂.postcomp q hq ha : LiftDerivation i a' g) +ᵥ
        b₃.postcomp q hq ha) := by
  apply ThickeningLift.ext
  refine Scheme.Hom.ext_of_appLE_eq_appLE (hom_base_eq _ _) fun V U e e' x ↦ ?_
  have e₁ : U ≤ (b₁.postcomp q hq ha).hom ⁻¹ᵁ V := le_preimage_hom _ _ e
  have e₂ : U ≤ (b₂.postcomp q hq ha).hom ⁻¹ᵁ V := le_preimage_hom _ _ e
  have e₃ : U ≤ (b₃.postcomp q hq ha).hom ⁻¹ᵁ V := le_preimage_hom _ _ e
  rw [hom_vsub_vadd_appLE _ _ _ e₁ e₂ e₃]
  simp only [postcomp_hom, Scheme.Hom.comp_preimage] at e e₁ e₂ e₃
  simpa only [postcomp_hom, Scheme.Hom.comp_preimage, Scheme.Hom.comp_appLE,
    CommRingCat.comp_apply] using
    hom_vsub_vadd_appLE b₁ b₂ b₃ e₁ e₂ e₃ e (q.app V x)

end ThickeningLift

namespace LiftDerivation

variable {T T' X S : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ X} {f : X ⟶ S}

private def restrictGlobal (U : T'.Opens) : Γ(T', ⊤) ⟶ Γ(T', U) :=
  T'.presheaf.map (homOfLE le_top).op

private theorem restrictGlobal_restrict {U V : T'.Opens} (e : U ≤ V) (r : Γ(T', ⊤)) :
    T'.presheaf.map (homOfLE e).op (restrictGlobal V r) = restrictGlobal U r := by
  rw [restrictGlobal, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private def scale (r : Γ(T', ⊤)) (D : LiftDerivation i a f) : LiftDerivation i a f :=
  ⟨fun V U x ↦ restrictGlobal U.val r * D.val V U x, (mem_liftDerivations i a f).2 <| by
    constructor
    · intro V U h x y
      rw [D.isLiftDerivation.map_add, mul_add]
    · intro V U h x
      rw [map_mul, D.isLiftDerivation.app_apply_eq_zero, mul_zero]
    · intro V V' U U' h h' hV hU x
      rw [D.isLiftDerivation.apply_map h h' hV hU, map_mul, restrictGlobal_restrict]
    · intro V U h x y x' y' hx hy
      rw [D.isLiftDerivation.leibniz V U h x y x' y' hx hy, mul_add]
      ac_rfl
    · intro W V U h e s
      rw [D.isLiftDerivation.map_appLE, mul_zero]⟩

@[simp]
private theorem scale_val (r : Γ(T', ⊤)) (D : LiftDerivation i a f) (V : X.Opens) (U)
    (x : Γ(X, V)) :
    (scale r D).val V U x = restrictGlobal U.val r * D.val V U x :=
  rfl

section

/-- The scalar action used to establish the global-sections module laws. -/
@[no_expose]
local instance smulGlobalSections : SMul Γ(T', ⊤) (LiftDerivation i a f) :=
  ⟨scale⟩

private theorem smul_val (r : Γ(T', ⊤)) (D : LiftDerivation i a f) (V : X.Opens) (U)
    (x : Γ(X, V)) :
    (r • D).val V U x =
      T'.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op r * D.val V U x :=
  scale_val r D V U x

/-- Derivations into the thickening ideal form a module over global sections. -/
@[no_expose]
instance moduleGlobalSections : Module Γ(T', ⊤) (LiftDerivation i a f) where
  smul := (· • ·)
  one_smul D := by ext V U x; simp [smul_val]
  mul_smul r s D := by ext V U x; simp [smul_val, mul_assoc]
  smul_zero r := by ext V U x; simp [smul_val]
  smul_add r D E := by ext V U x; simp [smul_val, mul_add]
  add_smul r s D := by ext V U x; simp [smul_val, add_mul]
  zero_smul D := by ext V U x; simp [smul_val]

end

/-- Evaluate scalar multiplication by a global section on a local section. -/
@[simp]
theorem smul_apply (r : Γ(T', ⊤)) (D : LiftDerivation i a f) (V : X.Opens) (U) (x : Γ(X, V)) :
    (r • D).val V U x =
      T'.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op r * D.val V U x :=
  scale_val r D V U x

end LiftDerivation

end TauCeti.AlgebraicGeometry
