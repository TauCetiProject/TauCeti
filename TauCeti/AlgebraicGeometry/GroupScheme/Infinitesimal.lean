/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Affine
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Infinitesimal points of a group scheme

The points of a group scheme that reduce to the identity across a first-order thickening
are the additive group of derivations at the identity with values in the thickening ideal.
In particular, taking an integer power corresponds to integer scalar multiplication.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

universe u

variable {T T' S : Scheme.{u}} (i : T ⟶ T') (h : T' ⟶ S) (G : Over S)

local notation "P" => Over.mk h
local notation "P₀" => Over.mk (i ≫ h)
local notation "j" => (Over.homMk i : P₀ ⟶ P)

local notation "ρ" =>
  GrpCat.Hom.hom (CategoryTheory.Functor.map (yonedaGrpObj G) (Quiver.Hom.op j))

local notation "liftEquiv" => ThickeningLift.equivOverHom i h

variable [GrpObj G]

local notation "a" => Over.Hom.left (1 : P₀ ⟶ G)
local notation "D" => LiftDerivation i a G.hom

/-- The unit point over the thickened test scheme lifts the unit on the closed subscheme. -/
noncomputable def unitThickeningLift : ThickeningLift i a G.hom h :=
  (liftEquiv (1 : P₀ ⟶ G)).symm ⟨1, MonObj.comp_one _⟩

local notation "b₀" => unitThickeningLift i h G

/-- The morphism underlying the unit lift is the underlying morphism of the unit point. -/
@[simp]
theorem unitThickeningLift_hom : (b₀).hom = (1 : P ⟶ G).left :=
  ThickeningLift.equivOverHom_symm_apply_hom _

local instance : Nonempty (ThickeningLift i a G.hom h) := ⟨b₀⟩

/-- A point in the reduction kernel restricts to the unit point. -/
theorem ker_restrict_eq_one (x : (ρ).ker) : j ≫ x.val = 1 := by
  have hx : ρ (x.val : P ⟶ G) = (1 : P₀ ⟶ G) := MonoidHom.mem_ker.mp x.property
  exact (yonedaGrpObj_map_apply j (x.val : P ⟶ G)).symm.trans hx

variable [IsFirstOrderThickening i]

omit [GrpObj G] in
private theorem overHom_vsub_vadd_comp {H : Over S} {x₀ : P₀ ⟶ G} {y₀ : P₀ ⟶ H}
    {x₁ x₂ x₃ : P ⟶ G} (h₁ : j ≫ x₁ = x₀) (h₂ : j ≫ x₂ = x₀) (h₃ : j ≫ x₃ = x₀)
    (q : G ⟶ H) (hq : x₀ ≫ q = y₀) :
    (liftEquiv x₀
      (((liftEquiv x₀).symm ⟨x₁, h₁⟩ -ᵥ (liftEquiv x₀).symm ⟨x₂, h₂⟩ :
        LiftDerivation i x₀.left G.hom) +ᵥ (liftEquiv x₀).symm ⟨x₃, h₃⟩)).val ≫ q =
      (liftEquiv y₀
        (((liftEquiv y₀).symm ⟨x₁ ≫ q, by rw [← Category.assoc, h₁, hq]⟩ -ᵥ
            (liftEquiv y₀).symm ⟨x₂ ≫ q, by rw [← Category.assoc, h₂, hq]⟩ :
            LiftDerivation i y₀.left H.hom) +ᵥ
          (liftEquiv y₀).symm ⟨x₃ ≫ q, by rw [← Category.assoc, h₃, hq]⟩)).val := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, ThickeningLift.equivOverHom_apply_val_left,
    ThickeningLift.equivOverHom_apply_val_left]
  simpa only [ThickeningLift.postcomp_hom,
    ThickeningLift.equivOverHom_symm_apply_postcomp _ _ hq] using
    congrArg ThickeningLift.hom
      (ThickeningLift.postcomp_vsub_vadd ((liftEquiv x₀).symm ⟨x₁, h₁⟩)
        ((liftEquiv x₀).symm ⟨x₂, h₂⟩) ((liftEquiv x₀).symm ⟨x₃, h₃⟩) q.left (Over.w q)
        (congrArg Over.Hom.left hq))

private theorem liftEquiv_symm_mul (x y : P ⟶ G) (hx : j ≫ x = 1) (hy : j ≫ y = 1) :
    (liftEquiv (1 : P₀ ⟶ G)).symm ⟨x * y, by rw [MonObj.comp_mul, hx, hy, _root_.one_mul]⟩ =
      ((liftEquiv (1 : P₀ ⟶ G)).symm ⟨x, hx⟩ -ᵥ b₀ : D) +ᵥ
        (liftEquiv (1 : P₀ ⟶ G)).symm ⟨y, hy⟩ := by
  let G₂ := G ⊗ G
  let p₁ := fst G G
  let p₂ := snd G G
  let m := μ[G]
  let a₂ : P₀ ⟶ G₂ := lift 1 1
  let l₁ := (liftEquiv a₂).symm ⟨lift x 1, by simp [a₂, hx]⟩
  let l₂ := (liftEquiv a₂).symm ⟨lift 1 1, by simp [a₂]⟩
  let l₃ := (liftEquiv a₂).symm ⟨lift 1 y, by simp [a₂, hy]⟩
  let l₄ := (liftEquiv a₂).symm ⟨lift x y, by simp [a₂, hx, hy]⟩
  let c := (l₁ -ᵥ l₂ : LiftDerivation i a₂.left G₂.hom) +ᵥ l₃
  have h₁ : a₂ ≫ p₁ = 1 := lift_fst _ _
  have h₂ : a₂ ≫ p₂ = 1 := lift_snd _ _
  have hm : a₂ ≫ m = 1 := by
    simp only [a₂, m, ← Hom.mul_def, _root_.one_mul]
  have hc : c = l₄ := by
    apply (liftEquiv a₂).injective
    apply Subtype.val_injective
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [c, l₁, l₂, l₃, l₄]
      rw [overHom_vsub_vadd_comp i h G₂ _ _ _ p₁ h₁]
      simp only [p₁, lift_fst, vsub_vadd, Equiv.apply_symm_apply]
    · dsimp only [c, l₁, l₂, l₃, l₄]
      rw [overHom_vsub_vadd_comp i h G₂ _ _ _ p₂ h₂]
      simp only [p₂, lift_snd, vsub_self, zero_vadd, Equiv.apply_symm_apply]
  apply (liftEquiv (1 : P₀ ⟶ G)).injective
  apply Subtype.val_injective
  have e : (liftEquiv a₂ c).val ≫ m = _ :=
    overHom_vsub_vadd_comp i h G₂ (by simp [a₂, hx]) (by simp [a₂])
      (by simp [a₂, hy]) m hm (x₁ := lift x 1) (x₂ := lift 1 1) (x₃ := lift 1 y)
  rw [hc] at e
  rw [Equiv.apply_symm_apply]
  simpa only [l₄, m, Equiv.apply_symm_apply, ← Hom.mul_def, _root_.mul_one, _root_.one_mul,
    unitThickeningLift] using e

/-- The kernel of reduction along a first-order thickening is the group of derivations at the
identity. A point is sent to the difference between the corresponding lift and the unit lift. -/
noncomputable def infinitesimalPointsMulEquiv : (ρ).ker ≃* Multiplicative D where
  toFun x := Multiplicative.ofAdd
    ((liftEquiv (1 : P₀ ⟶ G)).symm ⟨x.val, ker_restrict_eq_one i h G x⟩ -ᵥ b₀)
  invFun d := ⟨(liftEquiv (1 : P₀ ⟶ G) (Multiplicative.toAdd d +ᵥ b₀)).val,
    MonoidHom.mem_ker.mpr (by
      rw [yonedaGrpObj_map_apply]
      exact ThickeningLift.equivOverHom_apply_restrict _)⟩
  left_inv x := by
    apply Subtype.ext
    simp only [toAdd_ofAdd, vsub_vadd, Equiv.apply_symm_apply]
  right_inv d := by
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply, vadd_vsub, ofAdd_toAdd]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    let x' : P ⟶ G := x.val
    let y' : P ⟶ G := y.val
    have hx : j ≫ x' = 1 := ker_restrict_eq_one i h G x
    have hy : j ≫ y' = 1 := ker_restrict_eq_one i h G y
    have hxy : (⟨(x * y).val, ker_restrict_eq_one i h G (x * y)⟩ :
        {f : P ⟶ G // j ≫ f = 1}) = ⟨x' * y', by
          rw [MonObj.comp_mul, hx, hy, _root_.one_mul]⟩ :=
      Subtype.ext (Subgroup.coe_mul (ρ).ker x y)
    rw [hxy, liftEquiv_symm_mul i h G x' y' hx hy, vadd_vsub_assoc]

/-- The forward equivalence takes the difference from the unit lift. -/
@[simp]
theorem infinitesimalPointsMulEquiv_apply_toAdd (x : (ρ).ker) :
    (infinitesimalPointsMulEquiv i h G x).toAdd =
      ((liftEquiv (1 : P₀ ⟶ G)).symm ⟨x.val, ker_restrict_eq_one i h G x⟩ -ᵥ b₀ : D) :=
  toAdd_ofAdd _

/-- The inverse equivalence translates the unit lift by the given derivation. -/
@[simp]
theorem infinitesimalPointsMulEquiv_symm_apply_val_left (d : Multiplicative D) :
    ((infinitesimalPointsMulEquiv i h G).symm d).val.left =
      (Multiplicative.toAdd d +ᵥ b₀).hom := by
  exact ThickeningLift.equivOverHom_apply_val_left _

/-- Integer powers are bijective on first-order points reducing to the identity if the
integer is a unit in the ring of sections of the thickened test scheme. -/
theorem bijective_zpow_yonedaGrpObj_map_ker {n : ℤ} (hn : IsUnit (n : Γ(T', ⊤))) :
    Function.Bijective (fun x : (ρ).ker ↦ x ^ n) := by
  let e := infinitesimalPointsMulEquiv i h G
  let e' : Multiplicative D ≃ D := Multiplicative.toAdd
  have hb : Function.Bijective (fun d : D ↦ (n : Γ(T', ⊤)) • d) := hn.smul_bijective
  convert (e.symm.bijective.comp e'.symm.bijective).comp
    (hb.comp (e'.bijective.comp e.bijective)) using 1
  funext x
  apply e.injective
  simp only [Function.comp_apply, map_zpow, MulEquiv.apply_symm_apply, e',
    Int.cast_smul_eq_zsmul]
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, Equiv.apply_symm_apply]

/-- A vanishing integer scalar kills the kernel of reduction along a first-order thickening. -/
theorem zpow_yonedaGrpObj_map_ker_eq_one {n : ℤ} (hn : (n : Γ(T', ⊤)) = 0)
    (x : (ρ).ker) : x ^ n = 1 := by
  let e := infinitesimalPointsMulEquiv i h G
  apply e.injective
  simp only [map_zpow, map_one]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_zpow, toAdd_one, ← Int.cast_smul_eq_zsmul Γ(T', ⊤), hn, zero_smul]

end TauCeti.GroupScheme
