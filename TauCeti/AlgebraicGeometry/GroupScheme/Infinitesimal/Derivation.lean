/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Derivation.Module

/-!
# Derivations and first-order points of a group scheme

The reduction kernel of a first-order thickening is the additive group of derivations at
the identity with values in the thickening ideal. Integer powers act by integer scalar
multiplication.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §7, for the integer action on the
  tangent space at the identity.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

universe u

variable {T T' S : Scheme.{u}}

variable (i : T ⟶ T') (h : T' ⟶ S) (G : Over S)

local notation "P" => Over.mk h
local notation "P₀" => Over.mk (i ≫ h)
local notation "j" => (Over.homMk i : P₀ ⟶ P)
local notation "liftEquiv" => ThickeningLift.equivOverHom i h
local notation "a" => Over.Hom.left (1 : P₀ ⟶ G)
local notation "D" => LiftDerivation i a G.hom

/-- The unit point over the thickened test scheme lifts the unit on the closed subscheme. -/
noncomputable def unitThickeningLift [MonObj G] : ThickeningLift i a G.hom h :=
  (liftEquiv (1 : P₀ ⟶ G)).symm ⟨1, MonObj.comp_one _⟩

local notation "b₀" => unitThickeningLift i h G

/-- The morphism underlying the unit lift is the underlying morphism of the unit point. -/
@[simp]
theorem unitThickeningLift_hom [MonObj G] : (b₀).hom = (1 : P ⟶ G).left :=
  ThickeningLift.equivOverHom_symm_apply_hom _

local instance [MonObj G] : Nonempty (ThickeningLift i a G.hom h) := ⟨b₀⟩

section MonoidLifts

variable [MonObj G] [IsFirstOrderThickening i]

/-- Over a first-order thickening, multiplying two lifts of the unit translates the second
lift by the derivation measuring the difference between the first lift and the unit lift. -/
theorem equivOverHom_symm_mul (x y : P ⟶ G) (hx : j ≫ x = 1) (hy : j ≫ y = 1) :
    (liftEquiv (1 : P₀ ⟶ G)).symm ⟨x * y, by rw [MonObj.comp_mul, hx, hy, _root_.one_mul]⟩ =
      ((liftEquiv (1 : P₀ ⟶ G)).symm ⟨x, hx⟩ -ᵥ b₀ : D) +ᵥ
        (liftEquiv (1 : P₀ ⟶ G)).symm ⟨y, hy⟩ := by
  -- In the product, combine `(x, 1) - (1, 1) + (1, y)` as an affine expression.
  -- The multiplication morphism then sends this identity to the asserted formula for `x * y`.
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
  -- Projection reduces the expression to `x - 1 + 1` and `1 - 1 + y` in the lift torsor.
  have hc : c = l₄ := by
    apply (liftEquiv a₂).injective
    apply Subtype.val_injective
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [c, l₁, l₂, l₃, l₄]
      rw [ThickeningLift.equivOverHom_vsub_vadd_comp i h _ _ _ p₁ h₁]
      simp only [p₁, lift_fst, vsub_vadd, Equiv.apply_symm_apply]
    · dsimp only [c, l₁, l₂, l₃, l₄]
      rw [ThickeningLift.equivOverHom_vsub_vadd_comp i h _ _ _ p₂ h₂]
      simp only [p₂, lift_snd, vsub_self, zero_vadd, Equiv.apply_symm_apply]
  apply (liftEquiv (1 : P₀ ⟶ G)).injective
  apply Subtype.val_injective
  have e : (liftEquiv a₂ c).val ≫ m = _ :=
    ThickeningLift.equivOverHom_vsub_vadd_comp i h (by simp [a₂, hx]) (by simp [a₂])
      (by simp [a₂, hy]) m hm (x₁ := lift x 1) (x₂ := lift 1 1) (x₃ := lift 1 y)
  rw [hc] at e
  rw [Equiv.apply_symm_apply]
  simpa only [l₄, m, Equiv.apply_symm_apply, ← Hom.mul_def, _root_.mul_one, _root_.one_mul,
    unitThickeningLift] using e

end MonoidLifts

section FirstOrder

variable [GrpObj G] [IsFirstOrderThickening i]

/-- The kernel of reduction along a first-order thickening is the group of derivations at the
identity. A point is sent to the difference between the corresponding lift and the unit lift. -/
noncomputable def infinitesimalPointsMulEquiv : infinitesimalPoints G i h ≃* Multiplicative D where
  toEquiv := (Equiv.subtypeEquivRight (fun _ ↦ mem_infinitesimalPoints_iff)).trans
    ((liftEquiv (1 : P₀ ⟶ G)).symm.trans
      ((Equiv.vaddConst b₀).symm.trans Multiplicative.ofAdd))
  map_mul' x y := by
    let x' : P ⟶ G := x.val
    let y' : P ⟶ G := y.val
    have hx : j ≫ x' = 1 := mem_infinitesimalPoints_iff.mp x.property
    have hy : j ≫ y' = 1 := mem_infinitesimalPoints_iff.mp y.property
    let xy : {f : P ⟶ G // j ≫ f = 1} :=
      ⟨(x * y).val, mem_infinitesimalPoints_iff.mp (x * y).property⟩
    have hxy : xy = ⟨x' * y', by
          rw [MonObj.comp_mul, hx, hy, _root_.one_mul]⟩ :=
      Subtype.ext (Subgroup.coe_mul (infinitesimalPoints G i h) x y)
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul]
    -- Unpack the composed equivalence to expose the arguments of the lift product formula.
    change ((liftEquiv (1 : P₀ ⟶ G)).symm xy -ᵥ b₀ : D) =
      ((liftEquiv (1 : P₀ ⟶ G)).symm ⟨x', hx⟩ -ᵥ b₀ : D) +
        ((liftEquiv (1 : P₀ ⟶ G)).symm ⟨y', hy⟩ -ᵥ b₀ : D)
    rw [hxy, equivOverHom_symm_mul i h G x' y' hx hy, vadd_vsub_assoc]

/-- The forward equivalence takes the difference from the unit lift. -/
@[simp]
theorem infinitesimalPointsMulEquiv_apply_toAdd (x : infinitesimalPoints G i h) :
    (infinitesimalPointsMulEquiv i h G x).toAdd =
      ((liftEquiv (1 : P₀ ⟶ G)).symm
        ⟨x.val, mem_infinitesimalPoints_iff.mp x.property⟩ -ᵥ b₀ : D) := by
  simp only [infinitesimalPointsMulEquiv, MulEquiv.coe_mk, Equiv.trans_apply, toAdd_ofAdd]
  -- `subtypeEquivRight` keeps the underlying point, and the inverse of `vaddConst` takes
  -- the difference from the unit lift.
  rfl

/-- The inverse equivalence translates the unit lift by the given derivation. -/
@[simp]
theorem infinitesimalPointsMulEquiv_symm_apply_val_left (d : Multiplicative D) :
    ((infinitesimalPointsMulEquiv i h G).symm d).val.left =
      (Multiplicative.toAdd d +ᵥ b₀).hom := by
  -- The inverse undoes `ofAdd` and translates the unit lift. Changing the subtype proof
  -- from the restriction equation to kernel membership leaves its underlying point unchanged.
  exact ThickeningLift.equivOverHom_apply_val_left _

/-- Integer powers are bijective on first-order points reducing to the identity if the
integer is a unit in the ring of sections of the thickened test scheme. -/
theorem bijective_zpow_infinitesimalPoints_of_isUnit {n : ℤ} (hn : IsUnit (n : Γ(T', ⊤))) :
    Function.Bijective (fun x : infinitesimalPoints G i h ↦ x ^ n) := by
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

/-- An integer vanishing on the smaller test scheme kills the kernel of reduction along a
first-order thickening. -/
theorem zpow_infinitesimalPoints_eq_one_of_app_intCast_eq_zero {n : ℤ}
    (hn : i.app ⊤ (n : Γ(T', ⊤)) = 0)
    (x : infinitesimalPoints G i h) : x ^ n = 1 := by
  let e := infinitesimalPointsMulEquiv i h G
  apply e.injective
  simp only [map_zpow, map_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, toAdd_one]
  let E : D ≃+ LocalLiftDerivation i a G.hom ⊤ := LiftDerivation.equivLocalTop
  apply E.injective
  rw [map_zero, map_zsmul, ← Int.cast_smul_eq_zsmul Γ(T', ⊤)]
  exact LocalLiftDerivation.smul_eq_zero_of_app_eq_zero hn (E (e x).toAdd)

end FirstOrder

end TauCeti.GroupScheme
