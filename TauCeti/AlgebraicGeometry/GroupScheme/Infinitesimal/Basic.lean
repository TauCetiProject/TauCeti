/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Derivation.Module
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Infinitesimal points of a group scheme

The points of a group scheme that reduce to the identity across a first-order thickening
are the additive group of derivations at the identity with values in the thickening ideal.
In particular, taking an integer power corresponds to integer scalar multiplication.

## Main definitions

* `TauCeti.GroupScheme.infinitesimalPoints`: the subgroup of points whose restriction along
  a given morphism is the unit.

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

section Subgroup

variable (G : Over S) (i : T ⟶ T') (h : T' ⟶ S)

local notation "P" => Over.mk h
local notation "P₀" => Over.mk (i ≫ h)
local notation "j" => (Over.homMk i : P₀ ⟶ P)

/-- Restriction of a point to the smaller test scheme is precomposition with the lifted map. -/
theorem yonedaMonObj_map_homMk_apply [MonObj G] (y : P ⟶ G) :
    ((yonedaMonObj G).map (Quiver.Hom.op j)).hom y = j ≫ y :=
  -- The monoid-valued Yoneda map bundles precomposition as a monoid homomorphism.
  (rfl)

variable [GrpObj G]

/-- The subgroup of points of `G` over `h` whose restriction along `i` is the unit. -/
noncomputable def infinitesimalPoints : Subgroup (P ⟶ G) :=
  ((yonedaMonObj G).map (Quiver.Hom.op j)).hom.ker

/-- Infinitesimal points form the kernel of the monoid-valued Yoneda restriction. -/
theorem infinitesimalPoints_eq_ker :
    infinitesimalPoints G i h = ((yonedaMonObj G).map (Quiver.Hom.op j)).hom.ker :=
  (rfl)

variable {G i h}

/-- A point is infinitesimal for `i` exactly when its restriction along `i` is the unit. -/
theorem mem_infinitesimalPoints_iff {y : P ⟶ G} :
    y ∈ infinitesimalPoints G i h ↔ j ≫ y = 1 :=
  Iff.rfl

/-- An infinitesimal point is characterized by equality with the underlying unit morphism
after restriction along `i`. -/
theorem mem_infinitesimalPoints_iff_left {y : P ⟶ G} :
    y ∈ infinitesimalPoints G i h ↔
      i ≫ y.left = i ≫ (1 : P ⟶ G).left := by
  rw [mem_infinitesimalPoints_iff, ← MonObj.comp_one j]
  exact ⟨fun h ↦ congr(($h).left), fun h ↦ Over.OverMorphism.ext h⟩

/-- A homomorphism of group schemes maps infinitesimal points to infinitesimal points. -/
theorem infinitesimalPoints_le_comap {H : Over S} [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    infinitesimalPoints G i h ≤ (infinitesimalPoints H i h).comap (IsMonHom.monoidHom f _) := by
  intro y hy
  rw [Subgroup.mem_comap, IsMonHom.monoidHom_apply, mem_infinitesimalPoints_iff]
  rw [mem_infinitesimalPoints_iff] at hy
  rw [← Category.assoc, hy, MonObj.one_comp]

end Subgroup

variable (i : T ⟶ T') (h : T' ⟶ S) (G : Over S) [GrpObj G]

local notation "P" => Over.mk h
local notation "P₀" => Over.mk (i ≫ h)
local notation "j" => (Over.homMk i : P₀ ⟶ P)
local notation "liftEquiv" => ThickeningLift.equivOverHom i h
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

section FirstOrder

variable [IsFirstOrderThickening i]

private theorem liftEquiv_symm_mul (x y : P ⟶ G) (hx : j ≫ x = 1) (hy : j ≫ y = 1) :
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

/-- The kernel of reduction along a first-order thickening is the group of derivations at the
identity. A point is sent to the difference between the corresponding lift and the unit lift. -/
noncomputable def infinitesimalPointsMulEquiv : infinitesimalPoints G i h ≃* Multiplicative D where
  toFun x := Multiplicative.ofAdd
    ((liftEquiv (1 : P₀ ⟶ G)).symm ⟨x.val, mem_infinitesimalPoints_iff.mp x.property⟩ -ᵥ b₀)
  invFun d := ⟨(liftEquiv (1 : P₀ ⟶ G) (Multiplicative.toAdd d +ᵥ b₀)).val,
    mem_infinitesimalPoints_iff.mpr
      (ThickeningLift.equivOverHom_apply_restrict (Multiplicative.toAdd d +ᵥ b₀))⟩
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
    have hx : j ≫ x' = 1 := mem_infinitesimalPoints_iff.mp x.property
    have hy : j ≫ y' = 1 := mem_infinitesimalPoints_iff.mp y.property
    have hxy : (⟨(x * y).val, mem_infinitesimalPoints_iff.mp (x * y).property⟩ :
        {f : P ⟶ G // j ≫ f = 1}) = ⟨x' * y', by
          rw [MonObj.comp_mul, hx, hy, _root_.one_mul]⟩ :=
      Subtype.ext (Subgroup.coe_mul (infinitesimalPoints G i h) x y)
    rw [hxy, liftEquiv_symm_mul i h G x' y' hx hy, vadd_vsub_assoc]

/-- The forward equivalence takes the difference from the unit lift. -/
@[simp]
theorem infinitesimalPointsMulEquiv_apply_toAdd (x : infinitesimalPoints G i h) :
    (infinitesimalPointsMulEquiv i h G x).toAdd =
      ((liftEquiv (1 : P₀ ⟶ G)).symm
        ⟨x.val, mem_infinitesimalPoints_iff.mp x.property⟩ -ᵥ b₀ : D) :=
  toAdd_ofAdd _

/-- The inverse equivalence translates the unit lift by the given derivation. -/
@[simp]
theorem infinitesimalPointsMulEquiv_symm_apply_val_left (d : Multiplicative D) :
    ((infinitesimalPointsMulEquiv i h G).symm d).val.left =
      (Multiplicative.toAdd d +ᵥ b₀).hom := by
  exact ThickeningLift.equivOverHom_apply_val_left _

/-- Integer powers are bijective on first-order points reducing to the identity if the
integer is a unit in the ring of sections of the thickened test scheme. -/
theorem bijective_zpow_infinitesimalPoints {n : ℤ} (hn : IsUnit (n : Γ(T', ⊤))) :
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

/-- A vanishing integer scalar kills the kernel of reduction along a first-order thickening. -/
theorem zpow_infinitesimalPoints_eq_one {n : ℤ} (hn : (n : Γ(T', ⊤)) = 0)
    (x : infinitesimalPoints G i h) : x ^ n = 1 := by
  let e := infinitesimalPointsMulEquiv i h G
  apply e.injective
  simp only [map_zpow, map_one]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_zpow, toAdd_one, ← Int.cast_smul_eq_zsmul Γ(T', ⊤), hn, zero_smul]

end FirstOrder

/-- If an integer is a unit on an affine test scheme, multiplication by it is bijective on the
kernel of reduction modulo a square-zero ideal. -/
theorem bijective_zpow_infinitesimalPoints_quotient_of_sq_eq_bot {B : CommRingCat.{u}}
    (t : Spec B ⟶ S) (I : Ideal B) (hI : I ^ 2 = ⊥) (n : ℤ) (hn : IsUnit (n : B)) :
    Function.Bijective
      (fun x : infinitesimalPoints G (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) t ↦
        x ^ n) := by
  have := IsFirstOrderThickening.SpecMap_quotient_mk (B := B) hI
  exact bijective_zpow_infinitesimalPoints _ t G
    (by simpa only [map_intCast] using hn.map (Scheme.ΓSpecIso B).inv.hom)

end TauCeti.GroupScheme
