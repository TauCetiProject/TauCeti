/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Basic
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Character
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Ext
public import TauCeti.Algebra.Homology.Ext.SquareZeroLift
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Linear
import TauCeti.Algebra.Category.ModuleCat.FullSubcategory
import TauCeti.Algebra.Homology.Ext.Realization
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Extensions of modules with a central character

Let `A` be a topological algebra over a commutative ring `R`, with center `Z`, and let `M` and `N`
be discrete `A`-modules on which `Z` acts through the same character `χ : Z → R`. In an extension
`0 ⟶ N ⟶ E ⟶ M ⟶ 0` of discrete `A`-modules the center need not act through `χ`. For `z` in `Z` the
endomorphism `z - χ z` of `E` vanishes on `N` and on `M`, so it is given by an `A`-linear map
`∂_z : M ⟶ N`, and `z` acts on `E` by the matrix `[[χ z, ∂_z], [0, χ z]]`. This is the first-order
variation of the central character. It depends only on the class of `E`, and gives additive maps

`∂_z : Ext¹(M, N) ⟶ Hom(M, N)`.

The classes on which all of them vanish are exactly the classes of extensions in the category of
discrete modules with central character `χ`. Thus two extension classes with the same variation of
the central character differ by the class of an extension with central character `χ`.

For the self-extension `E_δ(M)` given by a continuous derivation `δ` of `A`, the map `∂_z` is
multiplication by `χ (δ z)`.

## Main definitions

* `TauCeti.centralVariation`: the maps `∂_z`.

## Main results

* `TauCeti.centralVariation_extClass_eq_iff`: the description of `∂_z` on elements of an extension.
* `TauCeti.centralVariation_naturality`: naturality in `M` and `N`.
* `TauCeti.mem_range_mapExtAddHom_iff_centralVariation_eq_zero`: the extension classes of the strict
  character fiber.
* `TauCeti.DerivationExtension.centralVariation_extClass_hom_hom_apply`: the variation along a
  derivation.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006, §7.4: the self-extensions of modules at the critical level which are given by
  outer derivations of the completed enveloping algebra.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open ModuleCat (fullSubcategory_zero_hom_hom_apply)

universe w w' v u

namespace TauCeti

section Variation

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [TopologicalSpace A]
  (χ : Subalgebra.center R A →ₐ[R] R)

attribute [local instance] instLinearCenterDiscreteModules

/-- Multiplication by `z - χ z`, as a natural endomorphism of discrete modules. -/
private noncomputable def subCharacter (z : Subalgebra.center R A) :
    𝟭 (discreteModules.{v} A).FullSubcategory ⟶ 𝟭 _ :=
  (z - algebraMap R _ (χ z)) • 𝟙 (𝟭 (discreteModules.{v} A).FullSubcategory)

private theorem subCharacter_app_hom_hom_apply (z : Subalgebra.center R A)
    (M : (discreteModules.{v} A).FullSubcategory) (m : M.obj) :
    ((subCharacter χ z).app M).hom.hom m = (z : A) • m - algebraMap R A (χ z) • m := by
  have h : (subCharacter χ z).app M = (z - algebraMap R _ (χ z)) • 𝟙 M := NatTrans.app_smul ..
  rw [h, center_smul_id_eq_homMk_smulLeft]
  exact (Module.End.smulLeft_apply _ (z - algebraMap R _ (χ z)).property m).trans (sub_smul ..)

variable {χ}

private theorem subCharacter_app_eq_zero_iff {M : (discreteModules.{v} A).FullSubcategory} :
    (∀ z, (subCharacter χ z).app M = 0) ↔ centralCharacterModules χ M.obj := by
  rw [centralCharacterModules_iff]
  refine forall_congr' fun z ↦ ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · rw [← sub_eq_zero, ← subCharacter_app_hom_hom_apply, h]
    exact fullSubcategory_zero_hom_hom_apply M M m
  · refine InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_))
    exact ((subCharacter_app_hom_hom_apply χ z M m).trans (sub_eq_zero.2 (h m))).trans
      (fullSubcategory_zero_hom_hom_apply M M m).symm

variable [HasExt.{w} (discreteModules.{v} A).FullSubcategory]
  {M N M' N' : (discreteModules.{v} A).FullSubcategory}

/-- **The first-order variation of the central character of an extension.** Let the center of `A`
act through `χ` on the discrete modules `M` and `N`. For an extension `E` of `M` by `N` and a
central element `z`, the endomorphism `z - χ z` of `E` factors through a map `M ⟶ N`, which depends
additively on the class of `E`. -/
noncomputable def centralVariation (hM : centralCharacterModules χ M.obj)
    (hN : centralCharacterModules χ N.obj) (z : Subalgebra.center R A) :
    Ext.{w} M N 1 →+ (M ⟶ N) :=
  NatTrans.extMul (subCharacter χ z) (subCharacter_app_eq_zero_iff.2 hN z)
    (subCharacter_app_eq_zero_iff.2 hM z)

/-- The variation of the central character of an extension `E`, on elements: a central element `z`
acts on `E` by `χ z` plus the variation. -/
theorem centralVariation_extClass_eq_iff
    {S : ShortComplex (discreteModules.{v} A).FullSubcategory} (hS : S.ShortExact)
    (h₃ : centralCharacterModules χ S.X₃.obj) (h₁ : centralCharacterModules χ S.X₁.obj)
    (z : Subalgebra.center R A) {φ : S.X₃ ⟶ S.X₁} :
    centralVariation h₃ h₁ z hS.extClass = φ ↔
      ∀ x : S.X₂.obj, (z : A) • x =
        algebraMap R A (χ z) • x + S.f.hom.hom (φ.hom.hom (S.g.hom.hom x)) := by
  refine (NatTrans.extMul_extClass_eq_iff (subCharacter χ z) _ _ hS).trans
    ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx := congrArg (fun q ↦ q.hom.hom x) h
    rw [← sub_eq_iff_eq_add', ← subCharacter_app_hom_hom_apply]
    exact hx.symm
  · refine InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    exact ((subCharacter_app_hom_hom_apply χ z S.X₂ x).trans (sub_eq_iff_eq_add'.2 (h x))).symm

/-- The variation of the central character respects morphisms of extensions. -/
theorem centralVariation_naturality (hM : centralCharacterModules χ M.obj)
    (hN : centralCharacterModules χ N.obj) (hM' : centralCharacterModules χ M'.obj)
    (hN' : centralCharacterModules χ N'.obj) (z : Subalgebra.center R A) {x : Ext.{w} M N 1}
    {x' : Ext.{w} M' N' 1} {a : N ⟶ N'} {c : M ⟶ M'}
    (h : x.comp (Ext.mk₀ a) (add_zero 1) = (Ext.mk₀ c).comp x' (zero_add 1)) :
    c ≫ centralVariation hM' hN' z x' = centralVariation hM hN z x ≫ a :=
  NatTrans.extMul_naturality (subCharacter χ z) _ _ _ _ h

/-- An extension of two modules with central character `χ` has central character `χ` exactly when
the variation of its central character vanishes. -/
theorem forall_centralVariation_extClass_eq_zero_iff
    {S : ShortComplex (discreteModules.{v} A).FullSubcategory} (hS : S.ShortExact)
    (h₃ : centralCharacterModules χ S.X₃.obj) (h₁ : centralCharacterModules χ S.X₁.obj) :
    (∀ z, centralVariation h₃ h₁ z hS.extClass = 0) ↔ centralCharacterModules χ S.X₂.obj := by
  rw [← subCharacter_app_eq_zero_iff]
  exact forall_congr' fun z ↦ NatTrans.extMul_extClass_eq_zero_iff (subCharacter χ z) _ _ hS

/-- **Extensions in the strict character fiber.** Let `M` and `N` be discrete modules with central
character `χ`. A class in `Ext¹(M, N)`, for all discrete modules, comes from the category of
discrete modules with central character `χ` exactly when the variation of its central character
vanishes. -/
theorem mem_range_mapExtAddHom_iff_centralVariation_eq_zero
    [HasExt.{w'} (discreteCentralCharacterModules.{v} χ).FullSubcategory]
    {M N : (discreteCentralCharacterModules.{v} χ).FullSubcategory}
    {x : Ext.{w}
      ((ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ)).obj M)
      ((ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ)).obj N) 1} :
    x ∈ ((ObjectProperty.ιOfLE
        (discreteCentralCharacterModules_le_discreteModules χ)).mapExtAddHom M N 1).range ↔
      ∀ z, centralVariation
        (discreteCentralCharacterModules_le_centralCharacterModules χ _ M.property)
        (discreteCentralCharacterModules_le_centralCharacterModules χ _ N.property) z x = 0 := by
  let F := ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules.{v} χ)
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨E, f, g, hfg, hS, rfl⟩ := y.exists_extClass_eq
    rw [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_extClass]
    exact (forall_centralVariation_extClass_eq_zero_iff (hS.map_of_exact F) _ _).2
      (discreteCentralCharacterModules_le_centralCharacterModules χ _ E.property)
  · intro h
    obtain ⟨E, f, g, hfg, hS, rfl⟩ := x.exists_extClass_eq
    have hE := (forall_centralVariation_extClass_eq_zero_iff hS _ _).1 h
    let E' : (discreteCentralCharacterModules.{v} χ).FullSubcategory :=
      ⟨E.obj, (discreteCentralCharacterModules_iff χ _).2 ⟨E.property, hE⟩⟩
    let S : ShortComplex (discreteCentralCharacterModules.{v} χ).FullSubcategory :=
      .mk (X₁ := N) (X₂ := E') (X₃ := M) (ObjectProperty.homMk f.hom) (ObjectProperty.homMk g.hom)
        (InducedCategory.hom_ext (congrArg (·.hom) hfg))
    have hS' : S.ShortExact := ShortExact.reflects_shortExact_of_faithful F hS
    -- `F` keeps the underlying modules and maps, so `S.map F` is the given complex by definition.
    have hF : (hS'.map_of_exact F).extClass = hS.extClass := rfl
    exact ⟨hS'.extClass, by rw [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_extClass, hF]⟩

/-- Two extension classes of discrete modules with central character `χ` differ by the class of an
extension with central character `χ` exactly when they have the same variation of the central
character. -/
theorem sub_mem_range_mapExtAddHom_iff_centralVariation_eq
    [HasExt.{w'} (discreteCentralCharacterModules.{v} χ).FullSubcategory]
    {M N : (discreteCentralCharacterModules.{v} χ).FullSubcategory}
    {x y : Ext.{w}
      ((ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ)).obj M)
      ((ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ)).obj N) 1} :
    x - y ∈ ((ObjectProperty.ιOfLE
        (discreteCentralCharacterModules_le_discreteModules χ)).mapExtAddHom M N 1).range ↔
      ∀ z, centralVariation
          (discreteCentralCharacterModules_le_centralCharacterModules χ _ M.property)
          (discreteCentralCharacterModules_le_centralCharacterModules χ _ N.property) z x =
        centralVariation
          (discreteCentralCharacterModules_le_centralCharacterModules χ _ M.property)
          (discreteCentralCharacterModules_le_centralCharacterModules χ _ N.property) z y := by
  simp only [mem_range_mapExtAddHom_iff_centralVariation_eq_zero, map_sub, sub_eq_zero]

end Variation

namespace DerivationExtension

open derivationLieAlgebra (coe_restrictCenter_apply)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [TopologicalSpace A]
  [SeparatelyContinuousAdd A] {χ : Subalgebra.center R A →ₐ[R] R} {δ : derivationLieAlgebra R A}
  {M : (discreteModules.{max u w} A).FullSubcategory}

/-- **The variation of the central character along a derivation.** Let `M` be a discrete module with
central character `χ`. The variation of the central character of the self-extension of `M` given by
a continuous derivation `δ`, at the central element `z`, is multiplication by `χ (δ z)`. -/
theorem centralVariation_extClass_hom_hom_apply (hδ : Continuous (δ : Module.End R A))
    (hM : centralCharacterModules χ M.obj) (z : Subalgebra.center R A) (m : M.obj) :
    (centralVariation hM hM z (extClass.{u, w} hδ M)).hom.hom m =
      algebraMap R A (χ (derivationLieAlgebra.restrictCenter R A δ z)) • m := by
  rw [extClass_def, ← (centralCharacterModules_iff χ _).1 hM, coe_restrictCenter_apply]
  -- compare the first components of the two descriptions of `z • (0, m)`
  have h := (centralVariation_extClass_eq_iff (shortExact_discreteShortComplex hδ M) hM hM z).1 rfl
    ⟨0, m⟩
  rw [discreteShortComplex_g_hom_hom_apply] at h
  have h' : (z : A) • (⟨0, m⟩ : DerivationExtension δ M.obj) = algebraMap R A (χ z) • ⟨0, m⟩ +
      inlHom δ M.obj ((centralVariation hM hM z
        (shortExact_discreteShortComplex hδ M).extClass).hom.hom m) :=
    h.trans (congrArg _ (discreteShortComplex_f_hom_hom_apply hδ M _))
  simpa using (congrArg fst h').symm

end DerivationExtension

end TauCeti
