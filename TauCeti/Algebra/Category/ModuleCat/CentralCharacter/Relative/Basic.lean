/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Basic
public import TauCeti.Algebra.Category.ModuleCat.Colimits

/-!
# Strict central characters with values in a coefficient algebra

Let `Λ` be an algebra over a commutative ring `k`, with center `Z`, and let `R` be a commutative
`k`-algebra. A module over `R ⊗[k] Λ` is a `Λ`-module with a commuting `R`-linear structure, that
is, a family of `Λ`-modules over `Spec R`. A family of central characters over the same base is a
homomorphism of `k`-algebras `χ : Z → R`. This file defines the modules over `R ⊗[k] Λ` on which
`Z` acts through `χ`: `(1 ⊗ z) • m = χ z • m` for all `z` in `Z`
(`TauCeti.relativeCentralCharacterModules`).

When `Λ` carries a topology, the relevant modules over `R ⊗[k] Λ` are those which are discrete as
`Λ`-modules (`TauCeti.relativeDiscreteModules`). No topology on `R` or on `R ⊗[k] Λ` is needed, and
no flatness over `R` is assumed. The two conditions together define the strict character fiber
`TauCeti.relativeDiscreteCentralCharacterModules χ`. It is closed under subobjects, quotients,
finite limits and all colimits, so its full subcategory is abelian with exact inclusion.

## Main results

* `TauCeti.relativeCentralCharacterModules_iff_tensorProduct`: the character equation says that
  `R ⊗[k] Z` acts through the `R`-linear extension `R ⊗[k] Z → R` of `χ`.
* `TauCeti.centralCharacterModules_iff_relativeCentralCharacterModules`: if `R` is free over `k`,
  for instance if `k` is a field, the center of the `R`-algebra `R ⊗[k] Λ` is `R ⊗[k] Z`, and
  the relative condition for `χ` is the condition `TauCeti.centralCharacterModules` for the
  `R`-algebra `R ⊗[k] Λ` and the character of its center which extends `χ`.
* `TauCeti.relativeDiscreteCentralCharacterModules_ofId_comp_iff`: for a constant family, given by
  a character `Z → k`, a module over `R ⊗[k] Λ` lies in the fiber exactly when the underlying
  `Λ`-module lies in the strict character fiber `TauCeti.discreteCentralCharacterModules`.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base.
* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §1.3: categories of
  smooth modules with a prescribed central character.
-/

public section

universe w v

open CategoryTheory Limits
open scoped TensorProduct ModuleCat.Algebra

namespace TauCeti

variable {k : Type*} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]
  {R : Type*} [CommRing R] [Algebra k R]

section Character

/-- The modules over `R ⊗[k] Λ` on which every central element `z` of `Λ` acts by the scalar
`χ z` of `R`, for a character `χ` of the center of `Λ` with values in `R`. -/
def relativeCentralCharacterModules (χ : Subalgebra.center k Λ →ₐ[k] R) :
    ObjectProperty (ModuleCat.{w} (R ⊗[k] Λ)) :=
  fun M => ∀ (z : Subalgebra.center k Λ) (m : M), ((1 : R) ⊗ₜ[k] (z : Λ)) • m = χ z • m

variable (χ : Subalgebra.center k Λ →ₐ[k] R)

/-- The defining equation of a strict central character with values in `R`. -/
theorem relativeCentralCharacterModules_iff (M : ModuleCat.{w} (R ⊗[k] Λ)) :
    relativeCentralCharacterModules χ M ↔ ∀ (z : Subalgebra.center k Λ) (m : M),
      ((1 : R) ⊗ₜ[k] (z : Λ)) • m = χ z • m :=
  Iff.rfl

/-- `Z` acts through `χ` exactly when `R ⊗[k] Z` acts through the `R`-linear extension
`r ⊗ z ↦ r * χ z` of `χ`. -/
theorem relativeCentralCharacterModules_iff_tensorProduct (M : ModuleCat.{w} (R ⊗[k] Λ)) :
    relativeCentralCharacterModules χ M ↔ ∀ (t : R ⊗[k] Subalgebra.center k Λ) (m : M),
      Algebra.TensorProduct.map (AlgHom.id R R) (Subalgebra.center k Λ).val t • m =
        Algebra.TensorProduct.productLeftAlgHom (AlgHom.id R R) χ t • m := by
  refine ⟨fun h t m => ?_, fun h z m => by simpa using h (1 ⊗ₜ z) m⟩
  induction t using TensorProduct.inductionOn with
  | tmul r z =>
    have hr : r ⊗ₜ[k] (z : Λ) = r • ((1 : R) ⊗ₜ[k] (z : Λ)) := by simp [TensorProduct.smul_tmul']
    simp [hr, h z m, mul_smul]
  | add t t' ht ht' => rw [map_add, map_add, add_smul, add_smul, ht, ht']

/-- The relative character condition is the inverse image, under restriction of scalars along
`R ⊗[k] Z → R ⊗[k] Λ`, of the character condition over the commutative `R`-algebra `R ⊗[k] Z`. -/
theorem relativeCentralCharacterModules_eq_inverseImage :
    relativeCentralCharacterModules.{w} χ =
      (centralCharacterModules ((Algebra.TensorProduct.productLeftAlgHom (AlgHom.id R R) χ).comp
        (Subalgebra.center R (R ⊗[k] Subalgebra.center k Λ)).val)).inverseImage
          (ModuleCat.restrictScalars
            (Algebra.TensorProduct.map (AlgHom.id R R) (Subalgebra.center k Λ).val).toRingHom) := by
  ext M
  rw [relativeCentralCharacterModules_iff_tensorProduct, ObjectProperty.prop_inverseImage_iff,
    centralCharacterModules_iff]
  have hc (t : R ⊗[k] Subalgebra.center k Λ) : t ∈ Subalgebra.center R _ :=
    Subalgebra.mem_center_iff.2 fun _ => mul_comm _ _
  exact ⟨fun h z m => h z m, fun h t m => h ⟨t, hc t⟩ m⟩

/-- Suppose that `R` is free over `k`, for instance that `k` is a field, and let `ψ` be a character
of the center of the `R`-algebra `R ⊗[k] Λ`. If `ψ` extends `χ`, the strict character condition for
`ψ` over the `R`-algebra `R ⊗[k] Λ` is the relative condition for `χ`. -/
theorem centralCharacterModules_iff_relativeCentralCharacterModules [Module.Free k R]
    (ψ : Subalgebra.center R (R ⊗[k] Λ) →ₐ[R] R)
    (hψ : ∀ (c : Subalgebra.center R (R ⊗[k] Λ)) (z : Subalgebra.center k Λ),
      (c : R ⊗[k] Λ) = (1 : R) ⊗ₜ[k] (z : Λ) → ψ c = χ z) (M : ModuleCat.{w} (R ⊗[k] Λ)) :
    centralCharacterModules ψ M ↔ relativeCentralCharacterModules χ M := by
  let ι := Algebra.TensorProduct.map (AlgHom.id R R) (Subalgebra.center k Λ).val
  have hι (t : R ⊗[k] Subalgebra.center k Λ) : ι t ∈ Subalgebra.center R (R ⊗[k] Λ) := by
    have h : ι t ∈ Subalgebra.center k (R ⊗[k] Λ) :=
      Subalgebra.center_tensorProduct_eq_range_of_free k R Λ ▸ ⟨t, rfl⟩
    exact Subalgebra.mem_center_iff.2 (Subalgebra.mem_center_iff.1 h)
  -- On the center `R ⊗[k] Z` of `R ⊗[k] Λ` the character `ψ` is the `R`-linear extension of `χ`.
  have hψι : ψ.comp (ι.codRestrict _ hι) =
      Algebra.TensorProduct.productLeftAlgHom (AlgHom.id R R) χ := by
    ext z
    simpa using hψ (ι.codRestrict _ hι (1 ⊗ₜ z)) z (by simp [ι])
  rw [relativeCentralCharacterModules_iff_tensorProduct, centralCharacterModules_iff, ← hψι]
  refine ⟨fun h t m => h ⟨ι t, hι t⟩ m, fun h c m => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, ι t = c := by
    have hc : (c : R ⊗[k] Λ) ∈ Subalgebra.center k (R ⊗[k] Λ) :=
      Subalgebra.mem_center_iff.2 (Subalgebra.mem_center_iff.1 c.property)
    rwa [Subalgebra.center_tensorProduct_eq_range_of_free] at hc
  obtain rfl : (⟨ι t, hι t⟩ : Subalgebra.center R (R ⊗[k] Λ)) = c := Subtype.ext ht
  exact h t m

/-- Relative strict characters pass to submodules. -/
instance : (relativeCentralCharacterModules.{w} χ).IsClosedUnderSubobjects := by
  rw [relativeCentralCharacterModules_eq_inverseImage]; infer_instance

/-- Relative strict characters pass to quotients. -/
instance : (relativeCentralCharacterModules.{w} χ).IsClosedUnderQuotients := by
  rw [relativeCentralCharacterModules_eq_inverseImage]; infer_instance

/-- The zero module has every relative strict character. -/
instance : (relativeCentralCharacterModules.{w} χ).ContainsZero := by
  rw [relativeCentralCharacterModules_eq_inverseImage]; infer_instance

/-- A relative strict character property is closed under finite limits. -/
instance : (relativeCentralCharacterModules.{w} χ).IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape J _ _ := by
    rw [relativeCentralCharacterModules_eq_inverseImage]; infer_instance

/-- Colimits of modules with the same relative strict character have that character. -/
instance (J : Type*) [Category* J] :
    (relativeCentralCharacterModules.{w} χ).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro M ⟨p⟩
    rw [relativeCentralCharacterModules_iff]
    intro z m
    -- The colimit is spanned by the images of its components.
    have hm := (ModuleCat.iSup_range_eq_top_of_isColimit p.isColimit).ge
      (Submodule.mem_top (x := m))
    induction hm using Submodule.iSup_induction' with
    | mem j x hx =>
      obtain ⟨n, rfl⟩ := hx
      have hn := (relativeCentralCharacterModules_iff χ _).1 (p.prop_diag_obj j) z n
      exact ((p.ι.app j).hom.map_smul _ n).symm.trans
        ((congrArg (p.ι.app j).hom hn).trans ((p.ι.app j).hom.map_smul_of_tower (χ z) n))
    | zero => rw [smul_zero, smul_zero]
    | add x y _ _ hx hy => rw [smul_add, smul_add, hx, hy]

/-- For a constant family, given by a character `χ₀` with values in `k`, the relative condition
says that the underlying `Λ`-module has strict central character `χ₀`. -/
theorem relativeCentralCharacterModules_ofId_comp_iff (χ₀ : Subalgebra.center k Λ →ₐ[k] k)
    (M : ModuleCat.{w} (R ⊗[k] Λ)) :
    relativeCentralCharacterModules ((Algebra.ofId k R).comp χ₀) M ↔
      centralCharacterModules χ₀ ((ModuleCat.restrictScalars
        (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom).obj M) := by
  have hs (r : k) (m : M) :
      algebraMap k R r • m = ((1 : R) ⊗ₜ[k] algebraMap k Λ r) • m := by
    rw [← algebraMap_smul (R ⊗[k] Λ) (algebraMap k R r) m, ← IsScalarTower.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply']
  rw [relativeCentralCharacterModules_iff, centralCharacterModules_iff]
  -- An element `l` of `Λ` acts on the restriction of `M` as `1 ⊗ l` acts on `M`, by
  -- `ModuleCat.restrictScalars.smul_def`.
  exact forall₂_congr fun z m => Eq.congr_right (hs (χ₀ z) m)

end Character

section Discrete

variable [TopologicalSpace Λ]

variable (k Λ R) in
/-- The modules over `R ⊗[k] Λ` which are discrete as `Λ`-modules: every orbit map
`l ↦ (1 ⊗ l) • m` is continuous on `Λ` for the discrete topology on the module. -/
def relativeDiscreteModules : ObjectProperty (ModuleCat.{w} (R ⊗[k] Λ)) :=
  (discreteModules Λ).inverseImage (ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom)

/-- A module over `R ⊗[k] Λ` is relatively discrete when its underlying `Λ`-module is discrete. -/
theorem relativeDiscreteModules_iff (M : ModuleCat.{w} (R ⊗[k] Λ)) :
    relativeDiscreteModules k Λ R M ↔ discreteModules Λ ((ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom).obj M) :=
  Iff.rfl

/-- A module over `R ⊗[k] Λ` is relatively discrete if and only if every set
`{l | (1 ⊗ l) • m = x}` is open in `Λ`. -/
theorem relativeDiscreteModules_iff_isOpen (M : ModuleCat.{w} (R ⊗[k] Λ)) :
    relativeDiscreteModules k Λ R M ↔ ∀ m x : M, IsOpen {l : Λ | ((1 : R) ⊗ₜ[k] l) • m = x} :=
  discreteModules_iff_isOpen

/-- Relative discreteness passes to submodules. -/
instance : (relativeDiscreteModules.{w} k Λ R).IsClosedUnderSubobjects :=
  inferInstanceAs ((discreteModules Λ).inverseImage _).IsClosedUnderSubobjects

/-- Relative discreteness passes to quotients. -/
instance : (relativeDiscreteModules.{w} k Λ R).IsClosedUnderQuotients :=
  inferInstanceAs ((discreteModules Λ).inverseImage _).IsClosedUnderQuotients

/-- The zero module is relatively discrete. -/
instance : (relativeDiscreteModules.{w} k Λ R).ContainsZero :=
  inferInstanceAs ((discreteModules Λ).inverseImage _).ContainsZero

/-- Relative discreteness is closed under finite limits. -/
instance : (relativeDiscreteModules.{w} k Λ R).IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape J _ _ :=
    inferInstanceAs (((discreteModules Λ).inverseImage _).IsClosedUnderLimitsOfShape J)

/-- Relative discreteness is closed under colimits. -/
instance (J : Type*) [Category* J] :
    (relativeDiscreteModules.{w} k Λ R).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro M ⟨p⟩
    -- The colimit is spanned over `Λ` by the images of its components.
    let i := (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom
    refine discreteModules_of_iSup_range_eq_top
      (fun j => ((ModuleCat.restrictScalars i).map (p.ι.app j)).hom)
      (eq_top_iff.2 fun (m : M) _ => ?_) p.prop_diag_obj
    have hm := (ModuleCat.iSup_range_eq_top_of_isColimit p.isColimit).ge
      (Submodule.mem_top (x := m))
    induction hm using Submodule.iSup_induction' with
    | mem j x hx => exact Submodule.mem_iSup_of_mem j hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)

variable (χ : Subalgebra.center k Λ →ₐ[k] R)

/-- The strict character fiber of a family of central characters `χ` with values in `R`: the
modules over `R ⊗[k] Λ` which are discrete over `Λ` and on which the center of `Λ` acts through
`χ`. -/
def relativeDiscreteCentralCharacterModules : ObjectProperty (ModuleCat.{w} (R ⊗[k] Λ)) :=
  relativeDiscreteModules k Λ R ⊓ relativeCentralCharacterModules χ

/-- Membership consists of discreteness over `Λ` and the relative character equation. -/
theorem relativeDiscreteCentralCharacterModules_iff (M : ModuleCat.{w} (R ⊗[k] Λ)) :
    relativeDiscreteCentralCharacterModules χ M ↔
      relativeDiscreteModules k Λ R M ∧ relativeCentralCharacterModules χ M :=
  Iff.rfl

/-- The fiber of a relative strict character is closed under subobjects. -/
instance : (relativeDiscreteCentralCharacterModules.{w} χ).IsClosedUnderSubobjects :=
  inferInstanceAs
    (relativeDiscreteModules k Λ R ⊓ relativeCentralCharacterModules χ).IsClosedUnderSubobjects

/-- The fiber of a relative strict character is closed under quotients. -/
instance : (relativeDiscreteCentralCharacterModules.{w} χ).IsClosedUnderQuotients :=
  inferInstanceAs
    (relativeDiscreteModules k Λ R ⊓ relativeCentralCharacterModules χ).IsClosedUnderQuotients

/-- The fiber of a relative strict character contains zero. -/
instance : (relativeDiscreteCentralCharacterModules.{w} χ).ContainsZero :=
  inferInstanceAs (relativeDiscreteModules k Λ R ⊓ relativeCentralCharacterModules χ).ContainsZero

/-- Finite limits in the fiber of a relative strict character are computed in all modules. -/
instance : (relativeDiscreteCentralCharacterModules.{w} χ).IsClosedUnderFiniteLimits :=
  inferInstanceAs
    (relativeDiscreteModules k Λ R ⊓ relativeCentralCharacterModules χ).IsClosedUnderFiniteLimits

/-- Colimits in the fiber of a relative strict character are computed in all modules. -/
instance (J : Type*) [Category* J] :
    (relativeDiscreteCentralCharacterModules.{w} χ).IsClosedUnderColimitsOfShape J :=
  inferInstanceAs ((relativeDiscreteModules k Λ R ⊓
    relativeCentralCharacterModules χ).IsClosedUnderColimitsOfShape J)

/-- For a constant family, given by a character `χ₀` with values in `k`, a module over
`R ⊗[k] Λ` lies in the fiber exactly when the underlying `Λ`-module lies in the strict discrete
fiber of `χ₀`. -/
theorem relativeDiscreteCentralCharacterModules_ofId_comp_iff
    (χ₀ : Subalgebra.center k Λ →ₐ[k] k) (M : ModuleCat.{w} (R ⊗[k] Λ)) :
    relativeDiscreteCentralCharacterModules ((Algebra.ofId k R).comp χ₀) M ↔
      discreteCentralCharacterModules χ₀ ((ModuleCat.restrictScalars
        (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom).obj M) := by
  rw [relativeDiscreteCentralCharacterModules_iff, relativeCentralCharacterModules_ofId_comp_iff,
    relativeDiscreteModules_iff, discreteCentralCharacterModules_iff]

/-- The fiber of a relative strict character is an abelian category. -/
noncomputable example :
    Abelian (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory :=
  inferInstance

end Discrete

end TauCeti
