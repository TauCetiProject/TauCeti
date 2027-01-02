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
public import TauCeti.Algebra.Category.ModuleCat.Limits
public import TauCeti.Algebra.Category.ModuleCat.Smooth.TensorProduct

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
* `TauCeti.relativeCentralCharacterModules_iff_of_dense_adjoin`: on relatively discrete modules, the
  character equation can be checked on topological generators of `Z`.
* `TauCeti.subsingleton_of_relativeCentralCharacterModules`: two characters whose values at some
  element of `Z` differ by a unit have only the zero modules in common.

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
  | tmul r z => simp [TensorProduct.tmul_eq_smul_one_tmul r (z : Λ), h z m, mul_smul]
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
  -- The scalars of `R` act on the restriction of `M` through `R ⊗[k] Z → R ⊗[k] Λ`.
  have hs (r : R) (m : M) : Algebra.TensorProduct.map (AlgHom.id R R) (Subalgebra.center k Λ).val
      (algebraMap R (R ⊗[k] Subalgebra.center k Λ) r) • m = r • m := by
    rw [AlgHom.commutes, algebraMap_smul]
  -- An element of `R ⊗[k] Z` acts on the restriction of `M` as its image in `R ⊗[k] Λ` acts on `M`,
  -- by `ModuleCat.restrictScalars.smul_def`.
  exact ⟨fun h z m => (h z m).trans (hs _ m).symm, fun h t m => (h ⟨t, hc t⟩ m).trans (hs _ m)⟩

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

/-- Two relative characters whose values at some central element differ by a unit of `R` have only
the zero modules in common. -/
theorem subsingleton_of_relativeCentralCharacterModules {χ χ' : Subalgebra.center k Λ →ₐ[k] R}
    {M : ModuleCat.{w} (R ⊗[k] Λ)} (hM : relativeCentralCharacterModules χ M)
    (hM' : relativeCentralCharacterModules χ' M) {z : Subalgebra.center k Λ}
    (hz : IsUnit (χ z - χ' z)) : Subsingleton M :=
  subsingleton_of_forall_eq 0 fun m ↦ by rw [← hz.smul_eq_zero, sub_smul, ← hM, ← hM', sub_self]

/-- Relative strict characters pass to submodules. -/
instance : (relativeCentralCharacterModules.{w} χ).IsClosedUnderSubobjects := by
  rw [relativeCentralCharacterModules_eq_inverseImage]; infer_instance

/-- Relative strict characters pass to quotients. -/
instance : (relativeCentralCharacterModules.{w} χ).IsClosedUnderQuotients := by
  rw [relativeCentralCharacterModules_eq_inverseImage]; infer_instance

/-- The zero module has every relative strict character. -/
instance : (relativeCentralCharacterModules.{w} χ).ContainsZero := by
  rw [relativeCentralCharacterModules_eq_inverseImage]; infer_instance

/-- Limits of modules with the same relative strict character have that character. -/
instance (J : Type*) [Category* J] :
    (relativeCentralCharacterModules.{w} χ).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro M ⟨p⟩
    rw [relativeCentralCharacterModules_iff]
    intro z m
    rw [← algebraMap_smul (R ⊗[k] Λ) (χ z) m]
    exact ModuleCat.smul_eq_smul_of_isLimit p.isLimit (a := (1 : R) ⊗ₜ[k] (z : Λ))
      (b := algebraMap R (R ⊗[k] Λ) (χ z)) (fun j n => by
        rw [algebraMap_smul]
        exact (relativeCentralCharacterModules_iff χ _).1 (p.prop_diag_obj j) z n) m

/-- A relative strict character property is closed under finite limits. -/
instance : (relativeCentralCharacterModules.{w} χ).IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape _ _ _ := inferInstance

/-- Colimits of modules with the same relative strict character have that character. -/
instance (J : Type*) [Category* J] :
    (relativeCentralCharacterModules.{w} χ).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro M ⟨p⟩
    rw [relativeCentralCharacterModules_iff]
    intro z m
    rw [← algebraMap_smul (R ⊗[k] Λ) (χ z) m]
    exact ModuleCat.smul_eq_smul_of_isColimit p.isColimit (a := (1 : R) ⊗ₜ[k] (z : Λ))
      (b := algebraMap R (R ⊗[k] Λ) (χ z)) (fun j n => by
        rw [algebraMap_smul]
        exact (relativeCentralCharacterModules_iff χ _).1 (p.prop_diag_obj j) z n) m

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

variable (χ : Subalgebra.center k Λ →ₐ[k] R)

/-- The strict character fiber of a family of central characters `χ` with values in `R`: the
modules over `R ⊗[k] Λ` which are discrete over `Λ` and on which the center of `Λ` acts through
`χ`. -/
def relativeDiscreteCentralCharacterModules : ObjectProperty (ModuleCat.{w} (R ⊗[k] Λ)) :=
  relativeDiscreteModules k Λ R ⊓ relativeCentralCharacterModules χ

/-- The fiber is the intersection of the relatively discrete modules with the modules of relative
strict character `χ`. -/
theorem relativeDiscreteCentralCharacterModules_eq_inf :
    relativeDiscreteCentralCharacterModules.{w} χ =
      relativeDiscreteModules k Λ R ⊓ relativeCentralCharacterModules χ :=
  (rfl)

/-- Membership consists of discreteness over `Λ` and the relative character equation. -/
theorem relativeDiscreteCentralCharacterModules_iff (M : ModuleCat.{w} (R ⊗[k] Λ)) :
    relativeDiscreteCentralCharacterModules χ M ↔
      relativeDiscreteModules k Λ R M ∧ relativeCentralCharacterModules χ M :=
  Iff.rfl

/-- The discrete modules with a relative strict character are discrete. -/
theorem relativeDiscreteCentralCharacterModules_le_relativeDiscreteModules :
    relativeDiscreteCentralCharacterModules.{w} χ ≤ relativeDiscreteModules k Λ R :=
  fun M hM ↦ ((relativeDiscreteCentralCharacterModules_iff χ M).1 hM).1

/-- The inclusion of the fiber of a relative strict character into the discrete modules. -/
abbrev relativeDiscreteCentralCharacterModulesInclusion :
    (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory ⥤
      (relativeDiscreteModules.{w} k Λ R).FullSubcategory :=
  ObjectProperty.ιOfLE (relativeDiscreteCentralCharacterModules_le_relativeDiscreteModules χ)

/-- **Relative characters of discrete modules can be checked on topological generators.** For a
character `χ` continuous for the discrete topology on `R`, the center acts on a relatively discrete
module through `χ` as soon as the elements of a set generating a dense subalgebra of the center
do. -/
theorem relativeCentralCharacterModules_iff_of_dense_adjoin [TopologicalSpace R]
    [DiscreteTopology R] {χ : Subalgebra.center k Λ →ₐ[k] R} (hχ : Continuous χ)
    {s : Set (Subalgebra.center k Λ)}
    (hs : Dense (Algebra.adjoin k s : Set (Subalgebra.center k Λ)))
    {M : ModuleCat.{w} (R ⊗[k] Λ)} (hM : relativeDiscreteModules k Λ R M) :
    relativeCentralCharacterModules χ M ↔
      ∀ z ∈ s, ∀ m : M, ((1 : R) ⊗ₜ[k] (z : Λ)) • m = χ z • m := by
  refine ⟨fun h z _ ↦ h z, fun h z m ↦ ?_⟩
  -- The actions of `Z` through `1 ⊗ z` and through `χ`, as homomorphisms to the endomorphisms.
  let φ := (Algebra.lsmul k k M).comp
    ((Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).comp (Subalgebra.center k Λ).val)
  let ψ := (Algebra.lsmul k k M).comp ((IsScalarTower.toAlgHom k R (R ⊗[k] Λ)).comp χ)
  have hψ (w : Subalgebra.center k Λ) (m : M) : ψ w m = χ w • m :=
    algebraMap_smul (R ⊗[k] Λ) (χ w) m
  have hφψ : Set.EqOn φ ψ (Algebra.adjoin k s) :=
    AlgHom.eqOn_adjoin_iff.2 fun w hw ↦ LinearMap.ext fun m ↦ (h w hw m).trans (hψ w m).symm
  -- Near `z` both sides are constant.
  obtain ⟨w, ⟨hwz, hwχ⟩, hw⟩ := hs.inter_open_nonempty
    ({w | ((1 : R) ⊗ₜ[k] (w : Λ)) • m = ((1 : R) ⊗ₜ[k] (z : Λ)) • m} ∩ χ ⁻¹' {χ z})
    ((((relativeDiscreteModules_iff_isOpen M).1 hM m _).preimage continuous_subtypeVal).inter
      ((isOpen_discrete _).preimage hχ)) ⟨z, rfl, rfl⟩
  rw [← hwz, ← hwχ, ← hψ, ← hφψ hw]
  -- `φ w` is multiplication by `1 ⊗ w`, by definition.
  rfl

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
