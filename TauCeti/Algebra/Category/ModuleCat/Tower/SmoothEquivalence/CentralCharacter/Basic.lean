/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.SmoothEquivalence
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Smooth modules with a central character of the completion

Let `A` be an algebra over a commutative ring `R`, let `J₀ ⊇ J₁ ⊇ ⋯` be a decreasing family of left
ideals of `A` with the right-shift estimate, let `Â = lim A ⧸ Jₙ` be the completion, an `R`-algebra
(`TauCeti.ModuleTower.limRing`, `TauCeti.ModuleTower.limAlgebra`), and let `Z` be the center of `Â`.
The center acts on every smooth `A`-module, although its elements need not come from `A`. For a
character `χ : Z →ₐ[R] R`, this file defines the smooth `A`-modules on which every `z ∈ Z` acts by
the scalar `χ z` (`TauCeti.ModuleTower.smoothCentralCharacterModules`), and proves that the
equivalence between smooth `A`-modules and discrete `Â`-modules
(`TauCeti.ModuleTower.smoothModulesEquivalence`) restricts to an equivalence between them and the
discrete `Â`-modules with the strict central character `χ`
(`TauCeti.discreteCentralCharacterModules`):

`TauCeti.ModuleTower.smoothCentralCharacterModulesEquivalence`.

The smooth modules with central character `χ` are closed under subobjects, quotients, finite limits
and all colimits in `A`-modules. So they form an abelian category, whose kernels, cokernels and
direct sums are those of the underlying `A`-modules, and the equivalence, like every equivalence of
categories, preserves them.

## Main definitions

* `TauCeti.ModuleTower.smoothCentralCharacterModules`: the smooth `A`-modules on which the center
  of `Â` acts through a character.
* `TauCeti.ModuleTower.smoothCentralCharacterModulesEquivalence`: these are equivalent to the
  discrete `Â`-modules with that strict central character.

## Main results

* `TauCeti.ModuleTower.discreteCentralCharacterModules_smoothModulesToDiscrete_obj_iff`,
  `TauCeti.ModuleTower.smoothCentralCharacterModules_discreteModulesToSmooth_obj_iff`: the two
  functors of `TauCeti.ModuleTower.smoothModulesEquivalence` preserve and detect the character.
* `TauCeti.ModuleTower.linear_smoothCentralCharacterModulesEquivalence_functor`: the equivalence of
  character fibers is `R`-linear.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §2.1.2 and §3.2.1, for smooth modules over
  an affine Kac--Moody algebra as discrete modules over its completed enveloping algebra, and §10.1,
  for the categories of smooth modules at the critical level with a fixed central character.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

open CategoryTheory Limits

universe w w' u

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A] {J : ℕ → Submodule A A}
  {hJ : Antitone J} (hJr : ∀ (b : A) (n : ℕ), ∃ m, ∀ c ∈ J m, c * b ∈ J n)
  (χ : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    Subalgebra.center R (quotients J hJ).lim →ₐ[R] R)

/-- The smooth `A`-modules on which every element `z` of the center of the completion `lim A ⧸ Jₙ`
acts by the scalar `χ z`. A point of the completion acts on a smooth module through
`TauCeti.ModuleTower.limSmul`, the extension of the action of `A`. -/
def smoothCentralCharacterModules : ObjectProperty (ModuleCat.{w} A) :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  fun M ↦ ∃ hM : smoothModules J M,
    ∀ (z : Subalgebra.center R (quotients J hJ).lim) (m : M),
      limSmul hM (z : (quotients J hJ).lim) m = algebraMap R A (χ z) • m

/-- An `A`-module has central character `χ` when it is smooth and the center of the completion acts
on it through `χ`. -/
theorem smoothCentralCharacterModules_iff {M : ModuleCat.{w} A} :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    smoothCentralCharacterModules hJr χ M ↔ ∃ hM : smoothModules J M,
      ∀ (z : Subalgebra.center R (quotients J hJ).lim) (m : M),
        limSmul hM (z : (quotients J hJ).lim) m = algebraMap R A (χ z) • m :=
  Iff.rfl

/-- The `A`-modules with central character `χ` are smooth. -/
theorem smoothCentralCharacterModules_le_smoothModules :
    smoothCentralCharacterModules.{w} hJr χ ≤ smoothModules J :=
  fun _ hM ↦ hM.choose

/-- **Extension to the completion preserves and detects the central character**: the discrete
module over the completion of a smooth `A`-module `M` has the strict central character `χ` exactly
when `M` has. -/
@[simp]
theorem discreteCentralCharacterModules_smoothModulesToDiscrete_obj_iff
    (M : (smoothModules.{w} J).FullSubcategory) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    discreteCentralCharacterModules χ ((smoothModulesToDiscrete (hJ := hJ) hJr).obj M).obj ↔
      smoothCentralCharacterModules hJr χ M.obj := by
  let := limRing (hJ := hJ) hJr
  let := limAlgebra (hJ := hJ) hJr R
  rw [discreteCentralCharacterModules_iff, centralCharacterModules_iff,
    smoothCentralCharacterModules_iff, exists_prop_of_true M.property]
  refine (and_iff_right ((smoothModulesToDiscrete (hJ := hJ) hJr).obj M).property).trans
    (forall₂_congr fun z m ↦ ?_)
  rw [smoothModulesToDiscrete_obj_smul, smoothModulesToDiscrete_obj_smul]
  exact Eq.congr_right (limSmul_algebraMap hJr M.property (χ z) m)

/-- **Restriction to `A` preserves and detects the central character**: the smooth `A`-module of a
discrete module `M` over the completion has central character `χ` exactly when `M` has. -/
@[simp]
theorem smoothCentralCharacterModules_discreteModulesToSmooth_obj_iff :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ∀ M : (discreteModules.{w} (quotients J hJ).lim).FullSubcategory,
      smoothCentralCharacterModules hJr χ ((discreteModulesToSmooth (hJ := hJ) hJr).obj M).obj ↔
        discreteCentralCharacterModules χ M.obj := by
  let := limRing (hJ := hJ) hJr
  let := limAlgebra (hJ := hJ) hJr R
  intro M
  rw [← discreteCentralCharacterModules_smoothModulesToDiscrete_obj_iff]
  -- By definition, the functors of `smoothModulesEquivalence` are `smoothModulesToDiscrete` and
  -- `discreteModulesToSmooth`, so its counit compares `M` with its image under the two.
  exact (discreteCentralCharacterModules χ).prop_iff_of_iso
    ((discreteModules _).ι.mapIso ((smoothModulesEquivalence hJr).counitIso.app M))

/-- A smooth `A`-module has central character `χ` exactly when the kernel of `χ` annihilates it. -/
theorem smoothCentralCharacterModules_iff_ker_limSmul_eq_zero {M : ModuleCat.{w} A}
    (hM : smoothModules J M) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    smoothCentralCharacterModules hJr χ M ↔
      ∀ z ∈ RingHom.ker (χ : Subalgebra.center R (quotients J hJ).lim →+* R), ∀ m : M,
        limSmul hM (z : (quotients J hJ).lim) m = 0 := by
  let := limRing (hJ := hJ) hJr
  let := limAlgebra (hJ := hJ) hJr R
  let N : (smoothModules.{w} J).FullSubcategory := ⟨M, hM⟩
  rw [← discreteCentralCharacterModules_smoothModulesToDiscrete_obj_iff hJr χ N,
    discreteCentralCharacterModules_iff,
    and_iff_right ((smoothModulesToDiscrete (hJ := hJ) hJr).obj N).property,
    centralCharacterModules_iff_ker_smul_eq_zero]
  exact forall₃_congr fun z _ m ↦ Eq.congr_left (smoothModulesToDiscrete_obj_smul hJr N z m)

/-! ### Closure properties -/

/-- Smooth modules with central character `χ` are closed under subobjects. -/
instance : (smoothCentralCharacterModules.{w} hJr χ).IsClosedUnderSubobjects where
  prop_of_mono f hf := by
    rintro ⟨hN, hz⟩
    have hM := ObjectProperty.prop_of_mono _ f hN
    refine ⟨hM, fun z m ↦ (ModuleCat.mono_iff_injective f).1 hf ?_⟩
    rw [map_limSmul hM hN f.hom, hz, map_smul]

/-- Smooth modules with central character `χ` are closed under quotients. -/
instance : (smoothCentralCharacterModules.{w} hJr χ).IsClosedUnderQuotients where
  prop_of_epi f hf := by
    rintro ⟨hM, hz⟩
    have hN := ObjectProperty.prop_of_epi _ f hM
    refine ⟨hN, fun z n ↦ ?_⟩
    obtain ⟨m, rfl⟩ := (ModuleCat.epi_iff_surjective f).1 hf n
    rw [← map_limSmul hM hN f.hom, hz, map_smul]

/-- The zero module is smooth with central character `χ`. -/
instance : (smoothCentralCharacterModules.{w} hJr χ).ContainsZero where
  exists_zero := ⟨ModuleCat.of A PUnit, ModuleCat.isZero_of_subsingleton _,
    ObjectProperty.prop_of_isZero _ (ModuleCat.isZero_of_subsingleton _),
    fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Finite limits of smooth modules with central character `χ` are computed in `A`-modules. -/
instance : (smoothCentralCharacterModules.{w} hJr χ).IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape K _ _ := ⟨by
    rintro M ⟨p⟩
    have := isClosedUnderFiniteLimits_smoothModules.{w} hJ.directed_ge
    have hM := ObjectProperty.prop_of_isLimit _ p.isLimit fun j ↦ (p.prop_diag_obj j).choose
    refine ⟨hM, fun z m ↦ Concrete.isLimit_ext _ p.isLimit _ _ fun j ↦ ?_⟩
    obtain ⟨hj, hz⟩ := p.prop_diag_obj j
    exact (map_limSmul hM hj (p.π.app j).hom z m).trans
      ((hz z _).trans (map_smul (p.π.app j).hom _ m).symm)⟩

/-- An `A`-module spanned by the images of linear maps out of smooth modules with central
character `χ` is smooth with central character `χ`. -/
theorem smoothCentralCharacterModules_of_iSup_range_eq_top {κ : Type*}
    {M : κ → ModuleCat.{w'} A} {N : ModuleCat.{w} A} (f : ∀ k, M k →ₗ[A] N)
    (hf : ⨆ k, LinearMap.range (f k) = ⊤) (hM : ∀ k, smoothCentralCharacterModules hJr χ (M k)) :
    smoothCentralCharacterModules hJr χ N := by
  have hN := smoothModules_of_iSup_range_eq_top hJ.directed_ge f hf fun k ↦ (hM k).choose
  refine ⟨hN, fun z n ↦ ?_⟩
  refine Submodule.iSup_induction _
    (motive := fun n ↦ limSmul hN z n = algebraMap R A (χ z) • n)
    (hf ▸ Submodule.mem_top) ?_ ?_ ?_
  · rintro k _ ⟨m, rfl⟩
    obtain ⟨hk, hz⟩ := hM k
    rw [← map_limSmul hk hN (f k), hz, map_smul]
  · rw [limSmul_zero, smul_zero]
  · intro n n' h h'
    rw [limSmul_add, h, h', smul_add]

/-- Colimits of smooth modules with central character `χ` are computed in `A`-modules. -/
instance (K : Type*) [Category* K] :
    (smoothCentralCharacterModules.{w} hJr χ).IsClosedUnderColimitsOfShape K where
  colimitsOfShape_le := by
    rintro _ ⟨p⟩
    exact smoothCentralCharacterModules_of_iSup_range_eq_top hJr χ (fun j ↦ (p.ι.app j).hom)
      (ModuleCat.iSup_range_eq_top_of_isColimit p.isColimit) p.prop_diag_obj

/-- The smooth modules with central character `χ` form an abelian category. -/
example : Abelian (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory :=
  inferInstance

/-! ### The equivalence -/

/-- **Smooth `A`-modules with a central character of the completion are the discrete modules over
the completion with that strict central character.** The equivalence between smooth `A`-modules and
discrete `lim A ⧸ Jₙ`-modules restricts to the smooth `A`-modules on which the center of the
completion acts through `χ` and the discrete modules on which it acts through `χ`. The functor
extends the action of `A` to the completion on the same underlying abelian group, and its inverse
restricts the action along `A → lim A ⧸ Jₙ`. -/
-- Exposed so that the underlying modules of the two functors are definitionally those of
-- `smoothModulesEquivalence`, as the formulas for morphisms and lineators require.
@[expose]
def smoothCentralCharacterModulesEquivalence :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory ≌
      (discreteCentralCharacterModules.{w} χ).FullSubcategory :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  -- View both sides as full subcategories of the smooth and of the discrete modules.
  (ObjectProperty.fullSubcategoryCongr
    (inf_eq_right.2 (smoothCentralCharacterModules_le_smoothModules hJr χ))).symm.trans <|
  ((smoothModules J).iteratedFullSubcategoryEquivalence _).symm.trans <|
  ((smoothModulesEquivalence hJr).congrFullSubcategory
    (P := (smoothCentralCharacterModules hJr χ).inverseImage (smoothModules J).ι)
    (Q := (discreteCentralCharacterModules χ).inverseImage (discreteModules _).ι)
    (by
      ext M
      exact discreteCentralCharacterModules_smoothModulesToDiscrete_obj_iff hJr χ M)).trans <|
  ((discreteModules _).iteratedFullSubcategoryEquivalence _).trans <|
  ObjectProperty.fullSubcategoryCongr
    (inf_eq_right.2 (discreteCentralCharacterModules_le_discreteModules χ))

/-- The equivalence of character fibers restricts the equivalence between smooth `A`-modules and
discrete modules over the completion. -/
theorem smoothCentralCharacterModulesEquivalence_functor_comp_ιOfLE :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    (smoothCentralCharacterModulesEquivalence.{w} hJr χ).functor ⋙
        ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ) =
      ObjectProperty.ιOfLE (smoothCentralCharacterModules_le_smoothModules hJr χ) ⋙
        smoothModulesToDiscrete hJr :=
  -- `smoothCentralCharacterModulesEquivalence` is a composite of comparisons of full subcategories,
  -- which do not change the underlying modules and maps, with `smoothModulesEquivalence`. So by
  -- definition both sides are `smoothModulesToDiscrete` on underlying modules and maps.
  (rfl)

/-- The inverse equivalence of character fibers restricts the inverse of the equivalence between
smooth `A`-modules and discrete modules over the completion. -/
theorem smoothCentralCharacterModulesEquivalence_inverse_comp_ιOfLE :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    (smoothCentralCharacterModulesEquivalence.{w} hJr χ).inverse ⋙
        ObjectProperty.ιOfLE (smoothCentralCharacterModules_le_smoothModules hJr χ) =
      ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ) ⋙
        discreteModulesToSmooth hJr :=
  -- `smoothCentralCharacterModulesEquivalence` is a composite of comparisons of full subcategories,
  -- which do not change the underlying modules and maps, with `smoothModulesEquivalence`. So by
  -- definition both sides are `discreteModulesToSmooth` on underlying modules and maps.
  (rfl)

/-- The equivalence of character fibers is additive, and so is its inverse
(`CategoryTheory.Equivalence.inverse_additive`). -/
instance additive_smoothCentralCharacterModulesEquivalence_functor :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    (smoothCentralCharacterModulesEquivalence.{w} hJr χ).functor.Additive :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  -- The functor does not change the underlying maps, on which addition is defined pointwise.
  { map_add := by intros; ext m; rfl }

open ModuleCat.Algebra in
/-- The equivalence of character fibers is linear over the coefficient ring, and so is its inverse
(`CategoryTheory.Equivalence.inverseLinear`). -/
instance linear_smoothCentralCharacterModulesEquivalence_functor :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    (smoothCentralCharacterModulesEquivalence.{w} hJr χ).functor.Linear R :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  -- `smoothCentralCharacterModulesEquivalence` is a composite of comparisons of full subcategories
  -- with `smoothModulesEquivalence`. By definition its functor is the lift of the composite below.
  ObjectProperty.lift_linear _ R
    (ObjectProperty.ιOfLE (smoothCentralCharacterModules_le_smoothModules.{w} hJr χ) ⋙
      smoothModulesToDiscrete.{u, w} hJr ⋙ (discreteModules _).ι)
    fun M ↦ ((smoothCentralCharacterModulesEquivalence hJr χ).functor.obj M).property

/-! The formulas below for the module structures, the morphisms, the unit and the counit hold by
definition for the same reason: apart from `TauCeti.ModuleTower.smoothModulesEquivalence`, every
factor of the equivalence is the identity on underlying modules and maps. -/

/-- The completion acts on the image of a smooth module with central character `χ` through
`TauCeti.ModuleTower.limSmul`. -/
theorem smoothCentralCharacterModulesEquivalence_functor_obj_smul
    (M : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory) (x : (quotients J hJ).lim)
    (m : ((smoothCentralCharacterModulesEquivalence hJr χ).functor.obj M).obj) :
    letI := limRing (hJ := hJ) hJr
    x • m = limSmul (smoothCentralCharacterModules_le_smoothModules hJr χ _ M.property) x m :=
  (rfl)

/-- An element of `A` acts on the restriction of a discrete module with strict central character
`χ` through its image in the completion. -/
theorem smoothCentralCharacterModulesEquivalence_inverse_obj_smul :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ∀ (M : (discreteCentralCharacterModules.{w} χ).FullSubcategory) (b : A)
      (m : ((smoothCentralCharacterModulesEquivalence hJr χ).inverse.obj M).obj),
      b • m = toLimQuotients J hJ b • show M.obj from m :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  fun M ↦ discreteModulesToSmooth_obj_smul hJr
    ((ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ)).obj M)

/-- The image of a linear map of smooth modules with central character `χ` is the same map. -/
@[simp]
theorem smoothCentralCharacterModulesEquivalence_functor_map_hom_apply
    {M N : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory} (f : M ⟶ N)
    (m : ((smoothCentralCharacterModulesEquivalence hJr χ).functor.obj M).obj) :
    letI := limRing (hJ := hJ) hJr
    ((smoothCentralCharacterModulesEquivalence hJr χ).functor.map f).hom m = f.hom m :=
  (rfl)

/-- The restriction to `A` of a linear map of discrete modules with strict central character `χ` is
the same map. -/
@[simp]
theorem smoothCentralCharacterModulesEquivalence_inverse_map_hom_apply :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ∀ {M N : (discreteCentralCharacterModules.{w} χ).FullSubcategory} (f : M ⟶ N)
      (m : ((smoothCentralCharacterModulesEquivalence hJr χ).inverse.obj M).obj),
      ((smoothCentralCharacterModulesEquivalence hJr χ).inverse.map f).hom m = f.hom m :=
  fun _ _ ↦ (rfl)

/-- The unit of the equivalence is the identity on the underlying abelian group. -/
@[simp]
theorem smoothCentralCharacterModulesEquivalence_unitIso_hom_app_hom_apply
    (M : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory) (m : M.obj) :
    dsimp% ((smoothCentralCharacterModulesEquivalence hJr χ).unitIso.hom.app M).hom m = m :=
  (rfl)

/-- The inverse of the unit of the equivalence is the identity on the underlying abelian group. -/
@[simp]
theorem smoothCentralCharacterModulesEquivalence_unitIso_inv_app_hom_apply
    (M : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory)
    (m : ((smoothCentralCharacterModulesEquivalence hJr χ).inverse.obj
      ((smoothCentralCharacterModulesEquivalence hJr χ).functor.obj M)).obj) :
    dsimp% ((smoothCentralCharacterModulesEquivalence hJr χ).unitIso.inv.app M).hom m =
      show M.obj from m :=
  (rfl)

/-- The counit of the equivalence is the identity on the underlying abelian group. -/
@[simp]
theorem smoothCentralCharacterModulesEquivalence_counitIso_hom_app_hom_apply :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ∀ (M : (discreteCentralCharacterModules.{w} χ).FullSubcategory)
      (m : ((smoothCentralCharacterModulesEquivalence hJr χ).functor.obj
        ((smoothCentralCharacterModulesEquivalence hJr χ).inverse.obj M)).obj),
      dsimp% ((smoothCentralCharacterModulesEquivalence hJr χ).counitIso.hom.app M).hom m =
        show M.obj from m :=
  fun _ _ ↦ (rfl)

/-- The inverse of the counit of the equivalence is the identity on the underlying abelian
group. -/
@[simp]
theorem smoothCentralCharacterModulesEquivalence_counitIso_inv_app_hom_apply :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    ∀ (M : (discreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj),
      dsimp% ((smoothCentralCharacterModulesEquivalence hJr χ).counitIso.inv.app M).hom m = m :=
  fun _ _ ↦ (rfl)

end TauCeti.ModuleTower
