/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Category.ModuleCat.Limits
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.ObjectProperty.Inf
public import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Strict central-character modules

For an associative `R`-algebra `A` and a character `χ : Subalgebra.center R A →ₐ[R] R`,
`centralCharacterModules χ` is the object property on `ModuleCat A` given by
`z • m = algebraMap R A (χ z) • m`. Writing the scalar through `algebraMap` avoids choosing
an additional `R`-module structure on a bundled `A`-module. This is equivalent to requiring
that every element of `ker χ` annihilate the module. Restriction through the inverse of an
algebra equivalence transports this property to the character precomposed with the inverse
center equivalence; `discreteCentralCharacterTwist` lifts this functor to the discrete fibers,
where it is `R`-linear and preserves finite limits, finite colimits and direct sums.

The property is closed under subobjects, quotients, all limits and all colimits. Its native
full subcategory is therefore abelian. Intersecting with `discreteModules A` gives
`discreteCentralCharacterModules χ`, the strict character fiber in the category of discrete
modules over a topological algebra. For a continuous character, membership of a discrete module
can be checked on topological generators of the center
(`centralCharacterModules_iff_of_dense_adjoin`,
`discreteCentralCharacterModules_iff_of_dense_adjoin_range`). This fiber is also abelian, with
exact inclusion into `ModuleCat A`. No closure under arbitrary ambient extensions is asserted: a
self-extension can have a nonzero off-diagonal central action.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §1.3: categories of
  smooth modules with a prescribed central character.
-/

public section

universe v u

open CategoryTheory Limits

namespace TauCeti

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A]

/-- Modules on which every central element acts by its value under `χ`. -/
def centralCharacterModules (χ : Subalgebra.center R A →ₐ[R] R) :
    ObjectProperty (ModuleCat.{v} A) :=
  fun M => ∀ (z : Subalgebra.center R A) (m : M),
    (z : A) • m = algebraMap R A (χ z) • m

/-- The defining scalar-action equation of a strict central character. -/
theorem centralCharacterModules_iff (χ : Subalgebra.center R A →ₐ[R] R)
    (M : ModuleCat.{v} A) :
    centralCharacterModules χ M ↔ ∀ (z : Subalgebra.center R A) (m : M),
      (z : A) • m = algebraMap R A (χ z) • m :=
  Iff.rfl

variable (χ : Subalgebra.center R A →ₐ[R] R)

/-- The strict character equation is equivalent to annihilation by the character kernel. -/
theorem centralCharacterModules_iff_ker_smul_eq_zero (M : ModuleCat.{v} A) :
    centralCharacterModules χ M ↔
      ∀ z : Subalgebra.center R A, z ∈ RingHom.ker (χ : _ →+* R) → ∀ m : M, (z : A) • m = 0 := by
  constructor
  · intro h z hz m
    rw [RingHom.mem_ker, RingHom.coe_coe] at hz
    simpa only [hz, map_zero, zero_smul] using h z m
  · intro h z m
    have hz : z - algebraMap R (Subalgebra.center R A) (χ z) ∈ RingHom.ker (χ : _ →+* R) := by
      simp
    have hm := h _ hz m
    simpa only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, sub_smul, sub_eq_zero] using hm

/-- A strict character passes to submodules. -/
instance : (centralCharacterModules.{v} χ).IsClosedUnderSubobjects where
  prop_of_mono f hf hN z m := by
    apply (ModuleCat.mono_iff_injective f).mp hf
    simpa only [map_smul] using hN z (f m)

/-- A strict character passes to quotients. -/
instance : (centralCharacterModules.{v} χ).IsClosedUnderQuotients where
  prop_of_epi f hf hM z n := by
    obtain ⟨m, rfl⟩ := (ModuleCat.epi_iff_surjective f).mp hf n
    simpa only [map_smul] using congrArg f (hM z m)

/-- Limits of modules with the same strict central character have that character. -/
instance (J : Type*) [Category* J] :
    (centralCharacterModules.{v} χ).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro M ⟨p⟩ z m
    simpa using ModuleCat.smul_eq_smul_of_isLimit p.isLimit (a := (z : A))
      (b := algebraMap R A (χ z)) (fun j n => by simpa using p.prop_diag_obj j z n) m

/-- Colimits of modules with the same strict central character have that character. -/
instance (J : Type*) [Category* J] :
    (centralCharacterModules.{v} χ).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro M ⟨p⟩ z m
    simpa using ModuleCat.smul_eq_smul_of_isColimit p.isColimit (a := (z : A))
      (b := algebraMap R A (χ z)) (fun j n => by simpa using p.prop_diag_obj j z n) m

/-- The zero module has every strict central character. -/
instance : (centralCharacterModules.{v} χ).ContainsZero where
  exists_zero := ⟨ModuleCat.of A PUnit, ModuleCat.isZero_of_subsingleton _,
    fun _ _ => Subsingleton.elim _ _⟩

/-- A strict central-character property is closed under finite limits. -/
instance : (centralCharacterModules.{v} χ).IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape _ _ _ := inferInstance

/-- Every morphism between modules with central characters `χ` and `χ'` is zero, if the values of
`χ` and `χ'` at some central element differ by a unit. -/
theorem eq_zero_of_centralCharacterModules {χ χ' : Subalgebra.center R A →ₐ[R] R}
    {M N : ModuleCat.{v} A} (hM : centralCharacterModules χ M) (hN : centralCharacterModules χ' N)
    {z : Subalgebra.center R A} (hz : IsUnit (χ z - χ' z)) (f : M ⟶ N) : f = 0 := by
  ext m
  rw [ModuleCat.hom_zero, LinearMap.zero_apply, ← (hz.map (algebraMap R A)).smul_eq_zero, map_sub,
    sub_smul, ← hN, ← map_smul, ← map_smul, ← hM, sub_self]

/-- Two central characters whose values at some central element differ by a unit have only the zero
modules in common. -/
theorem subsingleton_of_centralCharacterModules {χ χ' : Subalgebra.center R A →ₐ[R] R}
    {M : ModuleCat.{v} A} (hM : centralCharacterModules χ M) (hM' : centralCharacterModules χ' M)
    {z : Subalgebra.center R A} (hz : IsUnit (χ z - χ' z)) : Subsingleton M :=
  ModuleCat.subsingleton_of_isZero
    ((IsZero.iff_id_eq_zero M).2 (eq_zero_of_centralCharacterModules hM hM' hz (𝟙 M)))

section Discrete

variable [TopologicalSpace A]

/-- The strict central-character fiber among pointwise-continuous discrete `A`-modules.
Its full subcategory inherits an abelian structure from `ModuleCat A`. -/
def discreteCentralCharacterModules : ObjectProperty (ModuleCat.{v} A) :=
  discreteModules A ⊓ centralCharacterModules χ

/-- Membership consists of discrete continuity and the strict character equation. -/
theorem discreteCentralCharacterModules_iff (M : ModuleCat.{v} A) :
    discreteCentralCharacterModules χ M ↔
      discreteModules A M ∧ centralCharacterModules χ M :=
  Iff.rfl

/-- **Central characters of discrete modules can be checked on topological generators.** For a
character `χ` continuous for the discrete topology on `R`, the center acts on a discrete module
through `χ` as soon as the elements of a set generating a dense subalgebra of the center do. -/
theorem centralCharacterModules_iff_of_dense_adjoin [TopologicalSpace R] [DiscreteTopology R]
    {χ : Subalgebra.center R A →ₐ[R] R} (hχ : Continuous χ) {s : Set (Subalgebra.center R A)}
    (hs : Dense (Algebra.adjoin R s : Set (Subalgebra.center R A))) {M : ModuleCat.{v} A}
    (hM : discreteModules A M) :
    centralCharacterModules χ M ↔
      ∀ z ∈ s, ∀ m : M, (z : A) • m = algebraMap R A (χ z) • m := by
  refine ⟨fun h z _ ↦ h z, fun h z m ↦ ?_⟩
  -- The relation holds on the subalgebra generated by `s`, and near `z` both sides are constant.
  have hadjoin (w : Subalgebra.center R A) (hw : w ∈ Algebra.adjoin R s) (m : M) :
      (w : A) • m = algebraMap R A (χ w) • m := by
    induction hw using Algebra.adjoin_induction generalizing m with
    | mem w hw => exact h w hw m
    | algebraMap r => rw [AlgHom.commutes, Algebra.algebraMap_self_apply, Subalgebra.coe_algebraMap]
    | add w w' _ _ hw hw' =>
      rw [Subalgebra.coe_add, add_smul, hw, hw', map_add, map_add, add_smul]
    | mul w w' _ _ hw hw' =>
      rw [Subalgebra.coe_mul, mul_smul, hw', hw, map_mul, map_mul, mul_smul]
  obtain ⟨w, ⟨hwz, hwχ⟩, hw⟩ := hs.inter_open_nonempty
    ({w | (w : A) • m = (z : A) • m} ∩ χ ⁻¹' {χ z})
    (((discreteModules_iff_isOpen.1 hM m _).preimage continuous_subtypeVal).inter
      ((isOpen_discrete _).preimage hχ)) ⟨z, rfl, rfl⟩
  rw [← hwz, hadjoin w hw m, hwχ]

/-- **The fiber of a continuous character in terms of topological generators of the center.** A
discrete module lies in the strict fiber of `χ` exactly when each member `s k` of a family
generating a dense subalgebra of the center acts by the scalar `χ (s k)`. -/
theorem discreteCentralCharacterModules_iff_of_dense_adjoin_range [TopologicalSpace R]
    [DiscreteTopology R] {χ : Subalgebra.center R A →ₐ[R] R} (hχ : Continuous χ) {κ : Type*}
    {s : κ → Subalgebra.center R A}
    (hs : Dense (Algebra.adjoin R (Set.range s) : Set (Subalgebra.center R A)))
    {M : ModuleCat.{v} A} (hM : discreteModules A M) :
    discreteCentralCharacterModules χ M ↔
      ∀ (k : κ) (m : M), (s k : A) • m = algebraMap R A (χ (s k)) • m := by
  rw [discreteCentralCharacterModules_iff, and_iff_right hM,
    centralCharacterModules_iff_of_dense_adjoin hχ hs hM, Set.forall_mem_range]

/-- Discrete modules with a strict central character are discrete. -/
theorem discreteCentralCharacterModules_le_discreteModules :
    discreteCentralCharacterModules.{v} χ ≤ discreteModules A :=
  inf_le_left

/-- Discrete modules with a strict central character have that central character. -/
theorem discreteCentralCharacterModules_le_centralCharacterModules :
    discreteCentralCharacterModules.{v} χ ≤ centralCharacterModules χ :=
  inf_le_right

/-- Discrete strict-character modules are closed under subobjects. -/
instance : (discreteCentralCharacterModules.{v} χ).IsClosedUnderSubobjects :=
  inferInstanceAs ((discreteModules A ⊓ centralCharacterModules.{v} χ).IsClosedUnderSubobjects)

/-- Discrete strict-character modules are closed under quotients. -/
instance : (discreteCentralCharacterModules.{v} χ).IsClosedUnderQuotients :=
  inferInstanceAs ((discreteModules A ⊓ centralCharacterModules.{v} χ).IsClosedUnderQuotients)

/-- Discrete strict-character modules contain zero. -/
instance : (discreteCentralCharacterModules.{v} χ).ContainsZero :=
  inferInstanceAs ((discreteModules A ⊓ centralCharacterModules.{v} χ).ContainsZero)

/-- Finite limits in a discrete strict-character fiber are computed in all modules. -/
instance : (discreteCentralCharacterModules.{v} χ).IsClosedUnderFiniteLimits :=
  inferInstanceAs ((discreteModules A ⊓ centralCharacterModules.{v} χ).IsClosedUnderFiniteLimits)

/-- Arbitrary colimits in a discrete strict-character fiber are computed in all modules. -/
instance (J : Type*) [Category* J] :
    (discreteCentralCharacterModules.{v} χ).IsClosedUnderColimitsOfShape J :=
  inferInstanceAs
    ((discreteModules A ⊓ centralCharacterModules.{v} χ).IsClosedUnderColimitsOfShape J)

end Discrete

section Transport

variable {B : Type*} [Ring B] [Algebra R B]

/-- Restriction through `e⁻¹` transports a strict central character by the inverse center map. -/
theorem centralCharacterModules_restrictScalars_iff (e : A ≃ₐ[R] B) (M : ModuleCat.{v} A) :
    centralCharacterModules (χ.comp (Subalgebra.centerCongr e.symm).toAlgHom)
        ((ModuleCat.restrictScalars e.symm.toRingHom).obj M) ↔
      centralCharacterModules χ M := by
  rw [centralCharacterModules_iff, centralCharacterModules_iff]
  constructor
  · intro h z m
    -- Rewrite before substituting the vector of `M`, so the restricted action is still
    -- syntactically visible. The center comparison and the scalar map then cancel with `e⁻¹`.
    simp only [ModuleCat.restrictScalars.smul_def e.symm.toRingHom] at h
    simpa [Subalgebra.centerCongr_apply_coe e z, ← Subalgebra.symm_centerCongr] using!
      h (Subalgebra.centerCongr e z) m
  · intro h z m
    simp only [ModuleCat.restrictScalars.smul_def e.symm.toRingHom]
    simpa using! h ((Subalgebra.centerCongr e).symm z) m

variable [TopologicalSpace A] [TopologicalSpace B]

/-- A continuous inverse algebra equivalence carries discrete strict-character modules to
modules for the transported character. -/
theorem discreteCentralCharacterModules_restrictScalars (e : A ≃ₐ[R] B)
    (he : Continuous e.symm) {M : ModuleCat.{v} A}
    (hM : discreteCentralCharacterModules χ M) :
    discreteCentralCharacterModules (χ.comp (Subalgebra.centerCongr e.symm).toAlgHom)
      ((ModuleCat.restrictScalars e.symm.toRingHom).obj M) :=
  ⟨discreteModules_restrictScalars he hM.1,
    (centralCharacterModules_restrictScalars_iff χ e M).mpr hM.2⟩

/-- Twisting discrete strict-character modules through the inverse of an algebra equivalence.
The underlying modules and morphisms are the native restrictions of scalars. -/
-- Exposed so that the underlying restricted module is available in the types of morphism
-- formulas and elements, not merely up to transport along an equality of bundled modules.
@[expose] noncomputable def discreteCentralCharacterTwist (e : A ≃ₐ[R] B)
    (he : Continuous e.symm) :
    (discreteCentralCharacterModules.{v} χ).FullSubcategory ⥤
      (discreteCentralCharacterModules.{v}
        (χ.comp (Subalgebra.centerCongr e.symm).toAlgHom)).FullSubcategory :=
  (discreteCentralCharacterModules _).lift
    ((discreteCentralCharacterModules χ).ι ⋙ ModuleCat.restrictScalars e.symm.toRingHom)
    (fun M => discreteCentralCharacterModules_restrictScalars χ e he M.property)

/-- The underlying module of a twist is restriction through the inverse equivalence. -/
@[simp]
theorem discreteCentralCharacterTwist_obj_obj (e : A ≃ₐ[R] B) (he : Continuous e.symm)
    (M : (discreteCentralCharacterModules.{v} χ).FullSubcategory) :
    ((discreteCentralCharacterTwist χ e he).obj M).obj =
      (ModuleCat.restrictScalars e.symm.toRingHom).obj M.obj :=
  rfl

/-- Twisting does not change the underlying maps of modules. -/
@[simp]
theorem discreteCentralCharacterTwist_map_hom (e : A ≃ₐ[R] B) (he : Continuous e.symm)
    {M N : (discreteCentralCharacterModules.{v} χ).FullSubcategory} (f : M ⟶ N) :
    ((discreteCentralCharacterTwist χ e he).map f).hom =
      (ModuleCat.restrictScalars e.symm.toRingHom).map f.hom :=
  rfl

/-- The forgetful inclusion of a twisted character fiber is exactly restriction of scalars
following the source inclusion. -/
@[simp]
theorem discreteCentralCharacterTwist_comp_ι (e : A ≃ₐ[R] B) (he : Continuous e.symm) :
    discreteCentralCharacterTwist.{v} χ e he ⋙ (discreteCentralCharacterModules _).ι =
      (discreteCentralCharacterModules χ).ι ⋙ ModuleCat.restrictScalars e.symm.toRingHom :=
  rfl

/-- Twisting strict discrete character fibers is additive. -/
instance additive_discreteCentralCharacterTwist (e : A ≃ₐ[R] B) (he : Continuous e.symm) :
    (discreteCentralCharacterTwist.{v} χ e he).Additive :=
  -- The twist is defined as `ObjectProperty.lift` of restriction of scalars.
  inferInstanceAs (ObjectProperty.lift _ _ _).Additive

open ModuleCat.Algebra in
/-- Twisting strict discrete character fibers is linear over the coefficient ring. -/
instance linear_discreteCentralCharacterTwist (e : A ≃ₐ[R] B) (he : Continuous e.symm) :
    (discreteCentralCharacterTwist.{v} χ e he).Linear R :=
  -- The twist is defined as `ObjectProperty.lift` of restriction of scalars along the algebra
  -- homomorphism `e.symm`.
  ObjectProperty.lift_linear _ R
    ((discreteCentralCharacterModules χ).ι ⋙
      ModuleCat.restrictScalars e.symm.toAlgHom.toRingHom) _

/-- Twisting strict discrete character fibers preserves finite limits, in particular kernels. -/
instance preservesFiniteLimits_discreteCentralCharacterTwist (e : A ≃ₐ[R] B)
    (he : Continuous e.symm) :
    PreservesFiniteLimits (discreteCentralCharacterTwist.{v} χ e he) where
  -- The twist is defined as `ObjectProperty.lift` of restriction of scalars.
  preservesFiniteLimits _ _ _ :=
    inferInstanceAs (PreservesLimitsOfShape _ (ObjectProperty.lift _ _ _))

/-- Twisting strict discrete character fibers preserves the colimits of every shape which exist
for abelian groups, in particular direct sums. -/
instance preservesColimitsOfShape_discreteCentralCharacterTwist (e : A ≃ₐ[R] B)
    (he : Continuous e.symm) (J : Type*) [Category* J] [HasColimitsOfShape J AddCommGrpCat.{v}] :
    PreservesColimitsOfShape J (discreteCentralCharacterTwist.{v} χ e he) :=
  -- The twist is defined as `ObjectProperty.lift` of restriction of scalars.
  inferInstanceAs (PreservesColimitsOfShape J (ObjectProperty.lift _ _ _))

/-- Twisting strict discrete character fibers preserves finite colimits, in particular
cokernels. -/
instance preservesFiniteColimits_discreteCentralCharacterTwist (e : A ≃ₐ[R] B)
    (he : Continuous e.symm) :
    PreservesFiniteColimits (discreteCentralCharacterTwist.{v} χ e he) where
  preservesFiniteColimits _ _ _ := inferInstance

end Transport

end TauCeti
