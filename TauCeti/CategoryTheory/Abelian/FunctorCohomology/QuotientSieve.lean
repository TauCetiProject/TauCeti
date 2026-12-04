/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Subfunctor.Representable
import TauCeti.Algebra.Category.Grp.Adjunctions
import TauCeti.Algebra.Homology.Ext.EquivFor

/-!
# Quotient sieves cut out by a map to an acyclic object

Given a functor `φ : C' ⥤ C`, corepresentable functors `H_A : C' ⥤ Type w` (corepresented by `A`)
and `H_b : C ⥤ Type w` (corepresented by `b`), and a morphism `q : φ.obj A ⟶ b`, consider a
subfunctor (sieve) `R : Subfunctor H_A` cut out by factoring through `q` along `φ`: a morphism
`f : A ⟶ d` belongs to `R` if and only if `φ.map f` factors (uniquely) through `q`.

Using `CategoryTheory.Subfunctor.quotientSieveIso`, which identifies `φ ⋙ H_b ≅ R.toFunctor` when
`φ` is full and faithful, we prove for a coefficient functor `F : C ⥤ AddCommGrpCat.{w}`:

* If sections of `F` at `b` are detected by restriction along `φ` (in particular, if the degree-0
  comparison map `Functor.extComparison` at `ℤ[H_b]` is injective), then any section
  `x : F.obj (φ.obj A)` vanishing along every morphism in `R` satisfies `F.map q x = 0`
  (`CategoryTheory.Subfunctor.map_eq_zero_of_quotientSieve`,
  `CategoryTheory.Subfunctor.map_eq_zero_of_extComparison_injective`).
* If `F.map q` is surjective and `ℤ[φ ⋙ H_b]` has surjective restriction from `F.obj b` in degree 0
  and vanishing higher `Ext` into `φ ⋙ F` (in particular, if the comparison maps
  `Functor.extComparison` at `ℤ[H_b]` are surjective in all degrees), then restriction along `R.ι`
  induces a surjection `Extⁿ(ℤ[H_A], φ ⋙ F) → Extⁿ(ℤ[R], φ ⋙ F)` in every degree `n`
  (`CategoryTheory.Subfunctor.precomp_whiskerRight_ι_surjective_of_quotientSieve`,
  `CategoryTheory.Subfunctor.precomp_whiskerRight_ι_surjective_of_extComparison_surjective`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/TorsionTheories.lean` (declarations
  `New.Variety.surjective_restrict_of_quotient_sieve`,
  `New.Variety.map_eq_zero_of_dies_along_quotient_sieve`,
  `New.Variety.surjective_and_map_eq_zero_of_quotient_sieve`); Apache 2.0, Copyright 2026
  Anthropic, PBC. Generalized from `ULift (Hom A -)` and `IsAcyclicAt` to arbitrary
  `CorepresentableBy` functors and sharp injectivity/surjectivity hypotheses on
  `CategoryTheory.Functor.extComparison`.
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace CategoryTheory.Functor

/-- For a full functor `φ : C' ⥤ C` and `F : C ⥤ AddCommGrpCat.{w}`, evaluating `φ ⋙ F` on
`φ.preimage (q ≫ g)` factors as `F.map g (F.map q x)`. -/
theorem map_preimage_comp_apply {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    (φ : C' ⥤ C) [φ.Full] {A : C'} {b : C} (q : φ.obj A ⟶ b) {F : C ⥤ AddCommGrpCat.{w}}
    {d : C'} (g : b ⟶ φ.obj d) (x : F.obj (φ.obj A)) :
    (φ ⋙ F).map (φ.preimage (q ≫ g)) x = F.map g (F.map q x) := by
  simp only [Functor.comp_map, φ.map_preimage, Functor.map_comp,
    AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]

end CategoryTheory.Functor

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
  {H_A : C' ⥤ Type w} {A : C'} (e_A : H_A.CorepresentableBy A)
  {H_b : C ⥤ Type w} {b : C} (e_b : H_b.CorepresentableBy b)
  (R : Subfunctor H_A) (q : φ.obj A ⟶ b)

/-- Pulling back the free-abelian morphism corresponding to `x : F.obj (φ.obj A)` along
`R.quotientSieveIso` and `R.ι` yields the restriction along `φ` of the morphism corresponding to
`F.map q x : F.obj b`. -/
theorem quotientSieveIso_hom_comp_freeHomAddEquiv_symm [φ.Full] [φ.Faithful]
    {F : C ⥤ AddCommGrpCat.{w}}
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (x : F.obj (φ.obj A)) :
    Functor.whiskerRight (R.quotientSieveIso φ e_A e_b q h_factor h_mem).hom AddCommGrpCat.free ≫
      Functor.whiskerRight R.ι AddCommGrpCat.free ≫
      (e_A.freeHomAddEquiv (φ ⋙ F)).symm x =
    φ.whiskerLeft ((e_b.freeHomAddEquiv F).symm (F.map q x)) := by
  ext d : 2
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  refine AddCommGrpCat.free_hom_ext fun g ↦ ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  rw [AddCommGrpCat.free_map_apply]
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  rw [AddCommGrpCat.free_map_apply]
  simp only [ι_app, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, quotientSieveIso_hom_app_apply]
  rw [AddCommGrpCat.freeMk_eq_of, AddCommGrpCat.freeMk_eq_of,
    e_A.freeHomAddEquiv_symm_apply_app_of, Equiv.symm_apply_apply,
    e_b.freeHomAddEquiv_symm_apply_app_of, φ.map_preimage_comp_apply]

/-- If `φ : C' ⥤ C` is full, `R : Subfunctor H_A` contains every morphism `f : A ⟶ d` whose image
`φ.map f` factors through `q : φ.obj A ⟶ b`, and sections of `F` at `b` are determined by their
restrictions along `φ`, then any section `x : F.obj (φ.obj A)` vanishing along every morphism in `R`
satisfies `F.map q x = 0`. -/
theorem map_eq_zero_of_quotientSieve [φ.Full] {F : C ⥤ AddCommGrpCat.{w}}
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (h_inj : Function.Injective fun x : F.obj b ↦ φ.whiskerLeft ((e_b.freeHomAddEquiv F).symm x))
    (x : F.obj (φ.obj A))
    (h_dies : ∀ (d : C') (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d → (φ ⋙ F).map f x = 0) :
    F.map q x = 0 := by
  refine h_inj ?_
  ext d : 2
  simp only [Functor.whiskerLeft_app]
  refine AddCommGrpCat.free_hom_ext fun g ↦ ?_
  rw [AddCommGrpCat.freeMk_eq_of, e_b.freeHomAddEquiv_symm_apply_app_of,
    e_b.freeHomAddEquiv_symm_apply_app_of, map_zero, ← φ.map_preimage_comp_apply]
  exact h_dies d (φ.preimage (q ≫ e_b.homEquiv.symm g)) (h_mem _ _ (φ.map_preimage _).symm)

/-- If `φ : C' ⥤ C` is full and faithful, `R : Subfunctor H_A` is cut out uniquely by factoring
through `q : φ.obj A ⟶ b`, every map `ℤ[φ ⋙ H_b] ⟶ φ ⋙ F` comes from a section of `F` at `b`,
higher `Ext` groups of `ℤ[φ ⋙ H_b]` into `φ ⋙ F` vanish, and `F.map q` is surjective, then
restriction `Extⁿ(ℤ[H_A], φ ⋙ F) → Extⁿ(ℤ[R], φ ⋙ F)` is surjective in every degree `n`. -/
theorem precomp_whiskerRight_ι_surjective_of_quotientSieve [φ.Full] [φ.Faithful]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] {F : C ⥤ AddCommGrpCat.{w}}
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (h_surj : Function.Surjective fun x : F.obj b ↦ φ.whiskerLeft ((e_b.freeHomAddEquiv F).symm x))
    (h_vanish : ∀ n : ℕ, Subsingleton (Ext.{t'} ((φ ⋙ H_b) ⋙ AddCommGrpCat.free) (φ ⋙ F) (n + 1)))
    (h_onto : Function.Surjective (F.map q)) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ (Functor.whiskerRight R.ι AddCommGrpCat.free)).precomp
      (φ ⋙ F) (zero_add n)) := by
  let v := (R.quotientSieveIso φ e_A e_b q h_factor h_mem).hom
  refine (Function.Surjective.of_comp_iff'
    ((isExtEquivFor_of_isIso (Functor.whiskerRight v AddCommGrpCat.free)).bijective n) _).mp ?_
  cases n with
  | zero =>
    intro y
    obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective y
    obtain ⟨z, hz⟩ := h_surj f
    obtain ⟨x, hx⟩ := h_onto z
    refine ⟨Ext.mk₀ ((e_A.freeHomAddEquiv (φ ⋙ F)).symm x), ?_⟩
    have h_maps : Functor.whiskerRight v AddCommGrpCat.free ≫
        Functor.whiskerRight R.ι AddCommGrpCat.free ≫
        (e_A.freeHomAddEquiv (φ ⋙ F)).symm x = f := by
      rw [← hz, ← hx]
      exact R.quotientSieveIso_hom_comp_freeHomAddEquiv_symm φ e_A e_b q h_factor h_mem x
    simp only [Function.comp_apply, Ext.precomp, Ext.bilinearComp_apply_apply, Ext.mk₀_comp_mk₀]
    exact (congrArg Ext.mk₀ h_maps).trans (Ext.addEquiv₀_symm_apply f).symm
  | succ n =>
    have := h_vanish n
    exact Function.surjective_to_subsingleton _

include e_b in
/-- Corollary of `Subfunctor.map_eq_zero_of_quotientSieve` when the degree-0 comparison map
`Functor.extComparison` at `ℤ[H_b]` is injective. -/
theorem map_eq_zero_of_extComparison_injective [φ.Full]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}}
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (h_inj0 : Function.Injective (Functor.extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ (H_b ⋙ AddCommGrpCat.free))) 0))
    (x : F.obj (φ.obj A))
    (h_dies : ∀ (d : C') (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d → (φ ⋙ F).map f x = 0) :
    F.map q x = 0 := by
  refine R.map_eq_zero_of_quotientSieve φ e_A e_b q h_mem ?_ x h_dies
  intro x₁ x₂ h
  have h0 : Functor.extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ (H_b ⋙ AddCommGrpCat.free))) 0 (Ext.mk₀ ((e_b.freeHomAddEquiv F).symm x₁)) =
      Functor.extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ (H_b ⋙ AddCommGrpCat.free))) 0 (Ext.mk₀ ((e_b.freeHomAddEquiv F).symm x₂)) := by
    rw [Functor.extComparison_id_mk₀, Functor.extComparison_id_mk₀]
    exact congrArg Ext.mk₀ h
  exact (e_b.freeHomAddEquiv F).symm.injective
    (Ext.addEquiv₀.symm.injective (by simpa only [Ext.addEquiv₀_symm_apply] using h_inj0 h0))

include e_b in
/-- Corollary of `Subfunctor.precomp_whiskerRight_ι_surjective_of_quotientSieve` when the
comparison maps `Functor.extComparison` at `ℤ[H_b]` are surjective in every degree. -/
theorem precomp_whiskerRight_ι_surjective_of_extComparison_surjective
    [φ.Full] [φ.Faithful]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}}
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (h_surj : ∀ m : ℕ, Function.Surjective (Functor.extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ (H_b ⋙ AddCommGrpCat.free))) m))
    (h_onto : Function.Surjective (F.map q)) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ (Functor.whiskerRight R.ι AddCommGrpCat.free)).precomp
      (φ ⋙ F) (zero_add n)) := by
  have : H_b.IsCorepresentable := ⟨b, ⟨e_b⟩⟩
  refine R.precomp_whiskerRight_ι_surjective_of_quotientSieve φ e_A e_b q h_factor h_mem
    ?_ ?_ h_onto n
  · intro f
    obtain ⟨y, hy⟩ := h_surj 0 (Ext.mk₀ f)
    obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective y
    refine ⟨e_b.freeHomAddEquiv F g, ?_⟩
    dsimp only
    rw [AddEquiv.symm_apply_apply]
    apply Ext.addEquiv₀.symm.injective
    rw [Ext.addEquiv₀_symm_apply, Functor.extComparison_id_mk₀] at hy
    simpa only [Ext.addEquiv₀_symm_apply] using hy
  · intro m
    have := Ext.subsingleton_of_projective.{t} (H_b ⋙ AddCommGrpCat.free) F m
    exact (h_surj (m + 1)).subsingleton

end CategoryTheory.Subfunctor
