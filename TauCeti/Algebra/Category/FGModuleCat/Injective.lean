/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import TauCeti.CategoryTheory.Injective.Envelope
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.EssentialQuotient
import TauCeti.CategoryTheory.Abelian.Injective.Basic
import TauCeti.CategoryTheory.IrreducibleMorphism

/-!
# Injective finitely generated modules

A monomorphism of finitely generated modules is an injective linear map, so the inclusion of
`FGModuleCat R` into `ModuleCat R` preserves monomorphisms. Consequently, a finitely generated
module that is injective as a module is an injective object of `FGModuleCat R`. Conversely,
an injective object of `FGModuleCat R` has no proper essential extension, since adjoining even
one new element would give a proper essential extension among finitely generated modules.

## Main results

* `FGModuleCat.injective_of_moduleInjective`: an injective module that is finitely generated is an
  injective object of `FGModuleCat R`.
* `FGModuleCat.moduleInjective_of_injective`: an injective object of
  `FGModuleCat R` is an injective module.
* `FGModuleCat.isEssentialMono_hom_iff`: the inclusion of finitely generated modules preserves
  and reflects essential monomorphisms.
* `FGModuleCat.injective_obj_iff`: a finitely generated module is
  injective in `ModuleCat R` exactly when it is injective in `FGModuleCat R`.
* `FGModuleCat.exists_smul_eq_of_injective`: an injective object of `FGModuleCat R` is divisible
  by every right non-zero-divisor of `R`.
* `FGModuleCat.subsingleton_of_injective_of_not_isField`: over a domain that is not a field, such
  as `ℤ`, every injective object of `FGModuleCat R` is zero: it is divisible, and by Nakayama's
  lemma it is killed by a nonzero element.
-/

public section

namespace FGModuleCat

open CategoryTheory

universe u v

variable {R : Type u} [Ring R]

/-- A finitely generated injective module is an injective object of `FGModuleCat R`. -/
theorem injective_of_moduleInjective (X : FGModuleCat.{v} R)
    [Module.Injective R X] : Injective X :=
  (ModuleCat.isFG.{v} R).ι.injective_of_map_injective
    ((Module.injective_iff_injective_object R X).mp inferInstance)

/-- Essential monomorphisms between finitely generated modules agree in the finite
and ambient module categories. -/
@[simp]
theorem isEssentialMono_hom_iff {X Y : FGModuleCat.{v} R} (f : X ⟶ Y) :
    TauCeti.IsEssentialMono f.hom ↔ TauCeti.IsEssentialMono f := by
  let F := (ModuleCat.isFG.{v} R).ι
  refine ⟨fun h ↦ ⟨(F.mono_map_iff_mono f).1 h.mono, fun g hg ↦ ?_⟩,
    fun h ↦ ⟨(F.mono_map_iff_mono f).2 h.mono, fun {Z} g hg ↦ ?_⟩⟩
  · exact (F.mono_map_iff_mono g).1 (h.mono_of_mono_comp g.hom (F.map_mono (f ≫ g)))
  · have : Module.Finite R Y.obj := Y.property
    let p : Y ⟶ of R (LinearMap.range g.hom) := ofHom g.hom.rangeRestrict
    have hp : Mono (f ≫ p) := by
      rw [mono_iff_injective]
      exact (LinearMap.injective_codRestrict_iff _).mpr ((ModuleCat.mono_iff_injective _).mp hg)
    rw [ModuleCat.mono_iff_injective]
    exact g.hom.injective_rangeRestrict_iff.mp
      ((mono_iff_injective p).mp (h.mono_of_mono_comp p hp))

/-- A finitely generated module is injective among all modules exactly when it is an
injective object of `FGModuleCat R`. -/
@[simp]
theorem injective_obj_iff (X : FGModuleCat.{v} R) : Injective X.obj ↔ Injective X := by
  let F := (ModuleCat.isFG.{v} R).ι
  refine ⟨F.injective_of_map_injective, fun hX ↦
    (TauCeti.injective_iff_forall_isSplitMono _).mpr fun Y f _ ↦ ?_⟩
  -- It suffices to split the embedding after making it essential in a quotient.
  obtain ⟨Q, q, _, hq⟩ := ModuleCat.exists_epi_isEssentialMono_comp f
  have := hq.mono
  have : Epi (f ≫ q) := by
    obtain ⟨hi, he⟩ := (ModuleCat.isEssentialMono_iff _).mp hq
    let i := (f ≫ q).hom
    have : Module.Finite R X.obj := X.property
    refine (ModuleCat.epi_iff_surjective _).mpr fun y ↦ ?_
    -- The restriction to the image plus R y is both split and essential.
    let N := LinearMap.range i ⊔ Submodule.span R {y}
    let r := i.codRestrict N fun x ↦ Submodule.mem_sup_left (LinearMap.mem_range_self i x)
    let j : X ⟶ of R N := ofHom r
    have hj : TauCeti.IsEssentialMono j.hom := by
      have hr : TauCeti.IsEssential (LinearMap.range r) := by
        rw [LinearMap.range_codRestrict]
        exact he.comap N.subtype
      exact (ModuleCat.isEssentialMono_iff _).mpr
        ⟨(LinearMap.injective_codRestrict_iff _).mpr hi, hr⟩
    have : IsIso j := ((isEssentialMono_hom_iff j).mp hj).isIso_of_injective_source
    obtain ⟨x, hx⟩ := (epi_iff_surjective j).mp inferInstance
      ⟨y, Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  have := isIso_of_mono_of_epi (f ≫ q)
  exact TauCeti.isSplitMono_of_isSplitMono_comp f q

/-- The inclusion of finitely generated modules into all modules preserves injectives. -/
instance :
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).PreservesInjectiveObjects :=
  ⟨fun {X} hX ↦ (injective_obj_iff X).2 hX⟩

/-- An injective object among finitely generated modules is an injective `R`-module. -/
theorem moduleInjective_of_injective (X : FGModuleCat.{v} R) [Injective X] :
    Module.Injective R X :=
  (Module.injective_iff_injective_object R X).mpr ((injective_obj_iff X).mpr inferInstance)

end FGModuleCat

namespace FGModuleCat

open CategoryTheory

universe u

/-- **An injective object of `mod R` is divisible by every right non-zero-divisor** of a ring
`R`: every element is a multiple of `n` whenever right multiplication by `n` on `R` is
injective. -/
theorem exists_smul_eq_of_injective {R : Type u} [Ring R]
    (I : FGModuleCat.{u} R) [Injective I] {n : R} (hn : n ∈ nonZeroDivisorsRight R) (x : I) :
    ∃ y : I, n • y = x := by
  -- Extend `1 ↦ x` along the monomorphism `· * n : R ⟶ R` and evaluate at `1`.
  let m : FGModuleCat.of R R ⟶ FGModuleCat.of R R := FGModuleCat.ofHom (LinearMap.mulRight R n)
  have : Mono m := (ObjectProperty.ι _).mono_of_mono_map ((ModuleCat.mono_iff_injective _).2
    fun a b h ↦ (mul_cancel_right_mem_nonZeroDivisorsRight hn).1 h)
  let g : FGModuleCat.of R R ⟶ I := FGModuleCat.ofHom (LinearMap.toSpanSingleton R I x)
  refine ⟨(Injective.factorThru g m).hom.hom 1, ?_⟩
  -- `n • 1 = 1 * n` is `m 1`, by the definition of `m` as
  -- `FGModuleCat.ofHom (LinearMap.mulRight R n)`.
  rw [← LinearMap.map_smul, smul_eq_mul, mul_one, ← one_mul n]
  exact congr(($(Injective.comp_factorThru g m)).hom.hom 1).trans
    (LinearMap.toSpanSingleton_apply_one R I x)

section Domain

variable {R : Type u} [CommRing R] [IsDomain R]

/-- **`mod R` has no nonzero injective object** when `R` is a domain that is not a field, such as
`ℤ`. -/
theorem subsingleton_of_injective_of_not_isField (hR : ¬ IsField R)
    (I : FGModuleCat.{u} R) [Injective I] : Subsingleton I := by
  have hdiv (n : R) (hn : n ≠ 0) (x : I) : ∃ y : I, n • y = x :=
    exists_smul_eq_of_injective I
      ((mem_nonZeroDivisorsRight_iff _).2 fun a ha ↦ (mul_eq_zero.1 ha).resolve_right hn) x
  obtain ⟨p, hp₀, hpu⟩ : ∃ p : R, p ≠ 0 ∧ ¬ IsUnit p := by
    by_contra! h
    exact hR ⟨exists_pair_ne R, mul_comm, fun hp ↦ (h _ hp).exists_right_inv⟩
  -- By Nakayama's lemma, `I = p I` is killed by some `r ≡ 1 mod p`, which is nonzero as `p` is
  -- not a unit; and every element of `I` is a multiple of `r`.
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {p}) (⊤ : Submodule R I) Module.Finite.fg_top fun x _ ↦ by
      obtain ⟨y, rfl⟩ := hdiv p hp₀ x
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self p) Submodule.mem_top
  have hr' : r ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hr
    exact hpu (.of_mul_eq_one (-c) (by linear_combination -hc))
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hdiv r hr' a
  obtain ⟨z, rfl⟩ := hdiv r hr' b
  rw [hr0 y trivial, hr0 z trivial]

end Domain

end FGModuleCat
