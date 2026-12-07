/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Injective finitely generated modules

A monomorphism of finitely generated modules is an injective linear map, so the inclusion of
`FGModuleCat R` into `ModuleCat R` preserves monomorphisms. Consequently, a finitely generated
module that is injective as a module is an injective object of `FGModuleCat R`. Over a left
Noetherian ring the converse holds by Baer's criterion, since the ideals are finitely generated.

## Main results

* `FGModuleCat.injective_of_moduleInjective`: an injective module that is finitely generated is an
  injective object of `FGModuleCat R`.
* `FGModuleCat.moduleInjective_of_injective`: over a left Noetherian ring, an injective object of
  `FGModuleCat R` is an injective module.
* `FGModuleCat.injective_obj_iff`: over a left Noetherian ring, a finitely generated module is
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

/-- **Baer's criterion in `FGModuleCat R`.** Over a left Noetherian ring, an injective object among
the finitely generated modules is an injective `R`-module: the ideals of `R` are finitely
generated, so `FGModuleCat R` contains the inclusions that Baer's criterion tests. The smallness
hypothesis holds automatically when the modules live in a universe containing `R`. -/
theorem moduleInjective_of_injective [IsNoetherianRing R] [Small.{v} R] (X : FGModuleCat.{v} R)
    [Injective X] : Module.Injective R X := by
  refine Module.Baer.injective fun I g ↦ ?_
  let eI := Shrink.linearEquiv.{v} R I
  let eR := Shrink.linearEquiv.{v} R R
  have : Module.Finite R (Shrink.{v} I) := Module.Finite.equiv eI.symm
  have : Module.Finite R (Shrink.{v} R) := Module.Finite.equiv eR.symm
  -- The inclusion of the ideal, between finitely generated modules in the universe of `X`.
  let i : of R (Shrink.{v} I) ⟶ of R (Shrink.{v} R) :=
    ofHom (eR.symm.toLinearMap ∘ₗ I.subtype ∘ₗ eI.toLinearMap)
  have : Mono i := ConcreteCategory.mono_of_injective i
    (eR.symm.injective.comp (Subtype.val_injective.comp eI.injective))
  have h := Injective.comp_factorThru (ofHom (g ∘ₗ eI.toLinearMap)) i
  refine ⟨(Injective.factorThru (ofHom (g ∘ₗ eI.toLinearMap)) i).hom.hom ∘ₗ eR.symm.toLinearMap,
    fun x hx ↦ ?_⟩
  simpa [i, -Injective.comp_factorThru] using congrArg (fun φ ↦ φ.hom.hom (eI.symm ⟨x, hx⟩)) h

/-- Over a left Noetherian ring, a finitely generated module is injective among all modules exactly
when it is an injective object of `FGModuleCat R`. -/
theorem injective_obj_iff [IsNoetherianRing R] [Small.{v} R] (X : FGModuleCat.{v} R) :
    Injective X.obj ↔ Injective X :=
  (Module.injective_iff_injective_object R X).symm.trans
    ⟨fun _ ↦ injective_of_moduleInjective X, fun _ ↦ moduleInjective_of_injective X⟩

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
