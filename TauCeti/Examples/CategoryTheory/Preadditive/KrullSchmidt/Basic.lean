/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.NonLocalRing
public import TauCeti.Algebra.Category.FGModuleCat.End
public import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
public import TauCeti.Algebra.Category.ModuleCat.Indecomposable
public import TauCeti.Algebra.Category.FGModuleCat.Residue.Indecomposable
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.LocalRing.Length
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
public import TauCeti.Data.ZMod.LocalRing
public import TauCeti.Data.ZMod.Nilpotent
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.Projective
public import TauCeti.RingTheory.KrullSchmidt.Ideal

/-!
# Tests: Krull-Schmidt categories on `ℤ/p²ℤ`, `ℤ` and `ℤ[√-5]`

These checks exercise the Krull-Schmidt property and uniqueness of decompositions.

* For a prime `p`, `mod (ℤ/p²ℤ)` is Krull-Schmidt. Its indecomposables are `ℤ/p²ℤ`, of length
  `2`, and the residue field `ℤ/pℤ`, of length `1`. The decompositions `ℤ/pℤ ⊞ ℤ/p²ℤ` and
  `ℤ/p²ℤ ⊞ ℤ/p²ℤ` are not isomorphic, since their lengths `3` and `4` differ.
* `ℤ` is an indecomposable `ℤ`-module whose endomorphism ring `ℤ` is not local. So Fitting's lemma
  needs its Artinian hypothesis, and finitely generated abelian groups do not form a
  Krull-Schmidt category.
* A category whose objects are all zero, such as the category with one object and one morphism, is
  Krull-Schmidt: every object is the empty biproduct.
* Without local endomorphism rings uniqueness fails: over `A = ℤ[√-5]`, the ideal
  `𝔭 = (2, 1 + √-5)` is an indecomposable projective module that is not free, `A` is
  indecomposable, and `𝔭 ⊕ 𝔭 ≅ A ⊕ A`.

## References

* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015), 535-549,
  §4.
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing

namespace TauCeti

section ZModPrimeSq

variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)

/-- `mod (ℤ/p²ℤ)` is Krull-Schmidt. -/
example : IsKrullSchmidt (FGModuleCat.{0} R) := inferInstance

/-- The indecomposables of `mod (ℤ/p²ℤ)` are `ℤ/p²ℤ` and the residue field `ℤ/pℤ`. -/
example (M : FGModuleCat.{0} R) :
    Indecomposable M ↔ Nonempty (M ≅ FGModuleCat.of R R) ∨ Nonempty (M ≅ residueFG R) :=
  indecomposable_iff_nonempty_iso_regular_or_residueFG (ZMod.maximalIdeal_prime_pow_eq_span p 2)
    (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le p le_rfl) M

/-- The two indecomposables `ℤ/p²ℤ` and `ℤ/pℤ` of `mod (ℤ/p²ℤ)` have lengths `2` and `1`. -/
example : Module.length R R = 2 ∧ Module.length R (residueFG R).obj = 1 :=
  ⟨length_self_eq_two_of_maximalIdeal_eq_span (ZMod.maximalIdeal_prime_pow_eq_span p 2)
    (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le p le_rfl)
    (ZMod.natCast_self_pow_ne_zero (Fact.out : p.Prime).one_lt one_lt_two),
    Ideal.length_quotient_eq_one _⟩

/-- The decompositions `ℤ/pℤ ⊞ ℤ/p²ℤ` and `ℤ/p²ℤ ⊞ ℤ/p²ℤ` are not isomorphic: their lengths are
`1 + 2` and `2 + 2`. -/
example : IsEmpty (residueFG R ⊞ FGModuleCat.of R R ≅ FGModuleCat.of R R ⊞ FGModuleCat.of R R) := by
  refine ⟨fun e ↦ ?_⟩
  have h := (FGModuleCat.isoToLinearEquiv ((FGModuleCat.biprodIsoProd _ _).symm ≪≫ e ≪≫
    FGModuleCat.biprodIsoProd _ _)).length_eq
  have h2 : Module.length R R = 2 :=
    length_self_eq_two_of_maximalIdeal_eq_span (ZMod.maximalIdeal_prime_pow_eq_span p 2)
      (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le p le_rfl)
      (ZMod.natCast_self_pow_ne_zero (Fact.out : p.Prime).one_lt one_lt_two)
  rw [Module.length_prod, Module.length_prod, Ideal.length_quotient_eq_one] at h
  simp only [FGModuleCat.of_carrier, h2] at h
  norm_num at h

end ZModPrimeSq

section Int

/-- `ℤ` is an indecomposable `ℤ`-module. -/
theorem indecomposable_fgModuleCat_int : Indecomposable (FGModuleCat.of ℤ ℤ) :=
  (FGModuleCat.indecomposable_obj_iff _).1 <|
    (indecomposable_iff_isIndecomposableModule _).2 <|
      isIndecomposableModule_self_of_isDomain ℤ

/-- The endomorphism ring `ℤ` of the `ℤ`-module `ℤ` is not local. -/
theorem not_isLocalRing_end_fgModuleCat_int : ¬ IsLocalRing (End (FGModuleCat.of ℤ ℤ)) :=
  fun _ ↦ not_isLocalRing_def (R := ℤ) (a := 3) (b := -2) (by decide) (by decide) (by norm_num) <|
    IsLocalRing.of_surjective' (((FGModuleCat.endRingEquiv (FGModuleCat.of ℤ ℤ)).trans
      (RingEquiv.moduleEndSelf ℤ).symm).trans (RingEquiv.toOpposite ℤ).symm).toRingHom
      (RingEquiv.surjective _)

/-- `ℤ` is an indecomposable `ℤ`-module whose endomorphism ring `ℤ` is not local. -/
example : Indecomposable (FGModuleCat.of ℤ ℤ) ∧ ¬ IsLocalRing (End (FGModuleCat.of ℤ ℤ)) :=
  ⟨indecomposable_fgModuleCat_int, not_isLocalRing_end_fgModuleCat_int⟩

/-- Finitely generated abelian groups do not form a Krull-Schmidt category. -/
example : ¬ IsKrullSchmidt (FGModuleCat.{0} ℤ) := fun _ ↦
  not_isLocalRing_end_fgModuleCat_int
    ((IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).1 indecomposable_fgModuleCat_int)

end Int

section SqrtNegFive

open NumberField.SqrtNegFive

local notation "A" => QuadraticAlgebra ℤ (-5) 0

/-- **Uniqueness fails without local endomorphism rings**: over `A = ℤ[√-5]`, the ideal
`𝔭 = (2, 1 + √-5)` is an indecomposable projective module that is not free, `A` is indecomposable,
and yet `𝔭 ⊕ 𝔭 ≅ A ⊕ A`. -/
example : IsIndecomposableModule A primeAboveTwo ∧ Module.Projective A primeAboveTwo ∧
    ¬ Module.Free A primeAboveTwo ∧ IsIndecomposableModule A A ∧
    Nonempty ((primeAboveTwo × primeAboveTwo) ≃ₗ[A] A × A) := by
  have hind := Ideal.isIndecomposableModule_of_ne_bot primeAboveTwo.ne_bot
  refine ⟨hind, inferInstance, fun _ ↦ ?_, isIndecomposableModule_self_of_isDomain A,
    ⟨primeAboveTwo.prodEquiv.symm.trans (LinearEquiv.finTwoArrow A A)⟩⟩
  obtain ⟨e⟩ := hind.nonempty_linearEquiv_of_free
  refine primeAboveTwo.not_isPrincipal ⟨⟨(e.symm 1 : A), le_antisymm (fun x hx ↦ ?_) ?_⟩⟩
  · refine Ideal.mem_span_singleton'.2 ⟨e ⟨x, hx⟩, ?_⟩
    have := congrArg Subtype.val (e.symm.map_smul (e ⟨x, hx⟩) 1)
    simpa using this.symm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact (e.symm 1).property

end SqrtNegFive

section Zero

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

/-- A category all of whose objects are zero, such as the category with one object and one
morphism, is Krull-Schmidt: each object is the empty biproduct. -/
example (h : ∀ X : C, IsZero X) : IsKrullSchmidt C :=
  ⟨fun X ↦ ⟨0, isEmptyElim, isEmptyElim, ⟨(h X).iso (h _)⟩⟩⟩

end Zero

end TauCeti
