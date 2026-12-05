/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.IsFinite
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Category.Grp.Projective
public import TauCeti.CategoryTheory.Exact.Projective
public import TauCeti.CategoryTheory.Exact.YonedaExt.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.YonedaExt.Projective
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Self-extensions of `ℤ/2ℤ` among finite abelian groups

Finite abelian groups form a Serre class of abelian groups (`AddCommGrpCat.isFinite`), so they
carry the exact structure induced from the abelian exact structure of `AddCommGrpCat`. For this
exact category, `Ext¹(ℤ/2ℤ, ℤ/2ℤ)` has exactly two elements: the split class and the class of
`0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`.

The count is computed in all abelian groups, through
`TauCeti.ExactStructure.fullSubcategoryExt1Equiv`. There `0 → ℤ → ℤ → ℤ/2ℤ → 0`, with
multiplication by `2` and then reduction, has projective middle term, so `Ext¹(ℤ/2ℤ, ℤ/2ℤ)` is the
cokernel of `Hom(ℤ, ℤ/2ℤ) → Hom(ℤ, ℤ/2ℤ)`, precomposition with `2`
(`TauCeti.ExactStructure.Extension.homQuotientEquivExt1OfIsProjective`). This map is zero, and
`Hom(ℤ, ℤ/2ℤ) = ℤ/2ℤ`.
-/

public section

namespace TauCeti.Examples.FiniteAbelianGroupExt

open CategoryTheory Limits ExactStructure

/-! ### The exact category of finite abelian groups -/

/-- Finite abelian groups are closed under extensions. -/
theorem isExtensionClosed_isFinite :
    (ExactStructure.abelian AddCommGrpCat.{0}).IsExtensionClosed AddCommGrpCat.isFinite :=
  (isExtensionClosed_abelian_iff _).2 inferInstance

instance : AddCommGrpCat.isFinite.{0}.IsClosedUnderBinaryProducts :=
  AddCommGrpCat.isFinite.isClosedUnderBinaryProducts_of_isClosedUnderExtensions

/-- The exact category of finite abelian groups, with the conflations the short exact
sequences. -/
noncomputable abbrev finiteAbelian : ExactStructure AddCommGrpCat.isFinite.{0}.FullSubcategory :=
  (ExactStructure.abelian AddCommGrpCat).fullSubcategory _ isExtensionClosed_isFinite

/-- `ℤ/2ℤ`, as a finite abelian group. -/
abbrev zmodTwo : AddCommGrpCat.isFinite.{0}.FullSubcategory :=
  ⟨AddCommGrpCat.of (ZMod 2),
    (AddCommGrpCat.prop_isFinite_iff _).2 (inferInstanceAs (Finite (ZMod 2)))⟩

/-! ### The computation in all abelian groups -/

/-- `ℤ` is a projective abelian group. -/
instance : Projective (AddCommGrpCat.of ℤ) :=
  Projective.of_iso (AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of (ULift.{0} ℤ))
    (Y := AddCommGrpCat.of ℤ) AddEquiv.ulift) inferInstance

/-- Multiplication by `2` on `ℤ`. -/
noncomputable abbrev twoMul : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom (zmultiplesHom ℤ 2)

/-- Reduction modulo `2`. -/
abbrev reduce : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 2) :=
  AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))

/-- Doubling kills `ℤ/2ℤ`. -/
private theorem zsmul_two_zmod_two (x : ZMod 2) : (2 : ℤ) • x = 0 := by
  fin_cases x <;> decide

/-- Every map `ℤ → ℤ/2ℤ` kills `2`. -/
theorem twoMul_comp_eq_zero (u : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 2)) :
    twoMul ≫ u = 0 := AddCommGrpCat.ext fun n ↦ by
  suffices h : u.hom (n * 2) = 0 by simpa using h
  rw [mul_comm, ← smul_eq_mul, map_zsmul, zsmul_two_zmod_two]

/-- `0 → ℤ → ℤ → ℤ/2ℤ → 0`, multiplication by `2` and reduction, is short exact. -/
theorem shortExact_twoMul_reduce :
    (ShortComplex.mk twoMul reduce (twoMul_comp_eq_zero reduce)).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((ShortComplex.ab_exact_iff _).2 fun x hx ↦ by
      obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
      exact ⟨c, by simp [mul_comm]⟩)
    ((AddCommGrpCat.mono_iff_injective _).2 fun a b h ↦ by simpa using h)
    ((AddCommGrpCat.epi_iff_surjective _).2 fun x ↦ by
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective (n := 2) x
      exact ⟨n, by simp⟩)

/-- `0 → ℤ → ℤ → ℤ/2ℤ → 0`, as an extension. -/
@[expose] noncomputable def intExtension : (ExactStructure.abelian AddCommGrpCat.{0}).Extension
    (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of ℤ) where
  obj := AddCommGrpCat.of ℤ
  f := twoMul
  g := reduce
  zero := twoMul_comp_eq_zero reduce
  conflation := (abelian_conflation _).2 shortExact_twoMul_reduce

/-- Precomposition with multiplication by `2` is zero on `Hom(ℤ, ℤ/2ℤ)`. -/
private theorem range_leftComp_intExtension_f :
    LinearMap.range (Linear.leftComp ℤ (AddCommGrpCat.of (ZMod 2)) intExtension.f) = ⊥ :=
  LinearMap.range_eq_bot.2 <| LinearMap.ext fun u ↦ twoMul_comp_eq_zero u

/-- `Ext¹(ℤ/2ℤ, ℤ/2ℤ) = ℤ/2ℤ` among all abelian groups. -/
noncomputable def ambientExt1Equiv :
    (ExactStructure.abelian AddCommGrpCat.{0}).Ext1 (AddCommGrpCat.of (ZMod 2))
      (AddCommGrpCat.of (ZMod 2)) ≃ ZMod 2 :=
  (intExtension.homQuotientEquivExt1OfIsProjective
    ((abelian_isProjective_iff _).2 (inferInstanceAs (Projective (AddCommGrpCat.of ℤ)))) ℤ
    _).symm.toEquiv.trans <|
    (Submodule.quotEquivOfEqBot _ range_leftComp_intExtension_f).toEquiv.trans <|
      (⟨fun u ↦ u.hom, AddCommGrpCat.ofHom, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        (AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 2)) ≃ (ℤ →+ ZMod 2)).trans
        (zmultiplesHom (ZMod 2)).symm

/-! ### The extension `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0` -/

/-- Doubling, `ℤ/2ℤ → ℤ/4ℤ`. -/
def double : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * (x.val : ZMod 4)
  map_zero' := rfl
  map_add' := by decide

/-- `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`, doubling and reduction, among all abelian groups. -/
@[expose] noncomputable def zmodFourAmbient : (ExactStructure.abelian AddCommGrpCat.{0}).Extension
    (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2)) where
  obj := AddCommGrpCat.of (ZMod 4)
  f := AddCommGrpCat.ofHom double
  g := AddCommGrpCat.ofHom (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  zero := AddCommGrpCat.ext fun x ↦ by revert x; decide
  conflation := (abelian_conflation _).2 <| ShortComplex.ShortExact.mk'
    ((ShortComplex.ab_exact_iff _).2 (by decide))
    ((AddCommGrpCat.mono_iff_injective _).2 (by decide))
    ((AddCommGrpCat.epi_iff_surjective _).2 (by decide))

/-- `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`, as an extension of finite abelian groups. -/
noncomputable abbrev zmodFourExtension : finiteAbelian.Extension zmodTwo zmodTwo :=
  Extension.ofAmbient isExtensionClosed_isFinite zmodFourAmbient

/-! ### The checks -/

/-- **`Ext¹(ℤ/2ℤ, ℤ/2ℤ)` among finite abelian groups has two elements.** -/
theorem nat_card_ext1_zmodTwo : Nat.card (finiteAbelian.Ext1 zmodTwo zmodTwo) = 2 := by
  rw [Nat.card_congr ((fullSubcategoryExt1Equiv _ zmodTwo zmodTwo).trans ambientExt1Equiv),
    Nat.card_zmod]

/-- **`0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0` does not split**: every map `ℤ/2ℤ → ℤ/4ℤ` lands in `2ℤ/4ℤ`,
which reduces to `0`. -/
theorem ext1Mk_zmodFourExtension_ne_zero : Ext1.mk zmodFourExtension ≠ 0 := by
  rw [Ne, Ext1.mk_eq_zero_iff_isSplitEpi]
  rintro ⟨⟨s, hs⟩⟩
  have h : ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (s.hom.hom 1) = 1 :=
    congrArg (fun φ ↦ φ.hom.hom (1 : ZMod 2)) hs
  have h2 : s.hom.hom 1 + s.hom.hom 1 = 0 := by
    rw [← map_add, show (1 : ZMod 2) + 1 = 0 from rfl, map_zero]
  have key : ∀ a : ZMod 4, a + a = 0 → ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) a ≠ 1 := by
    decide
  exact key _ h2 h

/-- **The two classes of `Ext¹(ℤ/2ℤ, ℤ/2ℤ)` among finite abelian groups are the split class and
the class of `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`.** -/
theorem ext1_zmodTwo_eq_zero_or_eq (ξ : finiteAbelian.Ext1 zmodTwo zmodTwo) :
    ξ = 0 ∨ ξ = Ext1.mk zmodFourExtension := by
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' 0).1 nat_card_ext1_zmodTwo
  by_cases h : ξ = 0
  · exact .inl h
  · exact .inr ((hy ξ h).trans (hy _ ext1Mk_zmodFourExtension_ne_zero).symm)

end TauCeti.Examples.FiniteAbelianGroupExt
