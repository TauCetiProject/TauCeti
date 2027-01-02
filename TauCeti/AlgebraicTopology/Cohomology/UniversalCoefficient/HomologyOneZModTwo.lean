/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.DegreeOne
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
public import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.Linear
import TauCeti.Data.ZMod.Four
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.Two

/-!
# Integral cohomology torsion of a space with first homology `ℤ/2`

Let `B` be a space whose integral first singular homology `H₁(B; ℤ)` is identified with `ZMod 2`
by `h₁`. This is the situation of the base of a regular double cover with simply connected total
space. The class in `H¹(B; ℤ/2)` pairing with `H₁(B; ℤ)` as `h₁` is the character
`TopCat.doubleCoverCharacter` of the corresponding double cover of `B`. Its integral Bockstein
`TopCat.doubleCoverTorsionClass ∈ H²(B; ℤ)` generates the torsion subgroup of `H²(B; ℤ)`, which
is cyclic of order two, and its mod-two reduction is nonzero.

The coefficient comparisons use the canonical `ModuleCat.instLinear` structure. Consumers
specializing the generic Kronecker or Bockstein APIs to integers should select this structure
locally, as this module does, rather than the other integer-linear category instance.

## Main results

* `TopCat.natCast_smul_eq_zero_iff_exists_singularCohomologyBockstein_eq`: for any space and
  `n ≠ 0`, an integral class is killed by `n` exactly when it is the integral Bockstein of a
  class with `ℤ/n` coefficients.
* `TopCat.doubleCoverCharacter` and `TopCat.eq_zero_or_eq_doubleCoverCharacter`: the nonzero
  element of `H¹(B; ℤ/2)`.
* `TopCat.doubleCoverTorsionClass`, `TopCat.doubleCoverTorsionClass_ne_zero`,
  `TopCat.two_smul_doubleCoverTorsionClass` and
  `TopCat.reduction_doubleCoverTorsionClass_ne_zero`: the integral Bockstein of the character is
  a nonzero class of order two with nonzero mod-two reduction.
* `TopCat.eq_zero_or_eq_doubleCoverTorsionClass_of_pos_of_smul_eq_zero` and
  `TopCat.doubleCoverTorsionLinearEquiv`: the whole torsion subgroup of `H²(B; ℤ)` is
  `{0, doubleCoverTorsionClass}`, cyclic of order two.

## References

J. P. May, *A Concise Course in Algebraic Topology* (1999), Chapters 3, 15, 17 and 22,
printed pages 29, 117–118, 134 and 185.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology TauCeti

universe u

namespace TopCat

attribute [local instance 2000] ModuleCat.instLinear

variable (B : TopCat.{u})

section Bockstein

/-- On integral cohomology, the first coefficient map of `ℤ → ℤ → ℤ/n` induces multiplication
by `n`. -/
private theorem homologyMap_zmodCoefficientSequence_f (n j : ℕ)
    (y : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) j) :
    HomologicalComplex.homologyMap
      (((toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
        (zmodCoefficientSequence n).f) j y = (n : ℤ) • y := by
  rw [zmodCoefficientSequence_f, ChainComplex.linearYonedaObjMap_smul,
    ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_smul,
    HomologicalComplex.homologyMap_id, ← Int.cast_smul_eq_zsmul ℤ]
  -- Under `ModuleCat.instLinear`, a scalar multiple of the identity acts by that scalar.
  rfl

/-- For `n ≠ 0` and `i + 1 = j`, a class of `Hʲ(B; ℤ)` is killed by `n` exactly when it is the
integral Bockstein of a class of `Hⁱ(B; ℤ/n)`. -/
theorem natCast_smul_eq_zero_iff_exists_singularCohomologyBockstein_eq (n : ℕ) [NeZero n]
    (i j : ℕ) (hij : i + 1 = j)
    (y : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) j) :
    (n : ℤ) • y = 0 ↔ ∃ α, B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodCoefficientSequence_shortExact n) i j hij α = y := by
  rw [← homologyMap_zmodCoefficientSequence_f]
  refine ⟨fun hy ↦ (ShortComplex.moduleCat_exact_iff _).mp
    (B.singularCohomology_exact_coefficient₁ _ ℤ (zmodCoefficientSequence_shortExact n) i j hij)
      y hy, ?_⟩
  rintro ⟨α, rfl⟩
  exact ShortComplex.moduleCat_zero_apply (ShortComplex.mk _ _
    (B.singularCohomologyBockstein_comp _ ℤ (zmodCoefficientSequence_shortExact n) i j hij)) α

end Bockstein

section HomologyOne

variable (h₁ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj B ≃ₗ[ℤ] ZMod 2)

/-- The values of an integer-linear map out of `ZMod 2` are killed by two. -/
private theorem two_smul_down_eq_zero {M : Type*} [AddCommGroup M]
    (φ : ZMod 2 →ₗ[ℤ] ULift.{u} M) (a : ZMod 2) : (2 : ℤ) • (φ a).down = 0 := by
  have h : (2 : ℤ) • φ a = 0 := by
    rw [← map_zsmul, two_zsmul, CharTwo.add_self_eq_zero, map_zero]
  exact congrArg ULift.down h

/-- The mod-two character of the double cover classified by `h₁`: the class in `H¹(B; ℤ/2)`
whose Kronecker pairing with `H₁(B; ℤ)` is `h₁`. -/
def doubleCoverCharacter : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{u} (ZMod 2))) 1 :=
  (B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv _ h₁).symm
    ULift.moduleEquiv.symm.toLinearMap

/-- The character evaluates as the marked homology equivalence. -/
@[simp]
theorem singularKronecker_doubleCoverCharacter (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ)
    1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj B) :
    B.singularKronecker ℤ 1 (doubleCoverCharacter B h₁) c = ULift.up (h₁ c) :=
  B.singularKronecker_singularCohomologyOneLinearEquivOfHomologyLinearEquiv_symm _ h₁ _ c

include h₁ in
/-- First integral cohomology vanishes when first integral homology is cyclic of order two. -/
theorem doubleCover_integralCohomologyOne_eq_zero
    (α : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 1) : α = 0 := by
  let e := B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv
    (ModuleCat.of ℤ (ULift.{u} ℤ)) h₁
  apply e.injective
  ext a
  have h := two_smul_down_eq_zero (e α) a
  rw [map_zero, LinearMap.zero_apply, ULift.zero_down]
  rw [two_zsmul] at h
  omega

include h₁ in
/-- First cohomology with coefficients `ℤ/n` vanishes for odd `n`. -/
theorem doubleCover_oddCohomologyOne_eq_zero (n : ℕ) (hn : Odd n)
    (α : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} (ZMod n))) 1) : α = 0 := by
  let e := B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv
    (ModuleCat.of ℤ (ULift.{u} (ZMod n))) h₁
  apply e.injective
  ext a
  have h := two_smul_down_eq_zero (e α) a
  rw [two_zsmul, ZMod.add_self_eq_zero_iff_eq_zero hn] at h
  rw [map_zero, LinearMap.zero_apply, ULift.zero_down, h]

include h₁ in
/-- Reduction from `ℤ/4` to `ℤ/2` coefficients is zero in first cohomology. -/
theorem doubleCover_modFourReduction_eq_zero
    (α : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} (ZMod 4))) 1) :
    HomologicalComplex.homologyMap
      (((toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
        (zmodMulCastCoefficientSequence.{u} 2 (rfl : 2 * 2 = 4)).g) 1 α = 0 := by
  let e₂ := B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv
    (ModuleCat.of ℤ (ULift.{u} (ZMod 2))) h₁
  let e₄ := B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv
    (ModuleCat.of ℤ (ULift.{u} (ZMod 4))) h₁
  have he (a : ZMod 2) : e₂ (HomologicalComplex.homologyMap
      (((toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
        (zmodMulCastCoefficientSequence.{u} 2 (rfl : 2 * 2 = 4)).g) 1 α) a =
      ULift.up (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (e₄ α a).down) := by
    dsimp [e₂, e₄]
    rw [singularCohomologyOneLinearEquivOfHomologyLinearEquiv_apply,
      singularCohomologyOneLinearEquivOfHomologyLinearEquiv_apply,
      singularKronecker_coefficient_naturality, ConcreteCategory.comp_apply]
    exact zmodMulCastCoefficientSequence_g_apply 2 (rfl : 2 * 2 = 4)
      ((B.singularKronecker ℤ 1 α) (h₁.symm a)).down
  apply e₂.injective
  ext a
  rw [he, map_zero, LinearMap.zero_apply]
  exact ZMod.castHom_eq_zero_of_two_smul_eq_zero (two_smul_down_eq_zero (e₄ α) a)

/-- First mod-two cohomology consists of zero and the double-cover character. -/
theorem eq_zero_or_eq_doubleCoverCharacter
    (α : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} (ZMod 2))) 1) : α = 0 ∨ α = doubleCoverCharacter B h₁ := by
  let e := B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv
    (ModuleCat.of ℤ (ULift.{u} (ZMod 2))) h₁
  have hc : e (doubleCoverCharacter B h₁) = ULift.moduleEquiv.symm.toLinearMap :=
    e.apply_symm_apply _
  refine (ZMod.eq_zero_or_eq_one (e α 1).down).imp (fun h ↦ ?_) (fun h ↦ ?_) <;>
    refine e.injective (LinearMap.toAddMonoidHom_injective (AddMonoidHom.ext_zmod ?_))
  · simpa using (ULift.ext_iff.mpr h : e α 1 = 0)
  · simpa [hc] using (ULift.ext_iff.mpr h : e α 1 = ULift.up 1)

/-- The mod-two character is nonzero, as witnessed by its Kronecker evaluation. -/
@[simp]
theorem doubleCoverCharacter_ne_zero : doubleCoverCharacter B h₁ ≠ 0 := by
  intro h
  have he := singularKronecker_doubleCoverCharacter B h₁ (h₁.symm 1)
  rw [h, map_zero] at he
  simpa using congrArg ULift.down he

include h₁ in
/-- The integral Bockstein is injective on first mod-two cohomology. -/
theorem doubleCover_integralBockstein_injective : Function.Injective
    (B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodCoefficientSequence_shortExact 2) 1 2) :=
  (ModuleCat.mono_iff_injective _).mp ((B.singularCohomology_exact_coefficient₃
    (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (zmodCoefficientSequence_shortExact 2) 1 2).mono_g
      (by ext α; simp [doubleCover_integralCohomologyOne_eq_zero B h₁ α]))

include h₁ in
/-- The Bockstein of `ℤ/2 → ℤ/4 → ℤ/2` is injective on first mod-two cohomology. -/
theorem doubleCover_modFourBockstein_injective : Function.Injective
    (B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodMulCastCoefficientSequence_shortExact 2 (rfl : 2 * 2 = 4) two_ne_zero) 1 2) :=
  (ModuleCat.mono_iff_injective _).mp ((B.singularCohomology_exact_coefficient₃
    (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodMulCastCoefficientSequence_shortExact 2 (rfl : 2 * 2 = 4) two_ne_zero) 1 2).mono_g
      (by ext α; exact doubleCover_modFourReduction_eq_zero B h₁ α))

/-- The integral Bockstein of the double-cover character. -/
def doubleCoverTorsionClass : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 :=
  B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
    (zmodCoefficientSequence_shortExact 2) 1 2 rfl (doubleCoverCharacter B h₁)

/-- The torsion class is, by definition, the integral Bockstein of the character. -/
theorem doubleCoverTorsionClass_def : doubleCoverTorsionClass B h₁ =
    B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodCoefficientSequence_shortExact 2) 1 2 rfl (doubleCoverCharacter B h₁) :=
  (rfl)

/-- The integral Bockstein of the double-cover character is nonzero. -/
@[simp]
theorem doubleCoverTorsionClass_ne_zero : doubleCoverTorsionClass B h₁ ≠ 0 := by
  rw [doubleCoverTorsionClass_def, ← map_zero (B.singularCohomologyBockstein _ ℤ
    (zmodCoefficientSequence_shortExact 2) 1 2).hom]
  exact (doubleCover_integralBockstein_injective B h₁).ne (doubleCoverCharacter_ne_zero B h₁)

/-- The double-cover torsion class is killed by two. -/
@[simp]
theorem two_smul_doubleCoverTorsionClass : (2 : ℤ) • doubleCoverTorsionClass B h₁ = 0 := by
  simpa using (natCast_smul_eq_zero_iff_exists_singularCohomologyBockstein_eq B 2 1 2 rfl
    (doubleCoverTorsionClass B h₁)).mpr ⟨_, (doubleCoverTorsionClass_def B h₁).symm⟩

/-- Coefficient naturality identifies the mod-two reduction of the torsion class with the
Bockstein of the character for `ℤ/2 → ℤ/4 → ℤ/2`. -/
theorem reduction_doubleCoverTorsionClass :
    HomologicalComplex.homologyMap
      (((toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
        (zmodCoefficientSequence 2).g) 2 (doubleCoverTorsionClass B h₁) =
      B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        (zmodMulCastCoefficientSequence_shortExact 2 (rfl : 2 * 2 = 4) two_ne_zero) 1 2 rfl
        (doubleCoverCharacter B h₁) := by
  simpa [doubleCoverTorsionClass_def, ChainComplex.linearYonedaObjMap_id,
    HomologicalComplex.homologyMap_id] using ConcreteCategory.congr_hom
      (B.singularCohomologyBockstein_naturality_coefficients (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        (zmodCoefficientSequence_shortExact 2)
        (zmodMulCastCoefficientSequence_shortExact 2 (rfl : 2 * 2 = 4) two_ne_zero)
        (zmodCoefficientSequenceToMulCast 2 rfl) 1 2) (doubleCoverCharacter B h₁)

/-- The mod-two reduction of the torsion class is nonzero. -/
theorem reduction_doubleCoverTorsionClass_ne_zero :
    HomologicalComplex.homologyMap
      (((toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
        (zmodCoefficientSequence 2).g) 2 (doubleCoverTorsionClass B h₁) ≠ 0 := by
  rw [reduction_doubleCoverTorsionClass, ← map_zero (B.singularCohomologyBockstein _ ℤ
    (zmodMulCastCoefficientSequence_shortExact 2 (rfl : 2 * 2 = 4) two_ne_zero) 1 2).hom]
  exact (doubleCover_modFourBockstein_injective B h₁).ne (doubleCoverCharacter_ne_zero B h₁)

/-- The next integral Bockstein of the mod-two reduction of the torsion class vanishes. -/
theorem bockstein_reduction_doubleCoverTorsionClass :
    B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodCoefficientSequence_shortExact 2) 2 3 rfl
      (HomologicalComplex.homologyMap
        (((toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
          (zmodCoefficientSequence 2).g) 2 (doubleCoverTorsionClass B h₁)) = 0 :=
  ShortComplex.moduleCat_zero_apply (ShortComplex.mk _ _
    (B.comp_singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodCoefficientSequence_shortExact 2) 2 3)) (doubleCoverTorsionClass B h₁)

include h₁ in
/-- Multiplication by an odd natural number has trivial kernel in integral second cohomology. -/
theorem eq_zero_of_odd_of_smul_eq_zero (n : ℕ) (hn : Odd n)
    (y : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) (hy : (n : ℤ) • y = 0) : y = 0 := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨α, rfl⟩ :=
    (natCast_smul_eq_zero_iff_exists_singularCohomologyBockstein_eq B n 1 2 rfl y).mp hy
  rw [doubleCover_oddCohomologyOne_eq_zero B h₁ n hn α, map_zero]

/-- The torsion class is not twice any integral cohomology class. -/
theorem two_smul_ne_doubleCoverTorsionClass
    (y : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) : (2 : ℤ) • y ≠ doubleCoverTorsionClass B h₁ := by
  intro hy
  apply reduction_doubleCoverTorsionClass_ne_zero B h₁
  rw [← hy, show (2 : ℤ) • y = _ from (homologyMap_zmodCoefficientSequence_f B 2 2 y).symm]
  exact ShortComplex.moduleCat_zero_apply ((B.singularCochainComplexCoefficientShortComplex
    (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (zmodCoefficientSequence 2)).map
      (HomologicalComplex.homologyFunctor _ _ 2)) y

/-- The kernel of multiplication by two on integral second cohomology consists of zero and the
torsion class. -/
theorem two_smul_eq_zero_iff_eq_zero_or_eq_doubleCoverTorsionClass
    (y : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) :
    (2 : ℤ) • y = 0 ↔ y = 0 ∨ y = doubleCoverTorsionClass B h₁ := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨α, rfl⟩ := (natCast_smul_eq_zero_iff_exists_singularCohomologyBockstein_eq B 2 1 2
      rfl y).mp (by simpa using hy)
    rcases eq_zero_or_eq_doubleCoverCharacter B h₁ α with rfl | rfl
    · exact Or.inl (map_zero _)
    · exact Or.inr (doubleCoverTorsionClass_def B h₁).symm
  · rintro (rfl | rfl)
    · exact zsmul_zero 2
    · exact two_smul_doubleCoverTorsionClass B h₁

/-- If a positive natural number kills a class of integral second cohomology, then the class is
zero or the torsion class. -/
theorem eq_zero_or_eq_doubleCoverTorsionClass_of_pos_of_smul_eq_zero (n : ℕ) (hn : 0 < n)
    (y : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) (hy : (n : ℤ) • y = 0) :
    y = 0 ∨ y = doubleCoverTorsionClass B h₁ := by
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
    · have hky : (k : ℤ) • ((2 : ℤ) • y) = 0 := by
        rw [smul_smul, show (k : ℤ) * 2 = n by omega, hy]
      rcases ih k (by omega) (by omega) ((2 : ℤ) • y) hky with hzero | ht
      · exact (two_smul_eq_zero_iff_eq_zero_or_eq_doubleCoverTorsionClass B h₁ y).mp hzero
      · exact (two_smul_ne_doubleCoverTorsionClass B h₁ y ht).elim
    · exact Or.inl (eq_zero_of_odd_of_smul_eq_zero B h₁ n hodd y hy)

/-- The torsion class belongs to the integral torsion subgroup. -/
theorem doubleCoverTorsionClass_mem_torsion : doubleCoverTorsionClass B h₁ ∈
    AddCommGroup.torsion (B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) :=
  (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨2, two_pos, by simpa only [two_nsmul, two_zsmul] using two_smul_doubleCoverTorsionClass B h₁⟩)

/-- Every element of the integral torsion subgroup is zero or the torsion class. -/
theorem torsion_eq_zero_or_eq_doubleCoverTorsionClass
    (y : AddCommGroup.torsion (B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2)) :
    y.val = 0 ∨ y.val = doubleCoverTorsionClass B h₁ := by
  obtain ⟨n, hn, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    ((AddCommGroup.mem_torsion _).mp y.property)
  exact eq_zero_or_eq_doubleCoverTorsionClass_of_pos_of_smul_eq_zero B h₁ n hn y.val
    (by simpa only [natCast_zsmul] using hy)

/-- The whole integral second-cohomology torsion subgroup is the integer-linear cyclic group of
order two, generated by the torsion class. -/
def doubleCoverTorsionLinearEquiv : ZMod 2 ≃ₗ[ℤ]
    AddCommGroup.torsion (B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) :=
  let t : AddCommGroup.torsion (B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) :=
    ⟨doubleCoverTorsionClass B h₁, doubleCoverTorsionClass_mem_torsion B h₁⟩
  have ht : t ≠ 0 := fun h ↦ doubleCoverTorsionClass_ne_zero B h₁ (congrArg Subtype.val h)
  have hval (y) : y = 0 ∨ y = t := (torsion_eq_zero_or_eq_doubleCoverTorsionClass B h₁ y).imp
    Subtype.ext Subtype.ext
  (zmodAddEquivOfGenerator (g := t)
    (fun y ↦ (hval y).elim (fun h ↦ h ▸ zero_mem _) (fun h ↦ h ▸ AddSubgroup.mem_zmultiples t))
    ((Nat.card_eq_two_iff' 0).mpr ⟨t, ht, fun y hy ↦ (hval y).resolve_left hy⟩)).toIntLinearEquiv

/-- The torsion equivalence sends one to the torsion class. -/
@[simp]
theorem doubleCoverTorsionLinearEquiv_one :
    (doubleCoverTorsionLinearEquiv B h₁ 1).val = doubleCoverTorsionClass B h₁ := by
  simp [doubleCoverTorsionLinearEquiv]

end HomologyOne

end TopCat
