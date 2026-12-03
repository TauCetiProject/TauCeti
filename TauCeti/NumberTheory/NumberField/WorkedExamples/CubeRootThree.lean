/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# The wildly ramified cubic field of discriminant −243

Let θ be a root of `X³ − 3`. Dedekind's index criterion at 3 gives
`𝓞 ℚ(θ) = ℤ[θ]`, so the polynomial discriminant is the field discriminant.
The identity `(3) = (θ)³` and the norm of `(θ)` determine the unique prime
above 3 and its ramification index and residue degree.

This field contributes to the count of cubic fields totally ramified at 3 once the strict
bound on the absolute discriminant exceeds 243.

This formalisation adapts the [discriminant proof](https://github.com/SmwYin/XYin/blob/7cd0cf07c987ce49a78c99d7a625ebdb27491d1b/XYin/NFIL/NumberField/FieldExamples/CubeRootThree/Discriminant.lean#L31-L72)
and [prime factorisation proof](https://github.com/SmwYin/XYin/blob/7cd0cf07c987ce49a78c99d7a625ebdb27491d1b/XYin/NFIL/NumberField/FieldExamples/CubeRootThree/PrimeSplitting.lean#L32-L106) from `SmwYin/XYin`.
-/

public section

noncomputable section

open Polynomial NumberField
open scoped NumberField

namespace TauCeti.NumberField.CubeRootThree

private theorem irreducible_int : Irreducible (X ^ 3 - C (3 : ℤ)) := by
  have h := isEisensteinAt_X_pow_sub_C (Ideal.mem_span_singleton_self (3 : ℤ))
    (by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; decide) (by decide : 0 < 3)
  exact h.irreducible (Int.ideal_span_isMaximal_of_prime 3).isPrime
    (monic_X_pow_sub_C _ (by decide)).isPrimitive
    (by rw [natDegree_X_pow_sub_C]; decide)

instance : Fact (Irreducible (X ^ 3 - C (3 : ℚ))) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic_X_pow_sub_C (3 : ℤ) (by decide : 3 ≠ 0)).isPrimitive).mp irreducible_int
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at h
  exact ⟨h⟩

/-- The cubic field obtained by adjoining a cube root of three to ℚ. -/
abbrev K := AdjoinRoot (X ^ 3 - C (3 : ℚ))

/-- The cube root of three as an algebraic integer. -/
def theta : 𝓞 K :=
  ⟨AdjoinRoot.root (X ^ 3 - C (3 : ℚ)), X ^ 3 - C (3 : ℤ), monic_X_pow_sub_C _ (by decide),
    by simp [root_X_pow_sub_C_pow]⟩

/-- In the cubic field, the algebraic integer θ is the distinguished root of the defining cubic. -/
@[simp] theorem coe_theta : (theta : K) = AdjoinRoot.root (X ^ 3 - C (3 : ℚ)) := (rfl)

/-- The distinguished algebraic integer satisfies its defining equation. -/
@[simp] theorem theta_pow_three : theta ^ 3 = 3 := by
  apply RingOfIntegers.ext
  simp only [map_pow, coe_theta, root_X_pow_sub_C_pow,
    RingOfIntegers.coe_eq_algebraMap (3 : 𝓞 K), map_ofNat]

private abbrev basis := AdjoinRoot.powerBasis
  (Fact.out : Irreducible (X ^ 3 - C (3 : ℚ))).ne_zero

/-- The field of the Eisenstein cubic has degree three. -/
@[simp] theorem finrank_eq_three : Module.finrank ℚ K = 3 := by
  rw [basis.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

private def generator : IntegralPrimitiveElement K :=
  ⟨theta, basis.adjoin_gen_eq_top⟩

private theorem generator_val : generator.val = theta := rfl

/-- The minimal polynomial of the distinguished algebraic integer over ℤ. -/
@[simp] theorem minpoly_theta : minpoly ℤ theta = X ^ 3 - C 3 := by
  apply Polynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
  rw [← RingOfIntegers.minpoly_rat_coe, coe_theta]
  exact (AdjoinRoot.minpoly_root (Fact.out : Irreducible (X ^ 3 - C (3 : ℚ))).ne_zero).trans
    (by rw [(monic_X_pow_sub_C (3 : ℚ) (by decide : 3 ≠ 0)).leadingCoeff]; simp [C_ofNat])

private theorem discr_minpoly : (minpoly ℤ theta).discr = -243 := by
  rw [minpoly_theta, Polynomial.discr_X_pow_sub_C]
  norm_num

private theorem three_not_dvd_index : ¬ 3 ∣ generator.index := by
  apply generator.not_dvd_index_of_forall_eq_one_or_not_dvd_map
    (φ := fun _ : Unit ↦ (X : (ZMod 3)[X])) (Φ := fun _ ↦ (X : ℤ[X]))
    (e := fun _ ↦ 3) (H := -1) (fun _ ↦ irreducible_X) (fun _ ↦ monic_X)
    (fun _ _ _ ↦ Subsingleton.elim ..) (fun _ ↦ by decide) (fun _ ↦ by simp)
  · simp [generator_val]
  · intro _
    right
    simp [X_dvd_iff]

private theorem index_eq_one : generator.index = 1 := by
  have h := generator.discr_minpoly_eq_index_sq_mul_discr
  rw [generator_val, discr_minpoly, sq, mul_assoc] at h
  have hd : (generator.index : ℤ) ∣ (243 : ℤ) := dvd_neg.mp ⟨_, h⟩
  have hd' : generator.index ∣ 243 := by exact_mod_cast hd
  have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
  rw [h243] at hd'
  exact Nat.eq_one_of_dvd_coprimes
    ((Nat.prime_three.coprime_iff_not_dvd.mpr three_not_dvd_index).symm.pow_right 5) dvd_rfl hd'

/-- The full ring of integers is generated by the cube root of three. -/
@[simp] theorem adjoin_theta_eq_top : Algebra.adjoin ℤ {theta} = ⊤ := by
  have h := generator.index_eq_one_iff.mp index_eq_one
  rw [IntegralPrimitiveElement.adjoin_def] at h
  exact h

/-- The signed field discriminant of ℚ(∛3) is −243. -/
@[simp] theorem discr_eq_neg_two_hundred_forty_three : discr K = -243 := by
  have h := generator.discr_minpoly_eq_index_sq_mul_discr
  rw [generator_val, discr_minpoly, index_eq_one] at h
  simpa using h.symm

/-- The strict discriminant cutoff for this cubic field. -/
theorem abs_discr_lt_iff (B : ℝ) : |(discr K : ℝ)| < B ↔ 243 < B := by
  rw [discr_eq_neg_two_hundred_forty_three]
  norm_num

/-- The rational prime 3 factors as the cube of the ideal generated by θ. -/
theorem span_three_eq : Ideal.span {(3 : 𝓞 K)} = Ideal.span {theta} ^ 3 := by
  rw [Ideal.span_singleton_pow, theta_pow_three]

/-- The principal ideal generated by θ has absolute norm three. -/
@[simp high] theorem absNorm_span_theta : (Ideal.span {theta}).absNorm = 3 := by
  apply Nat.pow_left_injective (by decide : 3 ≠ 0)
  dsimp only
  rw [← map_pow, ← span_three_eq]
  exact (Ideal.absNorm_span_natCast (S := 𝓞 K) 3).trans
    (by rw [RingOfIntegers.rank, finrank_eq_three])

private theorem span_theta_ne_bot : Ideal.span {theta} ≠ ⊥ :=
  mt Ideal.absNorm_eq_zero_iff.mpr (absNorm_span_theta.trans_ne (by decide))

instance : (Ideal.span {theta}).IsPrime :=
  Ideal.isPrime_of_irreducible_absNorm (by rw [absNorm_span_theta]; exact Nat.prime_three)

private theorem three_mem_span_theta : (3 : 𝓞 K) ∈ Ideal.span {theta} := by
  rw [← theta_pow_three]
  exact Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) 3 (by decide)

instance : (Ideal.span {theta}).LiesOver (Ideal.span {(3 : ℤ)}) :=
  (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' (Nat.prime_iff_prime_int.mp Nat.prime_three)).mpr
    three_mem_span_theta

/-- The only prime above 3 is the principal ideal generated by θ. -/
@[simp] theorem primesOver_three :
    (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K) = {Ideal.span {theta}} := by
  ext P
  constructor
  · rintro ⟨hP, hlie⟩
    have h3 := (Ideal.liesOver_span_iff hP.ne_top
      (Nat.prime_iff_prime_int.mp Nat.prime_three)).mp hlie
    have hθ : theta ∈ P := hP.mem_of_pow_mem 3 (by rw [theta_pow_three]; exact h3)
    have hmax := Ideal.IsPrime.isMaximal (inferInstance : (Ideal.span {theta}).IsPrime)
      span_theta_ne_bot
    exact (hmax.eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr hθ)).symm
  · rintro rfl
    exact ⟨inferInstance, inferInstance⟩

/-- The residue field at the unique prime above 3 has degree one. -/
@[simp] theorem inertiaDeg_span_theta : (Ideal.span {theta}).inertiaDeg ℤ = 1 := by
  have h := Ideal.natAbs_pow_inertiaDeg (3 : ℤ) (Ideal.span {theta})
  rw [absNorm_span_theta] at h
  exact (Nat.prime_three.pow_eq_iff.mp h).2

/-- The unique prime above 3 has ramification index three. -/
@[simp] theorem ramificationIdx_span_theta : (Ideal.span {theta}).ramificationIdx ℤ = 3 := by
  have hmap : (Ideal.span {(3 : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {theta} ^ 3 := by
    simpa only [Ideal.map_span, Set.image_singleton, map_ofNat] using span_three_eq
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(3 : ℤ)}), hmap,
    multiplicity_pow_self span_theta_ne_bot (Ideal.isUnit_iff.not.mpr Ideal.IsPrime.ne_top')]
  exact Ideal.map_ne_bot_of_ne_bot (by simp)

end TauCeti.NumberField.CubeRootThree
