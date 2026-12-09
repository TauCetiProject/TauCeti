/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SignedQuotient
public import TauCeti.NumberTheory.Bianchi.Basic
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Splitting

/-!
# The index of a principal congruence subgroup in its Bianchi group

For a number field `F`, an embedding `ι : F →+* ℂ` and an ideal `I` of `𝓞 F`, the principal
congruence subgroup `bianchiGamma F ι I` has index `|SL(2, 𝓞 F ⧸ I) ⧸ {±1}|` in the Bianchi group
`bianchi F ι` (`relIndex_bianchiGamma_bianchi`). Reduction `SL(2, 𝓞 F) → SL(2, 𝓞 F ⧸ I)` is onto,
and a class of `PSL(2, ℂ)` coming from `A ∈ SL(2, 𝓞 F)` lies in `bianchiGamma F ι I` exactly when
`A` reduces to `1` or `-1`, so `bianchi F ι ⧸ bianchiGamma F ι I` is the quotient of
`SL(2, 𝓞 F ⧸ I)` by `{±1}`, not by its centre, which can be larger.

The subgroup `{±1}` of `SL(2, 𝓞 F ⧸ I)` has order two exactly when `2 ∉ I`, so the index is
`|SL(2, 𝓞 F ⧸ I)| / 2` when `2 ∉ I` (`two_mul_relIndex_bianchiGamma_bianchi`) and
`|SL(2, 𝓞 F ⧸ I)|` when `2 ∈ I` (`relIndex_bianchiGamma_bianchi_of_two_mem`). At a prime of norm
`q` not above `2` this is `q (q² - 1) / 2`, the order of `PSL(2, 𝔽_q)`.

The two named levels of smallest norm prime to `6` in the Gaussian and Eisenstein integers give
`[PSL(2, ℤ[i]) : Γ(2 + i)] = 60 = |PSL(2, 𝔽₅)|` and
`[PSL(2, ℤ[ω]) : Γ(3 + ω)] = 168 = |PSL(2, 𝔽₇)|`. By the index law for covolumes these indices turn
the covolumes `catalanConstant / 3` and `√3 L(2, χ₋₃) / 8` of the two Bianchi groups into the
volumes `20 catalanConstant` and `21 √3 L(2, χ₋₃)` of the corresponding hyperbolic 3-manifolds.

## Main results

* `TauCeti.relIndex_bianchiGamma_bianchi`: the index is the order of `SL(2, 𝓞 F ⧸ I) ⧸ {±1}`.
* `TauCeti.two_mul_relIndex_bianchiGamma_bianchi_of_isPrime`: at a prime `P` with `2 ∉ P`,
  twice the index is `N(P) (N(P)² - 1)`.
* `TauCeti.relIndex_bianchiGamma_span_two_add_bianchi`: the index of `Γ(2 + i)` is `60`.
* `TauCeti.relIndex_bianchiGamma_span_three_add_bianchi`: the index of `Γ(3 + ω)` is `168`.

## References

* J. Elstrodt, F. Grunewald and J. Mennicke, *Groups acting on hyperbolic space*, Springer
  Monographs in Mathematics, 1998, Chapter 7.
-/

public section

open NumberField
open scoped MatrixGroups

namespace TauCeti

variable {F : Type*} [Field F] [NumberField F] (ι : F →+* ℂ)


/-- **The index of a principal congruence subgroup in its Bianchi group** is the order of
`SL(2, 𝓞 F ⧸ I) ⧸ {±1}`. At `I = ⊥` both sides are `0`, the groups being infinite. -/
theorem relIndex_bianchiGamma_bianchi (I : Ideal (𝓞 F)) :
    (bianchiGamma F ι I).relIndex (bianchi F ι) =
      Nat.card (Matrix.SignedQuotient (Fin 2) (𝓞 F ⧸ I)) := by
  rw [bianchi_def, MonoidHom.range_eq_map, ← Subgroup.relIndex_comap,
    Subgroup.relIndex_top_right, comap_bianchiMap_bianchiGamma,
    Subgroup.index_comap_of_surjective _ (Ideal.specialLinearGroup_map_quotientMk_surjective I),
    Subgroup.index_eq_card]


/-- When `2 ∈ I`, the matrices `1` and `-1` agree modulo `I`, and the index of `bianchiGamma F ι I`
is the full order of `SL(2, 𝓞 F ⧸ I)`. -/
theorem relIndex_bianchiGamma_bianchi_of_two_mem {I : Ideal (𝓞 F)} (h2 : (2 : 𝓞 F) ∈ I) :
    (bianchiGamma F ι I).relIndex (bianchi F ι) = Nat.card SL(2, 𝓞 F ⧸ I) := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers (-1 : SL(2, 𝓞 F ⧸ I)))
  have hc : Nat.card (Subgroup.zpowers (-1 : SL(2, 𝓞 F ⧸ I))) = 1 := by
    rw [Nat.card_zpowers, (Matrix.SpecialLinearGroup.neg_one_eq_one_iff_two_mem I).mpr h2,
      orderOf_one]
  rw [hc, mul_one] at h
  rw [relIndex_bianchiGamma_bianchi, h]

/-- When `2 ∉ I`, the subgroup `{±1}` of `SL(2, 𝓞 F ⧸ I)` has order two, and the index of
`bianchiGamma F ι I` is half the order of `SL(2, 𝓞 F ⧸ I)`. -/
theorem two_mul_relIndex_bianchiGamma_bianchi {I : Ideal (𝓞 F)} (h2 : (2 : 𝓞 F) ∉ I) :
    2 * (bianchiGamma F ι I).relIndex (bianchi F ι) = Nat.card SL(2, 𝓞 F ⧸ I) := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers (-1 : SL(2, 𝓞 F ⧸ I)))
  rw [Nat.card_zpowers, orderOf_eq_prime neg_one_sq
    fun h ↦ h2 ((Matrix.SpecialLinearGroup.neg_one_eq_one_iff_two_mem I).mp h)] at h
  rw [relIndex_bianchiGamma_bianchi, h, mul_comm]

/-- **The index at a prime level.** For a prime `P` of `𝓞 F` with `2 ∉ P` and residue field
`𝔽_q`, `q = N(P)`, the index of `bianchiGamma F ι P` is `q (q² - 1) / 2`, the order of
`PSL(2, 𝔽_q)`. At `P = ⊥` both sides are `0`. -/
theorem two_mul_relIndex_bianchiGamma_bianchi_of_isPrime {P : Ideal (𝓞 F)} [P.IsPrime]
    (h2 : (2 : 𝓞 F) ∉ P) :
    2 * (bianchiGamma F ι P).relIndex (bianchi F ι) =
      Ideal.absNorm P * (Ideal.absNorm P ^ 2 - 1) := by
  rw [two_mul_relIndex_bianchiGamma_bianchi ι h2]
  rcases eq_or_ne P ⊥ with rfl | hP
  · have : Infinite (𝓞 F ⧸ (⊥ : Ideal (𝓞 F))) :=
      Infinite.of_injective _ (RingEquiv.quotientBot (𝓞 F)).symm.injective
    simp [Nat.card_eq_zero_of_infinite]
  · have : P.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hP
    let := Ideal.Quotient.field P
    rw [Ideal.absNorm_eq_natCard, natCard_SL_fin_two]

/-- At an ideal whose norm is an odd prime `p`, the index of `bianchiGamma F ι I` is
`p (p² - 1) / 2`, the order of `PSL(2, 𝔽_p)`. -/
theorem two_mul_relIndex_bianchiGamma_bianchi_of_absNorm_prime {I : Ideal (𝓞 F)}
    (hI : (Ideal.absNorm I).Prime) (hI2 : Ideal.absNorm I ≠ 2) :
    2 * (bianchiGamma F ι I).relIndex (bianchi F ι) =
      Ideal.absNorm I * (Ideal.absNorm I ^ 2 - 1) := by
  have : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm hI.prime.irreducible
  refine two_mul_relIndex_bianchiGamma_bianchi_of_isPrime ι fun h2 ↦ hI.one_lt.ne' ?_
  -- the odd prime `p = 2 k + 1` lies in `I`, so `1 = p - 2 k` does too
  obtain ⟨k, hk⟩ := hI.odd_of_ne_two hI2
  have hone : (1 : 𝓞 F) ∈ I := by
    have h := I.sub_mem (Ideal.absNorm_mem I) (I.mul_mem_right (k : 𝓞 F) h2)
    rw [hk] at h
    convert h using 1
    push_cast
    ring
  rw [Ideal.absNorm_eq_one_iff, Ideal.eq_top_iff_one]
  exact hone

/-- **The index of `Γ(2 + i)` in `PSL(2, ℤ[i])` is `60`**, the order of `PSL(2, 𝔽₅)`: the level
`2 + i` has norm `5`. Here `K` is any fourth cyclotomic field over `ℚ` with primitive fourth root
of unity `ζ`, and `ι` is either complex embedding. -/
theorem relIndex_bianchiGamma_span_two_add_bianchi {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {4} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 4) (ι : K →+* ℂ) :
    (bianchiGamma K ι (Ideal.span {2 + hζ.toInteger})).relIndex (bianchi K ι) = 60 := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  have hN := NumberField.GaussianRationals.absNorm_span_two_add
    hζ.minpoly_toInteger_eq_X_sq_add_one (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
  have h := two_mul_relIndex_bianchiGamma_bianchi_of_absNorm_prime ι
    (hN ▸ Nat.prime_five) (by rw [hN]; decide)
  rw [hN] at h
  omega

/-- **The index of `Γ(3 + ω)` in `PSL(2, ℤ[ω])` is `168`**, the order of `PSL(2, 𝔽₇)`: the level
`3 + ω` has norm `9 - 3 + 1 = 7`. Here `K` is any third cyclotomic field over `ℚ` with primitive
cube root of unity `ζ`, and `ι` is either complex embedding. -/
theorem relIndex_bianchiGamma_span_three_add_bianchi {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (ι : K →+* ℂ) :
    (bianchiGamma K ι (Ideal.span {3 + hζ.toInteger})).relIndex (bianchi K ι) = 168 := by
  have : NumberField K := IsCyclotomicExtension.numberField {3} ℚ K
  have hN : Ideal.absNorm (Ideal.span {3 + hζ.toInteger}) = 7 := by
    have h := hζ.norm_intCast_add_intCast_mul_toInteger_of_three 3 1
    norm_num at h
    rw [Ideal.absNorm_span_singleton, h]
    rfl
  have h := two_mul_relIndex_bianchiGamma_bianchi_of_absNorm_prime ι
    (hN ▸ (by decide : Nat.Prime 7)) (by rw [hN]; decide)
  rw [hN] at h
  omega

end TauCeti
