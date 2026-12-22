/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.NonGaloisQuartic.ReflexiveClosure
public import TauCeti.NumberTheory.NumberField.Ideal.SpecialInert.VerySpecial
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.Field.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Ideal.QuadraticSplitting
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Ramification
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.SpecialInert
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Very special inert primes of a non-Galois quartic CM field

Let `E = ℚ(a) ⊆ ℂ` with `a = i √(3 + √2)`, a root of `X⁴ + 6 X² + 7`. This is a CM field
(`TauCeti.NonGaloisQuarticCMType.isCMField_E`), and this file shows that its maximal real subfield
is `E⁺ = ℚ(θ)`, where `θ = a² + 3 = -√2` squares to `2` and `a² = θ - 3`. Its reflexive closure
`E_rflx` is the degree-eight normal closure of `E`, whose maximal real subfield is
`E⁺_rflx = ℚ(√2, √7) = E⁺(√7)`, a quadratic extension of `E⁺`
(`TauCeti.NonGaloisQuarticCMType.finrank_maximalRealSubfield_E_maximalRealSubfield_reflexiveClosure`).
A prime `v` of `E⁺` is therefore very special inert (`Ideal.IsVerySpecialInert`) exactly when it
is special inert in `E` and splits in `E⁺(√7)`, which is decided by the quadratic residue symbol of
`7`.

For a degree-one prime `v = (p, θ - c)` of `E⁺`, with `c² ≡ 2 mod p`, the criterion reads: `v` is
very special inert if and only if `c - 3` is not a square and `7` is a square modulo `p`
(`TauCeti.NonGaloisQuarticCMType.isVerySpecialInert_span_sub_intCast_iff`). The first condition
is special inertness in `E` (`TauCeti.NumberField.Sqrt2.isSpecialInert_span_sub_intCast_iff`),
the second is complete splitting in `E⁺(√7)`
(`Ideal.ncard_primesOver_eq_finrank_iff_isSquare_quotientMk`).

The two primes `(17, θ - 6)` and `(103, θ - 38)` are both special inert in `E`, but only the second
is very special inert: `7` is not a square modulo `17`, while `7 ≡ 25²` modulo `103`. So for this
field `E`, where `E_rflx ≠ E`, very special inertness is strictly stronger than special inertness,
in contrast with the case `E_rflx = E`
(`Ideal.isVerySpecialInert_iff_isSpecialInert_of_reflexiveClosure_eq_fieldRange`).

## Main results

* `TauCeti.NonGaloisQuarticCMType.θ`: the square root `θ = -√2` of `2` in `𝓞 E⁺`, with
  `TauCeti.NonGaloisQuarticCMType.gen_sq` giving `a² = θ - 3`.
* `TauCeti.NonGaloisQuarticCMType.isVerySpecialInert_span_sub_intCast_iff`: the criterion above.
* `TauCeti.NonGaloisQuarticCMType.isSpecialInert_span_seventeen_sub_six` and
  `TauCeti.NonGaloisQuarticCMType.not_isVerySpecialInert_span_seventeen_sub_six`: `(17, θ - 6)` is
  special inert but not very special inert.
* `TauCeti.NonGaloisQuarticCMType.isVerySpecialInert_span_one_hundred_three_sub_thirty_eight`:
  `(103, θ - 38)` is very special inert.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), Definitions 3.3.2–3.3.4 and Remark 3.3.3.
-/

public section

open IntermediateField Complex ComplexConjugate Module NumberField Polynomial Ideal
open TauCeti.NumberField

namespace TauCeti.NonGaloisQuarticCMType

local notation3 "E⁺" => maximalRealSubfield E

local notation3 "Eᵣ" => reflexiveClosure E (E.val : E →+* ℂ)

local notation3 "Eᵣ⁺" => maximalRealSubfield (reflexiveClosure E (E.val : E →+* ℂ))

/-! ### The square root `θ` of `2` in `E⁺` -/

private theorem algebraMap_gen_sq_add_three : algebraMap E ℂ (gen ^ 2 + 3) = ((-√2 : ℝ) : ℂ) := by
  rw [map_add, map_pow, AdjoinSimple.algebraMap_gen, map_ofNat, a_sq]
  push_cast
  ring

/-- `a² + 3 = -√2` lies in the maximal real subfield of `E`. -/
private theorem gen_sq_add_three_mem : gen ^ 2 + 3 ∈ E⁺ := by
  rw [IsCMField.mem_maximalRealSubfield_iff_star_eq (algebraMap E ℂ), algebraMap_gen_sq_add_three,
    Complex.star_def, conj_ofReal]

/-- `a² + 3 = -√2`, as an element of `E⁺`. -/
private noncomputable def θE : E⁺ := ⟨gen ^ 2 + 3, gen_sq_add_three_mem⟩

private theorem coe_θE : (θE : E) = gen ^ 2 + 3 := (rfl)

private theorem θE_sq : θE ^ 2 = algebraMap ℤ E⁺ 2 := by
  have h : (gen ^ 2 + 3) ^ 2 = (2 : E) := by
    apply (algebraMap E ℂ).injective
    rw [map_pow, algebraMap_gen_sq_add_three, map_ofNat, ← ofReal_pow, neg_sq,
      Real.sq_sqrt (by norm_num)]
    norm_num
  refine Subtype.ext ?_
  rw [SubmonoidClass.coe_pow, coe_θE, h, map_ofNat]
  exact (map_ofNat (maximalRealSubfield E).subtype 2).symm

private theorem not_isSquare_two_rat : ¬IsSquare ((2 : ℤ) : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  exact Int.prime_two.not_isSquare

/-- The algebraic integer `θ = a² + 3 = -√2` of the maximal real subfield `E⁺` of `E`, a square
root of `2` with `a² = θ - 3` (`TauCeti.NonGaloisQuarticCMType.gen_sq`). -/
noncomputable def θ : 𝓞 E⁺ := integralSqrt θE_sq

private theorem coe_θ : (θ : E⁺) = θE := algebraMap_integralSqrt θE_sq

/-- `θ = -√2` as a complex number. -/
theorem algebraMap_θ : algebraMap E ℂ (θ : E⁺) = ((-√2 : ℝ) : ℂ) := by
  rw [coe_θ, coe_θE, algebraMap_gen_sq_add_three]

/-- `θ² = 2`. -/
theorem θ_sq : θ ^ 2 = 2 := by
  rw [θ, integralSqrt_sq, map_ofNat]

/-- `a² = θ - 3` in `E`. -/
theorem gen_sq : gen ^ 2 = algebraMap E⁺ E θ - 3 := by
  rw [coe_θ, Subfield.algebraMap_ofSubfield, Subfield.coe_subtype, coe_θE, add_sub_cancel_right]

/-- `θ` has minimal polynomial `X² - 2` over `ℤ`. -/
theorem minpoly_θ : minpoly ℤ θ = X ^ 2 - 2 := by
  rw [θ, minpoly_integralSqrt θE_sq not_isSquare_two_rat, map_ofNat]

/-- `θ` generates `E⁺ = ℚ(θ)` over `ℚ`. -/
theorem adjoin_θ_eq_top : Algebra.adjoin ℚ {(θ : E⁺)} = ⊤ := by
  rw [← adjoin_simple_eq_top_iff_of_isAlgebraic (.of_finite ℚ _)]
  refine TauCeti.IntermediateField.adjoin_simple_eq_top_of_finrank_prime
    (finrank_rat_maximalRealSubfield_E ▸ Nat.prime_two) ?_
  rw [IntermediateField.mem_bot, coe_θ]
  exact notMem_range_algebraMap_of_sq_eq_of_not_isSquare not_isSquare_two_rat
    (by rw [θE_sq, IsScalarTower.algebraMap_apply ℤ ℚ, eq_intCast])

/-- The generator `a` of `E`, as an algebraic integer with `a² = θ - 3`. -/
private noncomputable def α : 𝓞 E :=
  ⟨gen, IsIntegral.of_pow two_pos (gen_sq ▸ ((θ.isIntegral_coe.map
    (IsScalarTower.toAlgHom ℤ E⁺ E)).sub isIntegral_algebraMap))⟩

private theorem α_sq : α ^ 2 = algebraMap (𝓞 E⁺) (𝓞 E) θ - 3 := by
  apply FaithfulSMul.algebraMap_injective (𝓞 E) E
  rw [map_pow, map_sub, map_ofNat, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 E⁺) E⁺ E]
  exact gen_sq

/-! ### `√7` in the maximal real subfield `ℚ(√2, √7)` of the reflexive closure -/

private theorem sqrt_seven_mem_reflexiveClosure : ((√7 : ℝ) : ℂ) ∈ Eᵣ :=
  reflexIntersection_le_reflexiveClosure _ (reflexIntersection_E ▸ mem_adjoin_simple_self ℚ _)

private theorem sqrt_seven_mem_maximalRealSubfield :
    (⟨_, sqrt_seven_mem_reflexiveClosure⟩ : Eᵣ) ∈ Eᵣ⁺ := by
  rw [IsCMField.mem_maximalRealSubfield_iff_star_eq (algebraMap Eᵣ ℂ)]
  simp

/-- `√7`, as an element of `E⁺_rflx`. -/
private noncomputable def sqrtSevenR : Eᵣ⁺ := ⟨_, sqrt_seven_mem_maximalRealSubfield⟩

private theorem sqrtSevenR_sq : sqrtSevenR ^ 2 = algebraMap ℤ Eᵣ⁺ 7 := by
  refine Subtype.ext (Subtype.ext ?_)
  simp only [eq_intCast, SubringClass.coe_intCast, SubmonoidClass.coe_pow, sqrtSevenR]
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `√7`, as an algebraic integer of `E⁺_rflx`. -/
private noncomputable def sqrtSeven : 𝓞 Eᵣ⁺ := integralSqrt sqrtSevenR_sq

private theorem sqrtSeven_sq : sqrtSeven ^ 2 = algebraMap (𝓞 E⁺) (𝓞 Eᵣ⁺) 7 := by
  rw [sqrtSeven, integralSqrt_sq, map_ofNat, map_ofNat]

/-- `√7 ∉ E⁺`: the real elements of `E` form `ℚ(√2)`, which does not contain `√7`. -/
private theorem sqrtSeven_notMem_range : (sqrtSeven : Eᵣ⁺) ∉ (algebraMap E⁺ Eᵣ⁺).range := by
  rintro ⟨y, hy⟩
  rw [sqrtSeven, RingOfIntegers.coe_eq_algebraMap, algebraMap_integralSqrt] at hy
  have h := congrArg (fun z : Eᵣ⁺ ↦ ((z : Eᵣ) : ℂ)) hy
  simp only [coe_algebraMap_maximalRealSubfield_reflexiveClosure, sqrtSevenR] at h
  refine sqrt_seven_notMem_adjoin_sqrt_two (h ▸ mem_E_and_im_eq_zero_iff.mp ⟨(y : E).property, ?_⟩)
  rw [h, ofReal_im]

/-! ### Very special inert primes -/

/-- **Very special inert primes of `E⁺` of degree one.** Let `p` be a prime and `c` an integer
with `c² ≡ 2 mod p`. The prime `(p, θ - c)` of `E⁺ = ℚ(√2)` is very special inert, with respect
to the inclusion `E ⊆ ℂ`, if and only if `c - 3` is not a square and `7` is a square modulo `p`.
The first condition is special inertness in `E`; the second is complete splitting in the maximal
real subfield `ℚ(√2, √7)` of the reflexive closure of `E`. -/
theorem isVerySpecialInert_span_sub_intCast_iff {p : ℕ} [hp : Fact p.Prime] {c : ℤ}
    (hc : (c : ZMod p) ^ 2 = 2) :
    (span {(p : 𝓞 E⁺), θ - c}).IsVerySpecialInert (E.val : E →+* ℂ) ↔
      ¬IsSquare ((c : ZMod p) - 3) ∧ IsSquare (7 : ZMod p) := by
  set v := span {(p : 𝓞 E⁺), θ - c}
  rw [← TauCeti.NumberField.Sqrt2.isSpecialInert_span_sub_intCast_iff minpoly_θ adjoin_θ_eq_top
    α_sq (Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E) hc]
  -- At a special inert `v`, very special inertness is complete splitting in `E⁺_rflx = E⁺(√7)`.
  suffices key : v.IsSpecialInert E →
      ((v.primesOver (𝓞 Eᵣ⁺)).ncard = finrank (𝓞 E⁺) (𝓞 Eᵣ⁺) ↔ IsSquare (7 : ZMod p)) from
    ⟨fun h ↦ ⟨h.toIsSpecialInert, (key h.toIsSpecialInert).mp h.ncard_primesOver_eq_finrank⟩,
      fun ⟨h, h7⟩ ↦ ⟨h, (key h).mpr h7⟩⟩
  intro h
  have hN : absNorm v = p := NumberField.Ideal.absNorm_span_sub_intCast (by
      rw [NumberField.RingOfIntegers.exponent_eq_one_iff.mpr
        (TauCeti.NumberField.Sqrt2.adjoin_eq_top minpoly_θ adjoin_θ_eq_top), Nat.dvd_one]
      exact hp.out.ne_one) (by simp [minpoly_θ, hc])
  -- Special inertness excludes `p = 2` by definition and `p = 7` since `7` ramifies in `E`.
  have hp2 : p ≠ 2 := hN ▸ h.absNorm_ne_two
  have hp7 : p ≠ 7 := by
    rintro rfl
    exact TauCeti.NumberField.Sqrt2.not_isUnramifiedIn_seven_of_sq_eq_sub_three minpoly_θ
      adjoin_θ_eq_top α_sq (Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E)
      (hN ▸ h.isUnramifiedIn)
  have : v.IsMaximal := h.isMaximal
  -- A prime `q ≠ p` does not lie in `v`, which lies over `p`.
  have hq {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) : (q : 𝓞 E⁺) ∉ v :=
    natCast_notMem_of_coprime_absNorm h.isMaximal.ne_top
      (hN ▸ (Nat.coprime_primes hq hp.out).mpr hpq.symm)
  have h2 : (2 : 𝓞 E⁺) ∉ v := by simpa using hq Nat.prime_two hp2
  have h7 : (7 : 𝓞 E⁺) ∉ v := by simpa using hq (by norm_num) hp7
  rw [ncard_primesOver_eq_finrank_iff_isSquare_quotientMk
    finrank_maximalRealSubfield_E_maximalRealSubfield_reflexiveClosure sqrtSeven_sq
    sqrtSeven_notMem_range v h2 h7]
  simpa using isSquare_quotientMk_intCast_iff_of_absNorm_eq hN 7

/-- The prime `(17, θ - 6)` of `E⁺` is special inert in `E`: modulo it `a² ≡ 3`, which is not a
square modulo `17`. -/
theorem isSpecialInert_span_seventeen_sub_six : (span {(17 : 𝓞 E⁺), θ - 6}).IsSpecialInert E :=
  TauCeti.NumberField.Sqrt2.isSpecialInert_span_seventeen_sub_six minpoly_θ adjoin_θ_eq_top α_sq
    (Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E)

/-- **A special inert prime that is not very special inert.** The prime `(17, θ - 6)` of `E⁺` does
not split in `E⁺_rflx = ℚ(√2, √7)`, since `7` is not a square modulo `17`. -/
theorem not_isVerySpecialInert_span_seventeen_sub_six :
    ¬(span {(17 : 𝓞 E⁺), θ - 6}).IsVerySpecialInert (E.val : E →+* ℂ) := by
  have hc : ((6 : ℤ) : ZMod 17) ^ 2 = 2 := by decide
  have h7 : ¬IsSquare (7 : ZMod 17) := by unfold IsSquare; decide
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h := isVerySpecialInert_span_sub_intCast_iff hc
  simp only [Nat.cast_ofNat, Int.cast_ofNat] at h
  exact fun hv ↦ h7 (h.mp hv).2

/-- **A very special inert prime.** The prime `(103, θ - 38)` of `E⁺` is special inert in `E`,
since `a² ≡ 35` modulo it and `35` is not a square modulo `103`, and it splits in
`E⁺_rflx = ℚ(√2, √7)`, since `7 ≡ 25²` modulo `103`. -/
theorem isVerySpecialInert_span_one_hundred_three_sub_thirty_eight :
    (span {(103 : 𝓞 E⁺), θ - 38}).IsVerySpecialInert (E.val : E →+* ℂ) := by
  have hc : ((38 : ℤ) : ZMod 103) ^ 2 = 2 := by decide
  have hsq : ¬IsSquare ((38 : ZMod 103) - 3) := by unfold IsSquare; decide
  have h7 : IsSquare (7 : ZMod 103) := ⟨25, by decide⟩
  have : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  have h := isVerySpecialInert_span_sub_intCast_iff hc
  simp only [Nat.cast_ofNat, Int.cast_ofNat] at h
  exact h.mpr ⟨hsq, h7⟩

end TauCeti.NonGaloisQuarticCMType
