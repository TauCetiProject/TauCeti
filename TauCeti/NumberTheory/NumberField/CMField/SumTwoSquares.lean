/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.SumTwoSquares
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.Unramified
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Quadratic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Sums of two squares in the maximal real subfield of a CM field

Let `K` be a CM field containing a primitive fourth and a primitive seventh root of unity, such
as a primitive `5040`-th root of unity, and `K⁺` its maximal real subfield. Then `K = K⁺(i)`
with `i² = -1`, and `K / K⁺` is unramified at every finite place
(`NumberField.IsCMField.isUnramifiedAt_of_isPrimitiveRoot`). So every unit of a completion `K⁺_v`
at a finite place is a norm from `K`, that is a sum of two squares in `K⁺_v`
(`NumberField.IsCMField.exists_sq_add_sq_of_isPrimitiveRoot`).

Combined with the Hasse principle for sums of two squares, this gives the arithmetic input to the
classical proof of Landherr's theorem for hermitian forms over such a field `K`
(`NumberField.IsCMField.exists_sq_add_sq_add_mul_eq_of_isPrimitiveRoot`): for `p, q, B ∈ K⁺` with
`p` totally positive and, at each finite place, `p` or `q` a unit, there are `a, b, c, d ∈ K⁺` with
`p = a² + c² + (q p - B²) (b² + d²)` and `a b + c d = 0`. So `p` is the value
`conj α * α + (q p - B²) * conj β * β` of the hermitian form `⟨1, q p - B²⟩` at `α = a + c i` and
`β = i (b + d i)`, for which `conj β * α` lies in `K⁺`. Over every CM field, the Hasse principle
for representing `1` and Landherr's theorem are proved without these lemmas, through the
Hasse–Minkowski theorem and the local-global principle for norm forms
(`TauCeti.NumberTheory.NumberField.CMField.HasseRepresentation`).

## Main results

* `NumberField.IsCMField.exists_sq_add_sq_of_isPrimitiveRoot`: the units of the completions of
  `K⁺` are sums of two squares.
* `NumberField.IsCMField.exists_sq_add_sq_or_of_isPrimitiveRoot`: if, at each finite place, `p`
  or `q` is a unit, then `p` or the nonzero `q` is a sum of two squares in the completion.
* `NumberField.IsCMField.exists_sq_add_sq_add_mul_eq_of_isPrimitiveRoot`: the input to the
  classical proof of Landherr's theorem with these roots of unity.
* `IsPrimitiveRoot.exists_hermitian_eq_one`: for a primitive fourth root of unity in `K`, a binary
  hermitian form `⟨p, β; conj β, q⟩` with `p` totally positive and, at each finite place, `p` or
  the nonzero `q` a sum of two squares in the completion, represents `1`; with these roots of
  unity this is the global step of the classical proof of the Hasse principle for representing
  `1`.

## References

* W. Landherr, *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper*,
  Abh. Math. Sem. Univ. Hamburg 11 (1936), 245–248.
* J.-P. Serre, *Local Fields*, Chapter V, §2 (the norm of an unramified extension maps the units
  onto the units).

## Provenance

`NumberField.IsCMField.exists_sq_add_sq_add_mul_eq_of_isPrimitiveRoot` follows
`New.exists_sq_add_sq_quadraticAlgebra` in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Adelic/Landherr.lean`, where the units are prescribed at places of `K` and the conclusion
is a norm from a quadratic algebra over `F[X] / (X² - (q p - B²))`; here the units are prescribed at
the places of `K⁺` and the conclusion is stated in coordinates over `K⁺`. Its local input
(`New.mem_closure_range_norm_of_apply_eq`, through the norms `conj y * y` of units of the integral
finite adeles of `K`) is replaced here by the unramifiedness of `K / K⁺`.

`IsPrimitiveRoot.exists_hermitian_eq_one` follows the algebraic part of
`New.Core.exists_form_eq_one` in the same file, stated for a binary hermitian form in coordinates
over `K`, with `NumberField.IsCMField.complexConj K` in place of a star structure.
-/

public section

open IsDedekindDomain NumberField

namespace NumberField.IsCMField

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

local notation3 "K⁺" => maximalRealSubfield K

/-- **Units of the completions of `K⁺` are sums of two squares.** Let `K` be a CM field containing
a primitive fourth and a primitive seventh root of unity. Then every unit `a` of the completion of
`K⁺` at a finite place is a sum of two squares in that completion. -/
theorem exists_sq_add_sq_of_isPrimitiveRoot {ζ₄ ζ₇ : K} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (v : HeightOneSpectrum (𝓞 K⁺)) {a : v.adicCompletion K⁺}
    (ha : Valued.v a = 1) : ∃ x y : v.adicCompletion K⁺, a = x ^ 2 + y ^ 2 := by
  have hsq : ζ₄ ^ 2 = -1 := h₄.sq_eq_neg_one
  have hθ : ζ₄ ∉ Set.range (algebraMap K⁺ K) := by
    rintro ⟨r, rfl⟩
    exact h₄.notMem_maximalRealSubfield (by decide) r.property
  -- `K / K⁺` is unramified at every place of `K` above `v`
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  have hU : ∃ w : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal},
      Algebra.IsUnramifiedAt (𝓞 K⁺) w.val.asIdeal :=
    ⟨⟨⟨P, hP.isPrime, Ideal.ne_bot_of_mem_primesOver v.ne_bot ⟨hP.isPrime, hPv⟩⟩, hPv⟩,
      isUnramifiedAt_of_isPrimitiveRoot h₄ h₇ P⟩
  obtain ⟨x, y, h⟩ := TauCeti.exists_sq_sub_mul_sq_of_isUnramifiedAt hθ
    (d := -1) (by rw [hsq, map_neg, map_one]) hU ha
  exact ⟨x, y, by rw [h, map_neg, map_one, neg_one_mul, sub_neg_eq_add]⟩

/-- If, at every finite place of `K⁺`, the element `p` or the element `q` has valuation `1`, then
at every finite place `p`, or the nonzero `q`, is a sum of two squares in the completion: the local
hypothesis of `TauCeti.ClassFieldTheory.exists_sq_add_sq_add_mul_eq`. -/
theorem exists_sq_add_sq_or_of_isPrimitiveRoot {ζ₄ ζ₇ : K} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {p q : K⁺}
    (hpq : ∀ v : HeightOneSpectrum (𝓞 K⁺), v.valuation K⁺ p = 1 ∨ v.valuation K⁺ q = 1)
    (v : HeightOneSpectrum (𝓞 K⁺)) :
    (∃ x y : v.adicCompletion K⁺, algebraMap K⁺ (v.adicCompletion K⁺) p = x ^ 2 + y ^ 2) ∨
      q ≠ 0 ∧ ∃ x y : v.adicCompletion K⁺,
        algebraMap K⁺ (v.adicCompletion K⁺) q = x ^ 2 + y ^ 2 := by
  have hval (t : K⁺) (ht : v.valuation K⁺ t = 1) :
      Valued.v (algebraMap K⁺ (v.adicCompletion K⁺) t) = 1 := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ht]
  rcases hpq v with h | h
  · exact .inl (exists_sq_add_sq_of_isPrimitiveRoot h₄ h₇ v (hval p h))
  · refine .inr ⟨fun hq ↦ ?_, exists_sq_add_sq_of_isPrimitiveRoot h₄ h₇ v (hval q h)⟩
    rw [hq, map_zero] at h
    exact zero_ne_one h

/-- **The arithmetic input to the classical proof of Landherr's theorem.** Let `K` be a CM field
containing a primitive fourth and a primitive seventh root of unity, and `p, q, B ∈ K⁺` with `p`
totally positive, such that at every finite place of `K⁺` the element `p` or the element `q` has
valuation `1`. Then there are `a, b, c, d ∈ K⁺` with `a² + c² + (q p - B²) (b² + d²) = p` and `a b +
c d = 0`. -/
theorem exists_sq_add_sq_add_mul_eq_of_isPrimitiveRoot {ζ₄ ζ₇ : K} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {p q : K⁺} (B : K⁺) (hp : IsTotallyPositive p)
    (hpq : ∀ v : HeightOneSpectrum (𝓞 K⁺), v.valuation K⁺ p = 1 ∨ v.valuation K⁺ q = 1) :
    ∃ a b c d : K⁺, a ^ 2 + c ^ 2 + (q * p - B ^ 2) * (b ^ 2 + d ^ 2) = p ∧
      a * b + c * d = 0 :=
  TauCeti.ClassFieldTheory.exists_sq_add_sq_add_mul_eq hp
    (exists_sq_add_sq_or_of_isPrimitiveRoot h₄ h₇ hpq)

/-- **Representing `1`.** Let `ζ` be a primitive fourth root of unity in `K`, and `p, q ∈ K⁺` with
`p` totally positive such that at every finite place of `K⁺` the element `p`, or the nonzero element
`q`, is a sum of two squares in the completion. Then for every `β ∈ K` the hermitian form
`⟨p, β; conj β, q⟩` represents `1`: there are `x, y ∈ K` with
`conj x * x * p + conj x * y * β + conj y * x * conj β + conj y * y * q = 1`. -/
theorem _root_.IsPrimitiveRoot.exists_hermitian_eq_one {ζ : K} (h : IsPrimitiveRoot ζ 4)
    {p q : K⁺} (β : K) (hp : IsTotallyPositive p)
    (hloc : ∀ v : HeightOneSpectrum (𝓞 K⁺),
      (∃ x y : v.adicCompletion K⁺, algebraMap K⁺ (v.adicCompletion K⁺) p = x ^ 2 + y ^ 2) ∨
        q ≠ 0 ∧ ∃ x y : v.adicCompletion K⁺,
          algebraMap K⁺ (v.adicCompletion K⁺) q = x ^ 2 + y ^ 2) :
    ∃ x y : K, complexConj K x * x * p + complexConj K x * y * β +
      complexConj K y * x * complexConj K β + complexConj K y * y * q = 1 := by
  set c := complexConj K
  have hreal (r : K⁺) : c r = r := complexConj_apply_eq_self K r
  -- The real part `B = (β + conj β) / 2` of `β` lies in `K⁺`.
  let B : K⁺ := ⟨(β + c β) / 2, (complexConj_eq_self_iff K _).1 (by
    rw [map_div₀, map_add, complexConj_apply_apply, map_ofNat, add_comm])⟩
  have hB : β + c β = 2 * (B : K) := by
    dsimp only [B]
    exact (mul_div_cancel₀ _ two_ne_zero).symm
  obtain ⟨a, b, d, e, h_sum, h_orth⟩ :=
    TauCeti.ClassFieldTheory.exists_sq_add_sq_add_mul_eq (B := B) hp hloc
  have h_sum' : (a : K) ^ 2 + d ^ 2 + (q * p - B ^ 2) * (b ^ 2 + e ^ 2) = p := by
    exact_mod_cast congrArg Subtype.val h_sum
  have h_orth' : (a : K) * b + d * e = 0 := by exact_mod_cast congrArg Subtype.val h_orth
  -- With `i = ζ`, put `α = a + d i` and `γ = i (b + e i)`; then `conj γ * α` is real.
  have hi : ζ * ζ = -1 := by rw [← sq, h.sq_eq_neg_one]
  -- Conjugation inverts the root of unity `ζ`, and `ζ⁻¹ = -ζ`.
  have hci : c ζ = -ζ := by
    rw [complexConj_eq_inv_of_pow_eq_one four_ne_zero h.pow_eq_one]
    exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, hi, neg_neg])
  set α : K := a + d * ζ
  set γ : K := b * ζ - e
  have hα : c α * α = a ^ 2 + d ^ 2 := by
    simp only [α, map_add, map_mul, hreal, hci]
    linear_combination -(d : K) ^ 2 * hi
  have hγ : c γ * γ = b ^ 2 + e ^ 2 := by
    simp only [γ, map_sub, map_mul, hreal, hci]
    linear_combination -(b : K) ^ 2 * hi
  have h_cross : c γ * α = c α * γ := by
    simp only [α, γ, map_add, map_sub, map_mul, hreal, hci]
    linear_combination -2 * ζ * h_orth'
  -- `p` is positive at a real place of `K⁺`, so it is nonzero.
  have hp0 : (p : K) ≠ 0 := fun h0 ↦ by
    have hw := isTotallyPositive_iff.1 hp _ (IsTotallyReal.isReal (Classical.arbitrary _))
    have hp' : p = 0 := ZeroMemClass.coe_eq_zero.1 h0
    simp [hp'] at hw
  refine ⟨(α - γ * B) / p, γ, ?_⟩
  simp only [map_div₀, map_sub, map_mul, hreal]
  field_simp
  linear_combination h_sum' + hα + (q * p - B ^ 2 : K) * hγ + (c α * γ - c γ * γ * B) * hB
    + (c β - B) * h_cross

end NumberField.IsCMField
