/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Int.ModEq
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
import TauCeti.NumberTheory.GaussSum.OrbitsOfOrderFour
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.ResidueField

/-!
# Signs of Gauss sums over finite modules at one place of a CM field

Let `E` be a CM field with complex conjugation `x ↦ conj x`, finite adeles `𝔸_f` and integral
finite adeles `Ô`, and let `ψ` be an additive character of `𝔸_f` with values in the unit circle.
Let `v` be a finite place and `Q` a finite `Ô`-module on which the indicator of the places other
than `v` acts by zero, so that `Q` lives at `v`. Let `γ : Q → 𝔸_f` be hermitian-quadratic modulo
the kernel of `ψ`: `ψ(γ(t q)) = ψ(conj t · t · γ(q))` for `t ∈ Ô`. This file shows that an
identity between `c`, of absolute value one, and the Gauss sum `∑_{q ∈ Q} ψ(γ(q))`, of the shape
produced by the finite cocycle of the Weil representation of a unitary group, forces `c = 1`.

* If `conj v ≠ v`, the indicator `e` of `{v}` acts as the identity on `Q` and `conj e · e = 0`,
  so every term `ψ(γ(q)) = ψ(γ(e q))` is `1` and the Gauss sum is `#Q`. Then
  `c m₁ m₂ = (∑_q ψ(γ(q))) m₃` with `m₃ / m₂ / m₁ ≥ 0` forces `c = 1`.
* If `conj v = v` and `E` contains a primitive fourth and a primitive seventh root of unity, then
  `2 ∉ v`, so `Q` has no `2`-torsion; a unit `ν` of `Ô` with `conj ν · ν = -1` makes the Gauss sum
  real; and multiplication by a square root `i` of `-1` permutes `Q` with square `-1` and preserves
  the terms. By `TauCeti.eq_one_of_apply_apply_eq_neg`, an identity
  `c r ^ k = (∑_q ψ(γ(q))) r ^ m` with `r ≡ 1 (mod 4)` forces `c = 1`. In the application
  `r = -s`, where `s ^ 2` is the order of the residue field at `v` and `s ≡ 3 (mod 4)`
  (`NumberField.IsCMField.exists_natCard_quotient_eq_sq_and_mod_four_eq_three`).

## Main results

* `IsDedekindDomain.FiniteAdeleRing.indicatorOne_smul_eq_self`,
  `IsDedekindDomain.FiniteAdeleRing.eq_zero_of_algebraMap_smul_eq_zero`: on a module over `Ô`
  living at `v`, the indicator of `{v}` acts as the identity, and an element `r ∉ v` of the
  Dedekind domain acts injectively.
* `NumberField.IsCMField.isOfFinOrder_addChar`, `NumberField.IsCMField.isSelfAdjoint_sum_addChar`:
  the terms of the Gauss sum are roots of unity, and the sum is real when `conj ν · ν = -1` for a
  unit `ν` of `Ô`.
* `NumberField.IsCMField.addChar_eq_one_of_conjPlace_ne`: if `conj v ≠ v`, every term of the
  Gauss sum is `1`.
* `NumberField.IsCMField.eq_one_of_gaussSum_of_conjPlace_ne`: the sign at a place `v` with
  `conj v ≠ v`.
* `NumberField.IsCMField.eq_one_of_gaussSum_of_conjPlace_eq`: the sign at a place `v` with
  `conj v = v`.

## References

* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994).
* M. Harris, S. S. Kudla and W. J. Sweet, *Theta dichotomy for unitary groups*, J. Amer. Math. Soc.
  9 (1996), §1.

## Attribution

Ported from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0) at commit `bc0e48a9c6`,
file `src/Lib/Weil/Construction/FiniteCocycle.lean` (declarations
`New.stdLattice.eq_one_of_gauss_sum_of_inert` and `New.stdLattice.eq_one_of_gauss_sum_of_isSplit`);
that repository descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC). Here the character is any circle-valued additive character, and
the place-specific inputs come from `NumberField.IsCMField.exists_star_mul_self_eq_neg_one` and
`NumberField.IsCMField.two_notMem_and_exists_sub_notMem_of_isPrimitiveRoot`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing ComplexOrder

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {v : HeightOneSpectrum R} {Q : Type*} [AddCommGroup Q]
  [Module (integralAdeles R K) Q]

/-- On a module `Q` over the integral finite adeles `Ô` on which the indicator of the places other
than `v` acts by zero, the indicator of `{v}` acts as the identity. -/
theorem indicatorOne_smul_eq_self
    (h_kill : ∀ q : Q,
      (⟨indicatorOne {v}ᶜ, indicatorOne_mem_integralAdeles _⟩ : integralAdeles R K) • q = 0)
    (q : Q) :
    (⟨indicatorOne {v}, indicatorOne_mem_integralAdeles _⟩ : integralAdeles R K) • q = q := by
  have h_one : (⟨indicatorOne {v}, indicatorOne_mem_integralAdeles _⟩ : integralAdeles R K) +
      ⟨indicatorOne {v}ᶜ, indicatorOne_mem_integralAdeles _⟩ = 1 :=
    Subtype.ext (by simpa using add_sub_cancel (indicatorOne (K := K) {v}) 1)
  rw [← add_zero (_ • q), ← h_kill q, ← add_smul, h_one, one_smul]

/-- On a module `Q` over the integral finite adeles `Ô` on which the indicator of the places other
than `v` acts by zero, every `r ∉ v` acts injectively: `r q = 0` implies `q = 0`. -/
theorem eq_zero_of_algebraMap_smul_eq_zero {r : R} (hr : r ∉ v.asIdeal)
    (h_kill : ∀ q : Q,
      (⟨indicatorOne {v}ᶜ, indicatorOne_mem_integralAdeles _⟩ : integralAdeles R K) • q = 0)
    {q : Q} (hq : algebraMap R (integralAdeles R K) r • q = 0) : q = 0 := by
  have hrK : algebraMap R K r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 fun h ↦ hr (h ▸ v.asIdeal.zero_mem)
  -- `x` has component `r⁻¹` at `v` and `0` elsewhere; it is integral as `r` is a unit at `v`.
  set x := indicatorOne (K := K) {v} * algebraMap K (FiniteAdeleRing R K) (algebraMap R K r)⁻¹
    with hx_def
  have hx : x ∈ integralAdeles R K := by
    refine mem_integralAdeles.2 fun w ↦ ?_
    obtain rfl | hw := eq_or_ne w v
    · rw [mul_apply, indicatorOne_apply_of_mem rfl, one_mul]
      refine (HeightOneSpectrum.algebraMap_mem_adicCompletionIntegers_iff _ _).2
        ((map_inv₀ (w.valuation K) _).trans ?_).le
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_one_iff.2 hr, inv_one]
    · rw [mul_apply, indicatorOne_apply_of_notMem hw, zero_mul]
      exact zero_mem _
  have hx_mul : (⟨x, hx⟩ : integralAdeles R K) * algebraMap R _ r =
      ⟨indicatorOne {v}, indicatorOne_mem_integralAdeles _⟩ := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply R K,
      Subtype.coe_mk, hx_def, mul_assoc, ← map_mul, inv_mul_cancel₀ hrK, map_one, mul_one]
  -- `q` equals its part at `v`, which is `x (r q) = 0`.
  rw [← indicatorOne_smul_eq_self h_kill q, ← hx_mul, mul_smul, hq, smul_zero]

end IsDedekindDomain.FiniteAdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {v : HeightOneSpectrum (𝓞 E)}
  {Q : Type*} [AddCommGroup Q] [Module (integralAdeles (𝓞 E) E) Q]
  {ψ : AddChar 𝔸ᶠ[E] Circle} {γ : Q → 𝔸ᶠ[E]}

/-- If `ψ(γ(t q)) = ψ(conj t · t · γ(q))` for `t ∈ Ô`, then `ψ(γ(0)) = 1`. -/
theorem addChar_apply_zero
    (h_smul : ∀ (t : integralAdeles (𝓞 E) E) (q : Q),
      ψ (γ (t • q)) = ψ (star (t : 𝔸ᶠ[E]) * t * γ q)) :
    ψ (γ 0) = 1 := by
  simpa using h_smul 0 0

/-- If `Q` is finite and `ψ(γ(t q)) = ψ(conj t · t · γ(q))` for `t ∈ Ô`, then every term
`ψ(γ(q))` is a root of unity: `ψ(γ(q)) ^ (#Q ^ 2) = ψ(γ(#Q q)) = ψ(γ(0)) = 1`. -/
theorem isOfFinOrder_addChar [Finite Q]
    (h_smul : ∀ (t : integralAdeles (𝓞 E) E) (q : Q),
      ψ (γ (t • q)) = ψ (star (t : 𝔸ᶠ[E]) * t * γ q)) (q : Q) :
    IsOfFinOrder (ψ (γ q) : ℂ) := by
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card Q ^ 2, pow_pos Nat.card_pos 2, ?_⟩
  set N : integralAdeles (𝓞 E) E := (Nat.card Q : integralAdeles (𝓞 E) E) with hN
  have h := h_smul N q
  rw [hN, Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero', addChar_apply_zero h_smul, ← hN] at h
  have h_sq : Nat.card Q ^ 2 • γ q = star (N : 𝔸ᶠ[E]) * N * γ q := by
    simp [hN, sq, nsmul_eq_mul, mul_assoc]
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, h_sq, ← h, Circle.coe_one]

/-- If `ψ(γ(t q)) = ψ(conj t · t · γ(q))` for `t ∈ Ô` and `Ô` has a unit `ν` with
`conj ν · ν = -1`, then the Gauss sum `∑_{q ∈ Q} ψ(γ(q))` is real: multiplication by `ν` permutes
`Q` and conjugates the terms. -/
theorem isSelfAdjoint_sum_addChar [Fintype Q]
    (h_smul : ∀ (t : integralAdeles (𝓞 E) E) (q : Q),
      ψ (γ (t • q)) = ψ (star (t : 𝔸ᶠ[E]) * t * γ q))
    {ν : (integralAdeles (𝓞 E) E)ˣ} (hν : star ν * ν = -1) :
    IsSelfAdjoint (∑ q : Q, (ψ (γ q) : ℂ)) := by
  rw [IsSelfAdjoint, star_sum]
  refine Fintype.sum_bijective (ν • ·) (MulAction.bijective ν) _ _ fun q ↦ ?_
  rw [Units.smul_def, h_smul, coe_star_mul_self_eq_neg_one hν, neg_one_mul,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.star_def]

/-- Let `v` be a finite place of the CM field `E` with `conj v ≠ v`, and `Q` a module over the
integral finite adeles `Ô` on which the indicator of the places other than `v` acts by zero. If
`ψ(γ(t q)) = ψ(conj t · t · γ(q))` for `t ∈ Ô`, then `ψ(γ(q)) = 1` for every `q ∈ Q`. -/
theorem addChar_eq_one_of_conjPlace_ne (hv : v.conjPlace ≠ v)
    (h_smul : ∀ (t : integralAdeles (𝓞 E) E) (q : Q),
      ψ (γ (t • q)) = ψ (star (t : 𝔸ᶠ[E]) * t * γ q))
    (h_kill : ∀ q : Q,
      (⟨indicatorOne {v}ᶜ, indicatorOne_mem_integralAdeles _⟩ : integralAdeles (𝓞 E) E) • q = 0)
    (q : Q) : ψ (γ q) = 1 := by
  -- The indicator `e` of `{v}` acts as the identity on `Q`, and `conj e · e = 0`.
  have h_zero : star (indicatorOne {v}) * indicatorOne (K := E) {v} = 0 := by
    rw [star_indicatorOne, indicatorOne_mul_indicatorOne,
      show HeightOneSpectrum.conjPlace ⁻¹' {v} ∩ {v} = ∅ by simpa using hv, indicatorOne_empty]
  rw [← indicatorOne_smul_eq_self h_kill q, h_smul, Subtype.coe_mk, h_zero, zero_mul,
    AddChar.map_zero_eq_one]

/-- **The sign of a Gauss sum at a place moved by conjugation.** Let `v` be a finite place of the
CM field `E` with `conj v ≠ v`, and `Q` a finite module over the integral finite adeles `Ô` on
which the indicator of the places other than `v` acts by zero. Let `ψ(γ(t q)) = ψ(conj t · t ·
γ(q))` for `t ∈ Ô`. If `‖c‖ = 1`, `m₁ ≠ 0`, `m₂ ≠ 0`, `0 ≤ m₃ / m₂ / m₁` and
`c m₁ m₂ = (∑_q ψ(γ(q))) m₃`, then `c = 1`. -/
theorem eq_one_of_gaussSum_of_conjPlace_ne [Fintype Q] (hv : v.conjPlace ≠ v)
    (h_smul : ∀ (t : integralAdeles (𝓞 E) E) (q : Q),
      ψ (γ (t • q)) = ψ (star (t : 𝔸ᶠ[E]) * t * γ q))
    (h_kill : ∀ q : Q,
      (⟨indicatorOne {v}ᶜ, indicatorOne_mem_integralAdeles _⟩ : integralAdeles (𝓞 E) E) • q = 0)
    {c m₁ m₂ m₃ : ℂ} (hc : ‖c‖ = 1) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (h_nonneg : 0 ≤ m₃ / m₂ / m₁)
    (h_eq : c * m₁ * m₂ = (∑ q : Q, (ψ (γ q) : ℂ)) * m₃) :
    c = 1 := by
  -- Every term is `1`, so `c = #Q · m₃ / m₂ / m₁` is a nonnegative real of norm one.
  have h_quot : c = Fintype.card Q * (m₃ / m₂ / m₁) := by
    simpa [addChar_eq_one_of_conjPlace_ne hv h_smul h_kill, field, hm₁, hm₂, mul_right_comm]
      using h_eq
  have hc_nonneg : 0 ≤ c := (mul_nonneg (Nat.cast_nonneg _) h_nonneg).trans_eq h_quot.symm
  exact (Complex.eq_coe_norm_of_nonneg hc_nonneg).trans (mod_cast hc)

/-- **The sign of a Gauss sum at a place fixed by conjugation.** Let `E` be a CM field containing
a primitive fourth and a primitive seventh root of unity, `v` a finite place with `conj v = v`,
and `Q` a finite module over the integral finite adeles `Ô` on which the indicator of the places
other than `v` acts by zero. Let `ψ(γ(t q)) = ψ(conj t · t · γ(q))` for `t ∈ Ô`, and
`r ≡ 1 (mod 4)`. If `‖c‖ = 1` and `c r ^ k = (∑_q ψ(γ(q))) r ^ m`, then `c = 1`. -/
theorem eq_one_of_gaussSum_of_conjPlace_eq [Fintype Q] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (hv : v.conjPlace = v)
    (h_smul : ∀ (t : integralAdeles (𝓞 E) E) (q : Q),
      ψ (γ (t • q)) = ψ (star (t : 𝔸ᶠ[E]) * t * γ q))
    (h_kill : ∀ q : Q,
      (⟨indicatorOne {v}ᶜ, indicatorOne_mem_integralAdeles _⟩ : integralAdeles (𝓞 E) E) • q = 0)
    {r : ℤ} (hr : r ≡ 1 [ZMOD 4]) {k m : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (h_eq : c * r ^ k = (∑ q : Q, (ψ (γ q) : ℂ)) * r ^ m) :
    c = 1 := by
  -- `Q` has no `2`-torsion, since `2 ∉ v`.
  have h2 : (2 : 𝓞 E) ∉ v.asIdeal := (two_notMem_and_exists_sub_notMem_of_isPrimitiveRoot h₄ h₇
    v.asIdeal (HeightOneSpectrum.map_asIdeal_of_conjPlace_eq hv)).1
  have h_tors (q : Q) (hq : -q = q) : q = 0 :=
    eq_zero_of_algebraMap_smul_eq_zero h2 h_kill <| by
      rw [map_ofNat, two_smul]
      nth_rw 1 [← hq]
      exact neg_add_cancel q
  -- Multiplication by a square root `i` of `-1` has square `-1` and preserves the terms.
  obtain ⟨i, rfl⟩ : ∃ i : 𝓞 E, (i : E) = ζ₄ := ⟨⟨ζ₄, h₄.isIntegral (by norm_num)⟩, rfl⟩
  have hi : i * i = -1 := by
    have h := (h₄.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right
    exact_mod_cast (sq (i : E)).symm.trans h
  have hi_star : star (algebraMap E 𝔸ᶠ[E] i) * algebraMap E 𝔸ᶠ[E] i = 1 := by
    rw [← algebraMap_complexConj, ← map_mul,
      complexConj_eq_inv_of_pow_eq_one four_ne_zero h₄.pow_eq_one,
      inv_mul_cancel₀ (h₄.ne_zero four_ne_zero), map_one]
  -- The two `𝓞 E`-algebra structures on `𝔸_f` (through `Ô` and through `E`) agree.
  have hi_coe : ((algebraMap (𝓞 E) (integralAdeles (𝓞 E) E) i : integralAdeles (𝓞 E) E) :
      𝔸ᶠ[E]) = algebraMap E 𝔸ᶠ[E] i :=
    IsScalarTower.algebraMap_apply (𝓞 E) E 𝔸ᶠ[E] i
  let rot (q : Q) : Q := algebraMap (𝓞 E) (integralAdeles (𝓞 E) E) i • q
  have h_rot_term (q : Q) : (ψ (γ (rot q)) : ℂ) = ψ (γ q) := by
    rw [h_smul, hi_coe, hi_star, one_mul]
  have h_rot_sq (q : Q) : rot (rot q) = -q := by
    simp only [rot, smul_smul, ← map_mul, hi, map_neg, map_one, neg_one_smul]
  -- The sum is real, as `Ô` has a unit `ν` with `conj ν · ν = -1`.
  obtain ⟨ν, hν⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  exact TauCeti.eq_one_of_apply_apply_eq_neg h_tors h_rot_sq h_rot_term
    (isOfFinOrder_addChar h_smul) (by simp [addChar_apply_zero h_smul])
    (isSelfAdjoint_sum_addChar h_smul hν) hr hc h_eq

end NumberField.IsCMField
