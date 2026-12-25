/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Order
import TauCeti.Data.Nat.Digits
import TauCeti.NumberTheory.AddCharacter.Trace
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.GaussSum.Stickelberger
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# The valuation of Jacobi-type quotients above `p`

Let `p` be a prime and `ψ(x) = ζ ^ x` an additive character of `𝔽_p`. For a prime `P` above `p`
such that `ζ - 1` is a uniformizer at `P`, that is `ord_P(ζ - 1) = 1`, let `ω` be the Teichmüller
character of `𝔽_p` for `P`, so that `ω(x)` reduces to `x` modulo `P`. Write `⟨x⟩ = x - ⌊x⌋` for the
fractional part and `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋` (`TauCeti.jacobiTypeQuotientOrder`, in
`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Order`), a function of `x` modulo `ℤ`.
Write `ord_P` for the integer-valued discrete order at `P`, so that `ord_P(ζ - 1) = 1` and
`ord_P(p) = p - 1`; Lean's valuation at `P` takes values in `ℤᵐ⁰` and is `v x = exp (-ord_P(x))`.
The order normalised by `p` is `ord_P(x) / ord_P(p)`. Stickelberger's theorem gives the order of
the Jacobi-type quotient `J_c(ω⁻ᵃ, ψ)` of `TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic`
at `P`: with `x = a / (p - 1)`, `ord_P(J_c(ω⁻ᵃ, ψ)) = (p - 1) · m_c(x)`, so its order normalised by
`p` is `m_c(x)`. In Lean's multiplicative notation the second statement reads
`v (J_c(ω⁻ᵃ, ψ)) = v (p) ^ m_c(x)`, and it holds as well at every place `w` lying over `P` of a
Dedekind domain containing the values, where `ord_w(J_c(ω⁻ᵃ, ψ)) / ord_w(p)` is again `m_c(x)`.
The formula depends on `P` through `ω`: at another prime `P'` above `p`, with `ζ - 1` a
uniformizer at `P'`, it holds for the Teichmüller character of `P'`, and it transports from there
to the places lying over `P'`.

## Main results

* `TauCeti.valuation_gaussSumPowDiv_inv_pow`: Stickelberger's valuation of `j_c(ω⁻ᵃ, ψ)` above
  `p`, over any finite field of characteristic `p`, through base-`p` digit sums.
* `TauCeti.valuation_jacobiTypeQuotient_inv_pow`: over `𝔽_p`, the order of `J_c(ω⁻ᵃ, ψ)` at `P`
  is `(p - 1) · m_c(a / (p - 1))` in the normalisation `ord_P(ζ - 1) = 1`.
* `TauCeti.valuation_jacobiTypeQuotient_inv_pow_eq_zpow`,
  `TauCeti.valuation_jacobiTypeQuotient_inv_pow_eq_zpow_of_liesOver`: the order of `J_c(ω⁻ᵃ, ψ)`
  is `m_c(a / (p - 1))` in the normalisation `ord_P(p) = 1`, at `P` and at every place lying over
  `P` of a Dedekind extension of the coefficients, ramified or not.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2 (Stickelberger's theorem)
  and Theorem 15.1.
* K. Rubin, *Kolyvagin's system of Gauss sums*, in Arithmetic Algebraic Geometry (Texel, 1989),
  Progr. Math. 89 (1991), 309–324.
* The order of `J_c` corresponds to part of `New.OddPart.exists_isJacobiFamily` in
  `src/Lib/Cyclotomic/Stickelberger.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open AddChar MulChar

namespace TauCeti

open IsDedekindDomain

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}

omit [IsDedekindDomain R] [IsFractionRing R K] in
/-- Reading `j_c(χ, ψ)` for characters with values in `R` through the fraction field. -/
private theorem gaussSumPowDiv_ringHomComp {F : Type*} [Field F] [Fintype F] (c : ℕ)
    (χ : MulChar F R) (ψ : AddChar F R) :
    gaussSumPowDiv c (χ.ringHomComp (algebraMap R K))
        ((algebraMap R K).toMonoidHom.compAddChar ψ) =
      algebraMap R K (gaussSum χ ψ) ^ c / algebraMap R K (gaussSum (χ ^ c) ψ) := by
  rw [gaussSumPowDiv_def, MulChar.ringHomComp_pow, MulChar.gaussSum_ringHomComp,
    MulChar.gaussSum_ringHomComp]

/-- **Stickelberger's valuation of `j_c`.** Let `F` be a finite field with `q` elements and
characteristic `p`, `ω` a Teichmüller character with values in a Dedekind domain `R`, reducing to
`f` modulo the prime `v`, and `ψ(x) = ζ ^ Tr(x)` with `ord_v(ζ - 1) = 1`. For `0 ≤ a < q - 1`, the
quotient `j_c(ω⁻ᵃ, ψ) = g(ω⁻ᵃ, ψ) ^ c / g(ω⁻ᶜᵃ, ψ)`, read in the fraction field, has order
`c s(a) - s(c a mod (q - 1))` at `v`, where `s` is the base-`p` digit sum. -/
theorem valuation_gaussSumPowDiv_inv_pow {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    {f : F →+* R ⧸ v.asIdeal} {ω : MulChar F R} {ζ : R} {ψ : AddChar F R}
    (hω : ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x)
    (hψ : ∀ x, ψ x = ζ ^ (Algebra.trace (ZMod p) F x).val)
    (hζ : v.intValuation (ζ - 1) = WithZero.exp (-1)) (c : ℕ) {a : ℕ}
    (ha : a < Fintype.card F - 1) :
    v.valuation K (gaussSumPowDiv c ((ω⁻¹ ^ a).ringHomComp (algebraMap R K))
        ((algebraMap R K).toMonoidHom.compAddChar ψ)) =
      WithZero.exp (-(c * (Nat.digits p a).sum -
        (Nat.digits p (c * a % (Fintype.card F - 1))).sum : ℤ)) := by
  classical
  have hpow : (ω⁻¹ ^ a) ^ c = ω⁻¹ ^ (c * a % (Fintype.card F - 1)) := by
    rw [← pow_mul, mul_comm a c, ← pow_eq_pow_mod _ ω⁻¹.pow_card_sub_one_eq_one]
  -- Stickelberger's valuations of the numerator and the denominator
  have hca : c * a % (Fintype.card F - 1) < Fintype.card F - 1 := Nat.mod_lt _ (by omega)
  have hnum := intValuation_gaussSum_inv_pow hω hψ hζ ha
  have hden := intValuation_gaussSum_inv_pow hω hψ hζ hca
  rw [gaussSumPowDiv_ringHomComp, hpow]
  simp only [map_div₀, map_pow, HeightOneSpectrum.valuation_of_algebraMap, hnum, hden,
    ← WithZero.exp_nsmul, ← WithZero.exp_sub]
  congr 1
  push_cast
  ring

/-- Over `𝔽_p`, the exponents below `p - 1` are their own digit sums, so for `a < p - 1` the order
of `j_c(ω⁻ᵃ, ψ)` at `v` in `valuation_gaussSumPowDiv_inv_pow` is
`c a - (c a mod (p - 1)) = (p - 1) ⌊c a / (p - 1)⌋`. -/
private theorem valuation_gaussSumPowDiv_inv_pow_of_lt {f : ZMod p →+* R ⧸ v.asIdeal}
    {ω : MulChar (ZMod p) R} {ζ : R} {ψ : AddChar (ZMod p) R}
    (hω : ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x)
    (hψ : ∀ x, ψ x = ζ ^ x.val) (hζ : v.intValuation (ζ - 1) = WithZero.exp (-1)) (c : ℕ)
    {a : ℕ} (ha : a < p - 1) :
    v.valuation K (gaussSumPowDiv c ((ω⁻¹ ^ a).ringHomComp (algebraMap R K))
        ((algebraMap R K).toMonoidHom.compAddChar ψ)) =
      WithZero.exp (-((p - 1 : ℕ) * (c * a / (p - 1) : ℕ) : ℤ)) := by
  have hcard : Fintype.card (ZMod p) - 1 = p - 1 := by rw [ZMod.card]
  have hψ' (x : ZMod p) : ψ x = ζ ^ (Algebra.trace (ZMod p) (ZMod p) x).val := by
    rw [Algebra.trace_self_apply, hψ]
  have hsa : (Nat.digits p a).sum = a := Nat.sum_digits_of_lt (by omega)
  have hsca : (Nat.digits p (c * a % (p - 1))).sum = c * a % (p - 1) :=
    Nat.sum_digits_of_lt ((Nat.mod_lt _ (by omega)).trans (by omega))
  rw [valuation_gaussSumPowDiv_inv_pow hω hψ' hζ c (hcard ▸ ha), hcard, hsa, hsca]
  have h : ((p - 1 : ℕ) : ℤ) * ((c * a / (p - 1) : ℕ) : ℤ) + ((c * a % (p - 1) : ℕ) : ℤ) =
      c * a := by
    exact_mod_cast Nat.div_add_mod (c * a) (p - 1)
  congr 1
  linear_combination h

/-- The order of `J_c(ω⁻ᵃ, ψ)` at `v` over `𝔽_p`, for `a < p - 1`. -/
private theorem valuation_jacobiTypeQuotient_inv_pow_of_lt {f : ZMod p →+* R ⧸ v.asIdeal}
    {ω : MulChar (ZMod p) R} {ζ : R} {ψ : AddChar (ZMod p) R}
    (hω : ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x)
    (hψ : ∀ x, ψ x = ζ ^ x.val) (hζ : v.intValuation (ζ - 1) = WithZero.exp (-1)) (c : ℕ)
    {a : ℕ} (ha : a < p - 1) :
    v.valuation K (jacobiTypeQuotient c ((ω⁻¹ ^ a).ringHomComp (algebraMap R K))
        ((algebraMap R K).toMonoidHom.compAddChar ψ)) =
      WithZero.exp (-((p - 1 : ℕ) * jacobiTypeQuotientOrder c ((a : ℚ) / (p - 1 : ℕ)) : ℤ)) := by
  classical
  set n := p - 1
  have hn0 : 0 < n := by omega
  have hord : ω⁻¹ ^ n = 1 := by simpa only [ZMod.card] using ω⁻¹.pow_card_sub_one_eq_one
  -- the complementary exponent `a'`, with `ω⁻ᵃ'` the inverse of `ω⁻ᵃ`
  set a' := (n - a) % n with ha'
  have hinv : (ω⁻¹ ^ a)⁻¹ = ω⁻¹ ^ a' := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, pow_eq_pow_mod _ hord, ha', Nat.add_mod_mod, Nat.add_sub_cancel' ha.le,
      Nat.mod_self, pow_zero]
  -- `m_c(a / n)` is the difference of the quotients for `a` and its complementary residue `a'`
  have hm : jacobiTypeQuotientOrder c ((a : ℚ) / n) =
      ((c * a / n : ℕ) : ℤ) - ((c * a' / n : ℕ) : ℤ) := by
    rw [jacobiTypeQuotientOrder_natCast_div_natCast, Nat.mod_eq_of_lt ha]
  rw [jacobiTypeQuotient_def, map_div₀, MulChar.ringHomComp_inv, hinv,
    valuation_gaussSumPowDiv_inv_pow_of_lt hω hψ hζ c ha,
    valuation_gaussSumPowDiv_inv_pow_of_lt hω hψ hζ c (Nat.mod_lt _ hn0), ← WithZero.exp_sub, hm]
  congr 1
  ring

/-- **The order of `J_c` above `p`, normalised by `ord_v(ζ - 1) = 1`.** Let `ω` be a Teichmüller
character of `𝔽_p` with values in a Dedekind domain `R`, reducing to `f` modulo the prime `v`, and
`ψ(x) = ζ ^ x` with `ord_v(ζ - 1) = 1`. For every natural number `a`, the quotient
`J_c(ω⁻ᵃ, ψ)`, read in the fraction field, has order `(p - 1) · m_c(a / (p - 1))` at `v`. -/
theorem valuation_jacobiTypeQuotient_inv_pow {f : ZMod p →+* R ⧸ v.asIdeal}
    {ω : MulChar (ZMod p) R} {ζ : R} {ψ : AddChar (ZMod p) R}
    (hω : ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x)
    (hψ : ∀ x, ψ x = ζ ^ x.val) (hζ : v.intValuation (ζ - 1) = WithZero.exp (-1))
    (c a : ℕ) :
    v.valuation K (jacobiTypeQuotient c ((ω⁻¹ ^ a).ringHomComp (algebraMap R K))
        ((algebraMap R K).toMonoidHom.compAddChar ψ)) =
      WithZero.exp (-((p - 1 : ℕ) * jacobiTypeQuotientOrder c ((a : ℚ) / (p - 1 : ℕ)) : ℤ)) := by
  set n := p - 1
  have hn0 : 0 < n := by have := (Fact.out : p.Prime).two_le; omega
  have hord : ω⁻¹ ^ n = 1 := by simpa only [ZMod.card] using ω⁻¹.pow_card_sub_one_eq_one
  -- Both sides only depend on `a` modulo `n`.
  have hm : jacobiTypeQuotientOrder c ((a : ℚ) / n) =
      jacobiTypeQuotientOrder c (((a % n : ℕ) : ℚ) / n) := by
    rw [jacobiTypeQuotientOrder_natCast_div_natCast, jacobiTypeQuotientOrder_natCast_div_natCast,
      Nat.mod_mod]
  rw [pow_eq_pow_mod a hord, hm]
  exact valuation_jacobiTypeQuotient_inv_pow_of_lt hω hψ hζ c (Nat.mod_lt _ hn0)

/-- **The order of `J_c` above `p`, normalised by `ord_v(p) = 1`.** Under the hypotheses of
`valuation_jacobiTypeQuotient_inv_pow`, `v(J_c(ω⁻ᵃ, ψ)) = v(p) ^ m_c(a / (p - 1))`: the quotient
`J_c(ω⁻ᵃ, ψ)` has order `m_c(a / (p - 1))` at `v` in the normalisation `ord_v(p) = 1`. -/
theorem valuation_jacobiTypeQuotient_inv_pow_eq_zpow {f : ZMod p →+* R ⧸ v.asIdeal}
    {ω : MulChar (ZMod p) R} {ζ : R} {ψ : AddChar (ZMod p) R}
    (hω : ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x)
    (hψ : ∀ x, ψ x = ζ ^ x.val) (hζ : v.intValuation (ζ - 1) = WithZero.exp (-1))
    (c a : ℕ) :
    v.valuation K (jacobiTypeQuotient c ((ω⁻¹ ^ a).ringHomComp (algebraMap R K))
        ((algebraMap R K).toMonoidHom.compAddChar ψ)) =
      v.valuation K (p : K) ^ jacobiTypeQuotientOrder c ((a : ℚ) / (p - 1 : ℕ)) := by
  -- `p` has order `p - 1` at `v`.
  have hζp : ζ ^ p = 1 := AddChar.pow_eq_one_of_apply_eq_pow_trace (F := ZMod p) (ψ := ψ)
    fun x ↦ by rw [Algebra.trace_self_apply, hψ]
  have hp : v.valuation K (p : K) = WithZero.exp (-((p - 1 : ℕ) : ℤ)) := by
    rw [← map_natCast (algebraMap R K), HeightOneSpectrum.valuation_of_algebraMap,
      Valuation.map_natCast_eq_exp_of_pow_eq_one _ hζp hζ]
  rw [valuation_jacobiTypeQuotient_inv_pow hω hψ hζ c a, hp, ← WithZero.exp_zsmul, smul_eq_mul]
  congr 1
  ring

/-- **The order of `J_c` above `p` after an extension of the coefficients.** Let `B` be a
Dedekind domain over `R`, with fraction field `L`, and `w` a prime of `B` lying over `v`. Under
the hypotheses of `valuation_jacobiTypeQuotient_inv_pow` at `v`, which ask that `ω` reduce to
`f` modulo `v` and that `ζ - 1` be a uniformizer at `v`, the quotient `J_c(ω⁻ᵃ, ψ)`, read in `L`,
satisfies `w(J_c(ω⁻ᵃ, ψ)) = w(p) ^ m_c(a / (p - 1))`, however `w` ramifies over `v`: it has order
`m_c(a / (p - 1))` at `w` in the normalisation `ord_w(p) = 1`. A place of `L` over another prime
`v'` of `R` above `p` is covered by applying this to `v'`, with the Teichmüller character of `v'`
in place of `ω`, provided `ζ - 1` is also a uniformizer at `v'`. -/
theorem valuation_jacobiTypeQuotient_inv_pow_eq_zpow_of_liesOver {B L : Type*} [CommRing B]
    [IsDedekindDomain B] [Algebra R B] [Module.IsTorsionFree R B] [Field L] [Algebra R L]
    [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L] (w : HeightOneSpectrum B)
    [w.asIdeal.LiesOver v.asIdeal] {f : ZMod p →+* R ⧸ v.asIdeal} {ω : MulChar (ZMod p) R}
    {ζ : R} {ψ : AddChar (ZMod p) R} (hω : ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x)
    (hψ : ∀ x, ψ x = ζ ^ x.val) (hζ : v.intValuation (ζ - 1) = WithZero.exp (-1))
    (c a : ℕ) :
    w.valuation L (jacobiTypeQuotient c ((ω⁻¹ ^ a).ringHomComp (algebraMap R L))
        ((algebraMap R L).toMonoidHom.compAddChar ψ)) =
      w.valuation L (p : L) ^ jacobiTypeQuotientOrder c ((a : ℚ) / (p - 1 : ℕ)) := by
  -- `L` is an extension of the fraction field `K` of `R`, since `R → B → L` is injective.
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 <| by
    rw [IsScalarTower.algebraMap_eq R B L, RingHom.coe_comp]
    exact (IsFractionRing.injective B L).comp
      (Module.isTorsionFree_iff_algebraMap_injective.1 inferInstance)
  let := FractionRing.liftAlgebra R L
  -- Transport `J_c` and `p` from `K` to `L`; their valuations at `w` are those at `v` to the
  -- power `e`, the ramification index of `w` over `v`.
  have hJ : jacobiTypeQuotient c ((ω⁻¹ ^ a).ringHomComp (algebraMap R L))
      ((algebraMap R L).toMonoidHom.compAddChar ψ) =
        algebraMap (FractionRing R) L
          (jacobiTypeQuotient c ((ω⁻¹ ^ a).ringHomComp (algebraMap R (FractionRing R)))
            ((algebraMap R (FractionRing R)).toMonoidHom.compAddChar ψ)) := by
    rw [map_jacobiTypeQuotient]
    congr 1 <;> ext <;> simp [← IsScalarTower.algebraMap_apply]
  have hp : (p : L) = algebraMap (FractionRing R) L p := (map_natCast _ p).symm
  simp only [hJ, hp, ← HeightOneSpectrum.valuation_liesOver L v w,
    valuation_jacobiTypeQuotient_inv_pow_eq_zpow hω hψ hζ c a]
  -- `(v(p) ^ m) ^ e = (v(p) ^ e) ^ m`.
  simp only [← zpow_natCast, ← zpow_mul, mul_comm]

end TauCeti
