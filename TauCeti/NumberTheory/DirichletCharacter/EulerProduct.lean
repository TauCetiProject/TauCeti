/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Pow.EulerFactor

/-!
# Euler products of Dirichlet `L`-series over a set of primes

Mathlib's Euler product `DirichletCharacter.LSeries_eulerProduct_hasProd` runs over all primes.
Deleting any finite set `S` of primes from the Euler product multiplies the value by the finite
product `∏_{q ∈ S} (1 - χ(q) q⁻ˢ)`, while omitting primes where `χ` vanishes changes nothing
because their local factors are `1`. This file proves the combined statement
(`DirichletCharacter.LSeries_eulerProduct_hasProd_subtype_of_finset`) and derives its main
specializations: the product of `(1 - χ(p) p⁻ˢ)⁻¹` over any set of primes outside which `χ`
vanishes (`S = ∅`), the truncated Euler product of `ζ(s)` with any finite set `S` of primes
removed (`χ = 1` modulo `1`), and the Euler product of `LFunctionTrivChar N` over the primes not
dividing `N`. It also records the nonvanishing of a truncated zeta value
`∏_{q ∈ S} (1 - q⁻ˢ) · ζ(s)` on the closed half-plane `1 ≤ re s` whenever `1 ∉ S`.

## Main results

* `DirichletCharacter.LSeries_eulerProduct_hasProd_subtype_of_finset`: the Euler product of
  `L(χ, s)` over a set of primes obtained by removing a finite set `S` of primes and any primes
  where `χ` vanishes.
* `DirichletCharacter.LSeries_eulerProduct_hasProd_subtype`: the Euler product of `L(χ, s)` over
  any set of primes outside which `χ` vanishes.
* `DirichletCharacter.LFunctionTrivChar_eulerProduct_hasProd`: the Euler product of `ζ(s)` over
  the primes not dividing `N` converges to the `L`-function of the trivial character modulo `N`.
* `TauCeti.riemannZeta_eulerProduct_hasProd_subtype`: the Euler product of `ζ(s)` with any finite
  set `S` of primes removed converges to `∏_{q ∈ S} (1 - q⁻ˢ) · ζ(s)`.
* `TauCeti.prod_one_sub_cpow_mul_riemannZeta_ne_zero`: a truncated zeta value
  `∏_{q ∈ S} (1 - q⁻ˢ) · ζ(s)` is nonzero for `1 ∉ S` and `1 ≤ re s`.
-/

public section

open scoped LSeries.notation

namespace DirichletCharacter

/-- **The Euler product of a Dirichlet `L`-series with finitely many primes removed**: for
`1 < re s`, if `S` is a finite set whose elements with `χ q ≠ 0` are prime, and on the primes
where `χ p ≠ 0` the predicate `P` holds precisely off `S`, then the product of
`(1 - χ(p) p⁻ˢ)⁻¹` over `{p // P p}` converges to `∏_{q ∈ S} (1 - χ(q) q⁻ˢ) · L(χ, s)`. -/
theorem LSeries_eulerProduct_hasProd_subtype_of_finset {N : ℕ} (χ : DirichletCharacter ℂ N)
    {S : Finset ℕ} {P : Nat.Primes → Prop} (hS : ∀ q ∈ S, χ q ≠ 0 → q.Prime)
    (hP : ∀ p : Nat.Primes, χ p ≠ 0 → (P p ↔ (p : ℕ) ∉ S)) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : {p : Nat.Primes // P p} => (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      ((∏ q ∈ S, (1 - χ q * (q : ℂ) ^ (-s))) * L ↗χ s) := by
  classical
  let f : Nat.Primes → ℂ := fun p => (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))⁻¹
  let g : Nat.Primes → ℂ := Set.mulIndicator {p | P p} f
  let S' : Finset Nat.Primes := S.preimage Subtype.val Subtype.val_injective.injOn
  have hf_ne (p : Nat.Primes) : f p ≠ 0 := by
    refine inv_ne_zero (sub_ne_zero.mpr (ne_of_apply_ne norm ?_))
    have hlt : ‖χ p * ((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul]
      calc ‖χ p‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 * (1 / 2) :=
            mul_le_mul (χ.norm_le_one p) (Complex.norm_prime_cpow_le_one_half p hs)
              (norm_nonneg _) zero_le_one
        _ < 1 := by norm_num
    simpa only [norm_one] using hlt.ne'
  have hfg : ∀ p ∉ S', f p = g p := fun p hp => by
    have hpS : (p : ℕ) ∉ S := mt Finset.mem_preimage.mpr hp
    by_cases hχ : χ p = 0
    · simp [f, g, hχ, Set.mulIndicator_apply]
    · simp [g, Set.mulIndicator_of_mem ((hP p hχ).mpr hpS)]
  have hgS : ∏ p ∈ S', g p = 1 := Finset.prod_eq_one fun p hp => by
    have hpS : (p : ℕ) ∈ S := Finset.mem_preimage.mp hp
    by_cases hχ : χ p = 0
    · simp [f, g, hχ, Set.mulIndicator_apply]
    · simp [g, Set.mulIndicator_of_notMem (mt (hP p hχ).mp (not_not.mpr hpS))]
  have hfS : ∏ p ∈ S', f p = (∏ q ∈ S, (1 - χ q * (q : ℂ) ^ (-s)))⁻¹ := by
    rw [Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_preimage Subtype.val S Subtype.val_injective.injOn
      (fun q : ℕ => 1 - χ q * (q : ℂ) ^ (-s)) fun q hq hrange => ?_
    have hχ : χ q = 0 := by
      by_contra hχ
      exact hrange ⟨⟨q, hS q hq hχ⟩, rfl⟩
    simp [hχ]
  have h := (LSeries_eulerProduct_hasProd χ hs).congr_cofinite₀ (s := S') (g := g)
    (fun p _ => hf_ne p) hfg
  rw [hgS, hfS, one_div, inv_inv, mul_comm] at h
  exact hasProd_subtype_iff_mulIndicator.mpr h

/-- **The Euler product of a Dirichlet `L`-series over a set of primes**: if `χ` vanishes at every
prime outside `P`, then for `1 < re s` the product of `(1 - χ(p) p⁻ˢ)⁻¹` over the primes in `P`
converges to `L(χ, s)`. -/
theorem LSeries_eulerProduct_hasProd_subtype {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) {P : Nat.Primes → Prop} (hP : ∀ p, ¬ P p → χ p = 0) :
    HasProd (fun p : {p : Nat.Primes // P p} => (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      (L ↗χ s) := by
  simpa using χ.LSeries_eulerProduct_hasProd_subtype_of_finset (S := ∅) (P := P)
    (by simp) (fun p hχ => by simpa using mt (hP p) hχ) hs

/-- **The Euler product of `ζ` over the primes not dividing `N`**: for `1 < re s` the product of
`(1 - p⁻ˢ)⁻¹` over the primes `p ∤ N` converges to the `L`-function of the trivial character
modulo `N`, that is, to `∏_{q ∣ N} (1 - q⁻ˢ) · ζ(s)`. -/
theorem LFunctionTrivChar_eulerProduct_hasProd (N : ℕ) [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : {p : Nat.Primes // ¬ (p : ℕ) ∣ N} => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      (LFunctionTrivChar N s) := by
  rw [LFunctionTrivChar, LFunction_eq_LSeries _ hs]
  refine ((1 : DirichletCharacter ℂ N).LSeries_eulerProduct_hasProd_subtype hs
    (P := fun p => ¬ (p : ℕ) ∣ N) fun p hp =>
      MulChar.map_nonunit _ (by rwa [ZMod.isUnit_prime_iff_not_dvd p.prop])).congr_fun fun p => ?_
  rw [MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd p.val.prop).mpr p.prop), one_mul]

end DirichletCharacter

namespace TauCeti

/-- **The Euler product of `ζ` with finitely many primes removed**: for any finite set `S` of
primes, any predicate `P` holding on the primes outside `S`, and `1 < re s`, the product of
`(1 - p⁻ˢ)⁻¹` over `{p // P p}` converges to `∏_{q ∈ S} (1 - q⁻ˢ) · ζ(s)`. -/
theorem riemannZeta_eulerProduct_hasProd_subtype {S : Finset ℕ} {P : Nat.Primes → Prop}
    (hS : ∀ q ∈ S, q.Prime) (hP : ∀ p : Nat.Primes, P p ↔ (p : ℕ) ∉ S) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun p : {p : Nat.Primes // P p} => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      ((∏ q ∈ S, (1 - (q : ℂ) ^ (-s))) * riemannZeta s) := by
  have h := (1 : DirichletCharacter ℂ 1).LSeries_eulerProduct_hasProd_subtype_of_finset
    (fun q hq _ => hS q hq) (fun p _ => hP p) hs
  rw [DirichletCharacter.LSeries_modOne_eq, LSeries_one_eq_riemannZeta hs] at h
  simpa [MulChar.one_apply (isUnit_of_subsingleton _)] using h

/-- **A truncated zeta value is nonzero** on the closed half-plane `1 ≤ re s`: for any finite set
`S` of natural numbers not containing `1`, `∏_{q ∈ S} (1 - q⁻ˢ) · ζ(s) ≠ 0` (including at `s = 1`,
where Mathlib assigns `riemannZeta 1` a nonzero value). -/
theorem prod_one_sub_cpow_mul_riemannZeta_ne_zero {S : Finset ℕ} (hS : 1 ∉ S) {s : ℂ}
    (hs : 1 ≤ s.re) :
    (∏ q ∈ S, (1 - (q : ℂ) ^ (-s))) * riemannZeta s ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => ?_)
    (riemannZeta_ne_zero_of_one_le_re hs)
  rcases eq_or_ne q 0 with rfl | hq0
  · have hs0 : -s ≠ 0 := neg_ne_zero.mpr fun h => by norm_num [h] at hs
    simp [Complex.zero_cpow hs0]
  · have hq1 : 1 < (q : ℝ) := by exact_mod_cast (by grind : 1 < q)
    exact fun hz => (by linarith : s.re ≠ 0)
      (Complex.re_eq_zero_of_one_sub_mul_ofReal_cpow_neg_eq_zero hq1 (a := 1) norm_one
        (by simpa using hz))

end TauCeti
