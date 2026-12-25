/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.Ratio
public import TauCeti.NumberTheory.Height.RatioProducts

/-!
# Families of twists with small ratios

A family `θ` of `m`-fold twists, one for each pair `ι` of a prime `ℓ` and an isomorphism
`ℂ ≃ PadicAlgCl ℓ`, has **small ratios** of height at most `c`
(`TauCeti.CriticalPair.HasSmallRatios`) if the modulus of `θ ι` is prime to `ℓ` and, for
`1 ≤ j ≤ m`, every ramified critical pair `p` and `s = ±1`, the inverse ratios
`ι ↦ ratio(p, θ_ι ^ j, s)⁻¹` have height at most `c`.

The ratio product `Λ(ν, z; ϑ)` of a pair is the product of the ratios of the pairs `(ν, y)`,
`1 ≤ y ≤ z` (`TauCeti.CriticalPair.ratioProd_eq_prod_ratio`). Hence for a family with small
ratios, a rational power `e` of the modulus norms and ramified ratios `F_a`, `a ∈ A`, the family
`ι ↦ (Nm Q(θ_ι)^e ∏_{a ∈ A} F_a(θ_ι))⁻¹` has height at most `#A t c`
(`TauCeti.CriticalPair.HasSmallRatios.heightLe_inv_rpow_mul_prod`).

## References

Adapted from `New.Data.HasSmallRatios` in `src/New/Determinant/Twist/FitTwists.lean` and
`New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod` in `src/New/Determinant/Chain/Moduli.lean`
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.CriticalPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {Φ : CMType E} {Q : Finset (HeightOneSpectrum (𝓞 E))} {t B : ℕ}
  {ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}

variable (Φ Q t B ϖ) in
/-- A family `θ` of `m`-fold twists, one for each pair `ι` of a prime `ℓ` and an isomorphism
`ℂ ≃ PadicAlgCl ℓ`, has **small ratios** of height at most `c` if the modulus of `θ ι` is prime
to `ℓ` and, for `1 ≤ j ≤ m`, every ramified critical pair `p` and `s = ±1`, the inverse ratios
`ι ↦ ratio(p, θ_ι ^ j, s)⁻¹` form a family of height at most `c`. -/
structure HasSmallRatios {M m : ℕ} (c : ℝ) (θ : PrimePadicIso → MFoldTwist E M m) : Prop where
  /-- The norm of the modulus of `θ ι` is prime to the prime of `ι`. -/
  allowedAt (ι : PrimePadicIso) : (θ ι).AllowedAt ι.prime
  /-- The inverse ratios at the powers of the twists have height at most `c`. -/
  heightLe {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (p : CriticalPair Φ Q t B) (hp : p.IsRamified)
    (s : ℤˣ) :
    PrimePadicIso.HeightLe (fun ι ↦ (((p.ratio ϖ ((θ ι).toTameCharacter ^ j) s)⁻¹ : ℝ) : ℂ)) c

/-- **Heights of inverse ratios.** For a family `θ` of twists with small ratios of height at most
`c ≥ 0`, ramified ratios `F_a`, `a ∈ A`, and a rational `e`, the family
`ι ↦ (Nm Q(θ_ι)^e ∏_{a ∈ A} F_a(θ_ι))⁻¹` has height at most `#A t c`. -/
theorem HasSmallRatios.heightLe_inv_rpow_mul_prod {M m : ℕ} {c : ℝ}
    {θ : PrimePadicIso → MFoldTwist E M m} (h : HasSmallRatios Φ Q t B ϖ c θ) (hc : 0 ≤ c)
    {α : Type*} {A : Finset α} {F : α → MFoldTwist E M m → ℝ}
    (hF : ∀ a ∈ A, IsRamifiedRatio Φ Q t B ϖ (F a)) (e : ℚ) :
    PrimePadicIso.HeightLe
      (fun ι ↦ ((((θ ι).modulusNorm : ℝ) ^ (e : ℝ) : ℝ) * ∏ a ∈ A, (F a (θ ι) : ℂ))⁻¹)
      ((A.card : ℝ) * t * c) := by
  choose p hp n hn hnm hFp using fun a ha ↦ isRamifiedRatio_iff.1 (hF a ha)
  -- the ratio of the lowered pair `(ν_a, y)` at `θ_ι ^ n_a`, indexed by `a ∈ A`
  let f (a : A) (y : ℕ) (ι : PrimePadicIso) : ℂ :=
    ((if h : 0 < y ∧ y ≤ (p a a.property).point then
      ((p a a.property).lowerPoint y h.1 h.2).ratio ϖ ((θ ι).toTameCharacter ^ n a a.property) 1
    else 1 : ℝ) : ℂ)
  have hf (a : A) (_ : a ∈ A.attach) (y : ℕ) (hy : y ∈ Finset.Icc 1 (p a a.property).point) :
      PrimePadicIso.HeightLe (fun ι ↦ (f a y ι)⁻¹) c := by
    obtain ⟨hy1, hyp⟩ := Finset.mem_Icc.1 hy
    have hy0 : 0 < y := hy1
    have hpy := (isRamified_lowerPoint _ _ hy0 hyp).2 (hp a a.property)
    simpa [f, hy0, hyp] using h.heightLe (hn a a.property) (hnm a a.property) _ hpy 1
  have hcard (a : A) (_ : a ∈ A.attach) : (Finset.Icc 1 (p a a.property).point).card ≤ t := by
    simpa using (p a a.property).point_le
  have hN (ι : PrimePadicIso) : ι.prime.Coprime (θ ι).modulusNorm :=
    ((MFoldTwist.allowedAt_iff_coprime _ _).1 (h.allowedAt ι)).symm
  refine (PrimePadicIso.heightLe_inv_rpow_mul_prod hc hcard hf hN e).mono
    (by rw [Finset.card_attach]) fun ι ↦ ?_
  have hprod : ∏ a ∈ A, (F a (θ ι) : ℂ) =
      ∏ a ∈ A.attach, ∏ y ∈ Finset.Icc 1 (p a a.property).point, f a y ι := by
    rw [← Finset.prod_attach]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [hFp a a.property, ratioProd_eq_prod_ratio, Complex.ofReal_prod]
  rw [hprod]

end TauCeti.CriticalPair
