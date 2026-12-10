/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.ConjugateSection
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Division
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The Taylor series of the theta function of a conjugate CM lattice

Let `(L, t, a₁)` and `(L', t', σ a₁)` be CM lattices for `ω = (1 + √-d) / 2`, `d ≡ 7 mod 8`
(`PeriodPair.IsCMLattice`), where `σ` is a field automorphism of `ℂ` with `σ ω = ω`. Write `Θ`,
`Θ'` for the Taylor series at `0` of the translated theta functions `θ = L.translatedTheta t` and
`θ' = L'.translatedTheta t'`, `σ(F)` for a power series `F` with `σ` applied to its coefficients,
and `Q = Θ' σ(Θ)⁻¹`.

## Main results

* `TauCeti.one_lt_norm_cmOmega`: `|ω| > 1` for `d ≥ 7`.
* `PeriodPair.IsCMPoint.exists_isIsogeny_cmOmega`: multiplication by `ω` is an isogeny of degree
  `|ω|²` of a lattice with a CM point.
* `PeriodPair.IsCMLattice.rescale_map_mul_inv_taylorSeries_translatedTheta`: if `z ↦ a z` is an
  isogeny of degree `N` from `L` to itself and `z ↦ σ(a) z` one of degree `N` from `L'` to
  itself, with `a ≠ 0`, then `Q(σ(a) X) = Q ^ N`.
* `PeriodPair.IsCMLattice.taylorSeries_translatedTheta_eq_map`: `Θ' = σ(Θ)`, that is, `Q = 1`.
* `PeriodPair.IsCMLattice.taylorSeries_monomialSection_eq_map`: the Taylor series of every
  monomial section of `L'` is `σ` applied to that of the corresponding monomial section of `L`.

## Proof

The transport `B` to `L'` of the theta function `z ↦ θ(a z)` of `L`
(`PeriodPair.IsCMLattice.exists_conjugate_isogeny_sections`) has Taylor series `Q ^ N σ(Θ(a X))`
and vanishes at the zeros of `z ↦ θ'(σ(a) z)`, which are simple. Both are theta functions of
degree `N` of `L'`, so `B` is a multiple of `z ↦ θ'(σ(a) z)`, and comparing values at `0` gives
equality; this gives `Q(σ(a) X) = Q ^ N`. For `a = ω` the degree is `N = |ω|²`. If `Q ≠ 1`, let
`X ^ n` be the lowest term of `Q - 1`; comparing coefficients of `X ^ n` in
`Q(ω X) - 1 = Q ^ N - 1` gives `ω ^ n = |ω|²`, so `n = 2` as `|ω| > 1`, and then `ω` is real,
which is false.

## References

* The statements and proofs follow `New.rescale_thetaQuotient_of_conj_isogeny`,
  `New.CMLattice.thetaQuotient_eq_one`, `New.CMLattice.taylorAtZero_monomialSection_eq_taylorVia`
  and `New.CMLattice.taylorAtZero_theta_eq_taylorVia` in `Lib/CM/ConjugateCurve.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open TauCeti

/-- For `d ≥ 7`, `ω = (1 + √-d) / 2` has `|ω| > 1`, as `|ω|² = (d + 1) / 4`. -/
theorem TauCeti.one_lt_norm_cmOmega {d : ℕ} (hd : 7 ≤ d) : 1 < ‖cmOmega d‖ := by
  have h : ‖cmOmega d‖ ^ 2 = ((d : ℝ) + 1) / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply, re_cmOmega, im_cmOmega]
    linear_combination Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d) / 4
  have : (7 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [norm_nonneg (cmOmega d)]

/-- If `t` is a CM point of `P`, multiplication by `ω` is an isogeny from `P` to itself of degree
`|ω|²`. -/
theorem PeriodPair.IsCMPoint.exists_isIsogeny_cmOmega {P : PeriodPair} {d : ℕ} {s : ℂ}
    (hP : P.IsCMPoint d s) :
    ∃ M : ℕ, ZLattice.IsIsogeny P.lattice P.lattice (cmOmega d) M ∧
      (M : ℝ) = Complex.normSq (cmOmega d) := by
  obtain ⟨M, hM⟩ := ZLattice.exists_isIsogeny P.lattice (a := cmOmega d) fun x hx ↦ by
    obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    exact hP.cmOmega_mul_mem hl
  refine ⟨M, hM, ?_⟩
  have := hM.norm_sq_mul_covolume
  rw [Complex.sq_norm] at this
  exact (mul_right_cancel₀ (ZLattice.covolume_pos _ _).ne' this).symm

namespace PeriodPair.IsCMLattice

variable {L L' : PeriodPair} {d N : ℕ} {t t' a₁ a : ℂ}

/-- **Rescaling the quotient of conjugate theta series.** Let `(L, t, a₁)` and `(L', t', σ a₁)`
be CM lattices for `d ≡ 7 mod 8`, let `z ↦ a z`, `a ≠ 0`, be an isogeny of degree `N` from `L` to
itself and `z ↦ σ(a) z` one of degree `N` from `L'` to itself. Then `Q = Θ' σ(Θ)⁻¹`, for the
Taylor series `Θ`, `Θ'` at `0` of the translated theta functions, satisfies
`Q(σ(a) X) = Q ^ N`. -/
theorem rescale_map_mul_inv_taylorSeries_translatedTheta (hC : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ) (hD : L'.IsCMLattice d t' (σ a₁))
    (ha : ZLattice.IsIsogeny L.lattice L.lattice a N) (ha₀ : a ≠ 0)
    (ha' : ZLattice.IsIsogeny L'.lattice L'.lattice (σ a) N) :
    PowerSeries.rescale (σ a) (taylorSeries (L'.translatedTheta t') 0 *
        (PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (L.translatedTheta t) 0))⁻¹) =
      (taylorSeries (L'.translatedTheta t') 0 *
        (PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (L.translatedTheta t) 0))⁻¹) ^ N := by
  obtain ⟨A, -, B, hB, -, hB0, -, hB_ser, h_quot⟩ :=
    hC.exists_conjugate_isogeny_sections hC hd ha σ hD.isNormalizedPointed hD.isNormalizedPointed
  have ht' := hD.isNormalizedPointed.notMem
  have hσa : σ a ≠ 0 := (map_ne_zero σ).2 ha₀
  have hcomp (P : PeriodPair) (x c : ℂ) : taylorSeries (fun z ↦ P.translatedTheta x (c * z)) 0 =
      PowerSeries.rescale c (taylorSeries (P.translatedTheta x) 0) := by
    simpa using taylorSeries_comp_mul_left (a := 0)
      ((P.differentiable_translatedTheta x).analyticAt (c * 0))
  -- `B` vanishes at the (simple) zeros of `z ↦ θ'(σ(a) z)`, so it is a multiple of it.
  have hg := hD.isCMPoint.comp_mul_mem_thetaSpace_of_isIsogeny hD.isCMPoint hd ha' (k := 1)
    (by simpa using L'.translatedTheta_mem_thetaSpace t')
  rw [one_mul] at hg
  obtain ⟨c, hc⟩ := AppellHumbertData.exists_eq_smul_of_mem_thetaSpace hB hg
    (fun z hz ↦ by
      rw [deriv_comp_mul_left]
      exact mul_ne_zero hσa (L'.deriv_translatedTheta_ne_zero ht'
        ((L'.translatedTheta_eq_zero_iff ht').1 hz)))
    (fun z hz ↦ by
      have hmem := (L'.translatedTheta_eq_zero_iff ht').1 hz
      have hnot : σ a * z ∉ L'.lattice := fun h ↦ ht' ((add_mem_cancel_left h).1 hmem)
      simpa [hz, hnot, L'.reducedSigma_eq_zero_iff] using h_quot z)
  obtain rfl : c = 1 := by simpa [hB0, L'.translatedTheta_zero ht'] using (congrFun hc 0).symm
  rw [one_smul] at hc
  -- Compare the two forms of the Taylor series of `B` and cancel `σ(Θ)(σ(a) X)`.
  have hΘ := L.inv_map_taylorSeries_translatedTheta_mul_cancel hC.isNormalizedPointed.notMem σ
  set Θ := PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (L.translatedTheta t) 0)
  set Q := taylorSeries (L'.translatedTheta t') 0 * Θ⁻¹
  have hQ : taylorSeries (L'.translatedTheta t') 0 = Q * Θ := by rw [mul_assoc, hΘ, mul_one]
  have h := hB_ser
  rw [hc, hcomp, hcomp, ← PowerSeries.rescale_map, hQ, map_mul] at h
  refine mul_right_cancel₀ (fun h0 ↦ ?_) h
  simpa [Θ, PowerSeries.coeff_rescale, PowerSeries.coeff_map, constantCoeff_taylorSeries,
    L.translatedTheta_zero hC.isNormalizedPointed.notMem] using congrArg (PowerSeries.coeff 0) h0

/-- **The theta function of a conjugate CM lattice.** Let `(L, t, a₁)` and `(L', t', σ a₁)` be
CM lattices for `d ≡ 7 mod 8`, where `σ` is a field automorphism of `ℂ` with `σ ω = ω`. Then the
Taylor series at `0` of `L'.translatedTheta t'` is `σ` applied to that of `L.translatedTheta t`. -/
theorem taylorSeries_translatedTheta_eq_map (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d) (hD : L'.IsCMLattice d t' (σ a₁)) :
    taylorSeries (L'.translatedTheta t') 0 =
      PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (L.translatedTheta t) 0) := by
  have hΘ := L.inv_map_taylorSeries_translatedTheta_mul_cancel hC.isNormalizedPointed.notMem σ
  set Θ := PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (L.translatedTheta t) 0)
  set Q := taylorSeries (L'.translatedTheta t') 0 * Θ⁻¹ with hQdef
  suffices hQ : Q = 1 by rw [← one_mul Θ, ← hQ, hQdef, mul_assoc, hΘ, mul_one]
  by_contra hne
  obtain ⟨n, W, hW, hfac⟩ := WfDvdMonoid.max_power_factor (sub_ne_zero.2 hne)
    PowerSeries.irreducible_X
  set ω := cmOmega d
  -- `z ↦ ω z` is an isogeny of degree `N = |ω|²` of `L` and of `L'`.
  obtain ⟨N, hN, hNω⟩ := hC.isCMPoint.exists_isIsogeny_cmOmega
  obtain ⟨N', hN', hN'ω⟩ := hD.isCMPoint.exists_isIsogeny_cmOmega
  rw [show N' = N by exact_mod_cast hN'ω.trans hNω.symm] at hN'
  have hNωC : (N : ℂ) = ω * (starRingEnd ℂ) ω := by
    rw [Complex.mul_conj, ← hNω, Complex.ofReal_natCast]
  have hrescale := hC.rescale_map_mul_inv_taylorSeries_translatedTheta hd σ hD hN
    (by simp [Complex.ext_iff]) (by rwa [hσ])
  rw [hσ] at hrescale
  -- Compare the coefficients of `X ^ n` in `Q(ω X) - 1 = (Q - 1) ∑_{i < N} Q ^ i`.
  have hseries : PowerSeries.rescale ω (PowerSeries.X ^ n * W) =
      PowerSeries.X ^ n * (W * ∑ i ∈ Finset.range N, Q ^ i) := by
    rw [← mul_assoc, ← hfac, mul_geom_sum, map_sub, map_one, hrescale]
  have hQ0 : PowerSeries.constantCoeff Q = 1 := by
    have hΘ0 : PowerSeries.constantCoeff Θ = 1 := by
      simp [Θ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        L.translatedTheta_zero hC.isNormalizedPointed.notMem]
    simp [Q, hΘ0, constantCoeff_taylorSeries, L'.translatedTheta_zero hD.isNormalizedPointed.notMem]
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [PowerSeries.coeff_rescale] at hcoeff
  simp only [PowerSeries.coeff_X_pow_mul', le_refl, ite_true,
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sum, map_pow, hQ0,
    one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcoeff
  have hW0 : PowerSeries.constantCoeff W ≠ 0 := mt PowerSeries.X_dvd_iff.2 hW
  have hpow : ω ^ n = ω * (starRingEnd ℂ) ω :=
    hNωC ▸ mul_right_cancel₀ hW0 (hcoeff.trans (mul_comm _ _))
  -- Taking norms, `n = 2` as `|ω| > 1`; then `ω = conj ω`, which is false.
  have hnorm : 1 < ‖ω‖ := one_lt_norm_cmOmega (by omega)
  obtain rfl : n = 2 := pow_right_injective₀ (by positivity) hnorm.ne' (by
    simp only [← norm_pow, hpow, norm_mul, Complex.norm_conj, sq])
  have hω0 : ω ≠ 0 := norm_pos_iff.1 (one_pos.trans hnorm)
  have hreal : (starRingEnd ℂ) ω = ω := (mul_left_cancel₀ hω0 (by rw [← hpow, sq])).symm
  have him := congrArg Complex.im hreal
  simp only [Complex.conj_im, ω, im_cmOmega] at him
  have : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  linarith

/-- **Monomial sections of a conjugate CM lattice.** Under the hypotheses of
`PeriodPair.IsCMLattice.taylorSeries_translatedTheta_eq_map`, the Taylor series at `0` of the
monomial section `θ'^a (s'²)^b G'^c` of `L'` is `σ` applied to that of `θ^a (s²)^b G^c`. -/
theorem taylorSeries_monomialSection_eq_map (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d) (hD : L'.IsCMLattice d t' (σ a₁))
    (a b c : ℕ) :
    taylorSeries (L'.monomialSection t' (σ a₁) a b c) 0 =
      PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (L.monomialSection t a₁ a b c) 0) := by
  refine (hC.isNormalizedPointed.taylorSeries_monomialSection_eq_pow_mul_map (σ : ℂ →+* ℂ)
    hD.isNormalizedPointed a b c).trans ?_
  rw [hC.taylorSeries_translatedTheta_eq_map hd σ hσ hD, mul_comm (PowerSeries.map _ _),
    L.inv_map_taylorSeries_translatedTheta_mul_cancel hC.isNormalizedPointed.notMem, one_pow,
    one_mul]

end PeriodPair.IsCMLattice
