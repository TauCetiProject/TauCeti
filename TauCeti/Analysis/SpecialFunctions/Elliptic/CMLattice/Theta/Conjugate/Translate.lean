/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Theta
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.TranslateCongruence
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Conjugate translates of the theta function of a CM lattice

Let `(L, t, a₁)` and `(L', t', σ a₁)` be CM lattices for `ω = (1 + √-d) / 2`, `d ≡ 7 mod 8`
(`PeriodPair.IsCMLattice`), where `σ` is a field automorphism of `ℂ` with `σ ω = ω`. Write `θ`,
`θ'` for the translated theta functions `L.translatedTheta t`, `L'.translatedTheta t'`, `T_y`,
`T'_y` for the twisted translations by `y` of `L` and `L'`, `σ(F)` for a power series `F` with `σ`
applied to its coefficients, and `Θ_m`, `Θ'_m` for the theta functions of degree `m` of `θ`, `θ'`.

## Main results

* `PeriodPair.IsCMLattice.exists_conjugate_section_eq_map`: for every `z` there are `u` and
  `μ ≠ 0` such that every `f ∈ Θ_m` has a `g ∈ Θ'_m` with Taylor series `σ(f)` at `0` and
  `g(z) = μ ^ m σ(f(u))`.
* `PeriodPair.IsCMPoint.exists_forall_apply_mul_eq_pow_mul`: in this situation, if `σ a = a` and
  `a Λ ⊆ Λ`, there is `N` such that every entire `g` whose Taylor series is `σ(f)` for some
  `f ∈ Θ_m` satisfies `g(a z) = μ ^ (m N) σ(f(a u))`.
* `PeriodPair.IsCMLattice.eq_one_of_taylorSeries_twistedTranslate_eq_map`: if `n s Λ ⊆ Λ`,
  `σ(n s) = n s` and `2 n² u ∈ Λ`, and the Taylor series of `x ↦ c T'_{s (2 n² z)} θ'(n x)` is `σ`
  applied to that of `x ↦ T_{s (2 n² u)} θ(n x)`, then `c = 1`.

This is the step of the complex multiplication for translates of `θ` showing that the constant
factor between a transported translate and the corresponding translate is `1`.

## Proof

The first result is `PeriodPair.IsNormalizedPointed.exists_conjugate_section` with `Q = 1`
(`PeriodPair.IsCMLattice.taylorSeries_translatedTheta_eq_map`). For the second, transport
`x ↦ f(a x) ∈ Θ_{m N}` (`PeriodPair.IsCMPoint.comp_mul_mem_thetaSpace_of_isIsogeny`); its
transport and `x ↦ g(a x)` are entire with the same Taylor series, so they are equal. For the
third, put `p = n² s u` and `p' = n² s z`, and evaluate at `-n s z` with `a = -n s`: there the
translates by `2 p`, `2 p'` take the values `θ(p)`, `θ'(p')`, and the transport of `x ↦ θ(n x)`
relates `θ'(p')` to `θ(p)` with the same factor. So `c = 1` unless `θ(p) = 0`; then `θ'(p') = 0`,
and the values at `0`, which are `-1` on both sides
(`PeriodPair.twistedTranslate_translatedTheta_add_self_apply_zero`), give `c = 1`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/CM/ConjugateCurve.lean`, declarations
  `New.CMLattice.exists_forall_apply_mul_eq_pow_mul` and
  `New.CMLattice.eq_one_of_taylorVia_twistedTranslate_theta`, and the transport step of
  `New.CMLattice.exists_taylorVia_twistedTranslate_theta`.
-/

public section

open TauCeti

namespace PeriodPair.IsCMLattice

variable {L L' : PeriodPair} {d : ℕ} {t t' a₁ : ℂ}

/-- **Conjugate sections of CM lattices.** Let `(L, t, a₁)` and `(L', t', σ a₁)` be CM lattices
for `d ≡ 7 mod 8`, where `σ ω = ω`. For every `z` there are `u` and `μ ≠ 0`, with `u = t` if
`θ'(z) = 0`, such that every theta function `f` of degree `m` of `L` has a theta function `g` of
degree `m` of `L'` whose Taylor series at `0` is `σ` applied to that of `f`, with
`g(z) = μ ^ m σ(f(u))`. -/
theorem exists_conjugate_section_eq_map (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d) (hC' : L'.IsCMLattice d t' (σ a₁)) (z : ℂ) :
    ∃ u : ℂ, ∃ μ ≠ (0 : ℂ), (L'.translatedTheta t' z = 0 → u = t) ∧
      ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ (m • (ZLattice.sigmaSignData L.lattice +
          AppellHumbertData.ofAddChar
            ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace →
        ∃ g ∈ (m • (ZLattice.sigmaSignData L'.lattice +
            AppellHumbertData.ofAddChar
              ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace,
          taylorSeries g 0 = PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries f 0) ∧
            g z = μ ^ m * σ (f u) := by
  obtain ⟨u, μ, hμ, hu, h⟩ :=
    hC.isNormalizedPointed.exists_conjugate_section σ hC'.isNormalizedPointed z
  rw [hC.taylorSeries_translatedTheta_eq_map hd σ hσ hC', mul_comm,
    L.inv_map_taylorSeries_translatedTheta_mul_cancel hC.isNormalizedPointed.notMem] at h
  simp only [one_pow, one_mul] at h
  exact ⟨u, μ, hμ, hu, h⟩

end PeriodPair.IsCMLattice

namespace PeriodPair.IsCMPoint

variable {L L' : PeriodPair} {d : ℕ} {t t' : ℂ}

/-- **Transport evaluated at multiples.** Let `t` be a CM point of `L` for `d ≡ 7 mod 8`, and
suppose that every theta function `f` of degree `m` of `L` has a theta function of degree `m` of
`L'` whose Taylor series at `0` is `σ` applied to that of `f` and whose value at `z` is
`μ ^ m σ(f(u))` (as given by `PeriodPair.IsCMLattice.exists_conjugate_section_eq_map`). If
`σ a = a` and `a Λ ⊆ Λ`, there is `N` such that every entire `g` whose Taylor series at `0` is
`σ` applied to that of such an `f` satisfies `g(a z) = μ ^ (m N) σ(f(a u))`. -/
theorem exists_forall_apply_mul_eq_pow_mul (hC : L.IsCMPoint d t) (hd : d % 8 = 7)
    {σ : ℂ ≃+* ℂ} {z u μ a : ℂ}
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ (m • (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace →
      ∃ g ∈ (m • (ZLattice.sigmaSignData L'.lattice +
          AppellHumbertData.ofAddChar
            ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace,
        taylorSeries g 0 = PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries f 0) ∧
          g z = μ ^ m * σ (f u))
    (hσa : σ a = a) (ha : ∀ l ∈ L.lattice, a * l ∈ L.lattice) :
    ∃ N : ℕ, ∀ {m : ℕ} {f g : ℂ → ℂ}, f ∈ (m • (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace →
      Differentiable ℂ g → taylorSeries g 0 = PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries f 0) →
        g (a * z) = μ ^ (m * N) * σ (f (a * u)) := by
  obtain ⟨N, hN⟩ := ZLattice.exists_isIsogeny L.lattice (a := a) fun x hx ↦ by
    obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    exact ha l hl
  refine ⟨N, fun {m f g} hf hg hfg ↦ ?_⟩
  obtain ⟨G, hG, hG_ser, hG_val⟩ := transport (hC.comp_mul_mem_thetaSpace_of_isIsogeny hC hd hN hf)
  -- The transport of `x ↦ f(a x)` and `x ↦ g(a x)` are entire with the same Taylor series.
  obtain rfl : G = fun x ↦ g (a * x) := by
    refine AnalyticOnNhd.eq_of_taylorSeries_eq (a := 0)
      (fun x _ ↦ (AppellHumbertData.differentiable_of_mem_thetaSpace hG).analyticAt x)
      (fun x _ ↦ (hg.comp (differentiable_id.const_mul a)).analyticAt x) ?_
    rw [hG_ser, taylorSeries_comp_mul_left_zero
        ((AppellHumbertData.differentiable_of_mem_thetaSpace hf).analyticAt 0),
      taylorSeries_comp_mul_left_zero (hg.analyticAt 0), hfg, ← PowerSeries.rescale_map,
      RingEquiv.coe_toRingHom, hσa]
  exact hG_val

end PeriodPair.IsCMPoint

namespace PeriodPair.IsCMLattice

variable {L L' : PeriodPair} {d : ℕ} {t t' a₁ : ℂ}

/-- **The constant factor is `1`.** Let `(L, t, a₁)` and `(L', t', σ a₁)` be CM lattices for
`d ≡ 7 mod 8`, where `σ ω = ω`, and let `z`, `u`, `μ ≠ 0` be as in
`PeriodPair.IsCMLattice.exists_conjugate_section_eq_map`. Let `n : ℤ` and `s` with
`n s Λ ⊆ Λ`, `σ(n s) = n s` and `2 n² u ∈ Λ`. If the Taylor series at `0` of
`x ↦ c T'_{s (2 n² z)} θ'(n x)` is `σ` applied to that of `x ↦ T_{s (2 n² u)} θ(n x)`, where
`T`, `T'` are the twisted translations of `L`, `L'`, then `c = 1`. -/
theorem eq_one_of_taylorSeries_twistedTranslate_eq_map (hC : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d)
    (hC' : L'.IsCMLattice d t' (σ a₁)) {n : ℤ} {s z u c μ : ℂ} (hμ : μ ≠ 0)
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ (m • (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace →
      ∃ g ∈ (m • (ZLattice.sigmaSignData L'.lattice +
          AppellHumbertData.ofAddChar
            ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace,
        taylorSeries g 0 = PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries f 0) ∧
          g z = μ ^ m * σ (f u))
    (hs : ∀ l ∈ L.lattice, n * s * l ∈ L.lattice) (hσs : σ (n * s) = n * s)
    (hu : 2 * n ^ 2 * u ∈ L.lattice)
    (hser : taylorSeries (fun x ↦ c * (ZLattice.sigmaSignData L'.lattice).twistedTranslate
        (s * (2 * n ^ 2 * z)) (L'.translatedTheta t') (n * x)) 0 =
      PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (fun x ↦
        (ZLattice.sigmaSignData L.lattice).twistedTranslate (s * (2 * n ^ 2 * u))
          (L.translatedTheta t) (n * x)) 0)) :
    c = 1 := by
  have h2t := hC.isNormalizedPointed.two_mul_mem
  obtain ⟨N, hN⟩ := hC.isCMPoint.exists_forall_apply_mul_eq_pow_mul hd transport
    (a := -(n * s)) (by rw [map_neg, hσs]) fun l hl ↦ by simpa using neg_mem (hs l hl)
  -- The translates by `2 p`, `p = n² s u`, at `-p`, and `θ(n x)`, transported.
  have h_shift := hN (L.twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace h2t
    (by simpa [mul_assoc, mul_left_comm] using hs _ hu))
    ((((ZLattice.sigmaSignData L'.lattice).differentiable_twistedTranslate _
      (L'.differentiable_translatedTheta t')).comp (differentiable_id.const_mul _)).const_mul c)
    hser
  have hmem := L.twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace (u := 0)
    (n := n) h2t (by simp)
  rw [AppellHumbertData.twistedTranslate_zero] at hmem
  have h_plain := hN (g := fun x ↦ L'.translatedTheta t' (n * x)) hmem (by fun_prop) (by
    rw [taylorSeries_comp_mul_left_zero ((L'.differentiable_translatedTheta t').analyticAt 0),
      taylorSeries_comp_mul_left_zero ((L.differentiable_translatedTheta t).analyticAt 0),
      hC.taylorSeries_translatedTheta_eq_map hd σ hσ hC',
      ← PowerSeries.rescale_map, map_intCast])
  have h_origin := congrArg PowerSeries.constantCoeff hser
  simp only [PowerSeries.constantCoeff_map, constantCoeff_taylorSeries, mul_zero] at h_origin
  have h_double (v : ℂ) : s * (2 * n ^ 2 * v) = n * (n * s * v) + n * (n * s * v) := by ring
  have h_neg (v : ℂ) : n * (-(n * s) * v) = -(n * (n * s * v)) := by ring
  simp only [h_double, h_neg, Function.comp_apply,
    AppellHumbertData.twistedTranslate_add_self_apply_neg] at h_shift h_plain h_origin
  rw [L.translatedTheta_even h2t, L'.translatedTheta_even hC'.isNormalizedPointed.two_mul_mem]
    at h_plain
  by_cases hp : L.translatedTheta t (n * (n * s * u)) = 0
  · have hq : L'.translatedTheta t' (n * (n * s * z)) = 0 := by simpa [hp] using h_plain
    rw [L.twistedTranslate_translatedTheta_add_self_apply_zero hC.isNormalizedPointed.notMem h2t hp,
      L'.twistedTranslate_translatedTheta_add_self_apply_zero hC'.isNormalizedPointed.notMem
        hC'.isNormalizedPointed.two_mul_mem hq] at h_origin
    simpa using h_origin
  · rw [← h_plain] at h_shift
    exact (mul_eq_right₀ (by rw [h_plain]; simp [hμ, hp])).1 h_shift

end PeriodPair.IsCMLattice
