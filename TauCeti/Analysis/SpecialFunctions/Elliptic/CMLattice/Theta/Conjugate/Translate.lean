/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Theta
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Transport
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Bound
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Lattice
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Division
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.TranslateCongruence

/-!
# Conjugate translates of the theta function of a CM lattice

Let `(L, t, a₁)` and `(L', t', σ a₁)` be CM lattices for `ω = (1 + √-d) / 2`, `d ≡ 7 mod 8`
(`PeriodPair.IsCMLattice`), where `σ` is a field automorphism of `ℂ` with `σ ω = ω`. Write `θ`,
`θ'` for the translated theta functions `L.translatedTheta t`, `L'.translatedTheta t'`, `T_y`,
`T'_y` for the twisted translations by `y` of `L` and `L'`, `σ(F)` for a power series `F` with `σ`
applied to its coefficients, and `Θ_m`, `Θ'_m` for the theta functions of degree `m` of `θ`, `θ'`.

## Main results

* `PeriodPair.IsCMLattice.exists_conjugate_section_eq_map`: for every `z` there are `u` and `μ`
  giving a section transport (`PeriodPair.IsSectionTransport`) from `(L, t)` to `(L', t')` along
  `σ` at `(z, u)` with scalar `μ` (nonzero by `PeriodPair.IsSectionTransport.ne_zero`), and with
  `u = t` whenever `θ'(z) = 0`.
* `PeriodPair.IsCMPoint.exists_forall_apply_mul_eq_pow_mul`: in this situation, if `σ a = a` and
  `a Λ ⊆ Λ`, there is `N` such that every entire `g` whose Taylor series is `σ(f)` for some
  `f ∈ Θ_m` satisfies `g(a z) = μ ^ (m N) σ(f(a u))`.
* `PeriodPair.IsCMLattice.eq_one_of_taylorSeries_twistedTranslate_eq_map`: if `n s Λ ⊆ Λ`,
  `σ(n s) = n s` and `2 n² u ∈ Λ`, and the Taylor series of `x ↦ c T'_{s (2 n² z)} θ'(n x)` is `σ`
  applied to that of `x ↦ T_{s (2 n² u)} θ(n x)`, then `c = 1`.
* `PeriodPair.IsCMLattice.exists_taylorSeries_twistedTranslate_eq_map`: for any period
  `Ω ∈ L.lattice` and any finite `S ⊆ ℂ` of elements having a nonzero integer multiple in
  `L.lattice.leftOrder`, there is `v ∈ L'.lattice` such that `σ` sends the Taylor series of
  `T_{s Ω} θ` to that of `T'_{s v} θ'` for all `s ∈ S`.
* `PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le`: for
  squarefree `d ≡ 7 mod 8` there is one bound `M` for `‖σ(T_{x Ω₀} θ(0))‖` over all CM lattices,
  periods `Ω₀ ∈ L.lattice`, automorphisms `σ` fixing `ω` and `x ∈ ℚ(√-d)`.

This file establishes the finite-set complex multiplication theorem for twisted translates of `θ`:
for any period `Ω ∈ L.lattice` of a CM lattice `L`, any finite set of `ℚ`-multiples of
`L.lattice.leftOrder` admits a single period `v ∈ L'.lattice` such that `σ` conjugates the Taylor
series of all translates `T_{s Ω} θ` to `T'_{s v} θ'`.

## Proof

The first result is `PeriodPair.IsNormalizedPointed.exists_conjugate_section` with `Q = 1`
(`PeriodPair.IsCMLattice.taylorSeries_translatedTheta_eq_map`). For the second, transport
`x ↦ f(a x) ∈ Θ_{m N}` (`PeriodPair.IsCMPoint.comp_mul_mem_thetaSpace_of_isIsogeny`); its
transport and `x ↦ g(a x)` are entire with the same Taylor series, so they are equal. For the
third, put `p = n² s u` and `p' = n² s z`, and evaluate at `-n s z` with `a = -n s`: there the
translates by `2 p`, `2 p'` take the values `θ(p)`, `θ'(p')`, and the transport of `x ↦ θ(n x)`
relates `θ'(p')` to `θ(p)` with the same factor. So `c = 1` unless `θ(p) = 0`; then `θ'(p') = 0`,
and the values at `0`, which are `-1` on both sides
(`PeriodPair.twistedTranslate_translatedTheta_add_self_apply_zero`), give `c = 1`. For the fourth,
when `Ω = 0` take `v = 0`; when `Ω ≠ 0`, pick a common nonzero integer `n` such that
`n Λ ⊆ L.lattice.leftOrder · Ω` and `n s ∈ L.lattice.leftOrder` for all `s ∈ S`, set
`w = Ω / (2 n²)`, and transport sections from `L'` to `L` along `σ.symm`; then `v = 2 n² w' ∈ Λ'`
by `PeriodPair.IsSectionTransport.mul_mem_lattice_iff`, and for each `s ∈ S` the transported
dilated translate vanishes at the simple zeros of `x ↦ T_{s Ω} θ(n x)`, so it is a scalar multiple
whose factor is `1` by `eq_one_of_taylorSeries_twistedTranslate_eq_map`. For the fifth, apply
the fourth to the Galois conjugate lattice (`PeriodPair.IsCMLattice.exists_galConjugate`) and
`S = {x}`, compare values at `0`, and use the uniform bound
`PeriodPair.exists_norm_twistedTranslate_translatedTheta_le`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Theorem 5.4;
  J. S. Milne, *Complex Multiplication*, §9.17.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/CM/ConjugateCurve.lean`, declarations
  `New.CMLattice.exists_forall_apply_mul_eq_pow_mul`,
  `New.CMLattice.eq_one_of_taylorVia_twistedTranslate_theta`,
  `New.CMLattice.exists_quadInt_of_twistedTranslate_theta_eq_zero`, and
  `New.CMLattice.exists_taylorVia_twistedTranslate_theta`.
* The conjugate bound is adapted from `New.Parameters.exists_norm_gal_torsion_value_le` in
  `src/New/Derivatives/Vacuum/IntegralVacuum.lean` of riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), stated here for any CM lattice and period instead of the fixed
  curve of the parameters.
-/

public section

open TauCeti

namespace PeriodPair.IsCMLattice

variable {L L' : PeriodPair} {d : ℕ} {t t' a₁ : ℂ}

/-- **Conjugate sections of CM lattices.** Let `(L, t, a₁)` and `(L', t', σ a₁)` be CM lattices
for `d ≡ 7 mod 8`, where `σ ω = ω`. For every `z` there are `u` and `μ`, with `u = t` if
`θ'(z) = 0`, giving a section transport `PeriodPair.IsSectionTransport L L' t t' σ z u μ`. -/
theorem exists_conjugate_section_eq_map (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d) (hC' : L'.IsCMLattice d t' (σ a₁)) (z : ℂ) :
    ∃ u μ : ℂ, (L'.translatedTheta t' z = 0 → u = t) ∧
      IsSectionTransport L L' t t' (σ : ℂ →+* ℂ) z u μ := by
  obtain ⟨u, μ, -, hu, h⟩ :=
    hC.isNormalizedPointed.exists_conjugate_section σ hC'.isNormalizedPointed z
  rw [hC.taylorSeries_translatedTheta_eq_map hd σ hσ hC', mul_comm,
    L.inv_map_taylorSeries_translatedTheta_mul_cancel hC.isNormalizedPointed.notMem] at h
  simp only [one_pow, one_mul] at h
  exact ⟨u, μ, hu, isSectionTransport_iff.mpr h⟩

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
    {σ : ℂ →+* ℂ} {z u μ a : ℂ}
    (transport : IsSectionTransport L L' t t' σ z u μ)
    (hσa : σ a = a) (ha : ∀ l ∈ L.lattice, a * l ∈ L.lattice) :
    ∃ N : ℕ, ∀ {m : ℕ} {f g : ℂ → ℂ}, f ∈ (m • (ZLattice.sigmaSignData L.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace →
      Differentiable ℂ g → taylorSeries g 0 = PowerSeries.map σ (taylorSeries f 0) →
        g (a * z) = μ ^ (m * N) * σ (f (a * u)) := by
  obtain ⟨N, hN⟩ := ZLattice.exists_isIsogeny L.lattice (a := a) fun x hx ↦ by
    obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    exact ha l hl
  refine ⟨N, fun {m f g} hf hg hfg ↦ ?_⟩
  simpa [hσa] using transport.apply_mul_eq
    (hC.comp_mul_mem_thetaSpace_of_isIsogeny hC hd hN hf) hg hfg

end PeriodPair.IsCMPoint

namespace PeriodPair.IsCMLattice

variable {L L' : PeriodPair} {d : ℕ} {t t' a₁ : ℂ}

/-- **The constant factor is `1`.** Let `(L, t, a₁)` and `(L', t', σ a₁)` be CM lattices for
`d ≡ 7 mod 8`, where `σ ω = ω`, and let `z`, `u`, `μ` give a section transport
(`PeriodPair.IsSectionTransport`, as in `PeriodPair.IsCMLattice.exists_conjugate_section_eq_map`).
Let `n : ℤ` and `s` with
`n s Λ ⊆ Λ`, `σ(n s) = n s` and `2 n² u ∈ Λ`. If the Taylor series at `0` of
`x ↦ c T'_{s (2 n² z)} θ'(n x)` is `σ` applied to that of `x ↦ T_{s (2 n² u)} θ(n x)`, where
`T`, `T'` are the twisted translations of `L`, `L'`, then `c = 1`. -/
theorem eq_one_of_taylorSeries_twistedTranslate_eq_map (hC : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d)
    (hC' : L'.IsCMLattice d t' (σ a₁)) {n : ℤ} {s z u c μ : ℂ}
    (transport : IsSectionTransport L L' t t' (σ : ℂ →+* ℂ) z u μ)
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
    (a := -(n * s)) (by simp [hσs])
    fun l hl ↦ by simpa using neg_mem (hs l hl)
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
  have h_origin := apply_eq_of_taylorSeries_eq_map hser
  simp only [mul_zero] at h_origin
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
    exact (mul_eq_right₀ (by rw [h_plain]; simp [transport.ne_zero, hp])).1 h_shift

/-- Bundled `σ`-conjugation facts shared by the translate-transport helpers below. -/
private structure ConjugateSetup (L L' : PeriodPair) (d : ℕ) (t t' a₁ : ℂ) (σ : ℂ ≃+* ℂ) where
  hC : L.IsCMLattice d t a₁
  hd : d % 8 = 7
  hσ_symm : σ.symm (cmOmega d) = cmOmega d
  hC' : L'.IsCMLattice d t' (σ a₁)
  hC_symm : L.IsCMLattice d t (σ.symm (σ a₁))
  hfix_symm : ∀ a ∈ L.lattice.leftOrder, σ.symm a = a
  hleft_eq : L.lattice.leftOrder = L'.lattice.leftOrder

private theorem ConjugateSetup.of (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ)
    (hσ : σ (cmOmega d) = cmOmega d) (h' : L'.IsNormalizedPointed t' (σ a₁)) :
    ConjugateSetup L L' d t t' a₁ σ :=
  have hσ_symm : σ.symm (cmOmega d) = cmOmega d := (RingEquiv.symm_apply_eq σ).mpr hσ.symm
  { hC
    hd
    hσ_symm
    hC' := hC.of_isNormalizedPointed_map hd σ h'
    hC_symm := by simpa using hC
    hfix_symm := fun _ ha ↦ L.map_eq_self_of_cmOmega_mem hC.isCMPoint.cmOmega_mem_leftOrder
      (σ := (σ.symm : ℂ →+* ℂ)) hσ_symm ha
    hleft_eq := hC.leftOrder_eq_of_galConjugate hd σ h' }

/-- Zero transfer for dilated translates: under a reverse section transport from `L'` to `L` along
`σ.symm` matching `w` in `L` with `w'` in `L'`, if `n * L.lattice ⊆ L.lattice.leftOrder · (2 n² w)`
and `n s ∈ L.lattice.leftOrder`, then any entire function `g` whose Taylor series at `0` is
`σ.symm` applied to that of the dilated translate `z ↦ (T'_{s (2 n² w')} θ')(n z)` in the
degree-`n.natAbs ^ 2` theta space for `(L', t')` vanishes at every zero of
`z ↦ (T_{s (2 n² w)} θ)(n z)`. -/
private theorem apply_eq_zero_of_twistedTranslate_eq_zero {σ : ℂ ≃+* ℂ}
    (setup : ConjugateSetup L L' d t t' a₁ σ) {n : ℤ} (h2n2 : (2 * n ^ 2 : ℂ) ≠ 0) {s w w' μ : ℂ}
    (transport : IsSectionTransport L' L t' t (σ.symm : ℂ →+* ℂ) w w' μ)
    (hΛ : ∀ l ∈ L.lattice, ∃ a ∈ L.lattice.leftOrder, a * (2 * n ^ 2 * w) = (n : ℂ) * l)
    (hs : (n : ℂ) * s ∈ L.lattice.leftOrder) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h_sec : (fun z : ℂ ↦ (ZLattice.sigmaSignData L'.lattice).twistedTranslate
        (s * (2 * n ^ 2 * w')) (L'.translatedTheta t') (n * z)) ∈
      (n.natAbs ^ 2 • (ZLattice.sigmaSignData L'.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace)
    (hg_ser : taylorSeries g 0 = PowerSeries.map (σ.symm : ℂ →+* ℂ) (taylorSeries
      (fun z : ℂ ↦ (ZLattice.sigmaSignData L'.lattice).twistedTranslate
        (s * (2 * n ^ 2 * w')) (L'.translatedTheta t') (n * z)) 0))
    {z : ℂ} (hz : (ZLattice.sigmaSignData L.lattice).twistedTranslate
      (s * (2 * n ^ 2 * w)) (L.translatedTheta t) (n * z) = 0) : g z = 0 := by
  have hz_mem : n * z + s * (2 * n ^ 2 * w) + t ∈ L.lattice :=
    (L.twistedTranslate_translatedTheta_apply_eq_zero_iff
      setup.hC.isNormalizedPointed.notMem _).mp hz
  have h2_mem : 2 * n * z + 2 * s * (2 * n ^ 2 * w) ∈ L.lattice := by
    convert sub_mem (zsmul_mem hz_mem 2) setup.hC.isNormalizedPointed.two_mul_mem using 1
    simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
  obtain ⟨b, hb, hbw⟩ := hΛ _ h2_mem
  have hz_eq : z = (b - (n * s + n * s)) * w :=
    mul_left_cancel₀ h2n2 (by linear_combination hbw.symm)
  have hpt (u : ℂ) : n * ((b - (n * s + n * s)) * u) + s * (2 * n ^ 2 * u) = n * b * u := by ring
  have hnb : (n : ℂ) * b ∈ L.lattice.leftOrder := mul_mem (Subalgebra.intCast_mem _ n) hb
  have hθ_zero := transport.apply_mul_eq_zero_iff (m := 1)
    setup.hC'.isNormalizedPointed.two_mul_mem
    (Submodule.mem_leftOrder_iff.mp (setup.hleft_eq ▸ hnb))
    (by simpa only [one_smul] using L'.translatedTheta_mem_thetaSpace t')
    (L.differentiable_translatedTheta t)
    transport.taylorSeries_translatedTheta_eq_map
  rw [RingHom.coe_coe, setup.hfix_symm _ hnb,
    L.translatedTheta_eq_zero_iff setup.hC.isNormalizedPointed.notMem,
    L'.translatedTheta_eq_zero_iff setup.hC'.isNormalizedPointed.notMem] at hθ_zero
  rw [hz_eq, hpt w] at hz_mem
  have hbw' : n * b * w' + t' ∈ L'.lattice := hθ_zero.mp hz_mem
  rw [hz_eq]
  have hdiff : b - (n * s + n * s) ∈ L.lattice.leftOrder := sub_mem hb (add_mem hs hs)
  have hg_zero := transport.apply_mul_eq_zero_iff setup.hC'.isNormalizedPointed.two_mul_mem
    (Submodule.mem_leftOrder_iff.mp (setup.hleft_eq ▸ hdiff)) h_sec hg hg_ser
  rw [RingHom.coe_coe, setup.hfix_symm _ hdiff] at hg_zero
  refine hg_zero.mpr ?_
  rw [L'.twistedTranslate_translatedTheta_apply_eq_zero_iff setup.hC'.isNormalizedPointed.notMem,
    hpt w']
  exact hbw'

/-- Transporting a single translated theta function: given a reverse section transport from `L'`
to `L` along `σ.symm` matching `w` in `L` with `w'` in `L'`, if `2 n² w ∈ L.lattice`,
`n * L.lattice ⊆ L.lattice.leftOrder · (2 n² w)`, and `n s ∈ L.lattice.leftOrder`, then `σ` sends
the Taylor series at `0` of `T_{s (2 n² w)} θ` to that of `T'_{s (2 n² w')} θ'`. -/
private theorem taylorSeries_twistedTranslate_eq_map_of_transport {σ : ℂ ≃+* ℂ}
    (setup : ConjugateSetup L L' d t t' a₁ σ) {n : ℤ} (hn : n ≠ 0) (h2n2 : (2 * n ^ 2 : ℂ) ≠ 0)
    {s w w' μ : ℂ} (transport : IsSectionTransport L' L t' t (σ.symm : ℂ →+* ℂ) w w' μ)
    (hΩ' : 2 * n ^ 2 * w ∈ L.lattice) (hv : 2 * n ^ 2 * w' ∈ L'.lattice)
    (hΛ : ∀ l ∈ L.lattice, ∃ a ∈ L.lattice.leftOrder, a * (2 * n ^ 2 * w) = (n : ℂ) * l)
    (hs : (n : ℂ) * s ∈ L.lattice.leftOrder) :
    taylorSeries ((ZLattice.sigmaSignData L'.lattice).twistedTranslate (s * (2 * n ^ 2 * w'))
        (L'.translatedTheta t')) 0 =
      PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries
        ((ZLattice.sigmaSignData L.lattice).twistedTranslate (s * (2 * n ^ 2 * w))
          (L.translatedTheta t)) 0) := by
  have hs' : ∀ l ∈ L'.lattice, (n : ℂ) * s * l ∈ L'.lattice :=
    Submodule.mem_leftOrder_iff.mp (setup.hleft_eq ▸ hs)
  have h_sec := L'.twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace
    (u := s * (2 * n ^ 2 * w')) (n := n) setup.hC'.isNormalizedPointed.two_mul_mem
    (by simpa [mul_assoc, mul_left_comm] using hs' _ hv)
  obtain ⟨g, hg, hg_ser, -⟩ := isSectionTransport_iff.mp transport h_sec
  have h_target := L.twistedTranslate_translatedTheta_comp_intCast_mul_mem_thetaSpace
    (u := s * (2 * n ^ 2 * w)) (n := n) setup.hC.isNormalizedPointed.two_mul_mem
    (by simpa [mul_assoc, mul_left_comm] using Submodule.mem_leftOrder_iff.mp hs _ hΩ')
  -- `g` vanishes at every (simple) zero of `z ↦ (T_{s (2 n² w)} θ)(n z)`, so `g = c • target`.
  obtain ⟨c, hc⟩ := AppellHumbertData.exists_eq_smul_of_mem_thetaSpace hg h_target
    (fun _ hz ↦ L.deriv_twistedTranslate_translatedTheta_comp_mul_ne_zero
      setup.hC.isNormalizedPointed.notMem _ _ (Int.cast_ne_zero.mpr hn) hz)
    (fun _ hz ↦ apply_eq_zero_of_twistedTranslate_eq_zero setup h2n2 transport hΛ hs
      (AppellHumbertData.differentiable_of_mem_thetaSpace hg) h_sec hg_ser hz)
  have hg_eq : g = fun z ↦ c * (ZLattice.sigmaSignData L.lattice).twistedTranslate
      (s * (2 * n ^ 2 * w)) (L.translatedTheta t) (n * z) :=
    funext fun z ↦ by rw [hc, Pi.smul_apply, smul_eq_mul]
  subst hg_eq
  obtain rfl : c = 1 := setup.hC'.eq_one_of_taylorSeries_twistedTranslate_eq_map
    setup.hd σ.symm setup.hσ_symm setup.hC_symm transport hs' (setup.hfix_symm _ hs) hv hg_ser
  -- Undo the `n`-rescaling and apply `σ`.
  simp only [one_mul] at hg_ser
  rw [taylorSeries_comp_mul_left_zero
      (((ZLattice.sigmaSignData L.lattice).differentiable_twistedTranslate _
        (L.differentiable_translatedTheta t)).analyticAt 0),
    taylorSeries_comp_mul_left_zero
      (((ZLattice.sigmaSignData L'.lattice).differentiable_twistedTranslate _
        (L'.differentiable_translatedTheta t')).analyticAt 0),
    ← PowerSeries.rescale_map, map_intCast] at hg_ser
  have hser' := PowerSeries.rescale_injective (Int.cast_ne_zero.mpr hn) hg_ser
  have hmap := congrArg (PowerSeries.map (σ : ℂ →+* ℂ)) hser'
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp, RingEquiv.comp_symm, PowerSeries.map_id,
    id_eq] at hmap
  exact hmap.symm

/-- **Conjugate translates on a finite set.** Let `(L, t, a₁)` be a CM lattice for `d ≡ 7 mod 8`,
`σ` a field automorphism of `ℂ` with `σ ω = ω`, and `(L', t', σ a₁)` a normalised pointed lattice.
For any period `Ω ∈ L.lattice` and every finite set `S ⊆ ℂ` of elements having a nonzero integer
multiple in `L.lattice.leftOrder`, there is a period `v ∈ L'.lattice` such that, for all `s ∈ S`,
the Taylor series at `0` of `T'_{s v} θ'` is `σ` applied to that of `T_{s Ω} θ`. -/
theorem exists_taylorSeries_twistedTranslate_eq_map (hC : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d)
    (h' : L'.IsNormalizedPointed t' (σ a₁)) {Ω : ℂ} (hΩ : Ω ∈ L.lattice)
    (S : Finset ℂ) (hS : ∀ s ∈ S, ∃ n : ℤ, n ≠ 0 ∧ (n : ℂ) * s ∈ L.lattice.leftOrder) :
    ∃ v ∈ L'.lattice, ∀ s ∈ S,
      taylorSeries ((ZLattice.sigmaSignData L'.lattice).twistedTranslate (s * v)
          (L'.translatedTheta t')) 0 =
        PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries
          ((ZLattice.sigmaSignData L.lattice).twistedTranslate (s * Ω)
            (L.translatedTheta t)) 0) := by
  let setup := ConjugateSetup.of hC hd σ hσ h'
  rcases eq_or_ne Ω 0 with rfl | hΩ_ne
  · refine ⟨0, zero_mem _, fun s _ ↦ ?_⟩
    simp only [mul_zero, AppellHumbertData.twistedTranslate_zero]
    exact hC.taylorSeries_translatedTheta_eq_map hd σ hσ setup.hC'
  · have hω := hC.isCMPoint.cmOmega_mem_leftOrder
    obtain ⟨m, hm_ne, hm⟩ :=
      L.exists_add_intCast_mul_mul_eq_intCast_mul_of_mem_leftOrder_lattice hω
        (im_cmOmega_ne_zero (by omega)) hΩ hΩ_ne
    obtain ⟨k, hk_ne, hSk⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem
      L.lattice.leftOrder.toSubmodule S (v := id)
      (fun s hs ↦ by
        obtain ⟨r, hr_ne, hr⟩ := hS s hs
        exact ⟨r, hr_ne, by simpa [zsmul_eq_mul] using hr⟩)
    let n : ℤ := m * k
    have hn : n ≠ 0 := mul_ne_zero hm_ne hk_ne
    have h2n2 : (2 * n ^ 2 : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hn))
    have hΛ : ∀ l ∈ L.lattice, ∃ a ∈ L.lattice.leftOrder, a * Ω = (n : ℂ) * l := fun l hl ↦ by
      obtain ⟨x, y, hxy⟩ := hm l hl
      refine ⟨(k : ℂ) * ((x : ℂ) + (y : ℂ) * cmOmega d),
        mul_mem (Subalgebra.intCast_mem _ k)
          (add_mem (Subalgebra.intCast_mem _ x) (mul_mem (Subalgebra.intCast_mem _ y) hω)), ?_⟩
      simp only [n, Int.cast_mul]
      linear_combination (k : ℂ) * hxy
    set w : ℂ := Ω / (2 * n ^ 2)
    have hw_eq : 2 * n ^ 2 * w = Ω := mul_div_cancel₀ Ω h2n2
    obtain ⟨w', μ, -, transport⟩ := setup.hC'.exists_conjugate_section_eq_map hd σ.symm
      setup.hσ_symm setup.hC_symm w
    have hv : 2 * n ^ 2 * w' ∈ L'.lattice := by
      have h := (transport.mul_mem_lattice_iff setup.hC'.isNormalizedPointed.two_mul_mem
        (a := ((2 * n ^ 2 : ℤ) : ℂ))
        (Submodule.mem_leftOrder_iff.mp (Subalgebra.intCast_mem _ _))).mp
      rw [map_intCast] at h
      push_cast at h
      exact h (hw_eq ▸ hΩ)
    refine ⟨2 * n ^ 2 * w', hv, fun s hsS ↦ ?_⟩
    have hns : (n : ℂ) * s ∈ L.lattice.leftOrder := by
      have hks : (k : ℂ) * s ∈ L.lattice.leftOrder := by simpa [zsmul_eq_mul] using hSk s hsS
      simpa only [n, Int.cast_mul, mul_assoc] using mul_mem (Subalgebra.intCast_mem _ m) hks
    rw [← hw_eq]
    exact taylorSeries_twistedTranslate_eq_map_of_transport setup hn h2n2 transport
      (hw_eq ▸ hΩ) hv (hw_eq ▸ hΛ) hns


local notation "Kcm(" d ")" => QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0

/-- Every element of `ℚ(√-d)` has, under `cmEmbedding d`, a nonzero integer multiple in the left
order of a lattice stable under `ω`: write `√-d = 2 ω - 1` and clear the denominators of the
coordinates. -/
theorem exists_intCast_mul_cmEmbedding_mem_leftOrder {L : PeriodPair}
    (hω : cmOmega d ∈ L.lattice.leftOrder) (x : Kcm(d)) :
    ∃ n : ℤ, n ≠ 0 ∧ (n : ℂ) * cmEmbedding d x ∈ L.lattice.leftOrder := by
  refine ⟨x.re.den * x.im.den, by positivity, ?_⟩
  have h_eq : ((x.re.den * x.im.den : ℤ) : ℂ) * cmEmbedding d x =
      ((x.re.num * x.im.den - x.im.num * x.re.den : ℤ) : ℂ) +
        ((2 * (x.im.num * x.re.den) : ℤ) : ℂ) * cmOmega d := by
    have h_re : (x.re : ℂ) * x.re.den = x.re.num := by exact_mod_cast Rat.mul_den_eq_num x.re
    have h_im : (x.im : ℂ) * x.im.den = x.im.num := by exact_mod_cast Rat.mul_den_eq_num x.im
    have h_sqrt : -((((-d : ℤ) : ℚ) : ℝ)) = d := by push_cast; ring
    rw [cmEmbedding_apply, QuadraticAlgebra.complexEmbedding_apply, h_sqrt, cmOmega_def]
    push_cast
    linear_combination (x.im.den : ℂ) * h_re + ((x.re.den : ℂ) * (√(d : ℝ) * Complex.I)) * h_im
  rw [h_eq]
  exact add_mem (Subalgebra.intCast_mem _ _) (mul_mem (Subalgebra.intCast_mem _ _) hω)

/-- The values at `0` of the translates of translated theta functions of CM lattices by the
points `x Ω₀`, `x ∈ ℚ(√-d)` and `Ω₀` a period, have conjugates bounded by one constant under the
automorphisms of `ℂ` fixing `ω = (1 + √-d) / 2`: each conjugate is such a value for a Galois
conjugate lattice, and these values are bounded uniformly over all lattices stable under `ω`. -/
theorem exists_norm_map_twistedTranslate_translatedTheta_zero_le (hs : Squarefree d)
    (hd : d % 8 = 7) :
    ∃ M : ℝ, ∀ (L : PeriodPair) (t a₁ : ℂ), L.IsCMLattice d t a₁ → ∀ Ω₀ ∈ L.lattice,
      ∀ σ : ℂ ≃+* ℂ, σ (cmOmega d) = cmOmega d → ∀ x : Kcm(d),
        ‖σ ((ZLattice.sigmaSignData L.lattice).twistedTranslate (cmEmbedding d x * Ω₀)
          (L.translatedTheta t) 0)‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_twistedTranslate_translatedTheta_le hs (N := 2) two_ne_zero
  refine ⟨M, fun L t a₁ hC Ω₀ h₀ σ hσ x ↦ ?_⟩
  obtain ⟨L', t', hC', -, -⟩ := hC.exists_galConjugate hd σ
  obtain ⟨v, -, hv⟩ := hC.exists_taylorSeries_twistedTranslate_eq_map hd σ hσ
    hC'.isNormalizedPointed h₀ {cmEmbedding d x} fun s hs ↦ by
      rw [Finset.mem_singleton.mp hs]
      exact exists_intCast_mul_cmEmbedding_mem_leftOrder hC.isCMPoint.cmOmega_mem_leftOrder x
  have h_value := apply_eq_of_taylorSeries_eq_map (hv _ (Finset.mem_singleton_self _))
  rw [RingHom.coe_coe] at h_value
  rw [← h_value]
  exact hM L' t' (fun _ ↦ hC'.isCMPoint.cmOmega_mul_mem)
    (by exact_mod_cast hC'.isCMPoint.two_mul_mem) _

end PeriodPair.IsCMLattice
