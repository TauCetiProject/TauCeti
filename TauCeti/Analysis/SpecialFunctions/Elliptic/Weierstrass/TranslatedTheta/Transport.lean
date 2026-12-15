/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Taylor.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import TauCeti.Analysis.Complex.AppellHumbert.BasePoints
import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
import TauCeti.Analysis.Complex.AppellHumbert.LatticeSigma
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Translation
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Division
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Section transport between translated theta spaces

For period pairs `L`, `L'`, `t, t', z, u, μ ∈ ℂ`, and `σ : ℂ →+* ℂ`,
`PeriodPair.IsSectionTransport L L' t t' σ z u μ` sends every degree-`m` theta section `f` of
`(L, t)` to a degree-`m` theta section `g` of `(L', t')` with
`taylorSeries g 0 = (taylorSeries f 0).map σ` and `g z = μ ^ m * σ (f u)`.

## Main definitions and results

* `PeriodPair.IsSectionTransport`, `PeriodPair.isSectionTransport_iff`,
  `PeriodPair.IsSectionTransport.apply_eq`, `PeriodPair.IsSectionTransport.apply_mul_eq`,
  `PeriodPair.IsSectionTransport.ne_zero`, `PeriodPair.IsSectionTransport.mem_lattice_iff`,
  `PeriodPair.IsSectionTransport.taylorSeries_translatedTheta_eq_map`,
  `PeriodPair.IsSectionTransport.two_mul_mem_iff`.
* Assuming `2 * t ∈ L.lattice`: `PeriodPair.IsSectionTransport.taylorSeries_reducedSigma_eq_map`.

## Provenance

The section-transport framework is distilled from `grh/src/Lib/CM/ConjugateCurve.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from CM lattices to arbitrary period pairs.
-/

public section

open TauCeti

namespace PeriodPair

/-- **Section transport along a ring endomorphism.** Every degree-`m` theta function `f` of
`(L, t)` has a degree-`m` theta function `g` of `(L', t')` whose Taylor series at `0` is `σ`
applied to that of `f`, with `g z = μ ^ m * σ (f u)`. -/
def IsSectionTransport (L L' : PeriodPair) (t t' : ℂ) (σ : ℂ →+* ℂ) (z u μ : ℂ) : Prop :=
  ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ (m • (ZLattice.sigmaSignData L.lattice +
    AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace →
    ∃ g ∈ (m • (ZLattice.sigmaSignData L'.lattice + AppellHumbertData.ofAddChar
        ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace,
      taylorSeries g 0 = PowerSeries.map σ (taylorSeries f 0) ∧ g z = μ ^ m * σ (f u)

/-- Unfolding `PeriodPair.IsSectionTransport`. -/
theorem isSectionTransport_iff {L L' : PeriodPair} {t t' : ℂ} {σ : ℂ →+* ℂ} {z u μ : ℂ} :
    IsSectionTransport L L' t t' σ z u μ ↔ ∀ {m : ℕ} {f : ℂ → ℂ},
      f ∈ (m • (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
        ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace →
      ∃ g ∈ (m • (ZLattice.sigmaSignData L'.lattice + AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace,
        taylorSeries g 0 = PowerSeries.map σ (taylorSeries f 0) ∧
          g z = μ ^ m * σ (f u) := Iff.rfl

namespace IsSectionTransport

variable {L L' : PeriodPair} {t t' z u μ : ℂ} {σ : ℂ →+* ℂ}

/-- Direct evaluation of a known entire conjugate section at `z` under a section transport. -/
theorem apply_eq (transport : IsSectionTransport L L' t t' σ z u μ) {m : ℕ} {f g : ℂ → ℂ}
    (hf : f ∈ (m • (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace)
    (hg : Differentiable ℂ g)
    (hfg : taylorSeries g 0 = PowerSeries.map σ (taylorSeries f 0)) :
    g z = μ ^ m * σ (f u) := by
  obtain ⟨G, hG, hG_ser, hG_val⟩ := isSectionTransport_iff.mp transport hf
  rwa [← Differentiable.eq_of_taylorSeries_eq (a := 0)
    (AppellHumbertData.differentiable_of_mem_thetaSpace hG) hg (hG_ser.trans hfg.symm)]

/-- Evaluation of a rescaled conjugate section at `σ a * z`: if `x ↦ f (a * x)` lies in the
degree-`k` source theta space, `g` is entire, and `taylorSeries g 0 = (taylorSeries f 0).map σ`,
then `g (σ a * z) = μ ^ k * σ (f (a * u))`. -/
theorem apply_mul_eq (transport : IsSectionTransport L L' t t' σ z u μ) {a : ℂ} {k : ℕ}
    {f g : ℂ → ℂ}
    (hf_mul : (fun x ↦ f (a * x)) ∈ (k • (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace)
    (hg : Differentiable ℂ g)
    (hfg : taylorSeries g 0 = PowerSeries.map σ (taylorSeries f 0)) :
    g (σ a * z) = μ ^ k * σ (f (a * u)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : g 0 = σ (f 0) := by
      simpa only [PowerSeries.constantCoeff_map, constantCoeff_taylorSeries] using
        congrArg PowerSeries.constantCoeff hfg
    simpa only [map_zero, zero_mul] using transport.apply_eq (g := fun _ ↦ g 0)
      (by simpa only [zero_mul] using hf_mul) (differentiable_const _)
      (by rw [taylorSeries_const, taylorSeries_const, PowerSeries.map_C, h0])
  · have hf : Differentiable ℂ f := by
      have hcomp : Differentiable ℂ ((fun x ↦ f (a * x)) ∘ fun x ↦ a⁻¹ * x) :=
        (AppellHumbertData.differentiable_of_mem_thetaSpace hf_mul).comp
          (differentiable_id.const_mul a⁻¹)
      rwa [show ((fun x ↦ f (a * x)) ∘ fun x ↦ a⁻¹ * x) = f from
        funext fun x ↦ by simp [mul_inv_cancel_left₀ ha]] at hcomp
    refine transport.apply_eq (g := fun x ↦ g (σ a * x)) hf_mul
      (hg.comp (differentiable_id.const_mul (σ a))) ?_
    rw [taylorSeries_comp_mul_left_zero (hg.analyticAt 0),
      taylorSeries_comp_mul_left_zero (hf.analyticAt 0), hfg, ← PowerSeries.rescale_map]

/-- Any section transport has a nonzero scalar factor `μ ≠ 0`. -/
theorem ne_zero (transport : IsSectionTransport L L' t t' σ z u μ) : μ ≠ 0 := by
  intro hμ0
  have hfin (P : PeriodPair) (s : ℂ) : Module.finrank ℂ (2 • (ZLattice.sigmaSignData P.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData P.lattice).riemannChar s))).thetaSpace =
      2 := by
    rw [smul_add, two_smul _ (AppellHumbertData.ofAddChar _), ← AppellHumbertData.ofAddChar_mul]
    refine (((ZLattice.isPositive_sigmaSignData P.lattice).nsmul
      two_ne_zero).finrank_thetaSpace_add_ofAddChar _).trans ?_
    rw [ZLattice.sigmaSignData_def]
    exact ZLattice.finrank_thetaSpace_nsmul_appellHumbertData _ two_ne_zero
  have hdim := hfin L t; have hdim' := hfin L' t'
  have := Module.finite_of_finrank_pos (hdim.symm ▸ Nat.two_pos)
  have := Module.finite_of_finrank_pos (hdim'.symm ▸ Nat.two_pos)
  let b := Module.finBasisOfFinrankEq ℂ _ hdim
  -- Transport a basis of the degree-2 space; when `μ = 0`, its images all vanish at `z`.
  have htr (i : Fin 2) : ∃ g : (2 • (ZLattice.sigmaSignData L'.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace,
      taylorSeries (g : ℂ → ℂ) 0 = PowerSeries.map σ (taylorSeries (b i : ℂ → ℂ) 0) ∧
        (g : ℂ → ℂ) z = 0 := by
    obtain ⟨g, hg, hser, hval⟩ := isSectionTransport_iff.mp transport (m := 2) (b i).property
    exact ⟨⟨g, hg⟩, hser, by simpa [hμ0] using hval⟩
  choose g hg_ser hg_val using htr
  have hli : LinearIndependent ℂ g := LinearIndependent.of_comp (Submodule.subtype _) <|
    linearIndependent_of_taylorSeries_eq_map
      (fun i z _ ↦ (AppellHumbertData.differentiable_of_mem_thetaSpace (b i).property).analyticAt z)
      (fun i ↦ (AppellHumbertData.differentiable_of_mem_thetaSpace (g i).property).analyticAt 0)
      (b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)) hg_ser
  have heval : (LinearMap.proj z).comp (Submodule.subtype _) = 0 :=
    (basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim'])).ext fun i ↦ by
      simpa using hg_val i
  obtain ⟨h, hh, hhz⟩ := ((ZLattice.isPositive_sigmaSignData L'.lattice).add_ofAddChar
    _).exists_mem_thetaSpace_nsmul_apply_ne_zero (n := 2) le_rfl z
  exact hhz (by simpa using LinearMap.congr_fun heval ⟨h, hh⟩)

/-- A section transport preserves lattice membership: `t' ∈ L'.lattice ↔ t ∈ L.lattice`. -/
theorem mem_lattice_iff (transport : IsSectionTransport L L' t t' σ z u μ) :
    t' ∈ L'.lattice ↔ t ∈ L.lattice := by
  constructor
  · intro ht'; by_contra ht
    obtain ⟨g, hg, hg_ser, -⟩ := isSectionTransport_iff.mp transport (m := 1)
      (by simpa only [one_smul] using L.translatedTheta_mem_thetaSpace t)
    rw [one_smul, (ZLattice.sigmaSignData L'.lattice).riemannChar_eq_one_of_mem ht',
      AppellHumbertData.ofAddChar_one, add_zero] at hg
    have h0 := congrArg PowerSeries.constantCoeff hg_ser
    simp only [PowerSeries.constantCoeff_map, constantCoeff_taylorSeries, L.translatedTheta_zero ht,
      ZLattice.apply_zero_of_mem_thetaSpace_sigmaSignData hg, map_one] at h0
    exact zero_ne_one h0
  · intro ht; by_contra ht'
    obtain ⟨g, hg, hg_ser, -⟩ := isSectionTransport_iff.mp transport (m := 1) (f := L.reducedSigma)
      (by rw [one_smul, (ZLattice.sigmaSignData L.lattice).riemannChar_eq_one_of_mem ht,
            AppellHumbertData.ofAddChar_one, add_zero]
          exact L.reducedSigma_mem_thetaSpace_sigmaSignData)
    rw [one_smul, L'.thetaSpace_eq_span_translatedTheta ht', Submodule.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    have h0 : c = 0 := by
      simpa only [PowerSeries.constantCoeff_map, constantCoeff_taylorSeries, Pi.smul_apply,
        smul_eq_mul, L'.translatedTheta_zero ht', L.reducedSigma_zero, mul_one, map_zero] using
        congrArg PowerSeries.constantCoeff hg_ser
    have h1 := congrArg (PowerSeries.coeff 1) hg_ser
    rw [PowerSeries.coeff_map, (L.differentiable_reducedSigma.analyticAt 0)
      |>.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv 1] at h1
    simp only [h0, zero_smul, taylorSeries_zero, map_zero, Nat.factorial_one, Nat.cast_one,
      inv_one, one_smul, iteratedDeriv_one, L.deriv_reducedSigma_zero, map_one] at h1
    exact zero_ne_one h1

/-- A section transport conjugates the Taylor series at `0` of `translatedTheta`. -/
theorem taylorSeries_translatedTheta_eq_map (transport : IsSectionTransport L L' t t' σ z u μ) :
    taylorSeries (L'.translatedTheta t') 0 =
      PowerSeries.map σ (taylorSeries (L.translatedTheta t) 0) := by
  by_cases ht : t ∈ L.lattice
  · rw [show L.translatedTheta t = 0 from funext (L.translatedTheta_eq_zero_of_mem ht),
      show L'.translatedTheta t' = 0 from
        funext (L'.translatedTheta_eq_zero_of_mem (transport.mem_lattice_iff.mpr ht)),
      taylorSeries_zero, map_zero]
  · have ht' : t' ∉ L'.lattice := transport.mem_lattice_iff.not.mpr ht
    obtain ⟨g, hg, hg_ser, -⟩ := isSectionTransport_iff.mp transport (m := 1)
      (by simpa only [one_smul] using L.translatedTheta_mem_thetaSpace t)
    rw [one_smul, L'.thetaSpace_eq_span_translatedTheta ht', Submodule.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    have h0 : c = 1 := by
      simpa only [PowerSeries.constantCoeff_map, constantCoeff_taylorSeries, Pi.smul_apply,
        smul_eq_mul, L.translatedTheta_zero ht, L'.translatedTheta_zero ht', mul_one,
        map_one] using congrArg PowerSeries.constantCoeff hg_ser
    simpa [h0] using hg_ser

/-- A section transport preserves half-periods: `2 * t' ∈ L'.lattice ↔ 2 * t ∈ L.lattice`. -/
theorem two_mul_mem_iff (transport : IsSectionTransport L L' t t' σ z u μ) :
    2 * t' ∈ L'.lattice ↔ 2 * t ∈ L.lattice := by
  by_cases ht : t ∈ L.lattice
  · have ht' := transport.mem_lattice_iff.mpr ht
    simp [two_mul, add_mem ht ht, add_mem ht' ht']
  · have ht' : t' ∉ L'.lattice := transport.mem_lattice_iff.not.mpr ht
    have hneg (P : PeriodPair) (s : ℂ) :
        taylorSeries (fun x ↦ P.translatedTheta s (-x)) 0 =
          PowerSeries.rescale (-1 : ℂ) (taylorSeries (P.translatedTheta s) 0) := by
      rw [show (fun x ↦ P.translatedTheta s (-x)) = fun x ↦ P.translatedTheta s ((-1 : ℂ) * x) from
        funext fun x ↦ by simp]
      exact taylorSeries_comp_mul_left_zero ((P.differentiable_translatedTheta s).analyticAt 0)
    have hiff : (fun x ↦ L'.translatedTheta t' (-x)) = L'.translatedTheta t' ↔
        (fun x ↦ L.translatedTheta t (-x)) = L.translatedTheta t := by
      have heq : taylorSeries (fun x ↦ L'.translatedTheta t' (-x)) 0 =
          taylorSeries (L'.translatedTheta t') 0 ↔
          taylorSeries (fun x ↦ L.translatedTheta t (-x)) 0 =
            taylorSeries (L.translatedTheta t) 0 := by
        rw [hneg, hneg, transport.taylorSeries_translatedTheta_eq_map]
        conv_lhs => rw [← map_one σ, ← map_neg σ, PowerSeries.rescale_map]
        exact (PowerSeries.map_injective σ σ.injective).eq_iff
      exact ⟨fun h ↦ Differentiable.eq_of_taylorSeries_eq (a := 0)
        ((L.differentiable_translatedTheta t).comp differentiable_neg)
        (L.differentiable_translatedTheta t) (heq.mp (congrArg (taylorSeries · 0) h)),
        fun h ↦ Differentiable.eq_of_taylorSeries_eq (a := 0)
        ((L'.differentiable_translatedTheta t').comp differentiable_neg)
        (L'.differentiable_translatedTheta t') (heq.mpr (congrArg (taylorSeries · 0) h))⟩
    have h2 (P : PeriodPair) {s : ℂ} (hs : s ∉ P.lattice) :
        2 * s ∈ P.lattice ↔ (fun x ↦ P.translatedTheta s (-x)) = P.translatedTheta s :=
      ⟨fun h2s ↦ funext (P.translatedTheta_even h2s), fun heven ↦ by
        rw [two_mul, ← P.translatedTheta_eq_zero_iff hs, ← congrFun heven s,
          P.translatedTheta_eq_zero_iff hs]; simp⟩
    rw [h2 L' ht', h2 L ht, hiff]

/-- A section transport from a half-period `2 * t ∈ L.lattice` conjugates the Taylor series at `0`
of `reducedSigma`. -/
theorem taylorSeries_reducedSigma_eq_map (transport : IsSectionTransport L L' t t' σ z u μ)
    (h2t : 2 * t ∈ L.lattice) :
    taylorSeries L'.reducedSigma 0 = PowerSeries.map σ (taylorSeries L.reducedSigma 0) := by
  have hsq : taylorSeries (L'.reducedSigma ^ 2) 0 =
      PowerSeries.map σ (taylorSeries (L.reducedSigma ^ 2) 0) := by
    obtain ⟨g, hg, hg_ser, -⟩ :=
      isSectionTransport_iff.mp transport (L.reducedSigma_sq_mem_thetaSpace h2t)
    rw [L'.two_nsmul_sigmaSignData_add_ofAddChar_riemannChar (transport.two_mul_mem_iff.mpr h2t),
      ZLattice.sigmaSignData_def, L'.thetaSpace_two_eq_span_weierstrassPMulSq
        (by rw [← ZLattice.sigmaSignData_def]; exact L'.reducedSigma_mem_thetaSpace_sigmaSignData)
        (fun h ↦ by have := L'.hasDerivAt_reducedSigma_zero.deriv; simp [h] at this)
        L'.reducedSigma_zero, Submodule.mem_span_pair] at hg
    obtain ⟨a, b, rfl⟩ := hg
    have h0 : a = 0 := by
      simpa only [PowerSeries.constantCoeff_map, constantCoeff_taylorSeries, Pi.add_apply,
        Pi.smul_apply, Pi.pow_apply, smul_eq_mul, L'.weierstrassPMulSq_of_mem (zero_mem _),
        L'.deriv_reducedSigma_zero, L'.reducedSigma_zero, L.reducedSigma_zero, one_pow, mul_one,
        zero_pow two_ne_zero, mul_zero, add_zero, map_zero] using
        congrArg PowerSeries.constantCoeff hg_ser
    subst h0
    have hcoeff2 (P : PeriodPair) :
        PowerSeries.coeff 2 (taylorSeries (P.reducedSigma ^ 2) 0) = 1 := by
      rw [taylorSeries_pow (P.differentiable_reducedSigma.analyticAt 0) 2, sq,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
      simp [(P.differentiable_reducedSigma.analyticAt 0)
        |>.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv, P.reducedSigma_zero,
        P.deriv_reducedSigma_zero]
    have h2 : b = 1 := by
      simpa only [zero_smul, zero_add,
        taylorSeries_const_smul _ ((L'.differentiable_reducedSigma.pow 2).analyticAt 0),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_map, hcoeff2, mul_one, map_one] using
        congrArg (PowerSeries.coeff 2) hg_ser
    simpa [h2] using hg_ser
  rw [taylorSeries_pow (L'.differentiable_reducedSigma.analyticAt 0) 2,
    taylorSeries_pow (L.differentiable_reducedSigma.analyticAt 0) 2, map_pow,
    sq_eq_sq_iff_eq_or_eq_neg] at hsq
  refine hsq.resolve_right fun hneg ↦ ?_
  have h1 := congrArg (PowerSeries.coeff 1) hneg
  rw [map_neg, PowerSeries.coeff_map,
    (L'.differentiable_reducedSigma.analyticAt 0)
      |>.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv 1,
    (L.differentiable_reducedSigma.analyticAt 0)
      |>.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv 1] at h1
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedDeriv_one,
    L'.deriv_reducedSigma_zero, L.deriv_reducedSigma_zero, map_one] at h1
  norm_num at h1

end IsSectionTransport

end PeriodPair
