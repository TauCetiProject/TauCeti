/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.OrderTwoDoubling
import Mathlib.Data.ZMod.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm.GoodReduction

/-!
# Ultrametric norms of theta and sigma torsion values

For a normalised pointed lattice `(Λ, t, a₁)` (`PeriodPair.IsNormalizedPointed`) and a ring
homomorphism `ι : ℂ →+* K` into an ultrametric normed field `K` with `‖ι a₁ ^ 4 - 64‖ = 1`,
the quartic doubling forms raise the norm of `(ι (T_z θ 0)², ι (T_z σ 0)²)` to the fourth power,
so at every torsion point `u` (`n * u ∈ Λ`, `n ≠ 0`) we have `max ‖ι (T_u σ 0)‖ ‖ι (T_u θ 0)‖ = 1`.

## Provenance

Adapted and generalized from `New.CMLattice.norm_squarePair_two_pow_mul`,
`New.CMLattice.max_norm_torsionValue`, `New.CMLattice.hasIntegralValues_sigma`, and
`New.CMLattice.hasIntegralValues_theta` in `grh/src/Lib/CM/Integrality/TorsionValues.lean` in
`grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from `CMLattice d` and `ℂ_[p]` to any `PeriodPair.IsNormalizedPointed`
with `‖ι a₁ ^ 4 - 64‖ = 1` and any ultrametric normed field `K`.
-/

public section

open Complex TauCeti
open scoped Real

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ} {K : Type*} [NormedField K]

private theorem norm_twistedTranslate_add_of_mem {D : AppellHumbertData L.lattice} {f : ℂ → ℂ}
    (hf : f ∈ D.thetaSpace) (hχ : ∀ l : L.lattice, D.semichar l ^ 2 = 1) (ι : ℂ →+* K)
    {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice) (l : L.lattice) :
    ‖ι (D.twistedTranslate (u + l) f 0)‖ = ‖ι (D.twistedTranslate u f 0)‖ := by
  rw [AppellHumbertData.twistedTranslate_add_eq_smul_of_mem_thetaSpace hf u l, Pi.smul_apply,
    smul_eq_mul, map_mul, norm_mul]
  obtain ⟨m, hm⟩ := D.exists_riemannForm_eq_intCast ⟨(n : ℂ) * u, hnu⟩ l
  have hE : (n : ℝ) * D.riemannForm u l = m := by
    have hmul : ((⟨(n : ℂ) * u, hnu⟩ : L.lattice) : ℂ) = (n : ℝ) • u := by
      simp [Complex.real_smul]
    rwa [hmul, map_smul, LinearMap.smul_apply, smul_eq_mul] at hm
  have hpow : (exp (π * I * D.riemannForm u l) * D.semichar l) ^ (2 * n) = 1 := by
    rw [mul_pow, ← exp_natCast_mul, pow_mul, ← Circle.coe_pow, hχ l, Circle.coe_one, one_pow,
      mul_one]
    have hE' : (n : ℂ) * (D.riemannForm u l : ℂ) = m := by exact_mod_cast hE
    rw [show ((2 * n : ℕ) : ℂ) * (π * I * D.riemannForm u l) = m * (2 * π * I) by
      push_cast; linear_combination 2 * π * I * hE', exp_int_mul_two_pi_mul_I]
  have h1 : ‖ι (exp (π * I * D.riemannForm u l) * D.semichar l)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero hn)).mp
      (by rw [← norm_pow, ← map_pow, hpow, map_one, norm_one])
  rw [h1, one_mul]

private theorem norm_twistedTranslate_pair_add_of_mem (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice) (l : L.lattice) :
    ‖(ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (u + l) (L.translatedTheta t) 0) ^ 2,
      ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (u + l) L.reducedSigma 0) ^ 2)‖ =
    ‖(ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0) ^ 2,
      ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma 0) ^ 2)‖ := by
  let D := ZLattice.sigmaSignData L.lattice
  have hχσ : ∀ m : L.lattice, D.semichar m ^ 2 = 1 := fun m ↦ by
    ext; simp only [D, ZLattice.semichar_sigmaSignData, Circle.coe_pow, ZLattice.coe_sigmaSign,
      Circle.coe_one]; split_ifs <;> norm_num
  have hχθ : ∀ m : L.lattice,
      (D + AppellHumbertData.ofAddChar (D.riemannChar t)).semichar m ^ 2 = 1 := fun m ↦ by
    rw [AppellHumbertData.semichar_add, AppellHumbertData.semichar_ofAddChar, Pi.mul_apply,
      mul_pow, hχσ m, one_mul, sq, ← mul_apply, ← D.riemannChar_add, ← two_mul,
      D.riemannChar_apply]
    exact D.circleExp_two_pi_mul_riemannForm_eq_one ⟨2 * t, h.two_mul_mem⟩ m
  have hθ_eq := norm_twistedTranslate_add_of_mem (L.translatedTheta_mem_thetaSpace t) hχθ ι hn hnu l
  rw [AppellHumbertData.twistedTranslate_eq_of_form_eq (D := D + _) (D' := D)
    (AppellHumbertData.form_add_ofAddChar _ _), AppellHumbertData.twistedTranslate_eq_of_form_eq
    (D := D + _) (D' := D) (AppellHumbertData.form_add_ofAddChar _ _)] at hθ_eq
  have hσ_eq := norm_twistedTranslate_add_of_mem L.reducedSigma_mem_thetaSpace_sigmaSignData
    hχσ ι hn hnu l
  simp only [Prod.norm_mk, norm_pow, D] at hθ_eq hσ_eq ⊢
  rw [hθ_eq, hσ_eq]

variable [IsUltrametricDist K]

/-- Doubling `k` times raises the ultrametric norm of `(ι (T_z θ 0)², ι (T_z σ 0)²)` to the
power `4 ^ k`. -/
theorem norm_twistedTranslate_zero_sq_two_pow_mul (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) (z : ℂ) (k : ℕ) :
    ‖(ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (2 ^ k * z)
        (L.translatedTheta t) 0) ^ 2,
      ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (2 ^ k * z)
        L.reducedSigma 0) ^ 2)‖ =
    ‖(ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate z (L.translatedTheta t) 0) ^ 2,
      ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate z L.reducedSigma 0) ^ 2)‖ ^ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := congrArg (Prod.map ι ι)
      (h.orderTwoFormDoubling_twistedTranslate_zero_sq (2 ^ k * z))
    rw [WeierstrassCurve.map_orderTwoFormDoubling] at hstep
    simp only [Prod.map_apply, map_pow, ← mul_assoc, ← pow_succ'] at hstep
    rw [← hstep, WeierstrassCurve.norm_orderTwoFormDoubling hdisc, ih, ← pow_mul, ← pow_succ]

/-- At every torsion point `u` (`n * u ∈ Λ`, `n ≠ 0`), `max ‖ι (T_u σ 0)‖ ‖ι (T_u θ 0)‖ = 1`. -/
theorem max_norm_twistedTranslate_zero_eq_one (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1)
    {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice) :
    max ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma 0)‖
        ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u
          (L.translatedTheta t) 0)‖ = 1 := by
  let D := ZLattice.sigmaSignData L.lattice
  let w : K × K := (ι (D.twistedTranslate u (L.translatedTheta t) 0) ^ 2,
    ι (D.twistedTranslate u L.reducedSigma 0) ^ 2)
  have hw_ne : w ≠ 0 := fun h0 ↦ h.notMem <| by
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    simp only [w, Prod.fst_zero, Prod.snd_zero, sq_eq_zero_iff, map_eq_zero,
      AppellHumbertData.twistedTranslate_apply, zero_add, mul_eq_zero, exp_ne_zero, false_or,
      L.translatedTheta_eq_zero_iff h.notMem, L.reducedSigma_eq_zero_iff] at h1 h2
    exact (add_mem_cancel_left h2).mp h1
  have hnorm_w : ‖w‖ = 1 := by
    have : NeZero n := ⟨hn⟩
    obtain ⟨i, j, hij, hmod⟩ :=
      Finite.exists_ne_map_eq_of_infinite fun i : ℕ ↦ ((2 ^ i : ℤ) : ZMod n)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (2 ^ j : ℤ) - 2 ^ i = n * k :=
      ((ZMod.intCast_eq_intCast_iff _ _ n).mp hmod).dvd
    let l : L.lattice := k • ⟨(n : ℂ) * u, hnu⟩
    have hshift : (2 : ℂ) ^ j * u = (2 : ℂ) ^ i * u + (l : ℂ) := by
      have hk' : ((2 : ℂ) ^ j - 2 ^ i) = n * k := by exact_mod_cast hk
      simp only [l, AddSubgroupClass.coe_zsmul, zsmul_eq_mul]; linear_combination u * hk'
    have hnu_i : (n : ℂ) * ((2 : ℂ) ^ i * u) ∈ L.lattice := by
      simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_left_comm] using
        nsmul_mem hnu (2 ^ i)
    have hpow : ‖w‖ ^ 4 ^ j = ‖w‖ ^ 4 ^ i := by
      rw [← h.norm_twistedTranslate_zero_sq_two_pow_mul ι hdisc u j,
        ← h.norm_twistedTranslate_zero_sq_two_pow_mul ι hdisc u i, hshift,
        norm_twistedTranslate_pair_add_of_mem h ι hn hnu_i l]
    by_contra hne
    exact hij (Nat.pow_right_injective (by norm_num)
      (pow_right_injective₀ (norm_pos_iff.mpr hw_ne) hne hpow)).symm
  have hsq : max ‖ι (D.twistedTranslate u L.reducedSigma 0)‖
      ‖ι (D.twistedTranslate u (L.translatedTheta t) 0)‖ ^ 2 = 1 := by
    rw [← hnorm_w, max_comm]
    simpa only [w, Prod.norm_mk, norm_pow] using
      (pow_left_monotoneOn (n := 2)).map_max (norm_nonneg _) (norm_nonneg _)
  exact (pow_eq_one_iff_of_nonneg (le_max_of_le_left (norm_nonneg _)) two_ne_zero).mp hsq

/-- Ultrametric integrality of `T_u σ 0` at every torsion point `u`. -/
theorem norm_twistedTranslate_reducedSigma_zero_le_one (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1)
    {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice) :
    ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma 0)‖ ≤ 1 :=
  le_of_max_le_left (h.max_norm_twistedTranslate_zero_eq_one ι hdisc hn hnu).le

/-- Ultrametric integrality of `T_u θ 0` at every torsion point `u`. -/
theorem norm_twistedTranslate_translatedTheta_zero_le_one (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1)
    {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice) :
    ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0)‖ ≤ 1 :=
  le_of_max_le_right (h.max_norm_twistedTranslate_zero_eq_one ι hdisc hn hnu).le

end PeriodPair.IsNormalizedPointed
