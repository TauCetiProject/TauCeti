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
Moreover, projective separation of `(t / 2 ^ j, v)` (`2 ^ j * v ∈ Λ`) implies that
`T_{t / 2 ^ (i + 1)} θ 0` and `T_{t / 2 ^ i} σ 0` have ultrametric norm `1`.

## Provenance

Adapted and generalized from `New.CMLattice.norm_squarePair_two_pow_mul`,
`New.CMLattice.max_norm_torsionValue`, `New.CMLattice.hasIntegralValues_sigma`, and
`New.CMLattice.hasIntegralValues_theta` in `grh/src/Lib/CM/Integrality/TorsionValues.lean`, and
`New.CMLattice.norm_det_squarePair_halvingPoint`,
`New.CMLattice.norm_torsionValue_theta_halvingPoint`, and
`New.CMLattice.norm_torsionValue_sigma_halvingPoint` in
`grh/src/Lib/CM/Integrality/IntegralSections.lean` in `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `CMLattice d` and `ℂ_[p]` to any `PeriodPair.IsNormalizedPointed` with
`‖ι a₁ ^ 4 - 64‖ = 1` and any ultrametric normed field `K`.
-/

public section

open Complex TauCeti
open scoped Real

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ} {K : Type*} [NormedField K]

private theorem norm_twistedTranslate_pair_add_of_mem (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice) (l : L.lattice) :
    ‖(ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (u + l) (L.translatedTheta t) 0) ^ 2,
      ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (u + l) L.reducedSigma 0) ^ 2)‖ =
    ‖(ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0) ^ 2,
      ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma 0) ^ 2)‖ := by
  let D := ZLattice.sigmaSignData L.lattice
  have hnu' : n • u ∈ L.lattice := by rwa [nsmul_eq_mul]
  have hχθ : ∀ m : L.lattice,
      (D + AppellHumbertData.ofAddChar (D.riemannChar t)).semichar m ^ 2 = 1 := fun m ↦ by
    simp only [AppellHumbertData.semichar_add, AppellHumbertData.semichar_ofAddChar, Pi.mul_apply,
      mul_pow, D, ZLattice.semichar_sigmaSignData_sq, one_mul]
    rw [sq, ← mul_apply, ← D.riemannChar_add, ← two_mul, D.riemannChar_apply]
    exact D.circleExp_two_pi_mul_riemannForm_eq_one ⟨2 * t, h.two_mul_mem⟩ m
  have hθ_eq := AppellHumbertData.norm_map_twistedTranslate_add_of_mem_thetaSpace
    (L.translatedTheta_mem_thetaSpace t) hχθ ι hn hnu' l 0
  rw [AppellHumbertData.twistedTranslate_eq_of_form_eq (D := D + _) (D' := D)
    (AppellHumbertData.form_add_ofAddChar _ _), AppellHumbertData.twistedTranslate_eq_of_form_eq
    (D := D + _) (D' := D) (AppellHumbertData.form_add_ofAddChar _ _)] at hθ_eq
  have hσ_eq := AppellHumbertData.norm_map_twistedTranslate_add_of_mem_thetaSpace
    L.reducedSigma_mem_thetaSpace_sigmaSignData ZLattice.semichar_sigmaSignData_sq ι hn hnu' l 0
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
  have hiter := congrArg (Prod.map ι ι)
    (h.iterate_orderTwoFormDoubling_twistedTranslate_zero_sq k z)
  rw [WeierstrassCurve.map_iterate_orderTwoFormDoubling] at hiter
  simp only [Prod.map_apply, map_pow] at hiter
  rw [← hiter, WeierstrassCurve.norm_iterate_orderTwoFormDoubling hdisc]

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
      AppellHumbertData.twistedTranslate_apply_eq_zero_iff, zero_add,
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

/-! ### Halving points -/

/-- Projective separation at halving points: if `2 ^ j * v ∈ Λ`, then the 2×2 determinant of the
squared torsion-value pairs at `t / 2 ^ j` and `v` has ultrametric norm `1`. -/
theorem norm_det_twistedTranslate_zero_sq_div_two_pow (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1)
    {j : ℕ} {v : ℂ} (hv : (2 : ℂ) ^ j * v ∈ L.lattice) :
    ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (t / 2 ^ j)
        (L.translatedTheta t) 0) ^ 2 *
      ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate v L.reducedSigma 0) ^ 2 -
     ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (t / 2 ^ j) L.reducedSigma 0) ^ 2 *
      ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate v
        (L.translatedTheta t) 0) ^ 2‖ = 1 := by
  have hc : ‖ι a₁‖ ≤ 1 := by
    have h2 : ‖(2 : K)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (1 : K) 1
      simpa [one_add_one_eq_two] using this
    have h64 : ‖(64 : K)‖ ≤ 1 := by
      have : (64 : K) = (2 : K) ^ 6 := by norm_num
      rw [this, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) h2
    have h4 : ‖ι a₁‖ ^ 4 ≤ 1 := by
      rw [← norm_pow, ← sub_add_cancel (ι a₁ ^ 4) 64]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdisc.le h64)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) four_ne_zero).mp h4
  have hnorm_pair {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice) :
      ‖(ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0) ^ 2,
        ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma 0) ^ 2)‖ = 1 := by
    rw [Prod.norm_mk, norm_pow, norm_pow, ← (pow_left_monotoneOn (n := 2)).map_max (norm_nonneg _)
      (norm_nonneg _), max_comm, h.max_norm_twistedTranslate_zero_eq_one ι hdisc hn hnu, one_pow]
  have ht_mem : ((2 ^ (j + 1) : ℕ) : ℂ) * (t / 2 ^ j) ∈ L.lattice := by
    have hmul : ((2 ^ (j + 1) : ℕ) : ℂ) * (t / 2 ^ j) = 2 * t := by
      push_cast; rw [pow_succ]; field_simp
    rw [hmul]
    exact h.two_mul_mem
  have hiter (u : ℂ) : (WeierstrassCurve.orderTwoFormDoubling (ι a₁))^[j]
      (ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0) ^ 2,
       ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma 0) ^ 2) =
      (ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (2 ^ j * u)
        (L.translatedTheta t) 0) ^ 2,
       ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (2 ^ j * u)
        L.reducedSigma 0) ^ 2) := by
    have := congrArg (Prod.map ι ι) (h.iterate_orderTwoFormDoubling_twistedTranslate_zero_sq j u)
    rw [WeierstrassCurve.map_iterate_orderTwoFormDoubling] at this
    simpa only [Prod.map_apply, map_pow] using this
  refine WeierstrassCurve.norm_det_eq_one_of_iterate_orderTwoFormDoubling hc
    (hnorm_pair (pow_ne_zero _ two_ne_zero) ht_mem).le
    (hnorm_pair (pow_ne_zero _ two_ne_zero) (by simpa using hv))
    (by rw [hiter, mul_div_cancel₀ t (pow_ne_zero j two_ne_zero)]
        exact hnorm_pair two_ne_zero (by simpa using h.two_mul_mem))
    (by rw [hiter, mul_div_cancel₀ t (pow_ne_zero j two_ne_zero)]
        simp [AppellHumbertData.twistedTranslate_apply, L.translatedTheta_eq_zero_iff h.notMem,
          ← two_mul, h.two_mul_mem])
    (by rw [hiter]; simp [AppellHumbertData.twistedTranslate_apply, L.reducedSigma_eq_zero_iff, hv])

/-- At every halving point `t / 2 ^ (i + 1)`, the theta torsion value has ultrametric norm `1`. -/
theorem norm_twistedTranslate_translatedTheta_div_two_pow_succ
    (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) (i : ℕ) :
    ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (t / 2 ^ (i + 1))
      (L.translatedTheta t) 0)‖ = 1 := by
  have hzero : (ZLattice.sigmaSignData L.lattice).twistedTranslate t
      (L.translatedTheta t) 0 = 0 := by
    simp [AppellHumbertData.twistedTranslate_apply, L.translatedTheta_eq_zero_iff h.notMem,
      ← two_mul, h.two_mul_mem]
  have h2t : (2 : ℂ) ^ (i + 1) * t ∈ L.lattice := by
    simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_assoc] using
      nsmul_mem h.two_mul_mem (2 ^ i)
  have hdet := h.norm_det_twistedTranslate_zero_sq_div_two_pow ι hdisc h2t
  simp only [hzero, map_zero, zero_pow two_ne_zero, mul_zero, sub_zero, norm_mul, norm_pow] at hdet
  set a := ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (t / 2 ^ (i + 1))
    (L.translatedTheta t) 0)‖
  set b := ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0)‖
  have hmem : ((2 ^ (i + 2) : ℕ) : ℂ) * (t / 2 ^ (i + 1)) ∈ L.lattice := by
    have hmul : ((2 ^ (i + 2) : ℕ) : ℂ) * (t / 2 ^ (i + 1)) = 2 * t := by
      push_cast; rw [pow_succ]; field_simp
    rw [hmul]
    exact h.two_mul_mem
  have ha : a ≤ 1 :=
    h.norm_twistedTranslate_translatedTheta_zero_le_one ι hdisc (pow_ne_zero _ two_ne_zero) hmem
  have hb : b ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _)
    (h.norm_twistedTranslate_reducedSigma_zero_le_one ι hdisc two_ne_zero
      (by simpa using h.two_mul_mem))
  nlinarith [norm_nonneg (ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (t / 2 ^ (i + 1))
    (L.translatedTheta t) 0)), mul_le_mul_of_nonneg_left hb (sq_nonneg a)]

/-- At every halving point `t / 2 ^ i`, the sigma torsion value has ultrametric norm `1`. -/
theorem norm_twistedTranslate_reducedSigma_div_two_pow
    (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) (i : ℕ) :
    ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (t / 2 ^ i)
      L.reducedSigma 0)‖ = 1 := by
  have hzero : (ZLattice.sigmaSignData L.lattice).twistedTranslate (2 * t)
      L.reducedSigma 0 = 0 := by
    simp [AppellHumbertData.twistedTranslate_apply, L.reducedSigma_eq_zero_iff, h.two_mul_mem]
  have h2t : (2 : ℂ) ^ i * (2 * t) ∈ L.lattice := by
    simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using nsmul_mem h.two_mul_mem (2 ^ i)
  have hdet := h.norm_det_twistedTranslate_zero_sq_div_two_pow ι hdisc h2t
  simp only [hzero, map_zero, zero_pow two_ne_zero, mul_zero, zero_sub, norm_neg, norm_mul,
    norm_pow] at hdet
  set a := ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (t / 2 ^ i) L.reducedSigma 0)‖
  set b := ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (2 * t) (L.translatedTheta t) 0)‖
  have hmem : ((2 ^ (i + 1) : ℕ) : ℂ) * (t / 2 ^ i) ∈ L.lattice := by
    have hmul : ((2 ^ (i + 1) : ℕ) : ℂ) * (t / 2 ^ i) = 2 * t := by
      push_cast; rw [pow_succ]; field_simp
    rw [hmul]
    exact h.two_mul_mem
  have ha : a ≤ 1 :=
    h.norm_twistedTranslate_reducedSigma_zero_le_one ι hdisc (pow_ne_zero _ two_ne_zero) hmem
  have hb : b ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _)
    (h.norm_twistedTranslate_translatedTheta_zero_le_one ι hdisc one_ne_zero
      (by simpa using h.two_mul_mem))
  nlinarith [norm_nonneg (ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (t / 2 ^ i)
    L.reducedSigma 0)), mul_le_mul_of_nonneg_left hb (sq_nonneg a)]

end PeriodPair.IsNormalizedPointed
