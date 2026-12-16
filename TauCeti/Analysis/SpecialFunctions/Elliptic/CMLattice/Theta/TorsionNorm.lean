/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.CubicSection
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.OrderTwoDoubling
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.KleinForm
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ValuationIntegrality
import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm.GoodReduction
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Ultrametric norms of theta and sigma torsion values

For a normalised pointed lattice `(Λ, t, a₁)` (`PeriodPair.IsNormalizedPointed`) and a ring
homomorphism `ι : ℂ →+* K` into an ultrametric normed field `K` with `‖ι a₁ ^ 4 - 64‖ = 1`,
the quartic doubling forms raise the norm of `(ι (T_z θ 0)², ι (T_z σ 0)²)` to the fourth power,
so at every torsion point `u` (`n * u ∈ Λ`, `n ≠ 0`) we have `max ‖ι (T_u σ 0)‖ ‖ι (T_u θ 0)‖ = 1`.
Moreover, projective separation of `(t / 2 ^ j, v)` (`2 ^ j * v ∈ Λ`) implies that
`T_{t / 2 ^ (i + 1)} θ 0` and `T_{t / 2 ^ i} σ 0` have ultrametric norm `1`, whence `x(u)` and
`y(u)` are integral at every torsion point `u` with `‖ι (T_u θ 0)‖ = 1`, the halving-point nodes
`x(t / 2 ^ (i + 1))` are pairwise separated by norm `1`, and `‖ι (x'(t / 2 ^ (i + 1)))‖ = 1`.
The cubic section `G = y θ³`, a root of `G² + a₁ σ² θ G = σ⁶ + σ² θ⁴`, and hence every monomial
`θ^a (σ²)^b G^c`, have integral torsion values in their degrees
(`norm_twistedTranslate_cubicSection_zero_le_one`,
`norm_twistedTranslate_monomialSection_zero_le_one`).
Through the Klein form `𝔨` (`PeriodPair.kleinForm`), the torsion values of `θ` have
`|θ[u]| = |𝔨(u + t; Λ)|` for every `u`, and `‖ι θ[u]‖ = ‖ι 𝔨(u + t; Λ)‖` at every torsion point
`u`, for `ι` into any seminormed ring with multiplicative norm
(`norm_torsionValue_translatedTheta`, `norm_map_torsionValue_translatedTheta`); both use that
`𝔨(t; Λ)` is a fourth root of unity (`kleinForm_pow_four`). Finally, ultrametric integrality of
degree-`k` torsion values is preserved by twisted translation by any torsion point
(`PeriodPair.norm_map_torsionValue_twistedTranslate_le_one`) and by pullback along any degree-`N`
isogeny (`PeriodPair.norm_map_torsionValue_comp_mul_le_one`).

## Provenance

Adapted and generalized from `New.CMLattice.norm_squarePair_two_pow_mul`,
`New.CMLattice.max_norm_torsionValue`, `New.CMLattice.hasIntegralValues_sigma`,
`New.CMLattice.hasIntegralValues_theta`, `New.CMLattice.hasIntegralValues_translatedYThetaCube`,
and `New.CMLattice.hasIntegralValues_monomialSection` in
`grh/src/Lib/CM/Integrality/TorsionValues.lean`, and
`New.CMLattice.norm_det_squarePair_halvingPoint`,
`New.CMLattice.norm_torsionValue_theta_halvingPoint`,
`New.CMLattice.norm_torsionValue_sigma_halvingPoint`,
`New.CMLattice.norm_translatedX_le_one`, `New.CMLattice.norm_translatedY_le_one`,
`New.CMLattice.norm_translatedX_halvingPoint_sub`, and
`New.CMLattice.norm_deriv_translatedX_halvingPoint` in
`grh/src/Lib/CM/Integrality/IntegralSections.lean` in `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `CMLattice d` and `ℂ_[p]` to any `PeriodPair.IsNormalizedPointed` with
`‖ι a₁ ^ 4 - 64‖ = 1` and any ultrametric normed field `K`.
-/

public section

open Complex TauCeti
open scoped NNReal Real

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

/-! ### Torsion values of `θ` through Klein forms -/

/-- For a normalised pointed lattice `(Λ, t, a₁)`, the Klein form at `t` is a fourth root of
unity: `𝔨(t; Λ)⁴ = 1`. -/
theorem kleinForm_pow_four (h : L.IsNormalizedPointed t a₁) : L.kleinForm t ^ 4 = 1 := by
  rw [kleinForm_eq_torsionValue_reducedSigma, AppellHumbertData.torsionValue_def,
    h.twistedTranslate_reducedSigma_zero_pow_four]

/-- **The absolute value of a torsion value of `θ`.** For a normalised pointed lattice
`(Λ, t, a₁)` and every `u ∈ ℂ`, the torsion value `θ[u]` of `θ = L.translatedTheta t` has
`|θ[u]| = |𝔨(u + t; Λ)|`, where `𝔨` is the Klein form. -/
theorem norm_torsionValue_translatedTheta (h : L.IsNormalizedPointed t a₁) (u : ℂ) :
    ‖(ZLattice.sigmaSignData L.lattice).torsionValue (L.translatedTheta t) u‖ =
      ‖L.kleinForm (u + t)‖ := by
  rw [L.torsionValue_translatedTheta, norm_mul, norm_mul, norm_inv,
    Complex.norm_eq_one_of_pow_eq_one h.kleinForm_pow_four four_ne_zero, inv_one, one_mul,
    norm_exp]
  simp

/-- **The absolute value of a torsion value of `θ` at a prime.** For a normalised pointed lattice
`(Λ, t, a₁)`, a torsion point `u` (`n u ∈ Λ` with `n ≠ 0`) and a ring homomorphism `ι` from `ℂ`
into a seminormed ring with multiplicative norm, the torsion value `θ[u]` of
`θ = L.translatedTheta t` has `‖ι θ[u]‖ = ‖ι 𝔨(u + t; Λ)‖`, where `𝔨` is the Klein form. -/
theorem norm_map_torsionValue_translatedTheta {R : Type*} [SeminormedRing R] [NormMulClass R]
    (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* R) {u : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hnu : (n : ℂ) * u ∈ L.lattice) :
    ‖ι ((ZLattice.sigmaSignData L.lattice).torsionValue (L.translatedTheta t) u)‖ =
      ‖ι (L.kleinForm (u + t))‖ := by
  -- if `‖1‖ = 0`, every norm vanishes; otherwise `‖1‖ = 1`
  refine norm_eq_norm_of_normOneClass fun _ ↦ ?_
  -- the images of roots of unity have norm one
  have hroot {x : ℂ} {k : ℕ} (hk : k ≠ 0) (hx : x ^ k = 1) : ‖ι x‖ = 1 :=
    TauCeti.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hx, map_one]) hk
  have hκ : ‖ι (L.kleinForm t)⁻¹‖ = 1 :=
    hroot four_ne_zero (by rw [inv_pow, h.kleinForm_pow_four, inv_one])
  -- `2 n E(u, t) = E(n u, 2 t)` is an integer `m`, so the phase is a `4 n`-th root of unity
  obtain ⟨m, hm⟩ := (ZLattice.sigmaSignData L.lattice).exists_riemannForm_eq_intCast
    ⟨_, hnu⟩ ⟨_, h.two_mul_mem⟩
  have hE : (n : ℂ) * u * starRingEnd ℂ (2 * t) = ((2 * n : ℝ) : ℂ) * (u * starRingEnd ℂ t) := by
    simp only [map_mul, map_ofNat]
    push_cast
    ring
  rw [ZLattice.riemannForm_sigmaSignData_apply, hE, im_ofReal_mul, mul_div_assoc] at hm
  have hmC : (2 * n : ℂ) *
      (((u * starRingEnd ℂ t).im / ZLattice.covolume L.lattice : ℝ) : ℂ) = m := by
    exact_mod_cast hm
  have hζ : ‖ι (exp (-(Real.pi * I *
      ((u * starRingEnd ℂ t).im / ZLattice.covolume L.lattice : ℝ))))‖ = 1 := by
    refine hroot (mul_ne_zero four_ne_zero hn) ?_
    rw [← exp_natCast_mul, ← exp_int_mul_two_pi_mul_I (-m)]
    congr 1
    simp only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_neg]
    linear_combination (-2 * Real.pi * I) * hmC
  rw [L.torsionValue_translatedTheta, map_mul, map_mul, norm_mul, norm_mul, hκ, hζ, one_mul,
    one_mul]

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
  have hc : ‖ι a₁‖ ≤ 1 := IsUltrametricDist.norm_le_one_of_norm_pow_sub_le_one four_ne_zero hdisc.le
    (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one K 64)
  have hnorm_pair {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice) :
      ‖(ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0) ^ 2,
        ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u L.reducedSigma 0) ^ 2)‖ = 1 := by
    rw [Prod.norm_mk, norm_pow, norm_pow, ← (pow_left_monotoneOn (n := 2)).map_max (norm_nonneg _)
      (norm_nonneg _), max_comm, h.max_norm_twistedTranslate_zero_eq_one ι hdisc hn hnu, one_pow]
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
    (hnorm_pair (pow_ne_zero _ two_ne_zero) (L.two_pow_succ_mul_div_two_pow_mem h.two_mul_mem j)).le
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
  have ha : a ≤ 1 := h.norm_twistedTranslate_translatedTheta_zero_le_one ι hdisc
    (pow_ne_zero _ two_ne_zero) (L.two_pow_succ_mul_div_two_pow_mem h.two_mul_mem (i + 1))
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
  have ha : a ≤ 1 := h.norm_twistedTranslate_reducedSigma_zero_le_one ι hdisc
    (pow_ne_zero _ two_ne_zero) (L.two_pow_succ_mul_div_two_pow_mem h.two_mul_mem i)
  have hb : b ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _)
    (h.norm_twistedTranslate_translatedTheta_zero_le_one ι hdisc one_ne_zero
      (by simpa using h.two_mul_mem))
  nlinarith [norm_nonneg (ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (t / 2 ^ i)
    L.reducedSigma 0)), mul_le_mul_of_nonneg_left hb (sq_nonneg a)]

/-! ### Translated coordinates at torsion and halving points -/

/-- At any torsion point `u` where `‖ι (T_u θ 0)‖ = 1`, the translated `x`-coordinate
`L.translatedX t u` is ultrametrically integral (`‖ι (x(u))‖ ≤ 1`). -/
theorem norm_translatedX_le_one (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* K)
    (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice)
    (hθ : ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0)‖ = 1) :
    ‖ι (L.translatedX t u)‖ ≤ 1 := by
  have hut : u + t ∉ L.lattice :=
    L.add_notMem_of_twistedTranslate_translatedTheta_ne_zero fun h0 ↦ by simp [h0] at hθ
  have heq := congrArg (fun z ↦ ‖ι z‖)
    (h.twistedTranslate_reducedSigma_zero_sq_eq_mul_translatedX hut)
  simp only [map_mul, map_pow, norm_mul, norm_pow, hθ, one_pow, one_mul] at heq
  rw [← heq]
  exact pow_le_one₀ (norm_nonneg _)
    (h.norm_twistedTranslate_reducedSigma_zero_le_one ι hdisc hn hnu)

/-- At any torsion point `u` where `‖ι (T_u θ 0)‖ = 1`, the translated `y`-coordinate
`L.translatedY t a₁ u` is ultrametrically integral (`‖ι (y(u))‖ ≤ 1`). -/
theorem norm_translatedY_le_one (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* K)
    (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice)
    (hθ : ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0)‖ = 1) :
    ‖ι (L.translatedY t a₁ u)‖ ≤ 1 := by
  let v := NormedField.valuation (K := K)
  have hut : u + t ∉ L.lattice :=
    L.add_notMem_of_twistedTranslate_translatedTheta_ne_zero fun h0 ↦ by simp [h0] at hθ
  have ha₁ : ‖ι a₁‖ ≤ 1 := IsUltrametricDist.norm_le_one_of_norm_pow_sub_le_one four_ne_zero
    hdisc.le (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one K 64)
  let a₁' : v.valuationSubring := ⟨ι a₁, by
    rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
    exact_mod_cast ha₁⟩
  have : (WeierstrassCurve.orderTwoForm (ι a₁)).IsIntegral v.valuationSubring :=
    ⟨⟨WeierstrassCurve.orderTwoForm a₁',
      (WeierstrassCurve.map_orderTwoForm a₁' (algebraMap v.valuationSubring K)).symm⟩⟩
  have hE : (WeierstrassCurve.orderTwoForm (ι a₁)).toAffine.Equation
      (ι (L.translatedX t u)) (ι (L.translatedY t a₁ u)) := by
    rw [WeierstrassCurve.orderTwoForm_equation_iff]
    have heq := congrArg ι ((WeierstrassCurve.orderTwoForm_equation_iff a₁ _ _).mp
      (h.equation_orderTwoForm hut))
    simpa only [map_add, map_mul, map_pow, ← translatedX_apply, ← translatedY_apply] using heq
  have hy := WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hE
    (by rw [NormedField.valuation_apply]
        exact_mod_cast h.norm_translatedX_le_one ι hdisc hn hnu hθ)
  rw [NormedField.valuation_apply] at hy
  exact_mod_cast hy

/-- The halving-point `x`-coordinates `x(t / 2 ^ (i + 1))` are pairwise separated by ultrametric
norm `1` for `i ≠ j`. -/
theorem norm_translatedX_div_two_pow_succ_sub (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* K)
    (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {i j : ℕ} (hij : i ≠ j) :
    ‖ι (L.translatedX t (t / 2 ^ (i + 1))) - ι (L.translatedX t (t / 2 ^ (j + 1)))‖ = 1 := by
  wlog hlt : i < j generalizing i j with hsymm
  · simpa only [norm_sub_rev] using hsymm hij.symm (hij.lt_or_gt.resolve_left hlt)
  let θsq (k : ℕ) : K :=
    ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (t / 2 ^ (k + 1))
      (L.translatedTheta t) 0) ^ 2
  let σsq (k : ℕ) : K :=
    ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate (t / 2 ^ (k + 1)) L.reducedSigma 0) ^ 2
  have hθ (k : ℕ) : ‖θsq k‖ = 1 := by
    simp only [θsq, norm_pow, h.norm_twistedTranslate_translatedTheta_div_two_pow_succ ι hdisc k,
      one_pow]
  have hσ (k : ℕ) : σsq k = θsq k * ι (L.translatedX t (t / 2 ^ (k + 1))) := by
    have hk : t / 2 ^ (k + 1) + t ∉ L.lattice :=
      L.add_notMem_of_twistedTranslate_translatedTheta_ne_zero fun h0 ↦ by
        simpa [h0] using h.norm_twistedTranslate_translatedTheta_div_two_pow_succ ι hdisc k
    simpa only [θsq, σsq, map_mul, map_pow] using
      congrArg ι (h.twistedTranslate_reducedSigma_zero_sq_eq_mul_translatedX hk)
  have hmem : (2 : ℂ) ^ (j + 1) * (t / 2 ^ (i + 1)) ∈ L.lattice := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have heq : (2 : ℂ) ^ (i + m + 1 + 1) * (t / 2 ^ (i + 1)) = ((2 ^ m : ℕ) : ℂ) * (2 * t) := by
      push_cast; rw [show i + m + 1 + 1 = (i + 1) + m + 1 by omega, pow_add, pow_add, pow_one]
      field_simp
    rw [heq]; simpa only [nsmul_eq_mul] using nsmul_mem h.two_mul_mem (2 ^ m)
  calc ‖ι (L.translatedX t (t / 2 ^ (i + 1))) - ι (L.translatedX t (t / 2 ^ (j + 1)))‖
      = ‖θsq j * θsq i *
          (ι (L.translatedX t (t / 2 ^ (i + 1))) - ι (L.translatedX t (t / 2 ^ (j + 1))))‖ := by
        simp only [norm_mul, hθ, one_mul]
    _ = ‖θsq j * σsq i - σsq j * θsq i‖ := by
        rw [hσ, hσ]; congr 1; ring
    _ = 1 := h.norm_det_twistedTranslate_zero_sq_div_two_pow ι hdisc hmem

/-- At every halving point `t / 2 ^ (i + 1)`, the derivative `x'(t / 2 ^ (i + 1))` has ultrametric
norm `1`. -/
theorem norm_deriv_translatedX_div_two_pow_succ (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* K)
    (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) (i : ℕ) :
    ‖ι (deriv (L.translatedX t) (t / 2 ^ (i + 1)))‖ = 1 := by
  have hθ := h.norm_twistedTranslate_translatedTheta_div_two_pow_succ ι hdisc i
  have hut : t / 2 ^ (i + 1) + t ∉ L.lattice :=
    L.add_notMem_of_twistedTranslate_translatedTheta_ne_zero fun h0 ↦ by simp [h0] at hθ
  have h2 : 2 * (t / 2 ^ (i + 1)) = t / 2 ^ i := by rw [pow_succ]; field_simp
  have heq := congrArg (fun z ↦ ‖ι z‖)
    (h.twistedTranslate_reducedSigma_two_mul_zero_sq_eq_mul_deriv_translatedX_sq hut)
  rw [h2] at heq
  simp only [map_mul, map_pow, norm_mul, norm_pow, hθ,
    h.norm_twistedTranslate_reducedSigma_div_two_pow ι hdisc i, one_pow, one_mul] at heq
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp heq.symm

/-! ### Monomial sections -/

/-- If `‖ι a₁ ^ 4 - 64‖ = 1`, then at every torsion point `u` the image under `ι` of the
degree-`3` torsion value of `G = L.cubicSection t a₁` has norm at most `1`. -/
theorem norm_twistedTranslate_cubicSection_zero_le_one (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {u : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hnu : (n : ℂ) * u ∈ L.lattice) :
    ‖ι ((3 • ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.cubicSection t a₁) 0)‖ ≤
      1 := by
  set c := (ZLattice.sigmaSignData L.lattice).torsionValue 1 u
  have hσ : ‖ι (c * L.reducedSigma u)‖ ≤ 1 := by
    rw [← pow_one c, ← AppellHumbertData.torsionValue_nsmul, one_nsmul,
      AppellHumbertData.torsionValue_def]
    exact h.norm_twistedTranslate_reducedSigma_zero_le_one ι hdisc hn hnu
  have hθ : ‖ι (c * L.translatedTheta t u)‖ ≤ 1 := by
    rw [← pow_one c, ← AppellHumbertData.torsionValue_nsmul, one_nsmul,
      AppellHumbertData.torsionValue_def]
    exact h.norm_twistedTranslate_translatedTheta_zero_le_one ι hdisc hn hnu
  have ha₁ : ‖ι a₁‖ ≤ 1 := IsUltrametricDist.norm_le_one_of_norm_pow_sub_le_one four_ne_zero
    hdisc.le (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one K 64)
  -- the curve equation `G² + a₁ σ² θ G = σ⁶ + σ² θ⁴` at `u`, scaled by `c⁶`
  have heq := congrArg (fun z ↦ ι (c ^ 6 * z)) (h.cubicSection_sq_add u)
  simp only [map_mul, map_add, map_pow] at heq
  rw [← AppellHumbertData.torsionValue_def, AppellHumbertData.torsionValue_nsmul]
  refine IsUltrametricDist.norm_le_one_of_sq_add_mul_eq
    (a := ι a₁ * ι (c * L.reducedSigma u) ^ 2 * ι (c * L.translatedTheta t u))
    (b := ι (c * L.reducedSigma u) ^ 6 + ι (c * L.reducedSigma u) ^ 2 *
      ι (c * L.translatedTheta t u) ^ 4) ?_ ?_ ?_
  · simp only [norm_mul, norm_pow]
    bound
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;>
      simp only [norm_mul, norm_pow] <;> bound
  · simp only [map_mul, map_pow]
    linear_combination heq

/-- If `‖ι a₁ ^ 4 - 64‖ = 1`, then at every torsion point `u` the image under `ι` of the torsion
value of the monomial section `θ^a (σ²)^b G^c` in its degree `a + 2b + 3c` has norm at most `1`. -/
theorem norm_twistedTranslate_monomialSection_zero_le_one (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {u : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hnu : (n : ℂ) * u ∈ L.lattice) (a b c : ℕ) :
    ‖ι (((a + 2 * b + 3 * c) • ZLattice.sigmaSignData L.lattice).twistedTranslate u
      (L.monomialSection t a₁ a b c) 0)‖ ≤ 1 := by
  set D := ZLattice.sigmaSignData L.lattice
  have hσ := h.norm_twistedTranslate_reducedSigma_zero_le_one ι hdisc hn hnu
  have hθ := h.norm_twistedTranslate_translatedTheta_zero_le_one ι hdisc hn hnu
  have hG := h.norm_twistedTranslate_cubicSection_zero_le_one ι hdisc hn hnu
  rw [← AppellHumbertData.torsionValue_def] at hσ hθ hG ⊢
  have hD : (a + 2 * b + 3 * c) • D = a • D + b • (2 • D) + c • (3 • D) := by
    rw [add_nsmul, add_nsmul, mul_nsmul, mul_nsmul]
  rw [hD, monomialSection_eq_mul_pow, AppellHumbertData.torsionValue_add_mul,
    AppellHumbertData.torsionValue_add_mul, AppellHumbertData.torsionValue_nsmul_pow,
    AppellHumbertData.torsionValue_nsmul_pow, AppellHumbertData.torsionValue_nsmul_pow,
    AppellHumbertData.torsionValue_nsmul_pow]
  simp only [map_mul, map_pow, norm_mul, norm_pow] at hσ hθ hG ⊢
  bound

end PeriodPair.IsNormalizedPointed

namespace PeriodPair

/-- If `f` has integral degree-`k` torsion values at `ι` for `L`, then so does its twisted
translate `T_v f` by any torsion point `v` (`m * v ∈ Λ`, `m ≠ 0`). -/
theorem norm_map_torsionValue_twistedTranslate_le_one {L : PeriodPair} {k : ℕ}
    {K : Type*} [NormedField K] [IsUltrametricDist K] (ι : ℂ →+* K) {f : ℂ → ℂ}
    (hf_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((k • ZLattice.sigmaSignData L.lattice).torsionValue f u)‖ ≤ 1)
    {v : ℂ} {m : ℕ} (hm : m ≠ 0) (hmv : (m : ℂ) * v ∈ L.lattice)
    {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice) :
    ‖ι ((k • ZLattice.sigmaSignData L.lattice).torsionValue
      ((k • ZLattice.sigmaSignData L.lattice).twistedTranslate v f) u)‖ ≤ 1 := by
  let val : Valuation ℂ ℝ≥0 := (NormedField.valuation (K := K)).comap ι
  let vT : L.lattice.torsionPoints :=
    ⟨v, Submodule.mem_torsionPoints_iff.mpr ⟨m, hm, by simpa [nsmul_eq_mul] using hmv⟩⟩
  let uT : L.lattice.torsionPoints :=
    ⟨u, Submodule.mem_torsionPoints_iff.mpr ⟨n, hn, by simpa [nsmul_eq_mul] using hnu⟩⟩
  have hsz := (k • ZLattice.sigmaSignData L.lattice).thetaSize_twistedTranslate (v := val) f vT uT
  rw [AppellHumbertData.thetaSize_eq_valuation_torsionValue,
    AppellHumbertData.thetaSize_eq_valuation_torsionValue] at hsz
  obtain ⟨r, hr, hruv⟩ := Submodule.mem_torsionPoints_iff.mp (uT + vT).property
  have hle : val ((k • ZLattice.sigmaSignData L.lattice).torsionValue f (uT + vT)) ≤ 1 := by
    simpa only [val, uT, vT, Submodule.coe_add, Valuation.comap_apply,
      NormedField.valuation_apply, ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm] using
      hf_int (u + v) r hr (by simpa [nsmul_eq_mul, mul_add] using hruv)
  simpa only [val, Valuation.comap_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    NNReal.coe_one, coe_nnNorm] using hsz.le.trans hle

/-- Pulling back a function `g` with integral degree-`k` torsion values along a degree-`N`
isogeny `z ↦ a * z` yields a function with integral degree-`(k * N)` torsion values. -/
theorem norm_map_torsionValue_comp_mul_le_one {L L' : PeriodPair} {a : ℂ} {N k : ℕ}
    (hiso : ZLattice.IsIsogeny L.lattice L'.lattice a N)
    {K : Type*} [SeminormedRing K] (ι : ℂ →+* K) {g : ℂ → ℂ}
    (hg_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L'.lattice →
      ‖ι ((k • ZLattice.sigmaSignData L'.lattice).torsionValue g u)‖ ≤ 1)
    {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice) :
    ‖ι (((k * N) • ZLattice.sigmaSignData L.lattice).torsionValue (fun z ↦ g (a * z)) u)‖ ≤ 1 := by
  rw [AppellHumbertData.torsionValue_def, ZLattice.sigmaSignData_def,
    ZLattice.twistedTranslate_nsmul_appellHumbertData_comp_mul_of_covolume_eq
      (ZLattice.isAppellHumbertMultiplier_sigmaSign (Λ := L.lattice))
      (ZLattice.isAppellHumbertMultiplier_sigmaSign (Λ := L'.lattice))
      hiso.norm_sq_mul_covolume]
  dsimp only
  rw [mul_zero, ← ZLattice.sigmaSignData_def, ← AppellHumbertData.torsionValue_def]
  exact hg_int (a * u) n hn (by rw [mul_left_comm]; exact hiso.mul_mem hnu)

end PeriodPair
