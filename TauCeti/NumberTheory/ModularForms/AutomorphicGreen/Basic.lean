/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.PointPair.Basic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.RealAnalytic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Pow
import TauCeti.Analysis.SumIntegralComparisons
import TauCeti.NumberTheory.Modular.Stabilizer

/-!
# The automorphic Green function of level `N`

For `N : ℕ`, a complex `s` with `1 < re s`, and `z, w ∈ ℍ`, the **automorphic Green function of
level `N`** of Gross and Zagier is

`G_{N,s}(z, w) = ∑_{γ ∈ Γ₀(N) / {±1}} g_s(z, γ w)`,

where `g_s(z, w) = -2 Q_{s-1}(cosh d(z, w))` is the point-pair invariant
(`TauCeti.UpperHalfPlane.pointPairInvariant`) and the sum runs over the image
`TauCeti.CongruenceSubgroup.Gamma0Projective N` of `Γ₀(N)` in `PSL(2, ℤ)`, so that each pair
`±γ` is counted once. For `z` off the `Γ₀(N)`-orbit of `w`, Gross and Zagier identify it with
`-4π` times the resolvent kernel of the hyperbolic Laplacian on `Γ₀(N) \ ℍ`; that identification
is not formalized here; the source `-4π δ` of `G_{N,s}` on the orbit is computed in
`TauCeti.NumberTheory.ModularForms.AutomorphicGreen.PointSource`. On the orbit the summand with
`γ w = z` takes the junk value `0` of `Q_{s-1}(1)`, and the sum carries no meaning there.

This file proves that the series converges absolutely for `1 < re s`, that its value is
`Γ₀(N)`-invariant in each variable, that it is symmetric in `z` and `w`, and that off the orbit
diagonal it is an eigenfunction of the hyperbolic Laplacian `Δ = -y² (∂ₓ² + ∂ᵧ²)` in each
variable: `Δ G_{N,s} = s (1 - s) G_{N,s}`, that is `Δ_GZ G_{N,s} = s (s - 1) G_{N,s}` for Gross and
Zagier's Laplacian `Δ_GZ = -Δ`.

The convergence rests on a lattice-point estimate for the orbit `Γ₀(N) w`, a comparison with the
real-analytic Eisenstein series `E_N` (`TauCeti.EisensteinSeries.realAnalyticEisenstein`):
for `1 < σ`,

`∑_{γ ∈ Γ₀(N) / {±1}} (cosh d(z, γ w))^{-σ} ≤ (2 Im w)^σ M(Im w, σ) E_N(z, σ)`,

with `M(b, σ) = ∫ (t² + b²)^{-σ} dt + 2 b^{-2σ}`. Writing `γ = r Tⁿ` with `r` a representative
of the coset `γ ⟨T⟩` and `ζ = r⁻¹ z`, the identity
`cosh d(ζ + n, w) = ((n + Re ζ - Re w)² + (Im ζ)² + (Im w)²) / (2 Im ζ Im w)` bounds the sum
over each coset by `(2 Im ζ Im w)^σ ∑_n ((n + Re ζ - Re w)² + (Im w)²)^{-σ}`. By the comparison
`TauCeti.abs_tsum_int_add_sq_add_sq_rpow_neg_sub_integral_le` of this sum with an integral, the
sum over `n` is at most `M(Im w, σ)` whatever `Re ζ` is. Since `Q_{s-1}(t) = O(t^{-re s})` as
`t → ∞` (`Complex.isBigO_legendreQ_rpow_atTop`), the Green series converges absolutely as soon
as `1 < re s`.

The eigen-equation is proved term by term. Near a point `z` off the orbit `Γ₀(N) w`, on a disc
that keeps a positive distance from the orbit, the first and second derivatives of `g_s(·, γ w)` are
bounded by multiples of `(cosh d(z, γ w))^{-re s}`
(`TauCeti.UpperHalfPlane.exists_norm_fderiv_pointPairInvariant_left_le`,
`TauCeti.UpperHalfPlane.exists_norm_fderiv_fderiv_pointPairInvariant_left_le`), whose sum over
the orbit converges by the lattice-point estimate. The Laplacian of the series is therefore the sum
of the Laplacians of its terms (`TauCeti.laplacian_tsum_of_isPreconnected`), and each term is an
eigenfunction with eigenvalue `s (1 - s)`
(`TauCeti.UpperHalfPlane.hyperbolicLaplacian_pointPairInvariant_left`).

## Main definitions

* `TauCeti.UpperHalfPlane.automorphicGreen`: the automorphic Green function `G_{N,s}(z, w)`.
* `TauCeti.UpperHalfPlane.automorphicGreenQuotient`: `G_{N,s}(z, ·)` as a function on
  `Γ₀(N) \ ℍ`.

## Main results

* `TauCeti.UpperHalfPlane.tsum_cosh_dist_smul_rpow_neg_le`: the lattice-point estimate above,
  with the summability `TauCeti.UpperHalfPlane.summable_cosh_dist_smul_rpow_neg`.
* `TauCeti.UpperHalfPlane.tendsto_cosh_dist_smul_cofinite_atTop`,
  `TauCeti.UpperHalfPlane.finite_setOf_dist_smul_le`: the orbit `Γ₀(N) w` is locally finite, with
  finitely many points in each hyperbolic ball, and
  `TauCeti.UpperHalfPlane.exists_pos_forall_le_dist_smul`: a point off the orbit keeps a positive
  distance from it.
* `TauCeti.UpperHalfPlane.summable_norm_pointPairInvariant_smul` and
  `TauCeti.UpperHalfPlane.hasSum_automorphicGreen`: absolute convergence of the defining series
  for `1 < re s`.
* `TauCeti.UpperHalfPlane.exists_summable_eventually_forall_norm_pointPairInvariant_smul_le`:
  uniform convergence of the Green series for `z` and `w` in bounded sets, up to finitely many
  terms.
* `TauCeti.UpperHalfPlane.automorphicGreen_smul_left`,
  `TauCeti.UpperHalfPlane.automorphicGreen_smul_right`: `Γ₀(N)`-invariance in each variable, with
  `TauCeti.UpperHalfPlane.automorphicGreenQuotient_smul` for the function on the quotient.
* `TauCeti.UpperHalfPlane.automorphicGreen_comm`: `G_{N,s}(z, w) = G_{N,s}(w, z)`.
* `TauCeti.UpperHalfPlane.hyperbolicLaplacian_automorphicGreen_left`,
  `TauCeti.UpperHalfPlane.hyperbolicLaplacian_automorphicGreen_right`: off the orbit diagonal,
  `Δ G_{N,s} = s (1 - s) G_{N,s}` in either variable.

## References

* B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986),
  Chapter II, §2, (2.10)–(2.13).
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Sections 2.6 and 4.1
  (lattice-point estimates by the Eisenstein series, and the automorphic kernel of a point-pair
  invariant).
-/

public section

noncomputable section

open Complex Filter Asymptotics Laplacian MulAction
open UpperHalfPlane hiding I
open scoped MatrixGroups

open TauCeti.CongruenceSubgroup TauCeti.EisensteinSeries ModularGroup

namespace TauCeti.UpperHalfPlane

/-! ### The lattice-point estimate -/

section LatticePoint

/-- The left cosets of `⟨T⟩` in `Γ₀(N) / {±1}`, which index the Eisenstein series `E_N`. -/
private abbrev CosetT (N : ℕ) :=
  Gamma0Projective N ⧸ (Subgroup.zpowers (T : PSL(2, ℤ))).subgroupOf (Gamma0Projective N)

/-- The point `r⁻¹ z` attached to the chosen representative `r` of a coset `q` of `⟨T⟩`. -/
private def cosetPoint {N : ℕ} (z : ℍ) (q : CosetT N) : ℍ :=
  ((q.out : Gamma0Projective N) : PSL(2, ℤ))⁻¹ • z

/-- An element `γ` of `Γ₀(N) / {±1}` is `r Tⁿ` for the representative `r` of its coset. -/
private theorem exists_zpow_T_eq {N : ℕ} (γ : Gamma0Projective N) :
    ∃ n : ℤ, (T : PSL(2, ℤ)) ^ n =
      (γ : PSL(2, ℤ))⁻¹ * (((QuotientGroup.mk γ : CosetT N).out : Gamma0Projective N) :
        PSL(2, ℤ)) := by
  have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk γ : CosetT N)).symm
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_iff] at h
  simpa using h

/-- The position `(γ ⟨T⟩, n)` of `γ = r Tⁿ`. -/
private def cosetIndex {N : ℕ} (γ : Gamma0Projective N) : CosetT N × ℤ :=
  (QuotientGroup.mk γ, (exists_zpow_T_eq γ).choose)

private theorem cosetIndex_injective {N : ℕ} :
    Function.Injective (cosetIndex (N := N)) := by
  intro γ₁ γ₂ h
  obtain ⟨hq, hn⟩ := Prod.mk.inj h
  have h₁ := (exists_zpow_T_eq γ₁).choose_spec
  have h₂ := (exists_zpow_T_eq γ₂).choose_spec
  rw [hn, h₂, hq, mul_left_inj, inv_inj] at h₁
  exact Subtype.ext h₁.symm

/-- `γ⁻¹ z` is the translate `r⁻¹ z + n` for `γ = r Tⁿ`. -/
private theorem inv_smul_eq_vadd_cosetPoint {N : ℕ} (γ : Gamma0Projective N) (z : ℍ) :
    (γ : PSL(2, ℤ))⁻¹ • z = ((cosetIndex γ).2 : ℝ) +ᵥ cosetPoint z (cosetIndex γ).1 := by
  have h := (exists_zpow_T_eq γ).choose_spec
  rw [cosetPoint, ← TauCeti.ModularGroup.coe_T_zpow_smul, ← mul_smul]
  simp only [cosetIndex]
  rw [h, mul_assoc, mul_inv_cancel, mul_one]

/-- The bound `(cosh d(ζ + x, w))^{-σ} ≤ (2 Im ζ Im w)^σ ((x + Re ζ - Re w)² + (Im w)²)^{-σ}`,
which forgets the contribution of `Im ζ` to the numerator of `cosh d`. -/
private theorem cosh_dist_vadd_rpow_neg_le (ζ w : ℍ) (x : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    Real.cosh (dist (x +ᵥ ζ) w) ^ (-σ) ≤
      (2 * ζ.im * w.im) ^ σ * ((x + (ζ.re - w.re)) ^ 2 + w.im ^ 2) ^ (-σ) := by
  have hA : 0 < (x + (ζ.re - w.re)) ^ 2 + w.im ^ 2 := by positivity
  have hB : 0 < 2 * ζ.im * w.im := by positivity
  rw [cosh_dist', vadd_re, vadd_im]
  calc (((x + ζ.re - w.re) ^ 2 + ζ.im ^ 2 + w.im ^ 2) / (2 * ζ.im * w.im)) ^ (-σ)
      ≤ (((x + (ζ.re - w.re)) ^ 2 + w.im ^ 2) / (2 * ζ.im * w.im)) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ζ.im]) hB.le) (by linarith)
    _ = (2 * ζ.im * w.im) ^ σ * ((x + (ζ.re - w.re)) ^ 2 + w.im ^ 2) ^ (-σ) := by
        rw [Real.div_rpow hA.le hB.le, Real.rpow_neg hB.le, div_inv_eq_mul, mul_comm]

/-- The majorant of `(cosh d(z, γ w))^{-σ}` at the position `(q, n)` of `γ`: the Eisenstein
summand of `q` times `(2 Im w)^σ ((n + Re ζ - Re w)² + (Im w)²)^{-σ}`, where `ζ` is the point of
the coset `q`. -/
private def majorant (N : ℕ) (z w : ℍ) (σ : ℝ) (p : CosetT N × ℤ) : ℝ :=
  (2 * w.im) ^ σ * realAnalyticEisensteinSummand N z σ p.1 *
    (((p.2 : ℝ) + ((cosetPoint z p.1).re - w.re)) ^ 2 + w.im ^ 2) ^ (-σ)

private theorem majorant_nonneg (N : ℕ) (z w : ℍ) (σ : ℝ) (p : CosetT N × ℤ) :
    0 ≤ majorant N z w σ p := by
  have := w.im_pos
  have := realAnalyticEisensteinSummand_nonneg N z σ p.1
  unfold majorant
  positivity

private theorem cosh_dist_smul_rpow_neg_le_majorant (N : ℕ) (z w : ℍ) {σ : ℝ} (hσ : 0 ≤ σ)
    (γ : Gamma0Projective N) :
    Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)) ^ (-σ) ≤ majorant N z w σ (cosetIndex γ) := by
  have hdist : dist z ((γ : PSL(2, ℤ)) • w) = dist ((γ : PSL(2, ℤ))⁻¹ • z) w := by
    rw [← dist_smul ((γ : PSL(2, ℤ))⁻¹) z, inv_smul_smul]
  rw [hdist, inv_smul_eq_vadd_cosetPoint]
  refine (cosh_dist_vadd_rpow_neg_le _ w _ hσ).trans_eq ?_
  have hζ := (cosetPoint z (cosetIndex γ).1).im_pos
  rw [majorant, realAnalyticEisensteinSummand_eq_out, ← cosetPoint,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * (cosetPoint z (cosetIndex γ).1).im) w.im_pos.le,
    Real.mul_rpow zero_le_two hζ.le, Real.mul_rpow zero_le_two w.im_pos.le]
  ring

/-- The sum over a coset is at most its Eisenstein summand times
`(2 Im w)^σ (∫ (t² + (Im w)²)^{-σ} dt + 2 (Im w)^{-2σ})`, whatever the coset. -/
private theorem tsum_majorant_le (N : ℕ) (z w : ℍ) {σ : ℝ} (hσ : 1 / 2 < σ) (q : CosetT N) :
    ∑' n : ℤ, majorant N z w σ (q, n) ≤
      (2 * w.im) ^ σ * realAnalyticEisensteinSummand N z σ q *
        ((∫ t : ℝ, (t ^ 2 + w.im ^ 2) ^ (-σ)) + 2 * w.im ^ (-2 * σ)) := by
  have := realAnalyticEisensteinSummand_nonneg N z σ q
  -- the integer sum is within `2 (Im w)^{-2σ}` of the translation-invariant integral
  have h := (abs_le.1 (abs_tsum_int_add_sq_add_sq_rpow_neg_sub_integral_le
    ((cosetPoint z q).re - w.re) w.im_pos hσ)).2
  rw [MeasureTheory.integral_add_right_eq_self (fun t : ℝ ↦ (t ^ 2 + w.im ^ 2) ^ (-σ))] at h
  simp only [majorant]
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem summable_majorant (N : ℕ) (z w : ℍ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (majorant N z w σ) := by
  refine (summable_prod_of_nonneg (majorant_nonneg N z w σ)).2 ⟨fun q ↦ ?_, ?_⟩
  · simp only [majorant]
    exact (summable_int_add_sq_add_sq_rpow_neg _ w.im (by linarith)).mul_left _
  · refine ((summable_realAnalyticEisensteinSummand N z hσ).mul_left ((2 * w.im) ^ σ)
      |>.mul_right ((∫ t : ℝ, (t ^ 2 + w.im ^ 2) ^ (-σ)) + 2 * w.im ^ (-2 * σ))).of_nonneg_of_le
      (fun q ↦ tsum_nonneg fun n ↦ majorant_nonneg N z w σ (q, n))
      fun q ↦ tsum_majorant_le N z w (by linarith) q

/-- For `1 < σ`, the series `∑_{γ ∈ Γ₀(N) / {±1}} (cosh d(z, γ w))^{-σ}` converges. -/
theorem summable_cosh_dist_smul_rpow_neg (N : ℕ) (z w : ℍ) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun γ : Gamma0Projective N ↦ Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)) ^ (-σ) :=
  ((summable_majorant N z w hσ).comp_injective cosetIndex_injective).of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg (Real.cosh_pos _).le _)
    (cosh_dist_smul_rpow_neg_le_majorant N z w (by linarith))

/-- **Lattice-point estimate for `Γ₀(N)`.** For `1 < σ`, the orbit sum
`∑_{γ ∈ Γ₀(N) / {±1}} (cosh d(z, γ w))^{-σ}` is at most `(2 Im w)^σ M(Im w, σ) E_N(z, σ)`, where
`M(b, σ) = ∫ (t² + b²)^{-σ} dt + 2 b^{-2σ}` and `E_N` is the real-analytic Eisenstein series at
`∞`. -/
theorem tsum_cosh_dist_smul_rpow_neg_le (N : ℕ) (z w : ℍ) {σ : ℝ} (hσ : 1 < σ) :
    ∑' γ : Gamma0Projective N, Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)) ^ (-σ) ≤
      (2 * w.im) ^ σ * ((∫ t : ℝ, (t ^ 2 + w.im ^ 2) ^ (-σ)) + 2 * w.im ^ (-2 * σ)) *
        realAnalyticEisenstein N z σ := by
  have hm := summable_majorant N z w hσ
  calc ∑' γ : Gamma0Projective N, Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)) ^ (-σ)
      ≤ ∑' p, majorant N z w σ p :=
        (summable_cosh_dist_smul_rpow_neg N z w hσ).tsum_le_tsum_of_inj cosetIndex
          cosetIndex_injective (fun p _ ↦ majorant_nonneg N z w σ p)
          (cosh_dist_smul_rpow_neg_le_majorant N z w (by linarith)) hm
    _ = ∑' q, ∑' n : ℤ, majorant N z w σ (q, n) := hm.tsum_prod
    _ ≤ ∑' q, (2 * w.im) ^ σ * realAnalyticEisensteinSummand N z σ q *
          ((∫ t : ℝ, (t ^ 2 + w.im ^ 2) ^ (-σ)) + 2 * w.im ^ (-2 * σ)) :=
        hm.prod.tsum_le_tsum (tsum_majorant_le N z w (by linarith))
          (((summable_realAnalyticEisensteinSummand N z hσ).mul_left _).mul_right _)
    _ = (2 * w.im) ^ σ * ((∫ t : ℝ, (t ^ 2 + w.im ^ 2) ^ (-σ)) + 2 * w.im ^ (-2 * σ)) *
          realAnalyticEisenstein N z σ := by
        rw [tsum_mul_right, tsum_mul_left, realAnalyticEisenstein_def]
        ring

/-- The orbit `Γ₀(N) w` is locally finite: `cosh d(z, γ w) → ∞` as `γ` leaves every finite subset of
`Γ₀(N) / {±1}`. -/
theorem tendsto_cosh_dist_smul_cofinite_atTop (N : ℕ) (z w : ℍ) :
    Tendsto (fun γ : Gamma0Projective N ↦ Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)))
      cofinite atTop := by
  have h0 := (summable_cosh_dist_smul_rpow_neg N z w one_lt_two).tendsto_cofinite_zero
  refine tendsto_atTop.2 fun B ↦ ?_
  have hB : 0 < max B 1 := lt_max_of_lt_right one_pos
  filter_upwards [h0.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hB (-2)))] with γ hγ
  refine le_trans (le_max_left B 1) (not_lt.1 fun hlt ↦ hγ.not_ge ?_)
  exact (Real.rpow_lt_rpow_of_neg (Real.cosh_pos _) hlt (by norm_num)).le

/-- Only finitely many `γ ∈ Γ₀(N) / {±1}` move `w` into the closed hyperbolic ball of radius `R`
around `z`. -/
theorem finite_setOf_dist_smul_le (N : ℕ) (z w : ℍ) (R : ℝ) :
    {γ : Gamma0Projective N | dist z ((γ : PSL(2, ℤ)) • w) ≤ R}.Finite := by
  refine (eventually_cofinite.1 ((tendsto_cosh_dist_smul_cofinite_atTop N z w).eventually_gt_atTop
    (Real.cosh R))).subset fun γ hγ ↦ not_lt.2 (Real.cosh_le_cosh.2 ?_)
  exact (abs_of_nonneg dist_nonneg).trans_le (hγ.trans (le_abs_self R))

/-- A point `z` off the orbit `Γ₀(N) w` keeps a positive distance from it. -/
theorem exists_pos_forall_le_dist_smul (N : ℕ) {z w : ℍ}
    (hzw : ∀ γ : Gamma0Projective N, (γ : PSL(2, ℤ)) • w ≠ z) :
    ∃ r > 0, ∀ γ : Gamma0Projective N, r ≤ dist z ((γ : PSL(2, ℤ)) • w) := by
  obtain ⟨γ₀, hγ₀⟩ := (tendsto_cosh_dist_smul_cofinite_atTop N z w).exists_forall_le
  refine ⟨dist z ((γ₀ : PSL(2, ℤ)) • w), dist_pos.2 (hzw γ₀).symm, fun γ ↦ ?_⟩
  have h := Real.cosh_le_cosh.1 (hγ₀ γ)
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h

end LatticePoint

/-! ### The automorphic Green function -/

section Green

variable {s : ℂ}

/-- **The automorphic Green function of level `N`**,
`G_{N,s}(z, w) = ∑_{γ ∈ Γ₀(N) / {±1}} g_s(z, γ w)`, where `g_s` is the point-pair invariant
`TauCeti.UpperHalfPlane.pointPairInvariant` and the sum runs over the image of `Γ₀(N)` in
`PSL(2, ℤ)`. The series converges absolutely for `1 < re s`
(`TauCeti.UpperHalfPlane.hasSum_automorphicGreen`); outside this range the value carries no
meaning. For `z` in the orbit `Γ₀(N) w`, the summand with `γ w = z` is the junk value `0`. -/
def automorphicGreen (N : ℕ) (s : ℂ) (z w : ℍ) : ℂ :=
  ∑' γ : Gamma0Projective N, pointPairInvariant s z ((γ : PSL(2, ℤ)) • w)

/-- Unfolds `TauCeti.UpperHalfPlane.automorphicGreen` as a sum over `Γ₀(N) / {±1}`. -/
theorem automorphicGreen_def (N : ℕ) (s : ℂ) (z w : ℍ) :
    automorphicGreen N s z w =
      ∑' γ : Gamma0Projective N, pointPairInvariant s z ((γ : PSL(2, ℤ)) • w) :=
  (rfl)

/-- **Absolute convergence of the automorphic Green function.** For `1 < re s` the series
`∑_{γ ∈ Γ₀(N) / {±1}} ‖g_s(z, γ w)‖` converges. -/
theorem summable_norm_pointPairInvariant_smul (N : ℕ) (hs : 1 < s.re) (z w : ℍ) :
    Summable fun γ : Gamma0Projective N ↦ ‖pointPairInvariant s z ((γ : PSL(2, ℤ)) • w)‖ := by
  have hν : -1 < (s - 1).re := by simp; linarith
  have hQ := (isBigO_legendreQ_rpow_atTop hν).comp_tendsto
    (tendsto_cosh_dist_smul_cofinite_atTop N z w)
  simp only [sub_re, one_re, sub_add_cancel] at hQ
  refine summable_of_isBigO (summable_cosh_dist_smul_rpow_neg N z w hs) ?_
  simp only [pointPairInvariant_def, norm_mul]
  exact hQ.norm_left.const_mul_left _

/-- The defining series of the automorphic Green function converges to it for `1 < re s`. -/
theorem hasSum_automorphicGreen (N : ℕ) (hs : 1 < s.re) (z w : ℍ) :
    HasSum (fun γ : Gamma0Projective N ↦ pointPairInvariant s z ((γ : PSL(2, ℤ)) • w))
      (automorphicGreen N s z w) :=
  (summable_norm_pointPairInvariant_smul N hs z w).of_norm.hasSum

/-- **Uniform convergence of the Green series on bounded sets.** For `1 < re s` and bounded sets
`K₁, K₂ ⊆ ℍ`, all but finitely many terms `g_s(z, γ w)` of the Green series are bounded, uniformly
in `z ∈ K₁` and `w ∈ K₂`, by the terms of a convergent series. The exceptions are needed because
`g_s(z, γ w)` is unbounded near `γ w = z`. -/
theorem exists_summable_eventually_forall_norm_pointPairInvariant_smul_le (N : ℕ) (hs : 1 < s.re)
    {K₁ K₂ : Set ℍ} (hK₁ : Bornology.IsBounded K₁) (hK₂ : Bornology.IsBounded K₂) :
    ∃ a : Gamma0Projective N → ℝ, Summable a ∧
      ∀ᶠ γ : Gamma0Projective N in cofinite, ∀ z ∈ K₁, ∀ w ∈ K₂,
        ‖pointPairInvariant s z ((γ : PSL(2, ℤ)) • w)‖ ≤ a γ := by
  have hν : -1 < (s - 1).re := by simp; linarith
  obtain ⟨R₁, hR₁⟩ := hK₁.subset_closedBall UpperHalfPlane.I
  obtain ⟨R₂, hR₂⟩ := hK₂.subset_closedBall UpperHalfPlane.I
  obtain ⟨C, hC0, hC⟩ := (isBigO_legendreQ_rpow_Ici hν (Real.one_lt_cosh.2 one_ne_zero)
    ).exists_pos
  rw [isBigOWith_principal] at hC
  -- The majorant is a multiple of the lattice-point series at `z = w = i`.
  set o : ℍ := UpperHalfPlane.I
  refine ⟨fun γ ↦ 2 * (C * (Real.exp (s.re * R₂) * (Real.exp (s.re * R₁) *
    Real.cosh (dist o ((γ : PSL(2, ℤ)) • o)) ^ (-s.re)))),
    ((((summable_cosh_dist_smul_rpow_neg N o o hs).mul_left _).mul_left _).mul_left _).mul_left _,
    ?_⟩
  -- Off the finite set where `d(o, γ o) ≤ R₁ + R₂ + 1`, the points `z` and `γ w` are at distance
  -- at least `1`.
  filter_upwards [(finite_setOf_dist_smul_le N o o (R₁ + R₂ + 1)).compl_mem_cofinite]
    with γ hγ z hz w hw
  have hγ' : R₁ + R₂ + 1 < dist o ((γ : PSL(2, ℤ)) • o) := not_le.1 hγ
  have hz' : dist z o ≤ R₁ := hR₁ hz
  have hw' : dist ((γ : PSL(2, ℤ)) • w) ((γ : PSL(2, ℤ)) • o) ≤ R₂ := by
    rw [dist_smul]
    exact hR₂ hw
  have hone : 1 ≤ dist z ((γ : PSL(2, ℤ)) • w) := by
    linarith [dist_triangle4 o z ((γ : PSL(2, ℤ)) • w) ((γ : PSL(2, ℤ)) • o), dist_comm o z]
  have hQ := hC (Real.cosh (dist z ((γ : PSL(2, ℤ)) • w))) <| Set.mem_Ici.2 <| by
    rwa [Real.cosh_le_cosh, abs_one, abs_of_nonneg dist_nonneg]
  rw [Real.norm_of_nonneg (by positivity), sub_re, one_re, sub_add_cancel] at hQ
  -- Move `γ w` to `γ o`, and then `z` to `o`.
  have hexp₂ := Real.cosh_dist_rpow_le_exp_mul_cosh_dist_rpow ((γ : PSL(2, ℤ)) • w)
    ((γ : PSL(2, ℤ)) • o) z (-s.re)
  have hexp₁ := Real.cosh_dist_rpow_le_exp_mul_cosh_dist_rpow z o ((γ : PSL(2, ℤ)) • o) (-s.re)
  rw [abs_neg, abs_of_pos (by linarith)] at hexp₁ hexp₂
  rw [dist_comm _ z, dist_comm _ z] at hexp₂
  rw [pointPairInvariant_def, norm_mul, norm_neg, Complex.norm_two]
  gcongr
  refine hQ.trans ?_
  gcongr
  refine hexp₂.trans ?_
  gcongr
  refine hexp₁.trans ?_
  gcongr

/-- **`Γ₀(N)`-invariance in the first variable**: `G_{N,s}(γ z, w) = G_{N,s}(z, w)` for
`γ ∈ Γ₀(N)`. -/
theorem automorphicGreen_smul_left {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N)
    (s : ℂ) (z w : ℍ) : automorphicGreen N s (γ • z) w = automorphicGreen N s z w := by
  let g : Gamma0Projective N := ⟨(γ : PSL(2, ℤ)), (mem_Gamma0Projective_mk N γ).mpr hγ⟩
  rw [automorphicGreen_def, automorphicGreen_def, ← (Equiv.mulLeft g).tsum_eq
    (fun δ : Gamma0Projective N ↦ pointPairInvariant s (γ • z) ((δ : PSL(2, ℤ)) • w))]
  refine tsum_congr fun δ ↦ ?_
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, mul_smul, g, UpperHalfPlane.pslMk_smul,
    pointPairInvariant_smul]

/-- **`Γ₀(N)`-invariance in the second variable**: `G_{N,s}(z, γ w) = G_{N,s}(z, w)` for
`γ ∈ Γ₀(N)`. -/
theorem automorphicGreen_smul_right {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N)
    (s : ℂ) (z w : ℍ) : automorphicGreen N s z (γ • w) = automorphicGreen N s z w := by
  let g : Gamma0Projective N := ⟨(γ : PSL(2, ℤ)), (mem_Gamma0Projective_mk N γ).mpr hγ⟩
  rw [automorphicGreen_def, automorphicGreen_def, ← (Equiv.mulRight g).tsum_eq
    (fun δ : Gamma0Projective N ↦ pointPairInvariant s z ((δ : PSL(2, ℤ)) • w))]
  refine tsum_congr fun δ ↦ ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_smul, g, UpperHalfPlane.pslMk_smul]

/-- **The automorphic Green function on the quotient**: for `z : ℍ`, the function
`Γ₀(N) w ↦ G_{N,s}(z, w)` on `Γ₀(N) \ ℍ`, well defined since `G_{N,s}(z, ·)` is invariant under
`Γ₀(N)` (`TauCeti.UpperHalfPlane.automorphicGreen_smul_right`). -/
def automorphicGreenQuotient (N : ℕ) (s : ℂ) (z : ℍ) :
    orbitRel.Quotient (CongruenceSubgroup.Gamma0 N) ℍ → ℂ :=
  MulAction.orbitRelQuotientLift (automorphicGreen N s z) fun γ w ↦
    automorphicGreen_smul_right γ.property s z w

@[simp]
theorem automorphicGreenQuotient_mk (N : ℕ) (s : ℂ) (z w : ℍ) :
    automorphicGreenQuotient N s z (Quotient.mk _ w) = automorphicGreen N s z w :=
  MulAction.orbitRelQuotientLift_mk w

/-- The function `automorphicGreenQuotient N s z` on `Γ₀(N) \ ℍ` depends on `z` only through its
`Γ₀(N)`-orbit. -/
theorem automorphicGreenQuotient_smul {N : ℕ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (s : ℂ) (z : ℍ) :
    automorphicGreenQuotient N s (γ • z) = automorphicGreenQuotient N s z := by
  ext x
  induction x using Quotient.inductionOn with | _ w =>
  simp only [automorphicGreenQuotient_mk, automorphicGreen_smul_left hγ]

/-- **Symmetry of the automorphic Green function**: `G_{N,s}(z, w) = G_{N,s}(w, z)`. -/
theorem automorphicGreen_comm (N : ℕ) (s : ℂ) (z w : ℍ) :
    automorphicGreen N s z w = automorphicGreen N s w z := by
  rw [automorphicGreen_def, automorphicGreen_def, ← (Equiv.inv (Gamma0Projective N)).tsum_eq
    (fun δ : Gamma0Projective N ↦ pointPairInvariant s w ((δ : PSL(2, ℤ)) • z))]
  refine tsum_congr fun δ ↦ ?_
  rw [Equiv.inv_apply, Subgroup.coe_inv, pointPairInvariant_comm s w,
    pointPairInvariant_smul_right]

/-! ### The eigen-equation -/

/-- On the hyperbolic ball of radius `R` about `z`, a bound `C (cosh d(τ, p)) ^ (-σ) / (Im τ) ^ k`
is at most a constant multiple of `(cosh d(z, p)) ^ (-σ)`. -/
private theorem mul_cosh_dist_rpow_neg_div_pow_le {τ z : ℍ} {R : ℝ} (hτ : dist τ z < R) (p : ℍ)
    {σ C : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C) (k : ℕ) :
    C * Real.cosh (dist τ p) ^ (-σ) / τ.im ^ k ≤
      C * Real.exp (σ * R) / (z.im / Real.exp R) ^ k * Real.cosh (dist z p) ^ (-σ) := by
  have him : z.im / Real.exp R ≤ τ.im :=
    (div_le_div_of_nonneg_left z.im_pos.le (Real.exp_pos _)
      (Real.exp_le_exp.2 ((dist_comm z τ).trans_lt hτ).le)).trans (im_div_exp_dist_le z τ)
  have hcosh : Real.cosh (dist τ p) ^ (-σ) ≤
      Real.exp (σ * R) * Real.cosh (dist z p) ^ (-σ) := by
    refine (Real.cosh_dist_rpow_le_exp_mul_cosh_dist_rpow τ z p (-σ)).trans ?_
    rw [abs_neg, abs_of_nonneg hσ]
    gcongr
  calc C * Real.cosh (dist τ p) ^ (-σ) / τ.im ^ k
      ≤ C * (Real.exp (σ * R) * Real.cosh (dist z p) ^ (-σ)) / (z.im / Real.exp R) ^ k := by
        gcongr
    _ = _ := by ring

/-- The hyperbolic ball of some radius `R > 0` about a point `z` off the orbit `Γ₀(N) w` stays at
distance at least `R` from the orbit. -/
private theorem exists_forall_cosh_le_cosh_dist_smul (N : ℕ) {z w : ℍ}
    (hzw : ∀ γ : Gamma0Projective N, (γ : PSL(2, ℤ)) • w ≠ z) :
    ∃ R > 0, ∀ τ : ℍ, dist τ z < R → ∀ γ : Gamma0Projective N,
      Real.cosh R ≤ Real.cosh (dist τ ((γ : PSL(2, ℤ)) • w)) := by
  obtain ⟨r, hr, hrγ⟩ := exists_pos_forall_le_dist_smul N hzw
  refine ⟨r / 2, half_pos hr, fun τ hτ γ ↦ ?_⟩
  rw [Real.cosh_le_cosh, abs_of_pos (half_pos hr), abs_of_nonneg dist_nonneg]
  linarith [dist_triangle z τ ((γ : PSL(2, ℤ)) • w), hrγ γ, dist_comm τ z]

/-- **The Laplacian of the Green series term by term.** For `1 < re s` and `z` off the orbit
`Γ₀(N) w`, the Euclidean Laplacian at `z` of `G_{N,s}(·, w)`, read through `ofComplex`, is the sum
of the Laplacians of the point-pair invariants `g_s(·, γ w)`. On a disc about `z` that keeps a
positive distance from the orbit, the first and second derivatives of `g_s(·, γ w)` are bounded by
multiples of the summable `(cosh d(z, γ w)) ^ (-re s)`. -/
private theorem laplacian_automorphicGreen_eq_tsum {N : ℕ} (hs : 1 < s.re) {z w : ℍ}
    (hzw : ∀ γ : Gamma0Projective N, (γ : PSL(2, ℤ)) • w ≠ z) :
    Δ ((fun τ ↦ automorphicGreen N s τ w) ∘ ofComplex) z =
      ∑' γ : Gamma0Projective N,
        Δ ((fun τ ↦ pointPairInvariant s τ ((γ : PSL(2, ℤ)) • w)) ∘ ofComplex) z := by
  have hs0 : 0 < s.re := by linarith
  -- On the hyperbolic ball of radius `R` about `z`, `cosh d(·, γ w)` stays above `cosh R > 1`.
  obtain ⟨R, hR, hfar⟩ := exists_forall_cosh_le_cosh_dist_smul N hzw
  have ht₀ : 1 < Real.cosh R := Real.one_lt_cosh.2 hR.ne'
  -- The terms of the series, as functions on `ℂ`, and the disc `U` on which they are bounded.
  set f : Gamma0Projective N → ℂ → ℂ :=
    fun γ ↦ (fun τ ↦ pointPairInvariant s τ ((γ : PSL(2, ℤ)) • w)) ∘ ofComplex
  set U := ((↑) : ℍ → ℂ) '' Metric.ball z R
  have hUeq : U = Metric.ball (z.center R : ℂ) (z.im * Real.sinh R) := image_coe_ball z R
  have hzU : (z : ℂ) ∈ U := ⟨z, Metric.mem_ball_self hR, rfl⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_fderiv_pointPairInvariant_left_le hs0 ht₀
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_fderiv_fderiv_pointPairInvariant_left_le hs0 ht₀
  have ha := summable_cosh_dist_smul_rpow_neg N z w hs
  have hf1 (γ : Gamma0Projective N) (ζ : ℂ) (hζ : ζ ∈ U) :
      ‖fderiv ℝ (f γ) ζ‖ ≤ C₁ * Real.exp (s.re * R) / (z.im / Real.exp R) *
        Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)) ^ (-s.re) := by
    obtain ⟨τ, hτ, rfl⟩ := hζ
    have h := mul_cosh_dist_rpow_neg_div_pow_le hτ ((γ : PSL(2, ℤ)) • w) hs0.le hC₁0.le 1
    rw [pow_one, pow_one] at h
    exact (hC₁ τ _ (hfar τ hτ γ)).trans h
  have hf2 (γ : Gamma0Projective N) (ζ : ℂ) (hζ : ζ ∈ U) :
      ‖fderiv ℝ (fderiv ℝ (f γ)) ζ‖ ≤ C₂ * Real.exp (s.re * R) / (z.im / Real.exp R) ^ 2 *
        Real.cosh (dist z ((γ : PSL(2, ℤ)) • w)) ^ (-s.re) := by
    obtain ⟨τ, hτ, rfl⟩ := hζ
    exact (hC₂ τ _ (hfar τ hτ γ)).trans
      (mul_cosh_dist_rpow_neg_div_pow_le hτ ((γ : PSL(2, ℤ)) • w) hs0.le hC₂0.le 2)
  have hcd (γ : Gamma0Projective N) : ContDiffOn ℝ 2 (f γ) U := by
    rintro ζ ⟨τ, hτ, rfl⟩
    refine (contDiffAt_pointPairInvariant_left hs0 fun h ↦ ?_).contDiffWithinAt
    have := hfar τ hτ γ
    rw [← h, dist_self, Real.cosh_zero] at this
    linarith
  have hsum : Summable fun γ ↦ f γ z :=
    (summable_norm_pointPairInvariant_smul N hs z w).of_norm.congr fun γ ↦ by
      simp [f, ofComplex_apply]
  have hG : (fun τ ↦ automorphicGreen N s τ w) ∘ ofComplex = fun ζ ↦ ∑' γ, f γ ζ := by
    ext ζ
    simp only [Function.comp_apply, automorphicGreen_def, f]
  rw [hG]
  exact laplacian_tsum_of_isPreconnected (ha.mul_left _) (ha.mul_left _)
    (hUeq ▸ Metric.isOpen_ball) (hUeq ▸ (convex_ball _ _).isPreconnected) hcd hf1 hf2 hzU hsum hzU

/-- **The automorphic Green function is an eigenfunction of the hyperbolic Laplacian** in its first
variable: for `1 < re s` and `z` off the orbit `Γ₀(N) w`,
`Δ_z G_{N,s}(z, w) = s (1 - s) G_{N,s}(z, w)`, that is `Δ_GZ G_{N,s} = s (s - 1) G_{N,s}` for Gross
and Zagier's Laplacian `Δ_GZ = -Δ`. -/
theorem hyperbolicLaplacian_automorphicGreen_left {N : ℕ} (hs : 1 < s.re) {z w : ℍ}
    (hzw : ∀ γ : Gamma0Projective N, (γ : PSL(2, ℤ)) • w ≠ z) :
    hyperbolicLaplacian (fun τ ↦ automorphicGreen N s τ w) z =
      s * (1 - s) * automorphicGreen N s z w := by
  rw [hyperbolicLaplacian_apply, laplacian_automorphicGreen_eq_tsum hs hzw, automorphicGreen_def,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun γ ↦ ?_
  rw [← hyperbolicLaplacian_pointPairInvariant_left (by linarith) (hzw γ).symm,
    hyperbolicLaplacian_apply]

/-- **The automorphic Green function is an eigenfunction of the hyperbolic Laplacian** in its
second variable: for `1 < re s` and `z` off the orbit `Γ₀(N) w`,
`Δ_w G_{N,s}(z, w) = s (1 - s) G_{N,s}(z, w)`. -/
theorem hyperbolicLaplacian_automorphicGreen_right {N : ℕ} (hs : 1 < s.re) {z w : ℍ}
    (hzw : ∀ γ : Gamma0Projective N, (γ : PSL(2, ℤ)) • w ≠ z) :
    hyperbolicLaplacian (fun τ ↦ automorphicGreen N s z τ) w =
      s * (1 - s) * automorphicGreen N s z w := by
  have hwz (γ : Gamma0Projective N) : (γ : PSL(2, ℤ)) • z ≠ w := fun h ↦
    hzw γ⁻¹ (by rw [← h, Subgroup.coe_inv, inv_smul_smul])
  simp_rw [automorphicGreen_comm N s z]
  exact hyperbolicLaplacian_automorphicGreen_left hs hwz

end Green

end TauCeti.UpperHalfPlane
