/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.PowerSeries.Pade.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Polynomial
import TauCeti.Analysis.Complex.LocallyUniformLimit.Order
import TauCeti.Analysis.Complex.Taylor.GeometricRemainder
import TauCeti.Analysis.Polynomial.Order
import TauCeti.RingTheory.PowerSeries.Pade.Baker
import TauCeti.RingTheory.PowerSeries.Trunc.Polynomial
import TauCeti.Topology.Algebra.Polynomial.CoeffCompactness

/-!
# The theorem of de Montessus de Ballore

Let `f = H / Q` on the closed disk `‖z‖ ≤ R`, where `H` is analytic at every point of the disk and
`Q` is a polynomial with `Q(0) ≠ 0` whose zeros, of any multiplicity, lie in the open disk and are
not zeros of `H`. Let `M = deg Q`. Then the Baker approximants `[L/M]` of the Taylor series of `f`
at `0` exist for all large `L`, their denominators converge to `Q / Q(0)`, and `[L/M]` converges to
`f` uniformly on every compact subset of the closed disk that contains no zero of `Q`. The degree
`M` of the denominators has to be the number of poles, counted with multiplicity.

The proof replaces the asymptotics of Hankel determinants of Baker and Graves-Morris by
compactness. Let `(p, q)` be a Padé pair of type `(L, M)`. Then `Q p` has degree at most `L + M`,
so it is the truncation of the Taylor series of `H q` below degree `L + M + 1`. If the
denominators `q` converge along a subsequence to a polynomial `q'`, these truncations converge to
`H q'` uniformly on the disk. Each is divisible by `Q`, and the order of vanishing at a point passes
to the limit, so `H q'` vanishes at every zero of `Q` to at least the order of `Q`. Since `H` does
not vanish there, `Q` divides `q'`, and `q'` is a constant multiple of `Q` because its degree is at
most `M`. Scaled to have coefficient vectors of norm one, the denominators range over a compact set
and have no subsequential limit `0`. Hence `q / q(0)` converges to `Q / Q(0)`.

The first statements are for a power series `F` with `Q F = H` as formal series, in place of the
function `f`; then `Q(0) ≠ 0` is a consequence, because `H(0)` would vanish otherwise.

## Main results

* `PowerSeries.tendsto_coeff_div_coeff_zero_of_isPadePair`: the coefficients of `q / q(0)`, for the
  denominators `q` of any Padé pairs of type `(L, M)`, converge to those of `Q / Q(0)`.
* `PowerSeries.eventually_exists_isBakerPade`: the Baker approximants `[L/M]` exist for large `L`.
* `PowerSeries.tendsto_coeff_of_isBakerPade`: their denominators converge to `Q / Q(0)`.
* `PowerSeries.tendstoUniformlyOn_of_isBakerPade`: they converge to `H / Q` uniformly on compact
  subsets of the closed disk without zeros of `Q`.
* `TauCeti.exists_pade_row_tendstoUniformlyOn`: the theorem of de Montessus de Ballore.

## References

* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., CUP, 1996, Theorem 6.2.1, p. 282,
  and Theorem 6.2.2, pp. 286–287.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 27.
-/

public section

open Filter Metric Polynomial Set TauCeti
open scoped Topology

namespace PowerSeries

variable {H : ℂ → ℂ} {R : ℝ} {Q : ℂ[X]} {F : PowerSeries ℂ}

/-- If the coefficients of polynomials `q i` of bounded degree converge to those of `q'`, and `N i`
tends to infinity, then the truncations below degree `N i` of the Taylor series of `H (q i)`
converge to `H q'` uniformly on a closed disk on which `H` is analytic. -/
private theorem tendstoUniformlyOn_eval_trunc_mul {ι : Type*} {l : Filter ι}
    (hH : AnalyticOnNhd ℂ H (closedBall 0 R)) {M : ℕ} {N : ι → ℕ} (hN : Tendsto N l atTop)
    {q : ι → ℂ[X]} {q' : ℂ[X]} (hq : ∀ᶠ i in l, (q i).natDegree ≤ M)
    (hc : ∀ j, Tendsto (fun i ↦ (q i).coeff j) l (𝓝 (q'.coeff j))) :
    TendstoUniformlyOn (fun i z ↦ (trunc (N i) (taylorSeries H 0 * (q i : PowerSeries ℂ))).eval z)
      (fun z ↦ H z * q'.eval z) l (closedBall 0 R) := by
  rcases l.eq_or_neBot with rfl | _
  · exact fun _ _ ↦ eventually_bot
  have hq' : q'.natDegree ≤ M := natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦
    tendsto_nhds_unique (hc j) <| tendsto_const_nhds.congr' <| hq.mono fun i hi ↦
      (coeff_eq_zero_of_natDegree_lt (hi.trans_lt hj)).symm
  set K : Set ℂ := closedBall 0 R
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  -- Compute in the topological algebra `C(K, ℂ)`.
  let H' : C(K, ℂ) := ⟨K.domRestrict H, hH.continuousOn.domRestrict⟩
  let S (n : ℕ) : C(K, ℂ) := (trunc n (taylorSeries H 0)).toContinuousMapOn K
  let P (j : ℕ) : C(K, ℂ) := (Polynomial.X ^ j : ℂ[X]).toContinuousMapOn K
  have hS : Tendsto S atTop (𝓝 H') := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1
      (by simpa using hH.tendstoUniformlyOn_eval_trunc_taylorSeries)
  have hsum : Tendsto (fun i ↦ ∑ j ∈ Finset.range (M + 1), (q i).coeff j • (S (N i - j) * P j)) l
      (𝓝 (∑ j ∈ Finset.range (M + 1), q'.coeff j • (H' * P j))) :=
    tendsto_finsetSum _ fun j _ ↦ (hc j).smul
      ((hS.comp ((tendsto_sub_atTop_nat j).comp hN)).mul_const _)
  rw [ContinuousMap.tendsto_iff_tendstoUniformly] at hsum
  have h : TendstoUniformlyOn (fun i z ↦ ∑ j ∈ Finset.range (M + 1),
      (q i).coeff j * ((trunc (N i - j) (taylorSeries H 0)).eval z * z ^ j))
      (fun z ↦ ∑ j ∈ Finset.range (M + 1), q'.coeff j * (H z * z ^ j)) l K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    convert hsum using 1
    · funext i z
      simp [S, P]
    · funext z
      simp [H', P]
  refine (h.congr (hq.mono fun i hi z _ ↦ ?_)).congr_right fun z _ ↦ ?_
  · simp [trunc_mul_coe_eq_sum _ (Nat.lt_succ_of_le hi), eval_finsetSum]
  · simp [eval_eq_sum_range' (Nat.lt_succ_of_le hq'), Finset.mul_sum, mul_left_comm]

/-- In the situation of `tendstoUniformlyOn_eval_trunc_mul`, let `Q` be a polynomial whose zeros lie
in the open disk and are not zeros of `H`. If `Q` divides the truncations, then it divides `q'`. -/
private theorem dvd_of_tendsto_coeff {ι : Type*} {l : Filter ι} [l.NeBot]
    (hH : AnalyticOnNhd ℂ H (closedBall 0 R))
    (hroot : ∀ z, Q.eval z = 0 → ‖z‖ < R ∧ H z ≠ 0) {M : ℕ} {N : ι → ℕ} (hN : Tendsto N l atTop)
    {q : ι → ℂ[X]} {q' : ℂ[X]} (hq : ∀ᶠ i in l, (q i).natDegree ≤ M)
    (hc : ∀ j, Tendsto (fun i ↦ (q i).coeff j) l (𝓝 (q'.coeff j)))
    (hdvd : ∀ᶠ i in l, Q ∣ trunc (N i) (taylorSeries H 0 * (q i : PowerSeries ℂ))) :
    Q ∣ q' := by
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact ((hroot R (by simp)).1.trans_le (le_abs_self R)).ne (by simp)
  rcases eq_or_ne q' 0 with rfl | hq0
  · exact dvd_zero _
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots hQ hq0, Multiset.le_iff_count]
  intro z
  rw [count_roots, count_roots]
  rcases eq_or_ne (Q.eval z) 0 with hz | hz
  swap
  · simp [rootMultiplicity_eq_zero hz]
  obtain ⟨hzR, hHz⟩ := hroot z hz
  have hzb : z ∈ ball (0 : ℂ) R := by simpa using hzR
  have hHa := hH z (ball_subset_closedBall hzb)
  -- The order of vanishing at `z` passes to the limit `H q'`, and `H` does not vanish at `z`.
  have hord := ((tendstoUniformlyOn_eval_trunc_mul hH hN hq hc).mono
    ball_subset_closedBall).tendstoLocallyUniformlyOn.natCast_le_analyticOrderAt
      (.of_forall fun i ↦ (Polynomial.differentiable _).differentiableOn) isOpen_ball hzb
      (n := Q.rootMultiplicity z) (hdvd.mono fun i hi ↦ ?_).frequently
  · have hmul := analyticOrderAt_mul hHa (AnalyticOnNhd.eval_polynomial q' z (mem_univ z))
    rw [hHa.analyticOrderAt_eq_zero.2 hHz, zero_add, Polynomial.analyticOrderAt_eval hq0] at hmul
    exact_mod_cast hord.trans_eq hmul
  · rcases eq_or_ne (trunc (N i) (taylorSeries H 0 * (q i : PowerSeries ℂ))) 0 with h0 | h0
    · simp [h0, analyticOrderAt_eq_top.2]
    · rw [Polynomial.analyticOrderAt_eval h0]
      exact_mod_cast rootMultiplicity_le_rootMultiplicity_of_dvd h0 hi z

/-- If `Q F = H` as power series and the zeros of `Q` are not zeros of `H`, then `Q(0) ≠ 0`. -/
private theorem eval_zero_ne_zero (hroot : ∀ z, Q.eval z = 0 → ‖z‖ < R ∧ H z ≠ 0)
    (hF : (Q : PowerSeries ℂ) * F = taylorSeries H 0) : Q.eval 0 ≠ 0 := by
  intro h
  refine (hroot 0 h).2 ?_
  rw [← constantCoeff_taylorSeries (f := H) (a := (0 : ℂ)), ← hF, map_mul,
    Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, h, zero_mul]

/-- **The denominators of a row of the Padé table converge.** Let `H` be analytic at every point of
the closed disk of radius `R`, let `Q` be a polynomial whose zeros lie in the open disk and are not
zeros of `H`, and let `F` be the power series with `Q F = H`. If `(p L, q L)` is a Padé pair of
type `(L, deg Q)` for `F` for all large `L`, then the coefficients of `q L / q L (0)` converge to
those of `Q / Q(0)`. In particular `q L (0) ≠ 0` for large `L`. -/
theorem tendsto_coeff_div_coeff_zero_of_isPadePair
    (hH : AnalyticOnNhd ℂ H (closedBall 0 R))
    (hroot : ∀ z, Q.eval z = 0 → ‖z‖ < R ∧ H z ≠ 0)
    (hF : (Q : PowerSeries ℂ) * F = taylorSeries H 0) {p q : ℕ → ℂ[X]}
    (hpq : ∀ᶠ L in atTop, IsPadePair F L Q.natDegree (p L) (q L)) (j : ℕ) :
    Tendsto (fun L ↦ (q L).coeff j / (q L).coeff 0) atTop (𝓝 (Q.coeff j / Q.eval 0)) := by
  have hQ0 := eval_zero_ne_zero hroot hF
  have hQ : Q ≠ 0 := fun h ↦ hQ0 (by simp [h])
  rw [← coeff_zero_eq_eval_zero] at hQ0 ⊢
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hns.eventually hpq)
  have hk (k : ℕ) := hk₀ (k + k₀) (Nat.le_add_left _ _)
  -- Up to scaling, a subsequence of the denominators converges to a polynomial `q' ≠ 0`.
  obtain ⟨q', hq'0, hq'd, c, hc0, φ, hφ, hlim⟩ :=
    Polynomial.exists_pos_smul_subseq_tendsto_coeff (fun k ↦ (hk k).den_ne_zero)
      fun k ↦ (hk k).natDegree_den_le
  have hL : Tendsto (fun k ↦ ns (φ k + k₀)) atTop atTop :=
    hns.comp ((tendsto_add_atTop_nat k₀).comp hφ.tendsto_atTop)
  -- The limit is a multiple of `Q`, and it has at most the degree of `Q`.
  obtain ⟨a, rfl⟩ : Q ∣ q' := by
    refine dvd_of_tendsto_coeff hH hroot (N := fun k ↦ ns (φ k + k₀) + Q.natDegree + 1)
      (q := fun k ↦ Polynomial.C (c (φ k) : ℂ) * q (ns (φ k + k₀)))
      ((tendsto_add_atTop_nat (Q.natDegree + 1)).comp hL)
      (.of_forall fun k ↦ (natDegree_C_mul_le _ _).trans (hk _).natDegree_den_le)
      (by simpa using hlim) (.of_forall fun k ↦ ?_)
    rw [Polynomial.coe_mul, Polynomial.coe_C, mul_left_comm, trunc_C_mul, ← hF,
      ← (hk _).mul_num_eq_trunc le_rfl]
    exact (dvd_mul_right _ _).mul_left _
  have ha0 : a ≠ 0 := right_ne_zero_of_mul hq'0
  obtain ⟨b, rfl⟩ : ∃ b, Polynomial.C b = a := natDegree_eq_zero.1 (by
    rw [natDegree_mul hQ ha0] at hq'd
    omega)
  have hb : b ≠ 0 := by simpa using ha0
  refine ⟨fun k ↦ φ k + k₀, ?_⟩
  have h := (hlim j).div (hlim 0) (by simp [hQ0, hb])
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, mul_div_mul_right _ _ hb] at h
  refine h.congr fun k ↦ ?_
  simp only [Complex.real_smul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (hc0 _).ne')

/-- **The Baker approximants of a row exist from some point on.** Let `H` be analytic at every point
of the closed disk of radius `R`, let `Q` be a polynomial whose zeros lie in the open disk and are
not zeros of `H`, and let `F` be the power series with `Q F = H`. Then the Baker approximant
`[L/deg Q]` of `F` exists for all large `L`. -/
theorem eventually_exists_isBakerPade (hH : AnalyticOnNhd ℂ H (closedBall 0 R))
    (hroot : ∀ z, Q.eval z = 0 → ‖z‖ < R ∧ H z ≠ 0)
    (hF : (Q : PowerSeries ℂ) * F = taylorSeries H 0) :
    ∀ᶠ L in atTop, ∃ A B : ℂ[X], IsBakerPade F L Q.natDegree A B := by
  choose p q hpq using fun L ↦ exists_isPadePair F L Q.natDegree
  have h := tendsto_coeff_div_coeff_zero_of_isPadePair hH hroot hF (.of_forall hpq) 0
  rw [coeff_zero_eq_eval_zero, div_self (eval_zero_ne_zero hroot hF)] at h
  filter_upwards [h.eventually_ne one_ne_zero] with L hL
  refine ⟨_, _, (hpq L).isBakerPade_C_mul ?_⟩
  rw [← coeff_zero_eq_eval_zero]
  exact (div_ne_zero_iff.1 hL).2

/-- **The denominators of the Baker approximants converge.** Let `H` be analytic at every point of
the closed disk of radius `R`, let `Q` be a polynomial whose zeros lie in the open disk and are not
zeros of `H`, and let `F` be the power series with `Q F = H`. If `A L / B L` is the Baker
approximant `[L/deg Q]` of `F` for all large `L`, then the coefficients of `B L` converge to those
of `Q / Q(0)`. -/
theorem tendsto_coeff_of_isBakerPade (hH : AnalyticOnNhd ℂ H (closedBall 0 R))
    (hroot : ∀ z, Q.eval z = 0 → ‖z‖ < R ∧ H z ≠ 0)
    (hF : (Q : PowerSeries ℂ) * F = taylorSeries H 0) {A B : ℕ → ℂ[X]}
    (hAB : ∀ᶠ L in atTop, IsBakerPade F L Q.natDegree (A L) (B L)) (j : ℕ) :
    Tendsto (fun L ↦ (B L).coeff j) atTop (𝓝 (Q.coeff j / Q.eval 0)) := by
  refine (tendsto_coeff_div_coeff_zero_of_isPadePair hH hroot hF
    (hAB.mono fun L hL ↦ hL.isPadePair) j).congr' (hAB.mono fun L hL ↦ ?_)
  rw [coeff_zero_eq_eval_zero (B L), hL.eval_zero, div_one]

/-- **Uniform convergence of the Baker approximants of a row.** Let `H` be analytic at every point
of the closed disk of radius `R`, let `Q` be a polynomial whose zeros lie in the open disk and are
not zeros of `H`, and let `F` be the power series with `Q F = H`. If `A L / B L` is the Baker
approximant `[L/deg Q]` of `F` for all large `L`, then `A L / B L` converges to `H / Q` uniformly on
every compact subset of the closed disk that contains no zero of `Q`. -/
theorem tendstoUniformlyOn_of_isBakerPade (hH : AnalyticOnNhd ℂ H (closedBall 0 R))
    (hroot : ∀ z, Q.eval z = 0 → ‖z‖ < R ∧ H z ≠ 0)
    (hF : (Q : PowerSeries ℂ) * F = taylorSeries H 0) {A B : ℕ → ℂ[X]}
    (hAB : ∀ᶠ L in atTop, IsBakerPade F L Q.natDegree (A L) (B L)) {S : Set ℂ} (hS : IsCompact S)
    (hSR : S ⊆ closedBall 0 R) (hSQ : ∀ z ∈ S, Q.eval z ≠ 0) :
    TendstoUniformlyOn (fun L z ↦ (A L).eval z / (B L).eval z) (fun z ↦ H z / Q.eval z) atTop
      S := by
  have hQ0 := eval_zero_ne_zero hroot hF
  set Q' : ℂ[X] := Polynomial.C (Q.eval 0)⁻¹ * Q
  have hd : ∀ᶠ L in atTop, (B L).natDegree ≤ Q.natDegree := hAB.mono fun L hL ↦ hL.natDegree_den_le
  have hc (j : ℕ) : Tendsto (fun L ↦ (B L).coeff j) atTop (𝓝 (Q'.coeff j)) := by
    simpa [Q', div_eq_inv_mul] using tendsto_coeff_of_isBakerPade hH hroot hF hAB j
  have hN : Tendsto (fun L ↦ L + Q.natDegree + 1) atTop atTop :=
    tendsto_add_atTop_nat (Q.natDegree + 1)
  -- The numerators `Q A` converge to `H Q'`, and the denominators `B` to `Q'`.
  have hnum : TendstoUniformlyOn (fun L z ↦ Q.eval z * (A L).eval z) (fun z ↦ H z * Q'.eval z)
      atTop (closedBall 0 R) := by
    refine (tendstoUniformlyOn_eval_trunc_mul hH hN hd hc).congr (hAB.mono fun L hL z _ ↦ ?_)
    simp only [← hF, ← hL.isPadePair.mul_num_eq_trunc le_rfl, eval_mul]
  have hden : TendstoUniformlyOn (fun L z ↦ (B L).eval z) (fun z ↦ Q'.eval z)
      atTop (closedBall 0 R) := by
    have h := tendstoUniformlyOn_eval_trunc_mul (H := fun _ ↦ 1) (R := R) analyticOnNhd_const
      hN hd hc
    simp only [taylorSeries_const, map_one, one_mul] at h
    refine h.congr (hd.mono fun L hL z _ ↦ ?_)
    simp only [trunc_coe_eq_self (show (B L).natDegree < L + Q.natDegree + 1 by omega)]
  have hQQ (z : ℂ) (hz : z ∈ S) : Q'.eval z ≠ 0 := by
    simpa [Q'] using ⟨hQ0, hSQ z hz⟩
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS]
  have hQc : TendstoLocallyUniformlyOn (fun (_ : ℕ) z ↦ Q.eval z) (fun z ↦ Q.eval z) atTop S :=
    TendstoUniformlyOn.tendstoLocallyUniformlyOn fun _ hu ↦
      .of_forall fun _ _ _ ↦ refl_mem_uniformity hu
  have h := (hnum.mono hSR).tendstoLocallyUniformlyOn.fun_div₀
    (hQc.fun_mul₀ (hden.mono hSR).tendstoLocallyUniformlyOn Q.continuousOn Q'.continuousOn)
    ((hH.continuousOn.mono hSR).mul Q'.continuousOn) (Q.continuousOn.mul Q'.continuousOn)
    fun z hz ↦ mul_ne_zero (hSQ z hz) (hQQ z hz)
  refine (h.congr fun L z hz ↦ ?_).congr_right fun z hz ↦ ?_
  · exact mul_div_mul_left _ _ (hSQ z hz)
  · exact mul_div_mul_right _ _ (hQQ z hz)

end PowerSeries

namespace TauCeti

open PowerSeries

variable {f H : ℂ → ℂ} {Q : ℂ[X]} {R : ℝ}

/-- If `f = H / Q` near `0`, with `H` and `f` as in the theorem of de Montessus de Ballore, then
`Q f = H` for the Taylor series at `0`. -/
private theorem coe_mul_taylorSeries_eq (hH : AnalyticAt ℂ H 0) (hQ0 : Q.eval 0 ≠ 0)
    (hf : f =ᶠ[𝓝 0] fun z ↦ H z / Q.eval z) :
    (Q : PowerSeries ℂ) * taylorSeries f 0 = taylorSeries H 0 := by
  have hQa : AnalyticAt ℂ (fun z ↦ Q.eval z) 0 := AnalyticOnNhd.eval_polynomial Q 0 (mem_univ _)
  have hQs : taylorSeries (fun z ↦ Q.eval z) 0 = (Q : PowerSeries ℂ) := by
    simpa using taylorSeries_aeval_zero (𝕜 := ℂ) Q
  rw [← hQs, ← taylorSeries_mul hQa ((hH.div hQa hQ0).congr hf.symm)]
  refine taylorSeries_congr ?_
  filter_upwards [hf, hQa.continuousAt.eventually_ne hQ0] with z hz hQz
  rw [Pi.mul_apply, hz, mul_div_cancel₀ _ hQz]

/-- **The theorem of de Montessus de Ballore.** Let `f = H / Q` on the closed disk of radius `R` off
the zeros of `Q`, where `H` is analytic at every point of the disk and `Q` is a polynomial with
`Q(0) ≠ 0` whose zeros, of any multiplicity, lie in the open disk and are not zeros of `H`. Then the
Baker approximants `[L/deg Q]` of the Taylor series of `f` at `0` exist for all large `L`, and they
converge to `f` uniformly on every compact subset of the closed disk that contains no zero of
`Q`. -/
theorem exists_pade_row_tendstoUniformlyOn (hQ0 : Q.eval 0 ≠ 0)
    (hroot : ∀ z, Q.eval z = 0 → ‖z‖ < R ∧ H z ≠ 0) (hH : AnalyticOnNhd ℂ H (closedBall 0 R))
    (hf : ∀ z ∈ closedBall (0 : ℂ) R, Q.eval z ≠ 0 → f z = H z / Q.eval z) :
    (∀ᶠ L in atTop, ∃ A B : ℂ[X], IsBakerPade (taylorSeries f 0) L Q.natDegree A B) ∧
    ∀ A B : ℕ → ℂ[X],
      (∀ᶠ L in atTop, IsBakerPade (taylorSeries f 0) L Q.natDegree (A L) (B L)) →
      ∀ S : Set ℂ, IsCompact S → S ⊆ closedBall 0 R → (∀ z ∈ S, Q.eval z ≠ 0) →
        TendstoUniformlyOn (fun L z ↦ (A L).eval z / (B L).eval z) f atTop S := by
  rcases lt_or_ge 0 R with hR | hR
  · have hF := coe_mul_taylorSeries_eq (hH 0 (mem_closedBall_self hR.le)) hQ0 <| by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) hR, Q.continuous.continuousAt.eventually_ne hQ0]
        with z hz hQz using hf z hz hQz
    exact ⟨eventually_exists_isBakerPade hH hroot hF, fun A B hAB S hS hSR hSQ ↦
      (tendstoUniformlyOn_of_isBakerPade hH hroot hF hAB hS hSR hSQ).congr_right fun z hz ↦
        (hf z (hSR hz) (hSQ z hz)).symm⟩
  · -- For `R ≤ 0` the polynomial `Q` is constant, and the closed disk is contained in `{0}`.
    have hQd : Q.natDegree = 0 := by
      by_contra h
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q fun hd ↦ h (natDegree_eq_of_degree_eq_some hd)
      exact ((norm_nonneg z).trans_lt (hroot z hz).1).not_ge hR
    rw [hQd]
    refine ⟨.of_forall fun L ↦ ⟨_, _, (isPadePair_trunc_one _ L).isBakerPade_C_mul (by simp)⟩,
      fun A B hAB S _ hSR _ ↦ ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hAB] with L hL z hz
    obtain rfl : z = 0 := by simpa using (mem_closedBall_zero_iff.1 (hSR hz)).trans hR
    have h := X_pow_dvd_iff.1 hL.X_pow_dvd 0 (by omega)
    simp only [map_sub, map_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries,
      Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, hL.eval_zero, mul_one,
      sub_eq_zero] at h
    simpa [hL.eval_zero, h] using hε

end TauCeti
