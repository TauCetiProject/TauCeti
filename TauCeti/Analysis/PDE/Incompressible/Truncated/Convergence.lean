/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Truncated.Solution
import TauCeti.Analysis.Calculus.Deriv.Norm.Sq
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.PDE.Incompressible.EulerHsSolution

/-!
# Convergence of the Fourier-truncated Euler and Navier–Stokes equations in `L²`

Let `s > d / 2 + 1`, where `d` is the dimension of `E`, and `ν ≥ 0`. The solutions `u_N` of the
Fourier-truncated Navier–Stokes equations
(`TauCeti.IsTruncatedNavierStokesSolution`) with data `S_N u₀`, `S_N = P_N ℙ R` the projection onto
the band-limited real solenoidal fields, are bounded in `Hˢ` uniformly in `N` and `ν`
(`TauCeti.exists_isTruncatedNavierStokesSolution`). This file proves that they converge uniformly
in time in `L²` as `N → ∞`, the first step in passing them to the limit.

For two band-limited real solenoidal fields `u` and `v`, with cutoffs `N ≤ N'`, the difference
`w = v - u` of the truncated fields `F_N` satisfies, in `L²`,

`Re ⟪w, F_{N'}(v) - F_N(u)⟫ =`
`  Re (-⟪w, (v · ∇) v - (u · ∇) u⟫ - ⟪v - P_N v, (u · ∇) u⟫ + ν ⟪w, Δ_{N'} w⟫)`,

because `S_{N'}` fixes `w` and is self-adjoint. As for the Euler equations
(`TauCeti.inner_inclusionLp_sub_eq_neg_integral_inner`) the first term is `-∫ ⟪W, (W · ∇) U⟫`,
bounded by `‖∇U‖_∞ ‖w‖₂² ≤ C ‖u‖_{Hˢ} ‖w‖₂²`; the second is bounded by
`‖v - P_N v‖₂ ‖(u · ∇) u‖₂ ≤ C ⟨N⟩^{1-s} ‖v‖_{Hˢ} ‖u‖²_{Hˢ}`, and the last is nonpositive
(`TauCeti.exists_re_inner_inclusionLp_sub_truncatedNavierStokesField_le`). Grönwall's inequality
then gives, for solutions bounded by `M` in `Hˢ`,

`‖v(t) - u(t)‖₂² ≤ (‖v(0) - u(0)‖₂² + C M³ ⟨N⟩^{1-s} t) e^{C M t}`

(`TauCeti.exists_norm_inclusionLp_sub_sq_le_of_isTruncatedNavierStokesSolution`), with `C`
depending only on `s` and `E`. Since `s > 1` and `‖S_{N'} u₀ - S_N u₀‖₂ ≤ ⟨N⟩^{-s} ‖u₀‖_{Hˢ}`, the
solutions with data `S_N u₀` form a uniform Cauchy sequence in `C([0, T]; L²)`, so they converge
uniformly on `[0, T]` to a continuous path in `L²` starting at `ℙ R u₀`
(`TauCeti.exists_tendstoUniformlyOn_inclusionLp_of_isTruncatedNavierStokesSolution`).

## Main declarations

* `TauCeti.exists_re_inner_inclusionLp_sub_truncatedNavierStokesField_le`: the `L²` energy
  estimate for the difference of two truncated fields with cutoffs `N ≤ N'`.
* `TauCeti.exists_norm_inclusionLp_sub_sq_le_of_isTruncatedNavierStokesSolution`: the `L²`
  distance of two truncated solutions, uniformly in `ν`.
* `TauCeti.exists_tendstoUniformlyOn_inclusionLp_of_isTruncatedNavierStokesSolution`: truncated
  solutions with data `S_n u₀` converge uniformly on `[0, T]` in `L²`.

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in `ℝ³`*, J. Funct. Anal. **9** (1972),
  296–305.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 3.2 (the approximate solutions form a Cauchy sequence in `C([0, T]; L²)`).
* T. Tao, *254A, Notes 3: Local well-posedness for the Euler equations*, 2019 (the
  Fourier-truncated Euler equations and their convergence).
-/

public section

noncomputable section

open MeasureTheory Module Set Filter Topology WithLp
open scoped BesselPotentialSpace Gradient InnerProductSpace

namespace TauCeti

open BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-! ### The `L²` energy estimate for differences -/

/-- The convective term `(u · ∇) P_N u` of a band-limited field `u ∈ Hˢ` with real continuous
representative `U`, negated and included in `H^{s-1}`, has the continuous representative
`-((U · ∇) U + ∇0)`, in the form used by `TauCeti.inner_inclusionLp_sub_eq_neg_integral_inner`. -/
private theorem toZeroAtInfty_inclusion_neg_convectiveCLM (hs : (finrank ℝ E : ℝ) + 2 < 2 * s)
    {N : ℝ} {u : H^{s}(E, E_ℂ)} {U : E → E} (hN : truncationCLM N s s u = u)
    (hU : ∀ x, toZeroAtInfty (by linarith) u x = complexificationOfRealₗᵢ E (U x)) (x : E) :
    toZeroAtInfty (s := s - 1) (by linarith) (inclusion (by linarith)
      (-convectiveCLM (by linarith) u (truncationCLM N (s + 1) s u))) x =
        complexificationOfRealₗᵢ E (-(fderiv ℝ U x (U x) + ∇ (fun _ ↦ (0 : ℝ)) x)) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  have h0 : 0 ≤ s - 1 := nonneg_of_finrank_lt_two_mul hs₁
  have hU1 : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs0 (by push_cast; linarith) hU
  have hw (y : E) : toZeroAtInfty (s := s + 1) (by linarith) (truncationCLM N (s + 1) s u) y =
      complexificationOfRealₗᵢ E (U y) := by
    rw [toZeroAtInfty_truncationCLM_of_eq hN hs0, hU]
  have hcont : Continuous fun y ↦
      complexificationOfRealₗᵢ E (-(fderiv ℝ U y (U y) + ∇ (fun _ ↦ (0 : ℝ)) y)) := by
    simp only [gradient_fun_const, add_zero]
    exact (complexificationOfRealₗᵢ E).continuous.comp
      ((hU1.continuous_fderiv one_ne_zero).clm_apply hU1.continuous).neg
  have hae : (toZeroAtInfty (s := s - 1) hs₁ (inclusion (by linarith)
      (-convectiveCLM (by linarith) u (truncationCLM N (s + 1) s u))) : E → E_ℂ) =ᵐ[volume]
        fun y ↦ complexificationOfRealₗᵢ E (-(fderiv ℝ U y (U y) + ∇ (fun _ ↦ (0 : ℝ)) y)) := by
    filter_upwards [(coeFn_inclusionLp_ae_eq_toZeroAtInfty (hs := hs₁) h0 (inclusion
        (r := s - 1) (by linarith) (-convectiveCLM hs0 u (truncationCLM N (s + 1) s u)))).symm,
      coeFn_inclusionLp_neg_ae_eq (nonneg_of_finrank_lt_two_mul hs0)
        (coeFn_inclusionLp_convectiveCLM_ae_eq hs0 hU hw)] with y h₁ h₂
    rw [h₁, inclusionLp_inclusion, h₂, gradient_fun_const, add_zero, map_neg]
  exact congrFun ((Continuous.ae_eq_iff_eq volume (toZeroAtInfty hs₁ _).continuous hcont).1 hae) x

/-- **The convective pairing.** Let `s > d / 2 + 1`. There is `K ≥ 0` such that for band-limited
real solenoidal fields `u = S_N u` and `v = S_{N'} v` in `Hˢ`, with `w = v - u`,
`-Re ⟪w, (v · ∇) v - (u · ∇) u⟫₂ ≤ K ‖u‖_{Hˢ} ‖w‖₂²`: the pairing is `∫ ⟪W, (W · ∇) U⟫`, by the
energy identity of the Euler equations. -/
private theorem exists_neg_re_inner_inclusionLp_sub_convectiveCLM_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ K, 0 ≤ K ∧ ∀ {N N' : ℝ} {u v : H^{s}(E, E_ℂ)},
      truncatedSolenoidalRealProjectionCLM N s u = u →
      truncatedSolenoidalRealProjectionCLM N' s v = v →
      -(⟪inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (v - u),
        inclusionLp (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
          (convectiveCLM (by linarith) v (truncationCLM N' (s + 1) s v) -
            convectiveCLM (by linarith) u (truncationCLM N (s + 1) s u))⟫_ℂ).re ≤
        K * ‖u‖ * ‖inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
          (v - u)‖ ^ 2 := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨K, hK, hKu⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (X := E) hs
  refine ⟨K, hK, fun {N N' u v} hu hv ↦ ?_⟩
  obtain ⟨huN, huP, huc⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hu
  obtain ⟨hvN, hvP, hvc⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hv
  have hU := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 huc
  have hV := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 hvc
  set U : E → E := fun x ↦ complexificationReCLM E (toZeroAtInfty hs0 u x)
  set V : E → E := fun x ↦ complexificationReCLM E (toZeroAtInfty hs0 v x)
  -- The pairing is `∫ ⟪W, (W · ∇) U⟫`, with `W = V - U`.
  have h := inner_inclusionLp_sub_eq_neg_integral_inner (s := s) (by linarith) hV hU
    (toZeroAtInfty_inclusion_neg_convectiveCLM hs hvN hV)
    (toZeroAtInfty_inclusion_neg_convectiveCLM hs huN hU)
    (trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self hs hV hvP)
    (trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self hs hU huP)
    (differentiable_const 0) (differentiable_const 0)
  rw [← map_sub, ← neg_sub', map_neg, map_neg, inclusionLp_inclusion, inner_neg_right,
    Complex.ofReal_neg, neg_inj] at h
  -- `‖w‖₂² = ∫ ‖W‖²`.
  have hwW (x : E) : toZeroAtInfty hs0 (v - u) x = complexificationOfRealₗᵢ E (V x - U x) :=
    toZeroAtInfty_sub_eq_complexificationOfReal hs0 hV hU x
  have hW2 : MemLp (fun x ↦ V x - U x) 2 volume :=
    memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs0 hwW
  have hnorm := inner_inclusionLp_eq_integral_inner hs0
    (coeFn_inclusionLp_ae_eq_complexificationOfReal hs0 hwW) hwW
  rw [inner_self_eq_norm_sq_to_K] at hnorm
  simp_rw [real_inner_self_eq_norm_sq] at hnorm
  have hnorm' : ‖inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul hs0) (v - u)‖ ^ 2 =
      ∫ x, ‖V x - U x‖ ^ 2 :=
    Complex.ofReal_injective (by push_cast; exact hnorm)
  rw [h, Complex.ofReal_re, hnorm', ← integral_const_mul]
  -- Pointwise, `|⟪W, (W · ∇) U⟫| ≤ ‖∇U‖ ‖W‖² ≤ K ‖u‖ ‖W‖²`.
  refine (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans
    (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
      ((hW2.integrable_norm_pow two_ne_zero).const_mul _) (.of_forall fun x ↦ ?_)))
  calc |⟪V x - U x, fderiv ℝ U x (V x - U x)⟫_ℝ|
      ≤ ‖V x - U x‖ * (‖fderiv ℝ U x‖ * ‖V x - U x‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((fderiv ℝ U x).le_opNorm _) (norm_nonneg _))
    _ ≤ ‖V x - U x‖ * (K * ‖u‖ * ‖V x - U x‖) := by gcongr; exact hKu hU x
    _ = K * ‖u‖ * ‖V x - U x‖ ^ 2 := by ring

/-- **The tail pairing.** For `0 ≤ N` and `u, v ∈ Hˢ`, `s > d / 2 + 1`,
`|Re ⟪v - P_N v, (u · ∇) P_N u⟫₂| ≤ ‖B‖ ⟨N⟩^{1-s} ‖u‖²_{Hˢ} ‖v‖_{Hˢ}`, where `B` is the convective
term: `‖v - P_N v‖₂ ≤ ⟨N⟩^{-s} ‖v‖_{Hˢ}` and `‖P_N u‖_{H^{s+1}} ≤ ⟨N⟩ ‖u‖_{Hˢ}`. -/
private theorem abs_re_inner_inclusionLp_sub_truncationCLM_convectiveCLM_le
    (hs : (finrank ℝ E : ℝ) < 2 * s) {N : ℝ} (hN : 0 ≤ N) (u v : H^{s}(E, E_ℂ)) :
    |(⟪inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul hs) (v - truncationCLM N s s v),
      inclusionLp (nonneg_of_finrank_lt_two_mul hs)
        (convectiveCLM hs u (truncationCLM N (s + 1) s u))⟫_ℂ).re| ≤
      ‖convectiveCLM (E := E) hs‖ * ((1 + N ^ 2) ^ ((1 - s) / 2) * ‖u‖ ^ 2 * ‖v‖) := by
  have h0 := nonneg_of_finrank_lt_two_mul hs
  set B := convectiveCLM (E := E) hs
  have h₁ := norm_inclusionLp_sub_truncationCLM_le h0 hN v
  have h₂ : ‖inclusionLp (p := 2) h0 (B u (truncationCLM N (s + 1) s u))‖ ≤
      ‖B‖ * ‖u‖ * ((1 + N ^ 2) ^ ((1 : ℝ) / 2) * ‖u‖) := by
    refine (norm_inclusionLp_apply_le h0 _).trans ((B.le_opNorm₂ _ _).trans ?_)
    gcongr
    simpa only [add_sub_cancel_left] using
      norm_truncationCLM_apply_le (r := s + 1) (by linarith) N u
  have hρ : (1 + N ^ 2) ^ (-s / 2) * (1 + N ^ 2) ^ ((1 : ℝ) / 2) =
      (1 + N ^ 2) ^ ((1 - s) / 2) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc _ ≤ (1 + N ^ 2) ^ (-s / 2) * ‖v‖ * (‖B‖ * ‖u‖ * ((1 + N ^ 2) ^ ((1 : ℝ) / 2) * ‖u‖)) := by
        gcongr
    _ = ‖B‖ * ((1 + N ^ 2) ^ (-s / 2) * (1 + N ^ 2) ^ ((1 : ℝ) / 2) * ‖u‖ ^ 2 * ‖v‖) := by ring
    _ = _ := by rw [hρ]

/-- **The projections in the `L²` pairing.** For band-limited real solenoidal fields `u = S_N u`
and `v = S_{N'} v`, `N ≤ N'`, and all `a, b ∈ Hˢ`, with `w = v - u`,
`⟪w, -P_{N'} ℙ a + P_N ℙ b⟫₂ = -⟪w, a - b⟫₂ - ⟪v - P_N v, b⟫₂`: `P_{N'}` and `ℙ` fix `w`, and
`ℙ P_N w = P_N w = w - (v - P_N v)`. -/
private theorem inner_inclusionLp_neg_truncationCLM_add_truncationCLM (h0 : 0 ≤ s)
    {N N' : ℝ} (hNN' : N ≤ N') {u v : H^{s}(E, E_ℂ)}
    (hu : truncatedSolenoidalRealProjectionCLM N s u = u)
    (hv : truncatedSolenoidalRealProjectionCLM N' s v = v) (a b : H^{s}(E, E_ℂ)) :
    ⟪inclusionLp (p := 2) h0 (v - u), inclusionLp h0 (-truncationCLM N' s s
      (lerayProjectionCLM s a) + truncationCLM N s s (lerayProjectionCLM s b))⟫_ℂ =
      -⟪inclusionLp h0 (v - u), inclusionLp h0 (a - b)⟫_ℂ -
        ⟪inclusionLp h0 (v - truncationCLM N s s v), inclusionLp h0 b⟫_ℂ := by
  set L := inclusionLp (E := E) (G := E_ℂ) (p := 2) h0
  obtain ⟨huN, huP, -⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hu
  obtain ⟨hvN, hvP, -⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hv
  have hwN : truncationCLM N' s s (v - u) = v - u := by
    rw [map_sub, hvN, ← huN, truncationCLM_truncationCLM_of_le hNN', huN]
  have hwP : lerayProjectionCLM s (v - u) = v - u := by rw [map_sub, hvP, huP]
  have hPw : lerayProjectionCLM s (truncationCLM N s s (v - u)) = truncationCLM N s s (v - u) := by
    rw [lerayProjectionCLM_truncationCLM, hwP]
  have hw : truncationCLM N s s (v - u) = (v - u) - (v - truncationCLM N s s v) := by
    rw [map_sub (truncationCLM N s s) v u, huN]
    abel
  rw [map_add, map_neg, inner_add_right, inner_neg_right,
    ← inner_inclusionLp_truncationCLM_left, ← inner_inclusionLp_truncationCLM_left,
    ← inner_inclusionLp_lerayProjectionCLM_left, ← inner_inclusionLp_lerayProjectionCLM_left,
    hwN, hPw, hwP, map_sub L a b, inner_sub_right, hw, map_sub L (v - u), inner_sub_left]
  ring

/-- **The `L²` energy estimate for differences of truncated fields.** Let `s > d / 2 + 1`. There is
`C ≥ 0` such that for every `ν ≥ 0`, all cutoffs `0 ≤ N ≤ N'` and all band-limited real solenoidal
fields `u = S_N u` and `v = S_{N'} v` in `Hˢ`, the truncated fields `F_N` satisfy
`Re ⟪v - u, F_{N'}(v) - F_N(u)⟫₂ ≤ C (‖u‖_{Hˢ} ‖v - u‖₂² + ⟨N⟩^{1-s} ‖u‖²_{Hˢ} ‖v‖_{Hˢ})`, where
`⟨N⟩ = (1 + N²)^{1/2}`. -/
theorem exists_re_inner_inclusionLp_sub_truncatedNavierStokesField_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν N N' : ℝ} {u v : H^{s}(E, E_ℂ)}, 0 ≤ ν → 0 ≤ N → N ≤ N' →
      truncatedSolenoidalRealProjectionCLM N s u = u →
      truncatedSolenoidalRealProjectionCLM N' s v = v →
      (⟪inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (v - u),
        inclusionLp (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
          (truncatedNavierStokesField (by linarith) ν N' v -
            truncatedNavierStokesField (by linarith) ν N u)⟫_ℂ).re ≤
        C * (‖u‖ * ‖inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
          (v - u)‖ ^ 2 + (1 + N ^ 2) ^ ((1 - s) / 2) * ‖u‖ ^ 2 * ‖v‖) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs0
  obtain ⟨K, hK, hconv⟩ := exists_neg_re_inner_inclusionLp_sub_convectiveCLM_le hs
  set B := convectiveCLM (E := E) hs0
  refine ⟨max K ‖B‖, le_max_of_le_left hK, fun {ν N N' u v} hν hN hNN' hu hv ↦ ?_⟩
  set L := inclusionLp (E := E) (G := E_ℂ) (p := 2) h0
  set Bu := B u (truncationCLM N (s + 1) s u)
  set Bv := B v (truncationCLM N' (s + 1) s v)
  -- The truncated Laplacians of `u` at the cutoffs `N` and `N'` agree.
  have hΔ : laplacianTruncationCLM N s u = laplacianTruncationCLM N' s u := by
    obtain ⟨huN, -, -⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hu
    rw [← huN, laplacianTruncationCLM_truncationCLM_of_le hNN']
  have hF : truncatedNavierStokesField hs0 ν N' v - truncatedNavierStokesField hs0 ν N u =
      (-truncationCLM N' s s (lerayProjectionCLM s Bv) +
        truncationCLM N s s (lerayProjectionCLM s Bu)) +
      (ν : ℂ) • laplacianTruncationCLM N' s (v - u) := by
    rw [truncatedNavierStokesField_def, truncatedNavierStokesField_def, hΔ, map_sub, smul_sub]
    abel
  -- The viscous pairing is nonpositive.
  have hvisc : (⟪L (v - u), L ((ν : ℂ) • laplacianTruncationCLM N' s (v - u))⟫_ℂ).re ≤ 0 := by
    rw [map_smul, inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re]
    exact mul_nonpos_of_nonneg_of_nonpos hν
      (re_inner_inclusionLp_laplacianTruncationCLM_self_nonpos h0 _ _)
  have h₁ := hconv hu hv
  have h₂ := abs_re_inner_inclusionLp_sub_truncationCLM_convectiveCLM_le hs0 hN u v
  rw [hF, map_add, inner_add_right, Complex.add_re,
    inner_inclusionLp_neg_truncationCLM_add_truncationCLM h0 hNN' hu hv, Complex.sub_re,
    Complex.neg_re]
  have hmax₁ : K * ‖u‖ * ‖L (v - u)‖ ^ 2 ≤ max K ‖B‖ * (‖u‖ * ‖L (v - u)‖ ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hmax₂ : ‖B‖ * ((1 + N ^ 2) ^ ((1 - s) / 2) * ‖u‖ ^ 2 * ‖v‖) ≤
      max K ‖B‖ * ((1 + N ^ 2) ^ ((1 - s) / 2) * ‖u‖ ^ 2 * ‖v‖) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith [neg_abs_le (⟪L (v - truncationCLM N s s v), L Bu⟫_ℂ).re]

/-! ### Convergence of the truncated solutions -/

/-- **The `L²` distance of two truncated solutions, uniformly in `ν`.** Let `s > d / 2 + 1`. There
is `C ≥ 0`, depending only on `s` and `E`, such that for every `ν ≥ 0` and all cutoffs
`0 ≤ N ≤ N'`, solutions `u` and `v` of the truncated equations on `[0, T]` with cutoffs `N` and
`N'`, both bounded by `M` in `Hˢ`, satisfy on `[0, T]`
`‖v(t) - u(t)‖₂² ≤ (‖v(0) - u(0)‖₂² + C M³ ⟨N⟩^{1-s} t) e^{C M t}`, where `⟨N⟩ = (1 + N²)^{1/2}`. -/
theorem exists_norm_inclusionLp_sub_sq_le_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν N N' T M : ℝ} {u v : ℝ → H^{s}(E, E_ℂ)}, 0 ≤ ν → 0 ≤ N → N ≤ N' →
      IsTruncatedNavierStokesSolution (by linarith) ν N T u →
      IsTruncatedNavierStokesSolution (by linarith) ν N' T v →
      (∀ t ∈ Icc 0 T, ‖u t‖ ≤ M) → (∀ t ∈ Icc 0 T, ‖v t‖ ≤ M) → ∀ t ∈ Icc 0 T,
        ‖inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
          (v t - u t)‖ ^ 2 ≤
        (‖inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
          (v 0 - u 0)‖ ^ 2 + C * M ^ 3 * (1 + N ^ 2) ^ ((1 - s) / 2) * t) *
            Real.exp (C * M * t) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs0
  obtain ⟨C, hC, hE⟩ := exists_re_inner_inclusionLp_sub_truncatedNavierStokesField_le hs
  refine ⟨2 * C, by positivity, fun {ν N N' T M u v} hν hN hNN' hu hv huM hvM t ht ↦ ?_⟩
  set L := inclusionLp (E := E) (G := E_ℂ) (p := 2) h0
  have hM : 0 ≤ M := (norm_nonneg _).trans (huM 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = (1 + N ^ 2) ^ ((1 - s) / 2) := ⟨_, rfl⟩
  have hρ : 0 ≤ ρ := hρdef ▸ by positivity
  set y : ℝ → ℝ := fun τ ↦ ‖L (v τ - u τ)‖ ^ 2
  -- `y = ‖v - u‖₂²` has derivative `2 Re ⟪v - u, F_{N'}(v) - F_N(u)⟫₂` within `[0, T]`.
  have hy (τ : ℝ) (hτ : τ ∈ Icc 0 T) : HasDerivWithinAt y
      (2 * (⟪L (v τ - u τ), L (truncatedNavierStokesField hs0 ν N' (v τ) -
        truncatedNavierStokesField hs0 ν N (u τ))⟫_ℂ).re) (Icc 0 T) τ :=
    ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
      ((hv.hasDerivWithinAt τ hτ).sub (hu.hasDerivWithinAt τ hτ))).norm_sq_re_inner ℂ
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hbound := le_gronwallBound_of_liminf_deriv_right_le (a := 0) (b := t)
    (f := y) (δ := y 0) (K := 2 * C * M) (ε := 2 * C * M ^ 3 * ρ)
    (f' := fun τ ↦ 2 * (⟪L (v τ - u τ), L (truncatedNavierStokesField hs0 ν N' (v τ) -
        truncatedNavierStokesField hs0 ν N (u τ))⟫_ℂ).re)
    (fun τ hτ ↦ (hy τ (hsub hτ)).continuousWithinAt.mono hsub)
    (fun τ hτ r hr ↦ by
      have hτT : τ < T := hτ.2.trans_le ht.2
      have hmem : Icc 0 T ∈ 𝓝[≥] τ :=
        mem_of_superset (Icc_mem_nhdsGE hτT) (Icc_subset_Icc_left hτ.1)
      refine (((hy τ (hsub (Ico_subset_Icc_self hτ))).mono_of_mem_nhdsWithin
        hmem).liminf_right_slope_le hr).mono fun z hz ↦ ?_
      simpa only [slope, vsub_eq_sub, smul_eq_mul] using hz)
    le_rfl
    (fun τ hτ ↦ by
      have hτ' := hsub (Ico_subset_Icc_self hτ)
      have h := hE hν hN hNN' (hu.truncatedSolenoidalRealProjectionCLM_eq τ hτ')
        (hv.truncatedSolenoidalRealProjectionCLM_eq τ hτ')
      rw [← hρdef] at h
      have hu' := huM τ hτ'
      have hv' := hvM τ hτ'
      have h₁ : ‖u τ‖ * y τ ≤ M * y τ := mul_le_mul_of_nonneg_right hu' (by positivity)
      have h₂ : ρ * ‖u τ‖ ^ 2 * ‖v τ‖ ≤ M ^ 3 * ρ := by
        calc ρ * ‖u τ‖ ^ 2 * ‖v τ‖ ≤ ρ * M ^ 2 * M := by gcongr
          _ = M ^ 3 * ρ := by ring
      have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC
      simp only [y] at h₁ h₃ ⊢
      nlinarith)
    t ⟨ht.1, le_rfl⟩
  rw [sub_zero, ← zero_add (y 0), gronwallBound_add_δ] at hbound
  have hg := gronwallBound_zero_le_mul_exp (x := t) (by positivity : 0 ≤ 2 * C * M)
    (by positivity : 0 ≤ 2 * C * M ^ 3 * ρ)
  calc y t ≤ 2 * C * M ^ 3 * ρ * t * Real.exp (2 * C * M * t) + y 0 * Real.exp (2 * C * M * t) :=
        hbound.trans (by linarith)
    _ = _ := by rw [hρdef]; ring

/-- The data `S_N u₀` of the truncated solutions are `L²`-close: for `0 ≤ N ≤ N'`,
`‖S_{N'} u₀ - S_N u₀‖₂ ≤ ⟨N⟩^{-s} ‖u₀‖_{Hˢ}`. -/
private theorem norm_inclusionLp_sub_truncatedSolenoidalRealProjectionCLM_le (h0 : 0 ≤ s)
    {N N' : ℝ} (hN : 0 ≤ N) (hNN' : N ≤ N') (u₀ : H^{s}(E, E_ℂ)) :
    ‖inclusionLp (p := 2) h0 (truncatedSolenoidalRealProjectionCLM N' s u₀ -
      truncatedSolenoidalRealProjectionCLM N s u₀)‖ ≤ (1 + N ^ 2) ^ (-s / 2) * ‖u₀‖ := by
  have h : truncatedSolenoidalRealProjectionCLM N s u₀ =
      truncationCLM N s s (truncatedSolenoidalRealProjectionCLM N' s u₀) := by
    rw [truncatedSolenoidalRealProjectionCLM_apply, truncatedSolenoidalRealProjectionCLM_apply,
      truncationCLM_truncationCLM_of_ge hNN']
  rw [h]
  exact (norm_inclusionLp_sub_truncationCLM_le h0 hN _).trans
    (mul_le_mul_of_nonneg_left (norm_truncatedSolenoidalRealProjectionCLM_apply_le N' u₀)
      (by positivity))

private theorem tendsto_one_add_natCast_sq_rpow {a : ℝ} (ha : a < 0) :
    Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ a) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.2 ha)).comp (tendsto_atTop_add_const_left atTop 1
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))
  simpa only [neg_neg, Function.comp_def] using h

/-- Truncated solutions with cutoffs `n : ℕ` and data `S_n u₀`, bounded in `Hˢ`, form a uniform
Cauchy sequence in `C([0, T]; L²)`. -/
private theorem uniformCauchySeqOn_inclusionLp_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) {ν T M : ℝ} (hν : 0 ≤ ν) (u₀ : H^{s}(E, E_ℂ))
    {u : ℕ → ℝ → H^{s}(E, E_ℂ)}
    (hu : ∀ n : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (u n))
    (hu₀ : ∀ n : ℕ, u n 0 = truncatedSolenoidalRealProjectionCLM n s u₀)
    (hM : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ M) :
    UniformCauchySeqOn
      (fun n t ↦ inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
        (u n t)) atTop (Icc 0 T) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs0
  have hs1 : 1 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  obtain ⟨C, hC, hE⟩ := exists_norm_inclusionLp_sub_sq_le_of_isTruncatedNavierStokesSolution hs
  set L := inclusionLp (E := E) (G := E_ℂ) (p := 2) h0
  obtain ⟨M', hM'0, hM'⟩ : ∃ M', 0 ≤ M' ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ M' :=
    ⟨max M 0, le_max_right _ _, fun n t ht ↦ (hM n t ht).trans (le_max_left _ _)⟩
  obtain ⟨T', hT'0, hTT'⟩ : ∃ T', 0 ≤ T' ∧ T ≤ T' := ⟨max T 0, le_max_right _ _, le_max_left _ _⟩
  -- The squared `L²` distance of `u m` and `u n`, `n ≤ m`, is at most `δ n`, and `δ n → 0`.
  set δ : ℕ → ℝ := fun n ↦ (((1 + (n : ℝ) ^ 2) ^ (-s / 2) * ‖u₀‖) ^ 2 +
    C * M' ^ 3 * (1 + (n : ℝ) ^ 2) ^ ((1 - s) / 2) * T') * Real.exp (C * M' * T')
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := (((tendsto_one_add_natCast_sq_rpow (by linarith : -s / 2 < 0)).mul_const
      ‖u₀‖).pow 2).add ((((tendsto_one_add_natCast_sq_rpow
        (by linarith : (1 - s) / 2 < 0)).const_mul (C * M' ^ 3)).mul_const T'))
    simpa only [zero_mul, mul_zero, add_zero, zero_pow two_ne_zero, ← mul_assoc] using
      h.mul_const (Real.exp (C * M' * T'))
  have hdist {m n : ℕ} (hnm : n ≤ m) {t : ℝ} (ht : t ∈ Icc 0 T) :
      dist (L (u m t)) (L (u n t)) ^ 2 ≤ δ n := by
    have h := hE hν (Nat.cast_nonneg n) (by exact_mod_cast hnm) (hu n) (hu m) (hM' n) (hM' m) t ht
    rw [dist_eq_norm, ← map_sub]
    refine h.trans ?_
    rw [hu₀, hu₀]
    have h₁ := norm_inclusionLp_sub_truncatedSolenoidalRealProjectionCLM_le h0 (Nat.cast_nonneg n)
      (by exact_mod_cast hnm : (n : ℝ) ≤ m) u₀
    have hT : t ≤ T' := ht.2.trans hTT'
    have hB : 0 ≤ C * M' ^ 3 * (1 + (n : ℝ) ^ 2) ^ ((1 - s) / 2) := by positivity
    exact mul_le_mul (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (mul_le_mul_of_nonneg_left hT hB))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT (mul_nonneg hC hM'0))) (Real.exp_pos _).le
      (add_nonneg (sq_nonneg _) (mul_nonneg hB hT'0))
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 hδ).2 (ε ^ 2) (by positivity))
  refine ⟨k, fun m hm n hn t ht ↦ ?_⟩
  have hsq {a : ℝ} (ha : a ^ 2 < ε ^ 2) (ha0 : 0 ≤ a) : a < ε :=
    (pow_lt_pow_iff_left₀ ha0 hε.le two_ne_zero).1 ha
  rcases le_total n m with hnm | hmn
  · exact hsq ((hdist hnm ht).trans_lt (hk n hn)) dist_nonneg
  · rw [dist_comm]
    exact hsq ((hdist hmn ht).trans_lt (hk m hm)) dist_nonneg

/-- **Convergence of the truncated solutions in `C([0, T]; L²)`.** Let `s > d / 2 + 1`, `ν ≥ 0` and
`u₀ ∈ Hˢ`. If, for every `n : ℕ`, `u n` solves the truncated equations with cutoff `n` on
`[0, T]` with data `S_n u₀`, and all of them are bounded by `M` in `Hˢ`, then they converge in `L²`
uniformly on `[0, T]` to a continuous path `w` with `w 0 = ℙ R u₀`, the real solenoidal part of
`u₀`. -/
theorem exists_tendstoUniformlyOn_inclusionLp_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) {ν T M : ℝ} (hν : 0 ≤ ν) (u₀ : H^{s}(E, E_ℂ))
    {u : ℕ → ℝ → H^{s}(E, E_ℂ)}
    (hu : ∀ n : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (u n))
    (hu₀ : ∀ n : ℕ, u n 0 = truncatedSolenoidalRealProjectionCLM n s u₀)
    (hM : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ M) :
    ∃ w : ℝ → Lp E_ℂ 2 (volume : Measure E), ContinuousOn w (Icc 0 T) ∧
      w 0 = inclusionLp (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
        (lerayProjectionCLM s (complexRealPartCLM E s u₀)) ∧
      TendstoUniformlyOn
        (fun n t ↦ inclusionLp (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (u n t)) w
        atTop (Icc 0 T) := by
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul (E := E) (by linarith)
  set L := inclusionLp (E := E) (G := E_ℂ) (p := 2) h0
  have hcauchy := uniformCauchySeqOn_inclusionLp_of_isTruncatedNavierStokesSolution hs hν u₀ hu
    hu₀ hM
  -- At time `0` the data `S_n u₀ = P_n ℙ R u₀` converge to `ℙ R u₀`.
  have h0lim : Tendsto (fun n : ℕ ↦ L (u n 0)) atTop
      (𝓝 (L (lerayProjectionCLM s (complexRealPartCLM E s u₀)))) := by
    simp only [hu₀, truncatedSolenoidalRealProjectionCLM_apply]
    exact (L.continuous.tendsto _).comp (tendsto_truncationCLM_self _)
  -- On `[0, T]` the uniform Cauchy sequence converges, uniformly, to its pointwise limit.
  set w : ℝ → Lp E_ℂ 2 (volume : Measure E) := fun t ↦ limUnder atTop fun n ↦ L (u n t)
  have hlim (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun n ↦ L (u n t)) atTop (𝓝 (w t)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy.cauchySeq ht))
  have hunif := hcauchy.tendstoUniformlyOn_of_tendsto hlim
  refine ⟨w, hunif.continuousOn (Frequently.of_forall fun n ↦ ?_), h0lim.limUnder_eq, hunif⟩
  exact L.continuous.comp_continuousOn fun t ht ↦ ((hu n).hasDerivWithinAt t ht).continuousWithinAt

end TauCeti
