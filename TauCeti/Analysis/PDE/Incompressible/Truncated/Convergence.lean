/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Truncated.Stability
import TauCeti.Algebra.Order.Ring.TimeStep
import TauCeti.Analysis.Sobolev.BesselPotential.Ehrling
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Convergence of the Fourier-truncated Navier–Stokes equations

Let `s > d / 2 + 1`, `ν ≥ 0` and `b ∈ Hˢ` real solenoidal with `2 C T ‖b‖ ≤ 1`, `C` the constant
of the Riccati bound (`TauCeti.exists_isTruncatedNavierStokesSolution`). The solutions `u n` of
the Fourier-truncated Navier–Stokes equations at the levels `n` with data `P_n b` are a Cauchy
sequence in `C([0, T]; Hˢ)`
(`TauCeti.exists_uniformCauchySeqOn_of_isTruncatedNavierStokesSolution`), and the modulus is
uniform in the data near `b` (`TauCeti.exists_norm_sub_lt_of_isTruncatedNavierStokesSolution`).

The `Hˢ` stability estimate loses one derivative, so the argument is that of Bona and Smith. Fix
`m ≤ n` and compare `u n` with the solution `v` at level `n` with the smoother data `P_m b`.
Interpolating the `L²` stability estimate against the `Hˢ` bounds,
`‖u n(t) - v(t)‖_{Hˢ} ≤ (δ + C T (δ e^{CRT})^{1/s} (2R)^{(s-1)/s} ‖b‖ e^{CRT}) e^{CRT}`,
`δ = ‖b - P_m b‖_{Hˢ}`
(`TauCeti.exists_norm_sub_le_of_isTruncatedNavierStokesSolution_truncationCLM`):
the derivative that `v` gains, `‖P_m b‖_{H^{s+1}} ≤ (1 + m²)^{1/2} ‖b‖`, is paid for by the
`L²` closeness of the data, `‖P_n b - P_m b‖_{L²} ≤ (1 + m²)^{-s/2} δ`. This bound tends to `0` as
`m → ∞` uniformly in `n`. For fixed `m`, the solutions with the smooth data `P_m b` at the levels
`n ≤ n'` differ in `Hˢ` by `O((1 + n²)^{-s/(2(s+1))})`
(`TauCeti.exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution_of_le`).

In `L²` no derivative is lost, and neither `T` nor the data need be small: if the solutions at the
levels `n` exist on `[0, T]`, are bounded in `Hˢ` uniformly in `n` and have data converging in
`L²`, they converge in `C([0, T]; L²)`
(`TauCeti.exists_tendstoUniformlyOn_inclusionLp_of_isTruncatedNavierStokesSolution_of_tendsto`),
since two of them, at levels `n ≤ n'`, differ in `L²` on `[0, T]` by at most `e^{CRT}` times
the sum of their distance at time `0` and `O((1 + n²)^{(1-s)/2})`. This applies to the data
`S_n u₀`, the band-limited real solenoidal parts of `u₀ ∈ Hˢ`
(`TauCeti.exists_tendstoUniformlyOn_inclusionLp_of_isTruncatedNavierStokesSolution`).

## Main declarations

* `TauCeti.exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution`: `Hˢ` stability at one
  level with the `H^{s-1}` distance interpolated between `L²` and `Hˢ`.
* `TauCeti.exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution_of_le`: two levels, the same
  data.
* `TauCeti.exists_norm_sub_le_of_isTruncatedNavierStokesSolution_truncationCLM`: the Bona–Smith
  comparison with the smoother data `P_m b`.
* `TauCeti.exists_uniformCauchySeqOn_of_isTruncatedNavierStokesSolution`: the Cauchy property.
* `TauCeti.exists_norm_inclusion_sub_le_of_isTruncatedNavierStokesSolution_of_le`: the `L²`
  distance at two levels, from `Hˢ` bounds alone.
* `TauCeti.exists_tendstoUniformlyOn_inclusionLp_of_isTruncatedNavierStokesSolution_of_tendsto`:
  solutions bounded in `Hˢ` on `[0, T]` with data converging in `L²` converge in `L²`, uniformly
  on `[0, T]`.
* `TauCeti.exists_tendstoUniformlyOn_inclusionLp_of_isTruncatedNavierStokesSolution`: the case of
  the data `S_n u₀`.
* `TauCeti.exists_norm_sub_lt_of_isTruncatedNavierStokesSolution`: continuity of the truncated
  solution maps, uniformly in the level.

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in `ℝ³`*, J. Funct. Anal. **9** (1972),
  296–305.
* T. Kato, *Quasi-linear equations of evolution, with applications to partial differential
  equations*, Lecture Notes in Math. **448**, Springer, 1975, 25–70.
* J. L. Bona and R. Smith, *The initial-value problem for the Korteweg–de Vries equation*, Philos.
  Trans. Roy. Soc. London Ser. A **278** (1975), 555–601 (the regularized data `P_m b`).
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 3.
* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations*, Graduate Studies in Math. **225**, AMS, 2022, Chapter 4.
-/

public section

noncomputable section

open MeasureTheory Module Set Filter Topology
open scoped BesselPotentialSpace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

namespace TauCeti

open BesselPotentialSpace

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-- **`Hˢ` stability of truncated solutions, after Bona–Smith.** Let `s > d / 2 + 1`. There is
`C ≥ 0` such that for `ν ≥ 0` and solutions `x, y` on `[0, T]` of the truncated equations at the
same level `N` with `‖x‖_{Hˢ}, ‖y‖_{Hˢ} ≤ R` and `‖P_N y(0)‖_{H^{s+1}} ≤ L`, on `[0, T]`

`‖x(t) - y(t)‖ ≤ (‖x(0) - y(0)‖ + C T (‖x(0) - y(0)‖_{L²} e^{CRT})^{1/s} (2R)^{(s-1)/s} L e^{CRT})
  e^{CRT}`.

The `L²` distance controls the `H^{s-1}` distance by interpolation, and this is the factor that the
term losing one derivative needs. -/
theorem exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν N T R L : ℝ} {x y : ℝ → H^{s}(E, E_ℂ)}, 0 ≤ ν →
      IsTruncatedNavierStokesSolution (by linarith) ν N T x →
      IsTruncatedNavierStokesSolution (by linarith) ν N T y →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R ∧ ‖y t‖ ≤ R) → ‖truncationCLM N (s + 1) s (y 0)‖ ≤ L →
      ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ (‖x 0 - y 0‖ + C * T *
        ((‖inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (x 0 - y 0)‖ *
          Real.exp (C * R * T)) ^ (1 / s) * (2 * R) ^ ((s - 1) / s) *
            (L * Real.exp (C * R * T)))) * Real.exp (C * R * T) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs0
  have h1 : 1 ≤ s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  obtain ⟨CS, hCS, hS⟩ := exists_norm_sub_le_of_isTruncatedNavierStokesSolution hs
  obtain ⟨CD, hCD, hD⟩ := exists_norm_inclusion_sub_le_of_isTruncatedNavierStokesSolution hs
  obtain ⟨CP, hCP, hP⟩ := exists_norm_truncationCLM_le_of_isTruncatedNavierStokesSolution hs
  refine ⟨CS + CD + CP, by positivity, fun {ν N T R L x y} hν hx hy hR hL t ht ↦ ?_⟩
  set C := CS + CD + CP
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 hT).1
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hE (a : ℝ) (ha : a ≤ C) (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      Real.exp (a * R * τ) ≤ Real.exp (C * R * T) :=
    Real.exp_le_exp.2 (mul_le_mul (mul_le_mul_of_nonneg_right ha hR0) hτ.2 hτ.1 (by positivity))
  set K := ‖inclusion h0 (x 0 - y 0)‖
  have hD' (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      ‖inclusion h0 (x τ - y τ)‖ ≤ K * Real.exp (C * R * T) := by
    have h₁ := hD (ν' := ν) (n := N) (n' := N) (c := 0) hν le_rfl hx hy (fun τ hτ ↦ (hR τ hτ).2)
      (fun τ _ ↦ by simp) τ hτ
    rw [zero_mul, add_zero] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (hE CD (by linarith) τ hτ) (norm_nonneg _))
  have hP' (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      ‖truncationCLM N (s + 1) s (y τ)‖ ≤ L * Real.exp (C * R * T) :=
    (hP hν hy (fun τ hτ ↦ (hR τ hτ).2) τ hτ).trans
      (mul_le_mul hL (hE CP (by linarith) τ hτ) (by positivity) hL0)
  have hI (τ : ℝ) (hτ : τ ∈ Icc 0 T) : ‖inclusion (by linarith : s - 1 ≤ s) (x τ - y τ)‖ ≤
      (K * Real.exp (C * R * T)) ^ (1 / s) * (2 * R) ^ ((s - 1) / s) := by
    refine (norm_inclusion_le_norm_inclusion_rpow_mul_norm_rpow_of_one_le h1 _).trans (mul_le_mul
      (Real.rpow_le_rpow (norm_nonneg _) (hD' τ hτ) (by positivity))
      (Real.rpow_le_rpow (norm_nonneg _) ?_ (div_nonneg (by linarith) (by linarith)))
      (by positivity) (by positivity))
    exact (norm_sub_le _ _).trans (by linarith [hR τ hτ])
  have hb : 0 ≤ (K * Real.exp (C * R * T)) ^ (1 / s) * (2 * R) ^ ((s - 1) / s) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
  have hc : 0 ≤ (K * Real.exp (C * R * T)) ^ (1 / s) * (2 * R) ^ ((s - 1) / s) *
      (L * Real.exp (C * R * T)) := mul_nonneg hb (by positivity)
  have h₁ := hS hν hx hy hR (fun τ hτ ↦ mul_le_mul (hI τ hτ) (hP' τ hτ) (norm_nonneg _) hb) t ht
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  refine h₁.trans (mul_le_mul (add_le_add le_rfl ?_) (hE CS (by linarith) t ht)
    (by positivity) (add_nonneg (norm_nonneg _) (by positivity)))
  calc _ ≤ C * ((K * Real.exp (C * R * T)) ^ (1 / s) * (2 * R) ^ ((s - 1) / s) *
        (L * Real.exp (C * R * T))) * T :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hc) ht.2 ht.1 (by positivity)
    _ = _ := by ring

/-- A band-limited field at level `n` has the same lift to `H^{s+1}` at every level `n' ≥ n`. -/
private theorem truncationCLM_eq_of_le_of_truncatedSolenoidalRealProjectionCLM_eq {n n' : ℝ}
    (h : n ≤ n') {a : H^{s}(E, E_ℂ)} (ha : truncatedSolenoidalRealProjectionCLM n s a = a) :
    truncationCLM n' (s + 1) s a = truncationCLM n (s + 1) s a := by
  obtain ⟨hN, -, -⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 ha
  rw [← truncationCLM_truncationCLM_of_le (s := s) h a, hN]

/-- The interpolation inequality `‖a - b‖_{Hˢ} ≤ ‖a - b‖_{L²}^{1/(s+1)} ‖a - b‖_{H^{s+1}}^{s/(s+1)}`
for band-limited real solenoidal fields `a` at level `n` and `b` at level `n' ≥ n`. -/
private theorem norm_sub_le_rpow_of_le (h0 : 0 ≤ s) {n n' : ℝ} (hnn : n ≤ n')
    {a b : H^{s}(E, E_ℂ)} (ha : truncatedSolenoidalRealProjectionCLM n s a = a)
    (hb : truncatedSolenoidalRealProjectionCLM n' s b = b) :
    ‖a - b‖ ≤ ‖inclusion h0 (a - b)‖ ^ (1 / (s + 1)) *
      (‖truncationCLM n (s + 1) s a‖ + ‖truncationCLM n' (s + 1) s b‖) ^ (s / (s + 1)) := by
  have hab : truncationCLM n' s s (a - b) = a - b :=
    (truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 (by
      rw [map_sub, truncatedSolenoidalRealProjectionCLM_eq_of_le hnn ha, hb])).1
  set z := truncationCLM n' (s + 1) s (a - b) with hzd
  have hz : inclusion (by linarith : s ≤ s + 1) z = a - b := by
    rw [inclusion_truncationCLM, hab]
  have hz0 : inclusion (by linarith : (0 : ℝ) ≤ s + 1) z = inclusion h0 (a - b) := by
    rw [inclusion_truncationCLM, ← inclusion_truncationCLM h0, hab]
  have hzn : ‖z‖ ≤ ‖truncationCLM n (s + 1) s a‖ + ‖truncationCLM n' (s + 1) s b‖ := by
    rw [hzd, map_sub, truncationCLM_eq_of_le_of_truncatedSolenoidalRealProjectionCLM_eq hnn ha]
    exact norm_sub_le _ _
  have hs1 : 0 < s + 1 := by linarith
  have h := norm_inclusion_le_norm_inclusion_rpow_mul_norm_rpow (r := 0) (t := s) (s := s + 1)
    (θ := s / (s + 1)) h0 (by linarith)
    ⟨div_nonneg h0 hs1.le, (div_le_one hs1).2 (by linarith)⟩ (by field_simp; ring) z
  have hθ : 1 - s / (s + 1) = 1 / (s + 1) := by field_simp; ring
  rw [hz, hz0, hθ] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hzn (div_nonneg h0 hs1.le)) (by positivity))

/-- The remainder of the `L²` stability estimate for one viscosity and two levels `n ≤ n'`: the
frequencies of the convective term between `n` and `n'`. -/
private theorem norm_truncationCLM_sub_truncationCLM_convectiveCLM_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) {ν n n' R K : ℝ} (hn : 0 ≤ n) (hnn : n ≤ n')
    {x : H^{s}(E, E_ℂ)} (hR0 : 0 ≤ R) (hR : ‖x‖ ≤ R) (hK : ‖truncationCLM n (s + 1) s x‖ ≤ K) :
    ‖truncationCLM n' 0 s (lerayProjectionCLM s (convectiveCLM (by linarith) x
        (truncationCLM n (s + 1) s x))) - truncationCLM n 0 s (lerayProjectionCLM s
          (convectiveCLM (by linarith) x (truncationCLM n (s + 1) s x)))‖ +
      |ν - ν| * ‖inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
        (laplacianTruncationCLM n s x)‖ ≤
      (1 + n ^ 2) ^ (-s / 2) * (‖convectiveCLM (E := E) (s := s) (by linarith)‖ * R * K) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs0
  rw [sub_self, abs_zero, zero_mul, add_zero]
  have h₁ := norm_truncationCLM_sub_truncationCLM_le h0 hn hnn
    (lerayProjectionCLM s (convectiveCLM hs0 x (truncationCLM n (s + 1) s x)))
  rw [zero_sub] at h₁
  refine h₁.trans
    (mul_le_mul_of_nonneg_left ((norm_lerayProjectionCLM_apply_le _).trans
      (((convectiveCLM hs0).le_opNorm₂ _ _).trans ?_)) (by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hR (convectiveCLM hs0).opNorm_nonneg) hK
    (norm_nonneg _) (mul_nonneg (convectiveCLM hs0).opNorm_nonneg hR0)

/-- **Truncated solutions at two levels with the same data.** Let `s > d / 2 + 1`. There is
`C ≥ 0` such that for `0 ≤ n ≤ n'`, `ν ≥ 0` and solutions `x, y` on `[0, T]` of the truncated
equations at levels `n` and `n'` with `x(0) = y(0)`, `‖x‖_{Hˢ}, ‖y‖_{Hˢ} ≤ R` and
`‖P_n x(0)‖_{H^{s+1}} ≤ L`, on `[0, T]`

`‖x(t) - y(t)‖ ≤ ((1 + n²)^{-s/2} C R L T e^{CRT})^{1/(s+1)} (2 L e^{CRT})^{s/(s+1)}`.

The `L²` distance is of order `(1 + n²)^{-s/2}`, the size of the frequencies above `n` of the
convective term, and interpolation against the `H^{s+1}` bounds turns this into `Hˢ` smallness. -/
theorem exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution_of_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν n n' T R L : ℝ} {x y : ℝ → H^{s}(E, E_ℂ)}, 0 ≤ ν → 0 ≤ n → n ≤ n' →
      IsTruncatedNavierStokesSolution (by linarith) ν n T x →
      IsTruncatedNavierStokesSolution (by linarith) ν n' T y → x 0 = y 0 →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R ∧ ‖y t‖ ≤ R) → ‖truncationCLM n (s + 1) s (x 0)‖ ≤ L →
      ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤
        ((1 + n ^ 2) ^ (-s / 2) * (C * R * L * T * Real.exp (C * R * T))) ^ (1 / (s + 1)) *
          (2 * L * Real.exp (C * R * T)) ^ (s / (s + 1)) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs0
  obtain ⟨CD, hCD, hD⟩ := exists_norm_inclusion_sub_le_of_isTruncatedNavierStokesSolution hs
  obtain ⟨CP, hCP, hP⟩ := exists_norm_truncationCLM_le_of_isTruncatedNavierStokesSolution hs
  set B := ‖convectiveCLM (E := E) hs0‖
  refine ⟨CD + CP + B, by positivity, fun {ν n n' T R L x y} hν hn hnn hx hy hxy hR hL t ht ↦ ?_⟩
  set C := CD + CP + B with hCd
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 hT).1
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hx0 := hx.truncatedSolenoidalRealProjectionCLM_eq 0 hT
  have hy0 : ‖truncationCLM n' (s + 1) s (y 0)‖ ≤ L := by
    rwa [← hxy, truncationCLM_eq_of_le_of_truncatedSolenoidalRealProjectionCLM_eq hnn hx0]
  have hPx (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      ‖truncationCLM n (s + 1) s (x τ)‖ ≤ L * Real.exp (CP * R * T) :=
    (hP hν hx (fun τ hτ ↦ (hR τ hτ).1) τ hτ).trans (mul_le_mul hL (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hτ.2 (by positivity))) (by positivity) hL0)
  have hPy (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      ‖truncationCLM n' (s + 1) s (y τ)‖ ≤ L * Real.exp (CP * R * T) :=
    (hP hν hy (fun τ hτ ↦ (hR τ hτ).2) τ hτ).trans (mul_le_mul hy0 (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hτ.2 (by positivity))) (by positivity) hL0)
  have hD' := hD (ν' := ν) hν hnn hx hy (fun τ hτ ↦ (hR τ hτ).2) (fun τ hτ ↦
    norm_truncationCLM_sub_truncationCLM_convectiveCLM_le hs hn hnn hR0 (hR τ hτ).1 (hPx τ hτ)) t ht
  rw [hxy, sub_self, map_zero, norm_zero, zero_add] at hD'
  have hB : 0 ≤ B := norm_nonneg (convectiveCLM (E := E) hs0)
  have hD'' : ‖inclusion h0 (x t - y t)‖ ≤
      (1 + n ^ 2) ^ (-s / 2) * (C * R * L * T * Real.exp (C * R * T)) := by
    have hexp : Real.exp (CP * R * T) * Real.exp (CD * R * t) ≤ Real.exp (C * R * T) := by
      rw [← Real.exp_add, hCd, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hCD hR0),
        mul_nonneg (mul_nonneg hB hR0) hT0]
    have h₃ : B * R * L * t ≤ C * R * L * T := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hR0) hL0) ht.2 ht.1 (by positivity)
    calc _ ≤ _ := hD'
      _ = (1 + n ^ 2) ^ (-s / 2) *
          (B * R * L * t * (Real.exp (CP * R * T) * Real.exp (CD * R * t))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h₃ hexp (by positivity) (by positivity))
        (by positivity)
  have hsum : ‖truncationCLM n (s + 1) s (x t)‖ + ‖truncationCLM n' (s + 1) s (y t)‖ ≤
      2 * L * Real.exp (C * R * T) := by
    have : L * Real.exp (CP * R * T) ≤ L * Real.exp (C * R * T) := by gcongr; linarith
    linarith [hPx t ht, hPy t ht]
  refine (norm_sub_le_rpow_of_le h0 hnn (hx.truncatedSolenoidalRealProjectionCLM_eq t ht)
    (hy.truncatedSolenoidalRealProjectionCLM_eq t ht)).trans (mul_le_mul
      (Real.rpow_le_rpow (norm_nonneg _) hD'' (by positivity))
      (Real.rpow_le_rpow (by positivity) hsum (by positivity)) (by positivity)
      (Real.rpow_nonneg (by positivity) _))

/-- **Comparison with smoother data.** Let `s > d / 2 + 1`. There is `C ≥ 0` such that for
`0 ≤ m ≤ n`, `ν ≥ 0` and solutions `x, y` on `[0, T]` of the truncated equations at level `n` with
data `x(0) = P_n b`, `y(0) = P_m b` and `‖x‖_{Hˢ}, ‖y‖_{Hˢ} ≤ R`, on `[0, T]`, with
`δ = ‖b - P_m b‖_{Hˢ}`,

`‖x(t) - y(t)‖ ≤ (δ + C T (δ e^{CRT})^{1/s} (2R)^{(s-1)/s} ‖b‖ e^{CRT}) e^{CRT}`.

This is the bound of Bona and Smith: `y` is smoother, `‖P_m b‖_{H^{s+1}} ≤ (1 + m²)^{1/2} ‖b‖`,
but its data are closer to those of `x` in `L²`, `‖P_n b - P_m b‖_{L²} ≤ (1 + m²)^{-s/2} δ`, and
the two powers of `1 + m²` cancel. -/
theorem exists_norm_sub_le_of_isTruncatedNavierStokesSolution_truncationCLM
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν m n T R : ℝ} {b : H^{s}(E, E_ℂ)} {x y : ℝ → H^{s}(E, E_ℂ)}, 0 ≤ ν →
      0 ≤ m → m ≤ n → IsTruncatedNavierStokesSolution (by linarith) ν n T x →
      IsTruncatedNavierStokesSolution (by linarith) ν n T y → x 0 = truncationCLM n s s b →
      y 0 = truncationCLM m s s b → (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R ∧ ‖y t‖ ≤ R) →
      ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ (‖b - truncationCLM m s s b‖ + C * T *
        ((‖b - truncationCLM m s s b‖ * Real.exp (C * R * T)) ^ (1 / s) *
          (2 * R) ^ ((s - 1) / s) * (‖b‖ * Real.exp (C * R * T)))) * Real.exp (C * R * T) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs0
  have hpos : 0 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  obtain ⟨C, hC, hA⟩ := exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution hs
  refine ⟨C, hC, fun {ν m n T R b x y} hν hm hmn hx hy hx0 hy0 hR t ht ↦ ?_⟩
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 ⟨le_rfl, hT0⟩).1
  set δ := ‖b - truncationCLM m s s b‖
  have ha : 0 < 1 + m ^ 2 := by positivity
  have hL : ‖truncationCLM n (s + 1) s (y 0)‖ ≤ (1 + m ^ 2) ^ (1 / 2 : ℝ) * ‖b‖ := by
    simpa only [hy0, add_sub_cancel_left] using
      norm_truncationCLM_truncationCLM_le_of_le hmn (by linarith : s ≤ s + 1) b
  have hK : ‖inclusion h0 (x 0 - y 0)‖ ≤ (1 + m ^ 2) ^ (-s / 2) * δ := by
    have h₁ := norm_inclusion_truncationCLM_sub_truncationCLM_le h0 hm hmn b
    rw [zero_sub] at h₁
    rwa [hx0, hy0]
  have hd : ‖x 0 - y 0‖ ≤ δ := by
    rw [hx0, hy0, ← truncationCLM_truncationCLM_of_le (r := s) (s := s) hmn b, ← map_sub]
    exact norm_truncationCLM_apply_le_of_le (le_refl s) n _
  -- The two powers of `1 + m²` cancel.
  have hcancel {X Y Z : ℝ} (hX : 0 ≤ X) : ((1 + m ^ 2) ^ (-s / 2) * X) ^ (1 / s) * Z *
      ((1 + m ^ 2) ^ (1 / 2 : ℝ) * Y) = X ^ (1 / s) * Z * Y := by
    have he : -s / 2 * (1 / s) = -(1 / 2) := by field_simp
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) hX, ← Real.rpow_mul ha.le, he,
      Real.rpow_neg ha.le]
    have h : (1 + m ^ 2) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    calc _ = X ^ (1 / s) * Z * Y *
          (((1 + m ^ 2) ^ (1 / 2 : ℝ))⁻¹ * (1 + m ^ 2) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ h, mul_one]
  refine (hA hν hx hy hR hL t ht).trans (mul_le_mul_of_nonneg_right (add_le_add hd
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) (Real.exp_pos _).le)
  rw [← hcancel (by positivity : 0 ≤ δ * Real.exp (C * R * T)),
    mul_assoc ((1 + m ^ 2) ^ (1 / 2 : ℝ))]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (by positivity) ?_ (by positivity)) (Real.rpow_nonneg (by linarith) _)) (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

/-! ### The Cauchy property -/

/-- The solutions of the truncated equations at every level `n` with the smoother data `P_m b`,
`m ≤ n`. -/
private theorem exists_isTruncatedNavierStokesSolution_truncationCLM
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) {C : ℝ} (hC : 0 ≤ C)
    (hex : ∀ {ν : ℝ}, 0 ≤ ν → ∀ (N : ℝ) {u₀ : H^{s}(E, E_ℂ)},
      truncatedSolenoidalRealProjectionCLM N s u₀ = u₀ → ∀ {T : ℝ}, 2 * C * T * ‖u₀‖ ≤ 1 →
        ∃ u : ℝ → H^{s}(E, E_ℂ), u 0 = u₀ ∧ IsTruncatedNavierStokesSolution (by linarith) ν N T u ∧
          ∀ t ∈ Icc 0 T, ‖u t‖ ≤ ‖u₀‖ / (1 - C * t * ‖u₀‖) ∧ ‖u t‖ ≤ 2 * ‖u₀‖)
    {ν T : ℝ} {b : H^{s}(E, E_ℂ)} (hν : 0 ≤ ν) (hP : lerayProjectionCLM s b = b)
    (hc : complexConjCLM E s b = b) (hT : 2 * C * T * ‖b‖ ≤ 1) :
    ∃ v : ℕ → ℕ → ℝ → H^{s}(E, E_ℂ), (∀ n m : ℕ, m ≤ n → v n m 0 = truncationCLM m s s b) ∧
      (∀ n m : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (v n m)) ∧
      ∀ n m : ℕ, ∀ t ∈ Icc 0 T, ‖v n m t‖ ≤ 2 * ‖b‖ := by
  have hS (m : ℕ) : truncatedSolenoidalRealProjectionCLM m s (truncationCLM m s s b) =
      truncationCLM m s s b := by
    rw [← truncatedSolenoidalRealProjectionCLM_eq_truncationCLM hP hc,
      truncatedSolenoidalRealProjectionCLM_truncatedSolenoidalRealProjectionCLM]
  have hd (n m : ℕ) :
      ‖truncatedSolenoidalRealProjectionCLM n s (truncationCLM m s s b)‖ ≤ ‖b‖ :=
    (norm_truncatedSolenoidalRealProjectionCLM_apply_le _ _).trans
      (norm_truncationCLM_apply_le_of_le le_rfl _ _)
  choose v hv0 hv hvb using fun n m : ℕ ↦ hex hν n
    (truncatedSolenoidalRealProjectionCLM_truncatedSolenoidalRealProjectionCLM n
      (truncationCLM m s s b)) (two_mul_mul_mul_le_one_of_le hC le_rfl (norm_nonneg _) (hd n m) hT)
  refine ⟨v, fun n m hmn ↦ ?_, hv, fun n m t ht ↦ (hvb n m t ht).2.trans (by linarith [hd n m])⟩
  rw [hv0, truncatedSolenoidalRealProjectionCLM_eq_of_le (by exact_mod_cast hmn) (hS m)]

/-- **The truncated solutions form a Cauchy sequence in `C([0, T]; Hˢ)`.** Let `s > d / 2 + 1`
and let `C` be the constant of the Riccati bound (`TauCeti.exists_isTruncatedNavierStokesSolution`).
For `ν ≥ 0`, a real solenoidal field `b ∈ Hˢ` and `2 C T ‖b‖ ≤ 1`, solutions `u n` on `[0, T]` of
the truncated equations at the levels `n` with data `P_n b` and `‖u n‖ ≤ 2 ‖b‖` are uniformly
Cauchy on `[0, T]`.

This is the argument of Bona and Smith: `u n` is close to the solution at level `n` with the
smoother data `P_m b`, uniformly in `n ≥ m`
(`TauCeti.exists_norm_sub_le_of_isTruncatedNavierStokesSolution_truncationCLM`), and for fixed
`m` these converge as `n → ∞`
(`TauCeti.exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution_of_le`). -/
theorem exists_uniformCauchySeqOn_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν T : ℝ} {b : H^{s}(E, E_ℂ)} {u : ℕ → ℝ → H^{s}(E, E_ℂ)}, 0 ≤ ν →
      lerayProjectionCLM s b = b → complexConjCLM E s b = b → 2 * C * T * ‖b‖ ≤ 1 →
      (∀ n : ℕ, u n 0 = truncationCLM n s s b) →
      (∀ n : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (u n)) →
      (∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ 2 * ‖b‖) → UniformCauchySeqOn u atTop (Icc 0 T) := by
  have hpos : 0 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  obtain ⟨C₀, hC₀, hex⟩ := exists_isTruncatedNavierStokesSolution hs
  obtain ⟨CA, -, hA⟩ := exists_norm_sub_le_of_isTruncatedNavierStokesSolution_truncationCLM hs
  obtain ⟨CB, -, hB⟩ := exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution_of_le hs
  refine ⟨C₀, hC₀, fun {ν T b u} hν hP hc hT hu0 hu hub ↦ ?_⟩
  obtain ⟨v, hv0, hv, hvb⟩ :=
    exists_isTruncatedNavierStokesSolution_truncationCLM hs hC₀ hex hν hP hc hT
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hδ := tendsto_norm_sub_truncationCLM_self b
  -- The Bona–Smith bound tends to `0` with `δ`.
  set e := Real.exp (CA * (2 * ‖b‖) * T)
  have h₀ := (((continuous_mul_const e).tendsto' 0 0 (zero_mul e)).comp hδ).rpow_const_nhds_zero
    (one_div_pos.2 hpos)
  obtain ⟨m₀, hm₀⟩ := (((hδ.add (((h₀.mul_const ((2 * (2 * ‖b‖)) ^ ((s - 1) / s))).mul_const
    (‖b‖ * e)).const_mul (CA * T))).mul_const e).eventually
      (gt_mem_nhds (by simpa using div_pos hε three_pos : _ < ε / 3))).exists
  have hAn (n : ℕ) (hn : m₀ ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖u n t - v n m₀ t‖ < ε / 3 :=
    (hA hν (Nat.cast_nonneg _) (by exact_mod_cast hn) (hu n) (hv n m₀) (hu0 n) (hv0 n m₀ hn)
      (fun τ hτ ↦ ⟨hub n τ hτ, hvb n m₀ τ hτ⟩) t ht).trans_lt hm₀
  set L := (1 + (m₀ : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖b‖
  have hL (n : ℕ) (hn : m₀ ≤ n) : ‖truncationCLM n (s + 1) s (v n m₀ 0)‖ ≤ L := by
    simpa only [hv0 n m₀ hn, add_sub_cancel_left] using norm_truncationCLM_truncationCLM_le_of_le
      (by exact_mod_cast hn : (m₀ : ℝ) ≤ n) (by linarith : s ≤ s + 1) b
  have h₁ : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-s / 2)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using (Real.tendsto_one_add_sq_rpow_neg_atTop
      (by positivity : 0 < s / 2)).comp tendsto_natCast_atTop_atTop
  set K := CB * (2 * ‖b‖) * L * T * Real.exp (CB * (2 * ‖b‖) * T)
  have h₂ := (((continuous_mul_const K).tendsto' 0 0 (zero_mul K)).comp h₁).rpow_const_nhds_zero
    (by positivity : 0 < 1 / (s + 1))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((h₂.mul_const
    ((2 * L * Real.exp (CB * (2 * ‖b‖) * T)) ^ (s / (s + 1)))).eventually
      (gt_mem_nhds (by simpa using div_pos hε three_pos : _ < ε / 3)))
  refine ⟨max m₀ N₁, fun n hn n' hn' t ht ↦ ?_⟩
  wlog hnn : n ≤ n' generalizing n n'
  · rw [dist_comm]
    exact this n' hn' n hn (le_of_not_ge hnn)
  have hBn : ‖v n m₀ t - v n' m₀ t‖ < ε / 3 :=
    (hB hν (Nat.cast_nonneg _) (by exact_mod_cast hnn) (hv n m₀) (hv n' m₀)
      (by rw [hv0 n m₀ (le_of_max_le_left hn), hv0 n' m₀ (le_of_max_le_left hn')])
      (fun τ hτ ↦ ⟨hvb n m₀ τ hτ, hvb n' m₀ τ hτ⟩) (hL n (le_of_max_le_left hn)) t ht).trans_lt
        (hN₁ n (le_of_max_le_right hn))
  rw [dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub (u n t) (v n m₀ t) (u n' t),
    norm_sub_le_norm_sub_add_norm_sub (v n m₀ t) (v n' m₀ t) (u n' t),
    norm_sub_rev (v n' m₀ t) (u n' t), hAn n (le_of_max_le_left hn) t ht,
    hAn n' (le_of_max_le_left hn') t ht]

/-! ### Convergence in `L²` under an `Hˢ` bound -/

/-- **The `L²` distance of truncated solutions bounded in `Hˢ`.** Let `s > d / 2 + 1`. There is
`C ≥ 0` such that for `ν ≥ 0`, `0 ≤ n ≤ n'` and solutions `x, y` on `[0, T]` of the truncated
equations at levels `n` and `n'` with `‖x‖_{Hˢ}, ‖y‖_{Hˢ} ≤ R`, on `[0, T]`

`‖x(t) - y(t)‖_{L²} ≤ (‖x(0) - y(0)‖_{L²} + C R² (1 + n²)^{(1-s)/2} t) e^{C R t}`.

Only `Hˢ` bounds are used: the lift `P_n x ∈ H^{s+1}` in the convective term costs
`(1 + n²)^{1/2}`, and the frequencies of that term above `n` gain `(1 + n²)^{-s/2}` in `L²`. -/
theorem exists_norm_inclusion_sub_le_of_isTruncatedNavierStokesSolution_of_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν n n' T R : ℝ} {x y : ℝ → H^{s}(E, E_ℂ)}, 0 ≤ ν → 0 ≤ n → n ≤ n' →
      IsTruncatedNavierStokesSolution (by linarith) ν n T x →
      IsTruncatedNavierStokesSolution (by linarith) ν n' T y →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R ∧ ‖y t‖ ≤ R) → ∀ t ∈ Icc 0 T,
        ‖inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (x t - y t)‖ ≤
          (‖inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (x 0 - y 0)‖ +
            C * R ^ 2 * (1 + n ^ 2) ^ ((1 - s) / 2) * t) * Real.exp (C * R * t) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨C, hC, hD⟩ := exists_norm_inclusion_sub_le_of_isTruncatedNavierStokesSolution hs
  set B := ‖convectiveCLM (E := E) hs0‖
  have hB : 0 ≤ B := norm_nonneg (convectiveCLM (E := E) hs0)
  refine ⟨C + B, by positivity, fun {ν n n' T R x y} hν hn hnn hx hy hR t ht ↦ ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR t ht).1
  have ht0 : 0 ≤ t := ht.1
  have hρ : (1 + n ^ 2) ^ (-s / 2) * (B * R * ((1 + n ^ 2) ^ (1 / 2 : ℝ) * R)) =
      B * R ^ 2 * (1 + n ^ 2) ^ ((1 - s) / 2) := by
    -- Split the exponent so that the gain `(1 + n²)^{-s/2}` and the cost `(1 + n²)^{1/2}`
    -- combine.
    have hexp : (1 - s) / 2 = -s / 2 + 1 / 2 := by ring
    rw [hexp, Real.rpow_add (by positivity)]
    ring
  have h := hD (ν' := ν) hν hnn hx hy (fun τ hτ ↦ (hR τ hτ).2) (fun τ hτ ↦
    (norm_truncationCLM_sub_truncationCLM_convectiveCLM_le hs hn hnn hR0 (hR τ hτ).1
      ((norm_truncationCLM_apply_le (by linarith : s ≤ s + 1) n (x τ)).trans (by
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (hR τ hτ).1 (by positivity)))).trans_eq hρ) t ht
  refine h.trans ?_
  gcongr <;> linarith

/-- **Convergence of the truncated solutions in `C([0, T]; L²)`.** Let `s > d / 2 + 1` and
`ν ≥ 0`. If, for every `n : ℕ`, `u n` solves the truncated equations at level `n` on `[0, T]`, all
of them are bounded by `R` in `Hˢ`, and their data `u n 0` converge in `L²` to `w₀`, then they
converge in `L²`, uniformly on `[0, T]`, to a continuous path `w` with `w 0 = w₀`.

Neither `T` nor the data are required to be small, in contrast to
`TauCeti.exists_uniformCauchySeqOn_of_isTruncatedNavierStokesSolution`, which gives convergence in
`Hˢ`. -/
theorem exists_tendstoUniformlyOn_inclusionLp_of_isTruncatedNavierStokesSolution_of_tendsto
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) {ν T R : ℝ} (hν : 0 ≤ ν)
    {u : ℕ → ℝ → H^{s}(E, E_ℂ)}
    (hu : ∀ n : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (u n))
    {w₀ : Lp E_ℂ 2 (volume : Measure E)}
    (hu₀ : Tendsto (fun n ↦ inclusionLp (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
      (u n 0)) atTop (𝓝 w₀))
    (hR : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ R) :
    ∃ w : ℝ → Lp E_ℂ 2 (volume : Measure E), ContinuousOn w (Icc 0 T) ∧ w 0 = w₀ ∧
      TendstoUniformlyOn
        (fun n t ↦ inclusionLp (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (u n t)) w
        atTop (Icc 0 T) := by
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul (E := E) (by linarith)
  have hs1 : 1 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  obtain ⟨C, hC, hD⟩ := exists_norm_inclusion_sub_le_of_isTruncatedNavierStokesSolution_of_le hs
  set L := inclusionLp (E := E) (G := E_ℂ) (p := 2) h0
  -- The `L²` distance of `u n` and `u m` is at most `δ (n, m)`, and `δ → 0`.
  set c : ℕ → ℝ := fun n ↦ C * R ^ 2 * (1 + (n : ℝ) ^ 2) ^ (-((s - 1) / 2)) * T
  set δ : ℕ × ℕ → ℝ := fun p ↦
    (dist (L (u p.1 0)) (L (u p.2 0)) + c p.1 + c p.2) * Real.exp (C * R * T)
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa using (((Real.tendsto_one_add_sq_rpow_neg_atTop (by linarith : 0 < (s - 1) / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul (C * R ^ 2)).mul_const T
  have hδ : Tendsto δ (atTop ×ˢ atTop) (𝓝 0) := by
    have h := cauchySeq_iff_tendsto_dist_atTop_0.1 hu₀.cauchySeq
    rw [← prod_atTop_atTop_eq] at h
    simpa using (((h.add (hc.comp tendsto_fst)).add (hc.comp tendsto_snd)).mul_const
      (Real.exp (C * R * T)))
  have hdist {n m : ℕ} (hnm : n ≤ m) {t : ℝ} (ht : t ∈ Icc 0 T) :
      dist (L (u n t)) (L (u m t)) ≤
        (dist (L (u n 0)) (L (u m 0)) + c n) * Real.exp (C * R * T) := by
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR n t ht)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub L, ← map_sub L]
    simp only [L, ← toLp_inclusion, norm_toLp_eq]
    refine (hD hν (Nat.cast_nonneg n) (Nat.cast_le.2 hnm) (hu n) (hu m)
      (fun τ hτ ↦ ⟨hR n τ hτ, hR m τ hτ⟩) t ht).trans ?_
    obtain ⟨ht0, htT⟩ := ht
    have hT0 := ht0.trans htT
    -- `c` is written with the exponent `-((s - 1) / 2)` of
    -- `Real.tendsto_one_add_sq_rpow_neg_atTop`, `hD` with `(1 - s) / 2`.
    have hexp : (1 - s) / 2 = -((s - 1) / 2) := by ring
    simp only [c, hexp]
    gcongr
  have hdist' {n m : ℕ} {t : ℝ} (ht : t ∈ Icc 0 T) : dist (L (u n t)) (L (u m t)) ≤ δ (n, m) := by
    have hc0 (k : ℕ) : 0 ≤ c k := by
      have hT0 : 0 ≤ T := ht.1.trans ht.2
      positivity
    rcases le_total n m with hnm | hmn
    · exact (hdist hnm ht).trans
        (mul_le_mul_of_nonneg_right (by linarith [hc0 m]) (Real.exp_pos _).le)
    · rw [dist_comm]
      refine (hdist hmn ht).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      rw [dist_comm]
      linarith [hc0 n]
  have hcauchy : UniformCauchySeqOn (fun n t ↦ L (u n t)) atTop (Icc 0 T) :=
    uniformCauchySeqOn_of_dist_le hδ (.of_forall fun p t ht ↦ hdist' ht)
  set w : ℝ → Lp E_ℂ 2 (volume : Measure E) := fun t ↦ limUnder atTop fun n ↦ L (u n t)
  have hunif := hcauchy.tendstoUniformlyOn_of_tendsto (f := w) fun t ht ↦
    (hcauchy.cauchySeq ht).tendsto_limUnder
  refine ⟨w, hunif.continuousOn (Frequently.of_forall fun n ↦ ?_), hu₀.limUnder_eq, hunif⟩
  exact L.continuous.comp_continuousOn fun t ht ↦ ((hu n).hasDerivWithinAt t ht).continuousWithinAt

/-- **Convergence of the truncated solutions in `C([0, T]; L²)`** for the data `S_n u₀`. Let
`s > d / 2 + 1`, `ν ≥ 0` and `u₀ ∈ Hˢ`. If, for every `n : ℕ`, `u n` solves the truncated equations
at level `n` on `[0, T]` with data `S_n u₀`, and all of them are bounded by `R` in `Hˢ`, then they
converge in `L²`, uniformly on `[0, T]`, to a continuous path `w` with `w 0 = ℙ (Re u₀)`, the real
solenoidal part of `u₀`. -/
theorem exists_tendstoUniformlyOn_inclusionLp_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) {ν T R : ℝ} (hν : 0 ≤ ν) (u₀ : H^{s}(E, E_ℂ))
    {u : ℕ → ℝ → H^{s}(E, E_ℂ)}
    (hu : ∀ n : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (u n))
    (hu₀ : ∀ n : ℕ, u n 0 = truncatedSolenoidalRealProjectionCLM n s u₀)
    (hR : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ R) :
    ∃ w : ℝ → Lp E_ℂ 2 (volume : Measure E), ContinuousOn w (Icc 0 T) ∧
      w 0 = inclusionLp (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
        (lerayProjectionCLM s (complexRealPartCLM E s u₀)) ∧
      TendstoUniformlyOn
        (fun n t ↦ inclusionLp (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (u n t)) w
        atTop (Icc 0 T) := by
  refine exists_tendstoUniformlyOn_inclusionLp_of_isTruncatedNavierStokesSolution_of_tendsto hs hν
    hu ?_ hR
  -- The data `S_n u₀ = P_n ℙ (Re u₀)` converge to `ℙ (Re u₀)`.
  simp only [hu₀, truncatedSolenoidalRealProjectionCLM_apply]
  exact ((inclusionLp _).continuous.tendsto _).comp (tendsto_truncationCLM_self _)

/-! ### Continuous dependence on the data -/

/-- The middle term of the continuity estimate: solutions at the same level with the smoother
data `P_m b'` and `P_m b`. -/
private theorem norm_sub_lt_of_bonaSmith (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) {CL : ℝ}
    (hCL : 0 ≤ CL)
    (hL : ∀ {ν N T R L : ℝ} {x y : ℝ → H^{s}(E, E_ℂ)}, 0 ≤ ν →
      IsTruncatedNavierStokesSolution (by linarith) ν N T x →
      IsTruncatedNavierStokesSolution (by linarith) ν N T y →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R ∧ ‖y t‖ ≤ R) → ‖truncationCLM N (s + 1) s (y 0)‖ ≤ L →
      ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ (‖x 0 - y 0‖ + CL * T *
        ((‖inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (x 0 - y 0)‖ *
          Real.exp (CL * R * T)) ^ (1 / s) * (2 * R) ^ ((s - 1) / s) *
            (L * Real.exp (CL * R * T)))) * Real.exp (CL * R * T))
    {ν T R η ε : ℝ} {b b' : H^{s}(E, E_ℂ)} {v v' : ℕ → ℕ → ℝ → H^{s}(E, E_ℂ)} {m n : ℕ}
    (hν : 0 ≤ ν) (hn : m ≤ n)
    (hv : ∀ n m : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (v n m))
    (hv' : ∀ n m : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (v' n m))
    (hv0 : ∀ n m : ℕ, m ≤ n → v n m 0 = truncationCLM m s s b)
    (hv0' : ∀ n m : ℕ, m ≤ n → v' n m 0 = truncationCLM m s s b')
    (hvb : ∀ n m : ℕ, ∀ t ∈ Icc 0 T, ‖v n m t‖ ≤ 2 * ‖b‖)
    (hvb' : ∀ n m : ℕ, ∀ t ∈ Icc 0 T, ‖v' n m t‖ ≤ 2 * ‖b'‖)
    (hR : ∀ (w : ℝ → H^{s}(E, E_ℂ)) (c : H^{s}(E, E_ℂ)), ‖c‖ ≤ ‖b‖ + 1 →
      (∀ τ ∈ Icc 0 T, ‖w τ‖ ≤ 2 * ‖c‖) → ∀ τ ∈ Icc 0 T, ‖w τ‖ ≤ R) (hbb : ‖b'‖ ≤ ‖b‖ + 1)
    (hh : ∀ δ : ℝ, 0 ≤ δ → δ < η → (δ + CL * T * ((δ * Real.exp (CL * R * T)) ^ (1 / s) *
      (2 * R) ^ ((s - 1) / s) * ((1 + (m : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖b‖ *
        Real.exp (CL * R * T)))) * Real.exp (CL * R * T) < ε)
    (hb' : ‖b' - b‖ < η) : ∀ t ∈ Icc 0 T, ‖v' n m t - v n m t‖ < ε := by
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul (E := E) (by linarith)
  intro t ht
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hLb : ‖truncationCLM n (s + 1) s (v n m 0)‖ ≤ (1 + (m : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖b‖ := by
    simpa only [hv0 n m hn, add_sub_cancel_left] using
      norm_truncationCLM_truncationCLM_le_of_le hmn (by linarith : s ≤ s + 1) b
  have hd : v' n m 0 - v n m 0 = truncationCLM m s s (b' - b) := by
    rw [hv0 n m hn, hv0' n m hn, map_sub]
  have hd₁ : ‖v' n m 0 - v n m 0‖ ≤ ‖b' - b‖ := by
    rw [hd]
    exact norm_truncationCLM_apply_le_of_le le_rfl _ _
  have hd₂ : ‖inclusion h0 (v' n m 0 - v n m 0)‖ ≤ ‖b' - b‖ :=
    (norm_inclusion_apply_le _ _).trans hd₁
  refine (hL hν (hv' n m) (hv n m) (fun τ hτ ↦ ⟨hR _ b' hbb (hvb' n m) τ hτ,
    hR _ b (by linarith) (hvb n m) τ hτ⟩) hLb t ht).trans_lt
      (lt_of_le_of_lt ?_ (hh _ (norm_nonneg _) hb'))
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ b (by linarith) (hvb n m) t ht)
  gcongr

/-- **Continuity of the truncated solution maps, uniformly in the level.** Let `s > d / 2 + 1`
and let `C` be the constant of the Riccati bound. Let `u n` be solutions on `[0, T]` of the
truncated equations at the levels `n` with data `P_n b`, for a real solenoidal `b ∈ Hˢ` with
`2 C T ‖b‖ ≤ 1`, and `‖u n‖ ≤ 2 ‖b‖`. For every `ε > 0` there are `η > 0` and `m` such that, if
`u' n` are such solutions with data `P_n b'` for a real solenoidal `b'` with
`2 C T ‖b'‖ ≤ 1` and `‖b' - b‖ < η`, then `‖u' n(t) - u n(t)‖ < ε` for all `n ≥ m` and
`t ∈ [0, T]`. The proof compares both with the solutions with the smoother data `P_m b'` and
`P_m b`. -/
theorem exists_norm_sub_lt_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν T : ℝ} {b : H^{s}(E, E_ℂ)} {u : ℕ → ℝ → H^{s}(E, E_ℂ)}, 0 ≤ ν →
      lerayProjectionCLM s b = b → complexConjCLM E s b = b → 2 * C * T * ‖b‖ ≤ 1 →
      (∀ n : ℕ, u n 0 = truncationCLM n s s b) →
      (∀ n : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (u n)) →
      (∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ 2 * ‖b‖) → ∀ ε, 0 < ε → ∃ η, 0 < η ∧ ∃ m : ℕ,
        ∀ {b' : H^{s}(E, E_ℂ)} {u' : ℕ → ℝ → H^{s}(E, E_ℂ)}, lerayProjectionCLM s b' = b' →
          complexConjCLM E s b' = b' → 2 * C * T * ‖b'‖ ≤ 1 → ‖b' - b‖ < η →
          (∀ n : ℕ, u' n 0 = truncationCLM n s s b') →
          (∀ n : ℕ, IsTruncatedNavierStokesSolution (by linarith) ν n T (u' n)) →
          (∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖u' n t‖ ≤ 2 * ‖b'‖) →
          ∀ n : ℕ, m ≤ n → ∀ t ∈ Icc 0 T, ‖u' n t - u n t‖ < ε := by
  have hpos : 0 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  obtain ⟨C₀, hC₀, hex⟩ := exists_isTruncatedNavierStokesSolution hs
  obtain ⟨CA, hCA, hA⟩ := exists_norm_sub_le_of_isTruncatedNavierStokesSolution_truncationCLM hs
  obtain ⟨CL, hCL, hL⟩ := exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution hs
  refine ⟨C₀, hC₀, fun {ν T b u} hν hP hc hT hu0 hu hub ε hε ↦ ?_⟩
  obtain ⟨v, hv0, hv, hvb⟩ :=
    exists_isTruncatedNavierStokesSolution_truncationCLM hs hC₀ hex hν hP hc hT
  set R := 2 * (‖b‖ + 1)
  -- The Bona–Smith bound is small for small `δ ≥ 0`.
  have hsmall (C e Q B : ℝ) : ∃ η, 0 < η ∧ ∀ δ : ℝ, 0 ≤ δ → δ < η →
      (δ + C * T * ((δ * e) ^ (1 / s) * Q * (B * e))) * e < ε / 3 := by
    have h₀ := ((continuous_mul_const e).tendsto' 0 0 (zero_mul e)).rpow_const_nhds_zero
      (one_div_pos.2 hpos)
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (((tendsto_id.add
      (((h₀.mul_const Q).mul_const (B * e)).const_mul (C * T))).mul_const e).eventually
        (gt_mem_nhds (by simpa using div_pos hε three_pos : _ < ε / 3)))
    exact ⟨η, hη, fun δ hδ hδη ↦ h (by rwa [Real.dist_0_eq_abs, abs_of_nonneg hδ])⟩
  obtain ⟨η₁, hη₁, hg⟩ := hsmall CA (Real.exp (CA * R * T)) ((2 * R) ^ ((s - 1) / s)) (‖b‖ + 1)
  have hδ := tendsto_norm_sub_truncationCLM_self b
  obtain ⟨m, hm⟩ := (hδ.eventually (gt_mem_nhds (half_pos hη₁))).exists
  obtain ⟨η₂, hη₂, hh⟩ := hsmall CL (Real.exp (CL * R * T)) ((2 * R) ^ ((s - 1) / s))
    ((1 + (m : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖b‖)
  refine ⟨min 1 (min (η₁ / 4) η₂), by positivity, m,
    fun {b' u'} hP' hc' hT' hb' hu0' hu' hub' n hn t ht ↦ ?_⟩
  obtain ⟨v', hv0', hv', hvb'⟩ :=
    exists_isTruncatedNavierStokesSolution_truncationCLM hs hC₀ hex hν hP' hc' hT'
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hbb : ‖b'‖ ≤ ‖b‖ + 1 := by
    linarith [norm_sub_norm_le b' b, min_le_left 1 (min (η₁ / 4) η₂)]
  have hR (w : ℝ → H^{s}(E, E_ℂ)) (c : H^{s}(E, E_ℂ)) (hc : ‖c‖ ≤ ‖b‖ + 1)
      (hw : ∀ τ ∈ Icc 0 T, ‖w τ‖ ≤ 2 * ‖c‖) (τ : ℝ) (hτ : τ ∈ Icc 0 T) : ‖w τ‖ ≤ R :=
    (hw τ hτ).trans (by linarith)
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
  have e₁ : ‖u' n t - v' n m t‖ < ε / 3 := by
    refine (hA hν (Nat.cast_nonneg _) hmn (hu' n) (hv' n m) (hu0' n) (hv0' n m hn)
      (fun τ hτ ↦ ⟨hR _ b' hbb (hub' n) τ hτ, hR _ b' hbb (hvb' n m) τ hτ⟩) t ht).trans_lt ?_
    refine lt_of_le_of_lt ?_ (hg ‖b' - truncationCLM m s s b'‖ (norm_nonneg _) ?_)
    · gcongr
    · linarith [norm_sub_truncationCLM_le (m : ℝ) b b', min_le_right 1 (min (η₁ / 4) η₂),
        min_le_left (η₁ / 4) η₂]
  have e₃ : ‖u n t - v n m t‖ < ε / 3 := by
    refine (hA hν (Nat.cast_nonneg _) hmn (hu n) (hv n m) (hu0 n) (hv0 n m hn)
      (fun τ hτ ↦ ⟨hR _ b (by linarith) (hub n) τ hτ, hR _ b (by linarith) (hvb n m) τ hτ⟩)
        t ht).trans_lt ?_
    exact lt_of_le_of_lt (by gcongr; linarith)
      (hg ‖b - truncationCLM m s s b‖ (norm_nonneg _) (by linarith))
  have e₂ := norm_sub_lt_of_bonaSmith hs hCL hL hν hn hv hv' hv0 hv0' hvb hvb' hR hbb hh
    (lt_of_lt_of_le hb' ((min_le_right _ _).trans (min_le_right _ _))) t ht
  linarith [norm_sub_le_norm_sub_add_norm_sub (u' n t) (v' n m t) (v n m t),
    norm_sub_le_norm_sub_add_norm_sub (u' n t) (v n m t) (u n t), norm_sub_rev (v n m t) (u n t)]

end TauCeti
