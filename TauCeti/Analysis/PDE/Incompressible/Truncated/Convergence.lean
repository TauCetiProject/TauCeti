/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Truncated.Stability
import TauCeti.Analysis.Sobolev.BesselPotential.Ehrling

/-!
# Convergence of the Fourier-truncated Navier–Stokes equations

Let `s > d / 2 + 1`, `ν ≥ 0` and `b ∈ Hˢ` real solenoidal with `2 C T ‖b‖ ≤ 1`, `C` the constant
of the Riccati bound (`TauCeti.exists_isTruncatedNavierStokesSolution`). The solutions `u n` of
the Fourier-truncated Navier–Stokes equations at the levels `n` with data `P_n b` are a Cauchy
sequence in `C([0, T]; Hˢ)`
(`TauCeti.uniformCauchySeqOn_of_isTruncatedNavierStokesSolution`), and the modulus is uniform in
the data near `b` (`TauCeti.exists_norm_sub_lt_of_isTruncatedNavierStokesSolution`).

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

## Main declarations

* `TauCeti.exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution`: `Hˢ` stability at one
  level with the `H^{s-1}` distance interpolated between `L²` and `Hˢ`.
* `TauCeti.exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution_of_le`: two levels, the same
  data.
* `TauCeti.exists_norm_sub_le_of_isTruncatedNavierStokesSolution_truncationCLM`: the Bona–Smith
  comparison with the smoother data `P_m b`.
* `TauCeti.uniformCauchySeqOn_of_isTruncatedNavierStokesSolution`: the Cauchy property.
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

/-- The interpolation inequality `‖e‖_{H^{s-1}} ≤ ‖e‖_{L²}^{1/s} ‖e‖_{Hˢ}^{(s-1)/s}`, `s ≥ 1`. -/
private theorem norm_inclusion_sub_one_le (hs : 1 ≤ s) (e : H^{s}(E, E_ℂ)) :
    ‖inclusion (by linarith : s - 1 ≤ s) e‖ ≤
      ‖inclusion (by linarith : (0 : ℝ) ≤ s) e‖ ^ (1 / s) * ‖e‖ ^ ((s - 1) / s) := by
  have hs0 : 0 < s := by linarith
  have h := norm_inclusion_le_norm_inclusion_rpow_mul_norm_rpow (r := 0) (t := s - 1)
    (θ := (s - 1) / s) (by linarith) (by linarith)
    ⟨div_nonneg (by linarith) hs0.le, (div_le_one hs0).2 (by linarith)⟩ (by field_simp; ring) e
  rwa [show 1 - (s - 1) / s = 1 / s by field_simp; ring] at h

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
    refine (norm_inclusion_sub_one_le h1 _).trans (mul_le_mul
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
  rw [hz, hz0, show 1 - s / (s + 1) = 1 / (s + 1) by field_simp; ring] at h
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
  refine (norm_truncationCLM_sub_truncationCLM_le h0 hn hnn _).trans
    (mul_le_mul_of_nonneg_left ((norm_lerayProjectionCLM_apply_le _).trans
      (((convectiveCLM hs0).le_opNorm₂ _ _).trans ?_)) (by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hR (convectiveCLM hs0).opNorm_nonneg) hK
    (norm_nonneg _) (mul_nonneg (convectiveCLM hs0).opNorm_nonneg hR0)

/-- The arithmetic of `TauCeti.exists_norm_sub_le_rpow_of_isTruncatedNavierStokesSolution_of_le`. -/
private theorem mul_mul_exp_le {a B CD CP R L T t : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hCD : 0 ≤ CD)
    (hCP : 0 ≤ CP) (hR : 0 ≤ R) (hL : 0 ≤ L) (ht : t ∈ Icc 0 T) :
    a * (B * R * (L * Real.exp (CP * R * T))) * t * Real.exp (CD * R * t) ≤
      a * ((CD + CP + B) * R * L * T * Real.exp ((CD + CP + B) * R * T)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hexp : Real.exp (CP * R * T) * Real.exp (CD * R * t) ≤ Real.exp ((CD + CP + B) * R * T) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hCD hR), mul_nonneg (mul_nonneg hB hR) hT]
  have h₃ : B * R * L * t ≤ (CD + CP + B) * R * L * T := mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hR) hL) ht.2 ht.1 (by positivity)
  calc _ = a * (B * R * L * t * (Real.exp (CP * R * T) * Real.exp (CD * R * t))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h₃ hexp (by positivity) (by positivity)) ha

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
  have hD'' : ‖inclusion h0 (x t - y t)‖ ≤
      (1 + n ^ 2) ^ (-s / 2) * (C * R * L * T * Real.exp (C * R * T)) :=
    hD'.trans (mul_mul_exp_le (by positivity) (convectiveCLM hs0).opNorm_nonneg hCD hCP hR0 hL0
      ht)
  have hsum : ‖truncationCLM n (s + 1) s (x t)‖ + ‖truncationCLM n' (s + 1) s (y t)‖ ≤
      2 * L * Real.exp (C * R * T) := by
    have : L * Real.exp (CP * R * T) ≤ L * Real.exp (C * R * T) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by
        gcongr
        rw [hCd]
        linarith [norm_nonneg (convectiveCLM (E := E) hs0)])) hL0
    linarith [hPx t ht, hPy t ht]
  refine (norm_sub_le_rpow_of_le h0 hnn (hx.truncatedSolenoidalRealProjectionCLM_eq t ht)
    (hy.truncatedSolenoidalRealProjectionCLM_eq t ht)).trans (mul_le_mul
      (Real.rpow_le_rpow (norm_nonneg _) hD'' (by positivity))
      (Real.rpow_le_rpow (by positivity) hsum (by positivity)) (by positivity)
      (Real.rpow_nonneg (by positivity) _))

/-- `((a^{-s/2} X)^{1/s} Z) (a^{1/2} Y) = X^{1/s} Z Y` for `a > 0`, `X ≥ 0` and `s > 0`. -/
private theorem rpow_mul_mul_rpow_cancel {a X Y Z : ℝ} (ha : 0 < a) (hX : 0 ≤ X) (hs : 0 < s) :
    (a ^ (-s / 2) * X) ^ (1 / s) * Z * (a ^ (1 / 2 : ℝ) * Y) = X ^ (1 / s) * Z * Y := by
  rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) hX, ← Real.rpow_mul ha.le,
    show -s / 2 * (1 / s) = -(1 / 2) by field_simp, Real.rpow_neg ha.le]
  have h : a ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  calc _ = X ^ (1 / s) * Z * Y * ((a ^ (1 / 2 : ℝ))⁻¹ * a ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ h, mul_one]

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
    have h₁ := norm_truncationCLM_apply_le (r := s + 1) (by linarith) m b
    rwa [show (s + 1 - s) / 2 = 1 / 2 by ring, ← truncationCLM_truncationCLM_of_le hmn, ← hy0]
      at h₁
  have hK : ‖inclusion h0 (x 0 - y 0)‖ ≤ (1 + m ^ 2) ^ (-s / 2) * δ := by
    rw [hx0, hy0]
    exact norm_inclusion_truncationCLM_sub_truncationCLM_le h0 hm hmn b
  have hd : ‖x 0 - y 0‖ ≤ δ := by
    rw [hx0, hy0, ← truncationCLM_truncationCLM_of_le (r := s) (s := s) hmn b, ← map_sub]
    exact norm_truncationCLM_apply_le_of_le (le_refl s) n _
  refine (hA hν hx hy hR hL t ht).trans (mul_le_mul_of_nonneg_right (add_le_add hd
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) (Real.exp_pos _).le)
  rw [← rpow_mul_mul_rpow_cancel ha (by positivity : 0 ≤ δ * Real.exp (C * R * T)) hpos,
    mul_assoc ((1 + m ^ 2) ^ (1 / 2 : ℝ))]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (by positivity) ?_ (by positivity)) (Real.rpow_nonneg (by linarith) _)) (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

/-! ### The Cauchy property -/

/-- The Bona–Smith bound tends to `0` with `δ`. -/
private theorem tendsto_bonaSmith_bound {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hs : 0 < s)
    (C T e Q B : ℝ) :
    Tendsto (fun m ↦ (δ m + C * T * ((δ m * e) ^ (1 / s) * Q * (B * e))) * e) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun m ↦ (δ m * e) ^ (1 / s)) atTop (𝓝 0) := by
    have h := (hδ.mul_const e).rpow_const (p := 1 / s) (Or.inr (by positivity))
    rwa [zero_mul, Real.zero_rpow (by positivity)] at h
  simpa using (hδ.add (((h₁.mul_const Q).mul_const (B * e)).const_mul (C * T))).mul_const e

/-- The bound for two levels with the same data tends to `0` with the lower level. -/
private theorem tendsto_rpow_neg_mul_rpow (hs : 0 < s) (K J : ℝ) :
    Tendsto (fun n : ℕ ↦ ((1 + (n : ℝ) ^ 2) ^ (-s / 2) * K) ^ (1 / (s + 1)) * J) atTop
      (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-s / 2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by positivity : 0 < s / 2)).comp
      (tendsto_atTop_mono (fun n : ℕ ↦ (by nlinarith [sq_nonneg ((n : ℝ) - 1)] :
        (n : ℝ) ≤ 1 + (n : ℝ) ^ 2)) tendsto_natCast_atTop_atTop)
    simpa only [neg_div, Function.comp_def] using h
  have h₂ := (h₁.mul_const K).rpow_const (p := 1 / (s + 1)) (Or.inr (by positivity))
  rw [zero_mul, Real.zero_rpow (by positivity)] at h₂
  simpa using h₂.mul_const J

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
  have hTd (n m : ℕ) :
      2 * C * T * ‖truncatedSolenoidalRealProjectionCLM n s (truncationCLM m s s b)‖ ≤ 1 := by
    rcases le_or_gt 0 T with h | h
    · exact (mul_le_mul_of_nonneg_left (hd n m) (by positivity)).trans hT
    · nlinarith [mul_nonneg (mul_nonneg zero_le_two hC)
        (norm_nonneg (truncatedSolenoidalRealProjectionCLM n s (truncationCLM m s s b)))]
  choose v hv0 hv hvb using fun n m : ℕ ↦ hex hν n
    (truncatedSolenoidalRealProjectionCLM_truncatedSolenoidalRealProjectionCLM n
      (truncationCLM m s s b)) (hTd n m)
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
theorem uniformCauchySeqOn_of_isTruncatedNavierStokesSolution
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
  have hδ : Tendsto (fun m : ℕ ↦ ‖b - truncationCLM m s s b‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_truncationCLM_self b))
  obtain ⟨m₀, hm₀⟩ := ((tendsto_bonaSmith_bound hδ hpos CA T (Real.exp (CA * (2 * ‖b‖) * T))
    ((2 * (2 * ‖b‖)) ^ ((s - 1) / s)) ‖b‖).eventually (gt_mem_nhds (by positivity :
      0 < ε / 3))).exists
  have hAn (n : ℕ) (hn : m₀ ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖u n t - v n m₀ t‖ < ε / 3 :=
    (hA hν (Nat.cast_nonneg _) (by exact_mod_cast hn) (hu n) (hv n m₀) (hu0 n) (hv0 n m₀ hn)
      (fun τ hτ ↦ ⟨hub n τ hτ, hvb n m₀ τ hτ⟩) t ht).trans_lt hm₀
  set L := (1 + (m₀ : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖b‖
  have hL (n : ℕ) (hn : m₀ ≤ n) : ‖truncationCLM n (s + 1) s (v n m₀ 0)‖ ≤ L := by
    have h₁ := norm_truncationCLM_apply_le (r := s + 1) (by linarith) (m₀ : ℝ) b
    rwa [show (s + 1 - s) / 2 = 1 / 2 by ring, ← truncationCLM_truncationCLM_of_le
      (by exact_mod_cast hn : (m₀ : ℝ) ≤ n), ← hv0 n m₀ hn] at h₁
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((tendsto_rpow_neg_mul_rpow hpos
    (CB * (2 * ‖b‖) * L * T * Real.exp (CB * (2 * ‖b‖) * T))
    ((2 * L * Real.exp (CB * (2 * ‖b‖) * T)) ^ (s / (s + 1)))).eventually
      (gt_mem_nhds (by positivity : 0 < ε / 3)))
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
  calc ‖u n t - u n' t‖ ≤ ‖u n t - v n m₀ t‖ + (‖v n m₀ t - v n' m₀ t‖ +
        ‖u n' t - v n' m₀ t‖) := by
        rw [norm_sub_rev (u n' t)]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (v n m₀ t) _).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by
        gcongr
        · exact hAn n (le_of_max_le_left hn) t ht
        · exact hAn n' (le_of_max_le_left hn') t ht
    _ = ε := by ring

/-! ### Continuous dependence on the data -/

/-- The bound of Bona and Smith is small for small `δ ≥ 0`. -/
private theorem exists_pos_bonaSmith_bound_lt (hs : 0 < s) (C T e Q B : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ η, 0 < η ∧ ∀ δ : ℝ, 0 ≤ δ → δ < η →
      (δ + C * T * ((δ * e) ^ (1 / s) * Q * (B * e))) * e < ε := by
  have hc : Continuous fun δ : ℝ ↦ (δ + C * T * ((δ * e) ^ (1 / s) * Q * (B * e))) * e := by
    have := Real.continuous_rpow_const (q := 1 / s) (by positivity)
    fun_prop
  have h := hc.tendsto 0
  rw [zero_mul, Real.zero_rpow (by positivity), zero_mul, zero_mul, mul_zero, add_zero,
    zero_mul] at h
  obtain ⟨η, hη, hηε⟩ := Metric.eventually_nhds_iff.1 (h.eventually (gt_mem_nhds hε))
  exact ⟨η, hη, fun δ hδ hδη ↦ hηε (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hδ])⟩

/-- The high frequencies of nearby fields are close. -/
private theorem norm_sub_truncationCLM_le (m : ℝ) (b b' : H^{s}(E, E_ℂ)) :
    ‖b' - truncationCLM m s s b'‖ ≤ ‖b - truncationCLM m s s b‖ + 2 * ‖b' - b‖ := by
  have h : b' - truncationCLM m s s b' =
      (b - truncationCLM m s s b) + ((b' - b) - truncationCLM m s s (b' - b)) := by
    rw [map_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  linarith [norm_truncationCLM_apply_le_of_le (le_refl s) m (b' - b)]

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
    have h₁ := norm_truncationCLM_apply_le (r := s + 1) (by linarith) (m : ℝ) b
    rwa [show (s + 1 - s) / 2 = 1 / 2 by ring, ← truncationCLM_truncationCLM_of_le hmn,
      ← hv0 n m hn] at h₁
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
  obtain ⟨η₁, hη₁, hg⟩ := exists_pos_bonaSmith_bound_lt hpos CA T (Real.exp (CA * R * T))
    ((2 * R) ^ ((s - 1) / s)) (‖b‖ + 1) (by positivity : 0 < ε / 3)
  have hδ : Tendsto (fun m : ℕ ↦ ‖b - truncationCLM m s s b‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_truncationCLM_self b))
  obtain ⟨m, hm⟩ := (hδ.eventually (gt_mem_nhds (half_pos hη₁))).exists
  obtain ⟨η₂, hη₂, hh⟩ := exists_pos_bonaSmith_bound_lt hpos CL T (Real.exp (CL * R * T))
    ((2 * R) ^ ((s - 1) / s)) ((1 + (m : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖b‖) (by positivity : 0 < ε / 3)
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
  -- the first and the last term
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
  calc ‖u' n t - u n t‖ ≤ ‖u' n t - v' n m t‖ + ‖v' n m t - v n m t‖ + ‖u n t - v n m t‖ := by
        rw [norm_sub_rev (u n t)]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (v n m t) _).trans
          (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := by ring

end TauCeti
