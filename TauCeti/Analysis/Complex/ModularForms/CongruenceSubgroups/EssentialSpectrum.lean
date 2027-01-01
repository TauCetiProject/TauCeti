/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.PositiveSpectralBottom
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.ClippedBottom
public import TauCeti.Analysis.Normed.Operator.LinearPMap.EssentialSpectrum
public import TauCeti.NumberTheory.Modular.OrbitHeight
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.CompactSupport
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.CuspCutoff
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.OrbitHeight
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.EssentialSpectrum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectrumParts
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# The essential spectrum of the Laplacian of `Γ \ ℍ` contains `[1/4, ∞)`

Let `Γ ≤ SL(2, ℤ)` have finite index, and let `Δ = Subgroup.friedrichsLaplacian Γ` be the
nonnegative self-adjoint hyperbolic Laplacian on `L²(Γ \ ℍ, μ_Γ)`. Every real `t ≥ 1/4` lies in the
essential spectrum of `Δ` (`Subgroup.ofReal_mem_essentialSpectrum_friedrichsLaplacian`). Hence the
positive spectral bottom satisfies `λ′₁(Γ) ≤ 1/4` (`Subgroup.positiveSpectralBottom_le_quarter`),
and it is at most every eigenvalue in `(0, 1/4)`, that is
`λ′₁(Γ) ≤ min (1/4, inf {μ : 0 < μ < 1/4, μ an eigenvalue of Δ})`
(`Subgroup.positiveSpectralBottom_le_clippedBottom`).

## The argument

Let `H` be the largest height of a point in an `SL(2, ℤ)`-orbit, as a function on `Γ \ ℍ`
(`Subgroup.quotientOrbitHeight`). On `{H > 1}`, a neighbourhood of all the cusps at once, `H` is
locally the imaginary part of an `SL(2, ℤ)`-translate. So a smooth function `f ∘ H` with `f`
supported in a compact subset of `(1, ∞)` lies in the domain of `Δ`, and `Δ (f ∘ H) = -H² f''(H)`
(`Subgroup.exists_friedrichsLaplacian_ae_eq_comp_quotientOrbitHeight`).

Write `t = 1/4 + r²`. The function `y ^ (1/2 + i r)` satisfies `-y² f'' = t f`. Multiply it by
`q (log y / N)` for a fixed bump function `q`. The mass formula
`Subgroup.setLIntegral_comp_quotientOrbitHeight` and the substitution `y = exp (N s)` give the
packet `u` squared norm `c N ∫ |q|²`, where `c > 0` does not depend on `N`. The error `Δ u - t u` is
a packet with profile `-(2 i r / N) q' - (1 / N²) q''`, so its squared norm is at most
`c N · C / N²`. Letting `N → ∞` shows that `t` is in the approximate point spectrum. No point of
`[1/4, ∞)` is isolated in `[1/4, ∞)`, so all of them lie in the essential spectrum.

## Main results

* `Subgroup.exists_friedrichsLaplacian_ae_eq_comp_quotientOrbitHeight`: functions of the height
  supported in the cusps lie in the domain of `Δ`, with `Δ (f ∘ H) = -H² f''(H)`.
* `Subgroup.ofReal_mem_essentialSpectrum_friedrichsLaplacian`: `[1/4, ∞)` lies in the essential
  spectrum of `Δ`.
* `Subgroup.positiveSpectralBottom_le_quarter`: `λ′₁(Γ) ≤ 1/4`.
* `Subgroup.positiveSpectralBottom_le_clippedBottom`: `λ′₁(Γ)` is at most the infimum of the
  eigenvalues in `(0, 1/4)`, clipped at `1/4`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002.
* W. Luo, Z. Rudnick and P. Sarnak, *On Selberg's eigenvalue conjecture*, Geom. Funct. Anal. 5
  (1995), 387–401.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), for Weyl sequences.
-/

public section

open Filter MeasureTheory MulAction Set Topology TauCeti.ModularGroup TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open Complex (I)
open scoped ContDiff Distributions ENNReal MatrixGroups

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

/-! ### Functions of the height in the domain of the Laplacian -/

/-- **The hyperbolic Laplacian of a function of the height.** Let `f` be smooth on `(0, ∞)` and
vanish below some `a > 1` and above some `b`. Then `f ∘ H`, for `H` the orbit height on `Γ \ ℍ`,
represents a vector of the domain of the hyperbolic Laplacian `Δ`, and `Δ (f ∘ H) = -H² f''(H)`. -/
theorem exists_friedrichsLaplacian_ae_eq_comp_quotientOrbitHeight {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {a b : ℝ} (ha : 1 < a) (h0 : ∀ t, 0 < t → t < a → f t = 0)
    (hb : ∀ t, b < t → f t = 0) :
    ∃ u : Γ.friedrichsLaplacian.domain,
      (u : Lp ℂ 2 Γ.quotientVolume) =ᵐ[Γ.quotientVolume] (fun x ↦ f (Γ.quotientOrbitHeight x)) ∧
      Γ.friedrichsLaplacian u =ᵐ[Γ.quotientVolume] fun x ↦
        -(Γ.quotientOrbitHeight x : ℂ) ^ 2 * deriv (deriv f) (Γ.quotientOrbitHeight x) := by
  have hsmooth : IsSmoothOnUpperHalfPlane fun z ↦
      f (Γ.quotientOrbitHeight (Quotient.mk (orbitRel Γ ℍ) z)) := by
    simpa only [quotientOrbitHeight_mk] using
      isSmoothOnUpperHalfPlane_of_contDiffAt (contDiffAt_comp_orbitHeight hf ha h0)
  have hcompact : HasCompactSupport fun x ↦ f (Γ.quotientOrbitHeight x) :=
    .of_support_subset_isCompact (Γ.isCompact_setOf_quotientOrbitHeight_le b) fun x hx ↦
      not_lt.1 fun h ↦ hx (hb _ h)
  obtain ⟨φ, hφ, -⟩ := exists_periodize_restrictTestFunction_eq hsmooth hcompact
  refine ⟨⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain_friedrichsLaplacian φ⟩,
    hφ ▸ Γ.coeFn_periodizeLp _, ?_⟩
  rw [friedrichsLaplacian_periodizeLp_restrictTestFunction]
  refine (Γ.coeFn_periodizeLp _).trans (.of_eq (funext fun x ↦ ?_))
  induction x using Quotient.inductionOn with | _ z =>
  have h := congrFun (hyperbolicLaplacian_periodize (Γ := Γ)
    (restrictTestFunction φ).hasCompactSupport
    (contDiffOn_two_restrictTestFunction_comp_ofComplex φ)) z
  simp only [hφ, quotientOrbitHeight_mk] at h
  rw [coe_hyperbolicLaplacianTestFunction, ← h, quotientOrbitHeight_mk]
  exact hyperbolicLaplacian_comp_orbitHeight (hf.of_le (by simp)) ha h0 z

/-! ### Wave packets in the cusps -/

/-- The wave packet `t ^ (1/2 + i r) q (log t / N)` with profile `q`, as a function of the
height `t`. -/
private noncomputable def packet (r N : ℝ) (q : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((1 / 2 + r * I) * (Real.log t : ℝ)) * q (Real.log t / N)

private theorem enorm_packet_sq {r N y : ℝ} (q : ℝ → ℂ) (hy : 0 < y) :
    ‖packet r N q y‖ₑ ^ 2 = ENNReal.ofReal y * ‖q (Real.log y / N)‖ₑ ^ 2 := by
  have h : ‖Complex.exp ((1 / 2 + r * I) * (Real.log y : ℝ))‖ ^ 2 = y := by
    rw [Complex.norm_exp, ← Real.exp_natCast_mul]
    simp [Real.exp_log hy]
  rw [packet, eNorm_mul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h]

/-- The norm of a wave packet, by the substitution `y = exp (N s)` in the mass formula. -/
private theorem norm_sq_eq_of_ae_eq_packet {r N : ℝ} (hN : 0 < N) {q : ℝ → ℂ} (hq : Continuous q)
    (hq0 : ∀ s ≤ 0, q s = 0) {v : Lp ℂ 2 Γ.quotientVolume}
    (hv : v =ᵐ[Γ.quotientVolume] fun x ↦ packet r N q (Γ.quotientOrbitHeight x)) :
    ‖v‖ ^ 2 = Γ.withCenter.index * (N * ∫ s, ‖q s‖ ^ 2) := by
  have hmeas : Measurable fun y ↦ ‖packet r N q y‖ₑ ^ 2 := by
    have h : Measurable (packet r N q) :=
      (Complex.measurable_exp.comp (by fun_prop)).mul (hq.measurable.comp (by fun_prop))
    exact h.eNorm.pow_const 2
  have h1 : ‖v‖ₑ ^ 2 = ∫⁻ x in {x | 1 < Γ.quotientOrbitHeight x},
      ‖packet r N q (Γ.quotientOrbitHeight x)‖ₑ ^ 2 ∂Γ.quotientVolume := by
    rw [Lp.eNorm_def, TauCeti.eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _),
      setLIntegral_eq_of_support_subset]
    · exact lintegral_congr_ae (hv.mono fun x hx ↦ by simp only [hx])
    · intro x hx
      by_contra h
      refine hx ?_
      have : q (Real.log (Γ.quotientOrbitHeight x) / N) = 0 := hq0 _ <|
        div_nonpos_of_nonpos_of_nonneg
          (Real.log_nonpos (Γ.quotientOrbitHeight_pos x).le (not_lt.1 h)) hN.le
      simp [packet, this]
  have himage : (fun s ↦ Real.exp (N * s)) '' Ioi 0 = Ioi 1 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨Real.log y / N, div_pos (Real.log_pos hy) hN, ?_⟩⟩
    · rintro ⟨s, hs, rfl⟩
      exact Real.one_lt_exp_iff.2 (mul_pos hN hs)
    · simp only
      rw [mul_div_cancel₀ _ hN.ne', Real.exp_log (zero_lt_one.trans hy)]
  have h2 : ∫⁻ y in Ioi 1, ENNReal.ofReal (y ^ 2)⁻¹ * ‖packet r N q y‖ₑ ^ 2 =
      ENNReal.ofReal N * ∫⁻ s, ‖q s‖ₑ ^ 2 := by
    rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (f' := fun s ↦ Real.exp (N * s) * N)
      (fun s _ ↦ by simpa using (((hasDerivAt_id s).const_mul N).exp).hasDerivWithinAt)
      (fun s _ t _ h ↦ mul_left_cancel₀ hN.ne' (Real.exp_injective h)),
      ← lintegral_const_mul _ (by fun_prop),
      ← setLIntegral_eq_of_support_subset (s := Ioi 0) (f := fun s ↦ ENNReal.ofReal N * _)]
    · refine lintegral_congr fun s ↦ ?_
      have he := Real.exp_pos (N * s)
      rw [enorm_packet_sq q he, Real.log_exp, mul_div_cancel_left₀ _ hN.ne', ← mul_assoc,
        ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        abs_of_pos (by positivity)]
      congr 2
      field_simp
    · intro s hs
      by_contra h
      exact hs (by simp [hq0 s (not_lt.1 h)])
  have h3 : ‖v‖ₑ ^ 2 = Γ.withCenter.index * (ENNReal.ofReal N * ∫⁻ s, ‖q s‖ₑ ^ 2) := by
    rw [h1, Γ.setLIntegral_comp_quotientOrbitHeight hmeas, h2]
  have h4 := congrArg ENNReal.toReal h3
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
    (by fun_prop)]
  simpa [ENNReal.toReal_mul, hN.le, ENNReal.ofReal_pow] using h4

private theorem hasDerivAt_packet {r N : ℝ} {q : ℝ → ℂ} (hq : Differentiable ℝ q) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (packet r N q) ((t : ℂ)⁻¹ *
      ((1 / 2 + r * I) * packet r N q t + (N : ℂ)⁻¹ * packet r N (deriv q) t)) t := by
  have hlog := Real.hasDerivAt_log ht.ne'
  have h1 := ((hlog.ofReal_comp).const_mul (1 / 2 + r * I)).cexp
  have h2 := (hq (Real.log t / N)).hasDerivAt.scomp t (hlog.div_const N)
  refine (h1.mul h2).congr_deriv ?_
  simp only [packet, Function.comp_apply, Complex.real_smul]
  push_cast
  ring

/-- The equation satisfied by a wave packet: it is an eigenfunction up to derivatives of the
profile, which carry a factor `N⁻¹`. -/
private theorem deriv_deriv_packet {r N : ℝ} {q : ℝ → ℂ} (hq : ContDiff ℝ 2 q) {t : ℝ}
    (ht : 0 < t) :
    -(t : ℂ) ^ 2 * deriv (deriv (packet r N q)) t =
      ((1 / 4 + r ^ 2 : ℝ) : ℂ) * packet r N q t +
        packet r N (fun s ↦ -(2 * r * I * (N : ℂ)⁻¹) * deriv q s -
          ((N : ℂ)⁻¹) ^ 2 * deriv (deriv q) s) t := by
  have hd : Differentiable ℝ q := hq.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv q) :=
    (contDiff_succ_iff_deriv (n := 1).1 hq).2.2.differentiable (by norm_num)
  have h : deriv (packet r N q) =ᶠ[𝓝 t] fun t ↦ (t : ℂ)⁻¹ *
      ((1 / 2 + r * I) * packet r N q t + (N : ℂ)⁻¹ * packet r N (deriv q) t) :=
    (eventually_gt_nhds ht).mono fun s hs ↦ (hasDerivAt_packet hd hs).deriv
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hinv : HasDerivAt (fun s : ℝ ↦ (s : ℂ)⁻¹) (-1 / (t : ℂ) ^ 2) t :=
    (hasDerivAt_id t).ofReal_comp.fun_inv ht0
  have hmain := hinv.fun_mul (((hasDerivAt_packet (r := r) (N := N) hd ht).const_mul
    (1 / 2 + r * I)).fun_add ((hasDerivAt_packet (r := r) (N := N) hd' ht).const_mul (N : ℂ)⁻¹))
  rw [h.deriv_eq, hmain.deriv]
  simp only [packet]
  generalize (N : ℂ)⁻¹ = m
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- A wave packet with profile supported in `[1, 3]` is a vector `u` of the domain of `Δ`, and
`Δ u - (1/4 + r²) u` is a wave packet whose profile carries a factor `N⁻¹`. -/
private theorem exists_packet {r N : ℝ} (hN : 0 < N) {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q)
    (h1 : ∀ s ≤ 1, q s = 0) (h3 : ∀ s, 3 ≤ s → q s = 0) :
    ∃ u : Γ.friedrichsLaplacian.domain,
      ‖(u : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2 = Γ.withCenter.index * (N * ∫ s, ‖q s‖ ^ 2) ∧
      ‖Γ.friedrichsLaplacian u - ((1 / 4 + r ^ 2 : ℝ) : ℂ) • (u : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2 =
        Γ.withCenter.index * (N * ∫ s, ‖-(2 * r * I * (N : ℂ)⁻¹) * deriv q s -
          ((N : ℂ)⁻¹) ^ 2 * deriv (deriv q) s‖ ^ 2) := by
  have hq1 : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.1 hq).2
  have hq2 : ContDiff ℝ ∞ (deriv (deriv q)) := (contDiff_infty_iff_deriv.1 hq1).2
  have hsmooth : ContDiffOn ℝ ∞ (packet r N q) (Ioi 0) := by
    have hlog : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
      Real.contDiffOn_log.mono fun t ht ↦ (ne_of_gt ht : t ≠ 0)
    exact ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hlog)).cexp).mul
      (hq.comp_contDiffOn (hlog.div_const N))
  obtain ⟨u, hu, hΔ⟩ := Γ.exists_friedrichsLaplacian_ae_eq_comp_quotientOrbitHeight hsmooth
    (a := Real.exp N) (b := Real.exp (3 * N)) (Real.one_lt_exp_iff.2 hN)
    (fun t ht hta ↦ by
      rw [packet, h1 _ ((div_le_one hN).2 ((Real.log_lt_iff_lt_exp ht).2 hta).le), mul_zero])
    (fun t ht ↦ by
      rw [packet, h3 _ ((le_div_iff₀ hN).2
        ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans ht)).2 ht).le), mul_zero])
  refine ⟨u, Γ.norm_sq_eq_of_ae_eq_packet hN hq.continuous (fun s hs ↦ h1 s (by linarith)) hu,
    Γ.norm_sq_eq_of_ae_eq_packet (r := r) hN
      ((continuous_const.mul hq1.continuous).sub (continuous_const.mul hq2.continuous))
      (q := fun s ↦ -(2 * r * I * (N : ℂ)⁻¹) * deriv q s - ((N : ℂ)⁻¹) ^ 2 * deriv (deriv q) s)
      (fun s hs ↦ ?_) ?_⟩
  · have h0 : q =ᶠ[𝓝 s] fun _ ↦ 0 :=
      (eventually_lt_nhds (hs.trans_lt zero_lt_one)).mono fun x hx ↦ h1 x hx.le
    simp [h0.deriv.deriv_eq, h0.deriv_eq]
  · filter_upwards [hu, hΔ, Lp.coeFn_sub (Γ.friedrichsLaplacian u)
      (((1 / 4 + r ^ 2 : ℝ) : ℂ) • (u : Lp ℂ 2 Γ.quotientVolume)),
      Lp.coeFn_smul ((1 / 4 + r ^ 2 : ℝ) : ℂ) (u : Lp ℂ 2 Γ.quotientVolume)] with x hx hΔx hs hm
    rw [hs, Pi.sub_apply, hm, Pi.smul_apply, hx, hΔx,
      deriv_deriv_packet (hq.of_le (by simp)) (Γ.quotientOrbitHeight_pos x), smul_eq_mul,
      add_sub_cancel_left]

/-- A smooth nonzero profile supported in `[1, 3]`. -/
private theorem exists_profile : ∃ q : ℝ → ℂ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧
    (∀ s, 1 ≤ |s - 2| → q s = 0) ∧ 0 < ∫ s, ‖q s‖ ^ 2 := by
  let χ : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hq : ContDiff ℝ ∞ fun s ↦ (χ s : ℂ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hqc : HasCompactSupport fun s ↦ (χ s : ℂ) :=
    χ.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨fun s ↦ χ s, hq, hqc, fun s hs ↦ by simp [χ.zero_of_le_dist (x := s) hs], ?_⟩
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 2)
    (hq.continuous.norm.pow 2) (hqc.norm.comp_left (g := (· ^ 2)) (by simp))
    (fun _ ↦ by positivity) ?_
  simp [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]

/-- The half-line `[1/4, ∞)` lies in the spectrum: the wave packets with `N → ∞` are approximate
eigenvectors. -/
private theorem ofReal_mem_spectrum_friedrichsLaplacian {t : ℝ} (ht : 1 / 4 ≤ t) :
    (t : ℂ) ∈ Γ.friedrichsLaplacian.spectrum := by
  refine LinearPMap.approximatePointSpectrum_subset_spectrum ?_
  by_contra h
  obtain ⟨c, hc, hle⟩ := LinearPMap.notMem_approximatePointSpectrum_iff.1 h
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, 1 / 4 + r ^ 2 = t :=
    ⟨√(t - 1 / 4), by rw [Real.sq_sqrt (by linarith)]; ring⟩
  obtain ⟨q, hq, hqc, hzero, hpos⟩ := exists_profile
  have hq1 : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.1 hq).2
  have hq2 : ContDiff ℝ ∞ (deriv (deriv q)) := (contDiff_infty_iff_deriv.1 hq1).2
  set g : ℝ → ℝ := fun s ↦ (2 * |r| * ‖deriv q s‖ + ‖deriv (deriv q) s‖) ^ 2 with hg
  have hgint : Integrable g := by
    refine Continuous.integrable_of_hasCompactSupport (by
      have := hq1.continuous
      have := hq2.continuous
      fun_prop) ?_
    exact ((hqc.deriv.norm.mul_left (f := fun _ ↦ 2 * |r|)).add hqc.deriv.deriv.norm).comp_left
      (g := (· ^ 2)) (by simp)
  have hbound (N : ℕ) (hN : 1 ≤ N) :
      c ^ 2 * ∫ s, ‖q s‖ ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 * ∫ s, g s := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hidx : (0 : ℝ) < Γ.withCenter.index := by
      exact_mod_cast Nat.pos_of_ne_zero FiniteIndex.index_ne_zero
    obtain ⟨u, hu, hv⟩ := Γ.exists_packet (r := r) hN0 hq
      (fun s hs ↦ hzero s (le_abs.2 (.inr (by linarith))))
      (fun s hs ↦ hzero s (le_abs.2 (.inl (by linarith))))
    have h1 := pow_le_pow_left₀ (by positivity) (hle u) 2
    rw [norm_sub_rev, mul_pow, hu, hv, mul_left_comm, mul_left_comm (c ^ 2)] at h1
    refine (le_of_mul_le_mul_left (le_of_mul_le_mul_left h1 hidx) hN0).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (hgint.const_mul _)
      (.of_forall fun s ↦ ?_)
    simp only [hg]
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    have h2 : ((N : ℝ)⁻¹) ^ 2 ≤ (N : ℝ)⁻¹ :=
      pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hN') two_ne_zero
    simp only [norm_mul, norm_neg, norm_pow, norm_inv, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Real.norm_eq_abs, mul_one, Complex.ofReal_natCast, Complex.norm_natCast]
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (deriv (deriv q) s))]
  have hlim : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹) ^ 2 * ∫ s, g s) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.mul_const (∫ s, g s)
  exact (ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hbound)).not_gt (by positivity)

/-- **The half-line `[1/4, ∞)` lies in the essential spectrum** of the hyperbolic Laplacian of
`Γ \ ℍ`, for every `Γ` of finite index. -/
theorem ofReal_mem_essentialSpectrum_friedrichsLaplacian {t : ℝ} (ht : 1 / 4 ≤ t) :
    (t : ℂ) ∈ Γ.friedrichsLaplacian.essentialSpectrum := by
  by_contra h
  refine ((Γ.isSelfAdjoint_friedrichsLaplacian.notMem_essentialSpectrum_iff_not_accPt _).1 h).2 ?_
  rw [accPt_iff_frequently_nhdsNE]
  have hmap : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] t) (𝓝[≠] (t : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs ↦ Complex.ofReal_injective.ne (ne_of_gt hs)⟩
  refine hmap.frequently (Eventually.frequently ?_)
  exact eventually_mem_nhdsWithin.mono fun s hs ↦
    Γ.ofReal_mem_spectrum_friedrichsLaplacian (ht.trans (le_of_lt hs))

/-! ### The positive spectral bottom -/

/-- **The positive spectral bottom of `Γ \ ℍ` is at most `1/4`**, for every `Γ` of finite index. -/
theorem positiveSpectralBottom_le_quarter : Γ.positiveSpectralBottom ≤ 1 / 4 :=
  Γ.positiveSpectralBottom_le_of_mem_spectrum (by norm_num)
    (by simpa using Γ.ofReal_mem_spectrum_friedrichsLaplacian (t := 1 / 4) le_rfl)

/-- The positive spectral bottom of `Γ \ ℍ` is at most the infimum of the eigenvalues of the
hyperbolic Laplacian in `(0, 1/4)`, clipped at `1/4`: `λ′₁(Γ)` is at most `1/4` and at most each of
these eigenvalues. -/
theorem positiveSpectralBottom_le_clippedBottom :
    Γ.positiveSpectralBottom ≤
      {μ : ℝ | 0 < μ ∧ μ < 1 / 4 ∧ (μ : ℂ) ∈ Γ.friedrichsLaplacian.pointSpectrum}.clippedBottom :=
  le_clippedBottom Γ.positiveSpectralBottom_le_quarter fun _ hμ ↦
    Γ.positiveSpectralBottom_le_of_mem_spectrum hμ.1.ne'
      (LinearPMap.pointSpectrum_subset_spectrum hμ.2.2)

end Subgroup
