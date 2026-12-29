/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.Asymptotics.Expansion.ComplexPowerLog
import TauCeti.Analysis.Asymptotics.Expansion.PowerSeries
import TauCeti.Analysis.Asymptotics.Expansion.ShiftedPower
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.Complex.Basic

/-!
# The functions `P_s` of stationary phase at an endpoint

Integrating `∫ e^{ixp(t)} q(t) dt` by parts repeatedly, where `p′ > 0`, produces the functions

`P₀ = q/p′`,   `P_{s+1} = P_s′/p′`,

that is `P_s = (p′⁻¹ d/dt)^s (q/p′)` (DLMF 2.3.21). They are `Asymptotics.phaseQuotient p q s`. In
the variable `v = p(t)` the function `P_s` is the `s`-th derivative of `q/p′`.

`Asymptotics.HasEndpointPhaseExpansion` collects the hypotheses (a) and (b) of DLMF §2.3(iv) on the
phase `p` and the amplitude `q`: both are smooth on an open set `J` that contains an interval
`(a, a + ε)`, for instance `J = (a, b)`, with `p′ > 0` on `J`, and as `t → a+` the expansions

`p(t) - p(a) ∼ ∑ p_s (t - a)^{s+μ}`,   `q(t) ∼ ∑ q_s (t - a)^{s+λ-1}`,   `p₀ > 0`,

may be differentiated termwise any number of times.

## Main definitions

* `Asymptotics.phaseQuotient`: the functions `P_s` of DLMF 2.3.21.
* `Asymptotics.HasEndpointPhaseExpansion`: the hypotheses on `p` and `q` at the endpoint `a`.

## Main results

* `Asymptotics.contDiffOn_phaseQuotient`, `Asymptotics.hasDerivAt_phaseQuotient`: the `P_s` are
  smooth where `p` and `q` are and `p′ ≠ 0`, with `P_s′ = P_{s+1} p′`.
* `Asymptotics.HasEndpointPhaseExpansion.exists_isBigO_phaseQuotient_mul_deriv`: `P_s p′` has an
  expansion in the powers `(t - a)^{j + λ - sμ - 1}` as `t → a+`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.3(iv),
  <https://dlmf.nist.gov/2.3#iv>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 3, §13.
-/

public section

open Filter Finset PowerSeries Set
open scoped ContDiff Topology

namespace Asymptotics

variable {p : ℝ → ℝ} {q : ℝ → ℂ} {J : Set ℝ} {a t : ℝ}

/-- The functions `P₀ = q/p′`, `P_{s+1} = P_s′/p′` of DLMF 2.3.21, so that
`P_s = (p′⁻¹ d/dt)^s (q/p′)`. -/
noncomputable def phaseQuotient (p : ℝ → ℝ) (q : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => fun t => q t / ((deriv p t : ℝ) : ℂ)
  | s + 1 => fun t => deriv (phaseQuotient p q s) t / ((deriv p t : ℝ) : ℂ)

theorem phaseQuotient_zero (p : ℝ → ℝ) (q : ℝ → ℂ) (t : ℝ) :
    phaseQuotient p q 0 t = q t / ((deriv p t : ℝ) : ℂ) := by
  simp only [phaseQuotient]

theorem phaseQuotient_succ (p : ℝ → ℝ) (q : ℝ → ℂ) (s : ℕ) (t : ℝ) :
    phaseQuotient p q (s + 1) t = deriv (phaseQuotient p q s) t / ((deriv p t : ℝ) : ℂ) := by
  simp only [phaseQuotient]

/-- If `P_s` agrees with `g` near `t`, then `P_{s+1}(t) = g′(t)/p′(t)`. -/
theorem phaseQuotient_succ_eq_of_eventuallyEq {g : ℝ → ℂ} {g' : ℂ} {s : ℕ}
    (hg : phaseQuotient p q s =ᶠ[𝓝 t] g) (hd : HasDerivAt g g' t) :
    phaseQuotient p q (s + 1) t = g' / ((deriv p t : ℝ) : ℂ) := by
  rw [phaseQuotient_succ, hg.deriv_eq, hd.deriv]

/-- The functions `P_s` are smooth where `p` and `q` are smooth and `p′ ≠ 0`. -/
theorem contDiffOn_phaseQuotient (hJ : IsOpen J) (hp : ContDiffOn ℝ ∞ p J)
    (hq : ContDiffOn ℝ ∞ q J) (h0 : ∀ t ∈ J, deriv p t ≠ 0) (s : ℕ) :
    ContDiffOn ℝ ∞ (phaseQuotient p q s) J := by
  have hp' : ContDiffOn ℝ ∞ (fun t => ((deriv p t : ℝ) : ℂ)) J :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_deriv_of_isOpen hJ).1 hp).2
  have hinv : ContDiffOn ℝ ∞ (fun t => ((deriv p t : ℝ) : ℂ)⁻¹) J :=
    hp'.inv fun t ht => Complex.ofReal_ne_zero.2 (h0 t ht)
  induction s with
  | zero =>
    exact (hq.mul hinv).congr fun t _ => by rw [phaseQuotient_zero, div_eq_mul_inv]
  | succ s ih =>
    exact (((contDiffOn_infty_iff_deriv_of_isOpen hJ).1 ih).2.mul hinv).congr fun t _ => by
      rw [phaseQuotient_succ, div_eq_mul_inv]

/-- `P_s′ = P_{s+1} p′` at the points where `p` and `q` are smooth and `p′ ≠ 0`. -/
theorem hasDerivAt_phaseQuotient (hJ : IsOpen J) (hp : ContDiffOn ℝ ∞ p J)
    (hq : ContDiffOn ℝ ∞ q J) (h0 : ∀ t ∈ J, deriv p t ≠ 0) (s : ℕ) (ht : t ∈ J) :
    HasDerivAt (phaseQuotient p q s) (phaseQuotient p q (s + 1) t * ((deriv p t : ℝ) : ℂ)) t := by
  have hd : DifferentiableAt ℝ (phaseQuotient p q s) t :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hJ).1
      (contDiffOn_phaseQuotient hJ hp hq h0 s)).1.differentiableAt (hJ.mem_nhds ht)
  rw [phaseQuotient_succ, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (h0 t ht))]
  exact hd.hasDerivAt

/-- **The hypotheses of stationary phase at an endpoint** (DLMF §2.3(iv), (a) and (b)). The phase
`p` and the amplitude `q` are smooth on `J`, an open set that contains `(a, a + ε)` for some
`ε > 0`, with `p′ > 0` there, and as `t → a+`, for all `k` and `N`,

* `(d/dt)^k (p(t) - p(a)) - ∑_{s<N} p_s (d/dt)^k (t - a)^{s+μ} = O((t - a)^{N+μ-k})`, `p₀ > 0`;
* `(d/dt)^k q(t) - ∑_{s<N} q_s (d/dt)^k (t - a)^{s+λ-1} = O((t - a)^{N+Re λ-1-k})`,

where `μ > 0` and `Re λ > 0`, and the derivatives of the powers are written with falling
factorials. -/
structure HasEndpointPhaseExpansion (J : Set ℝ) (a μ : ℝ) (lam : ℂ) (p : ℝ → ℝ) (q : ℝ → ℂ)
    (pc : ℕ → ℝ) (qc : ℕ → ℂ) : Prop where
  /-- The set `J` is open. -/
  isOpen : IsOpen J
  /-- The set `J` contains an interval `(a, a + ε)`. -/
  mem_nhdsGT : J ∈ 𝓝[>] a
  /-- The order `μ` of `p(t) - p(a)` at `a` is positive. -/
  mu_pos : 0 < μ
  /-- The amplitude is integrable at `a`. -/
  re_lam_pos : 0 < lam.re
  /-- The leading coefficient of the phase is positive. -/
  coeff_zero_pos : 0 < pc 0
  /-- The phase is smooth. -/
  contDiffOn_phase : ContDiffOn ℝ ∞ p J
  /-- The amplitude is smooth. -/
  contDiffOn_amplitude : ContDiffOn ℝ ∞ q J
  /-- The phase has no stationary point in `J`. -/
  deriv_pos : ∀ t ∈ J, 0 < deriv p t
  /-- The expansion of the phase, infinitely differentiable. -/
  isBigO_phase : ∀ k N : ℕ, (fun t => iteratedDeriv k (fun u => p u - p a) t -
      ∑ s ∈ range N, pc s * (descPochhammer ℝ k).eval ((s : ℝ) + μ) * (t - a) ^ ((s : ℝ) + μ - k))
    =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + μ - k)
  /-- The expansion of the amplitude, infinitely differentiable. -/
  isBigO_amplitude : ∀ k N : ℕ, (fun t => iteratedDeriv k q t -
      ∑ s ∈ range N, qc s * (descPochhammer ℂ k).eval ((s : ℂ) + lam - 1) *
        ((t - a : ℝ) : ℂ) ^ ((s : ℂ) + lam - 1 - k))
    =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + lam.re - 1 - k)

namespace HasEndpointPhaseExpansion

variable {μ : ℝ} {lam : ℂ} {pc : ℕ → ℝ} {qc : ℕ → ℂ}

/-- The expansion of `p′(t) ∼ ∑ (s + μ) p_s (t - a)^{s+μ-1}`, the first derivative of the expansion
of the phase. -/
theorem isBigO_deriv_phase (hpq : HasEndpointPhaseExpansion J a μ lam p q pc qc) (N : ℕ) :
    (fun t => deriv p t - ∑ s ∈ range N, ((s : ℝ) + μ) * pc s * (t - a) ^ ((s : ℝ) + μ - 1))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + μ - 1) := by
  have h := hpq.isBigO_phase 1 N
  simp only [iteratedDeriv_one, deriv_sub_const, descPochhammer_one, Polynomial.eval_X,
    Nat.cast_one] at h
  refine h.congr_left fun t => ?_
  refine congrArg (deriv p t - ·) (sum_congr rfl fun s _ => ?_)
  rw [mul_comm (pc s)]

/-- The derivatives of `p′` have expansions in the powers `(t - a)^{s+μ-1-k}`. -/
private lemma jetExpansion_deriv_phase (hpq : HasEndpointPhaseExpansion J a μ lam p q pc qc)
    (n : ℕ) : HasShiftedPowerJetExpansion a n ((μ : ℂ) - 1) fun t => ((deriv p t : ℝ) : ℂ) := by
  have h0 : ∀ k : ℕ, HasShiftedPowerExpansion a ((μ : ℂ) - 1 - k)
      fun t => ((iteratedDeriv k (deriv p) t : ℝ) : ℂ) := by
    intro k
    have h := HasShiftedPowerExpansion.of_isBigO_rpow (a := a) (g := iteratedDeriv k (deriv p))
      (κ := μ - ((k + 1 : ℕ) : ℝ))
      (c := fun s => pc s * (descPochhammer ℝ (k + 1)).eval ((s : ℝ) + μ)) fun N => by
        have h := hpq.isBigO_phase (k + 1) N
        rw [iteratedDeriv_succ', deriv_sub_const_fun] at h
        simpa only [add_sub_assoc] using h
    rwa [show ((μ - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) = (μ : ℂ) - 1 - k by push_cast; ring] at h
  have hd : ∀ k : ℕ, ∀ᶠ t in 𝓝[>] a,
      HasDerivAt (fun t => ((iteratedDeriv k (deriv p) t : ℝ) : ℂ))
        ((iteratedDeriv (k + 1) (deriv p) t : ℝ) : ℂ) t := by
    intro k
    filter_upwards [hpq.mem_nhdsGT] with t ht
    exact (((contDiffOn_infty_iff_deriv_of_isOpen hpq.isOpen).1
      hpq.contDiffOn_phase).2.hasDerivAt_iteratedDeriv_of_isOpen
        (by exact_mod_cast ENat.natCast_lt_top k) hpq.isOpen ht).ofReal_comp
  have h := HasShiftedPowerJetExpansion.of_forall_hasDerivAt
    (G := fun k t => ((iteratedDeriv k (deriv p) t : ℝ) : ℂ)) h0 hd n 0
  simpa only [Nat.cast_zero, sub_zero, iteratedDeriv_zero] using h

/-- `p′(a + u) / u^{μ-1} → μ p₀` as `u → 0+`. -/
private lemma tendsto_deriv_phase_div (hpq : HasEndpointPhaseExpansion J a μ lam p q pc qc) :
    Tendsto (fun u : ℝ => ((deriv p (a + u) : ℝ) : ℂ) / (u : ℂ) ^ ((μ : ℂ) - 1)) (𝓝[>] 0)
      (𝓝 ((μ * pc 0 : ℝ) : ℂ)) := by
  have h := (hasAsymptoticExpansion_div_rpow (g := deriv p) (κ := μ - 1)
    (c := fun s => ((s : ℝ) + μ) * pc s) fun N => by
      simpa only [add_sub_assoc] using hpq.isBigO_deriv_phase N).tendsto_constantCoeff
        Complex.tendsto_ofReal_nhdsGT_zero
  simp only [constantCoeff_mk, Nat.cast_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Complex.ofReal_div, Complex.ofReal_cpow (le_of_lt hu), Complex.ofReal_sub, Complex.ofReal_one]

/-- The derivatives of `q` have expansions in the powers `(t - a)^{s+λ-1-k}`. -/
private lemma jetExpansion_amplitude (hpq : HasEndpointPhaseExpansion J a μ lam p q pc qc)
    (n : ℕ) : HasShiftedPowerJetExpansion a n (lam - 1) q := by
  have h0 : ∀ k : ℕ, HasShiftedPowerExpansion a (lam - 1 - k) (iteratedDeriv k q) := by
    intro k
    refine hasShiftedPowerExpansion_iff_exists_isBigO.2
      ⟨fun s => qc s * (descPochhammer ℂ k).eval ((s : ℂ) + lam - 1), fun N => ?_⟩
    have hre : (lam - 1 - (k : ℂ)).re = lam.re - 1 - k := by
      rw [Complex.sub_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
    have hs : ∀ s : ℕ, (s : ℂ) + (lam - 1 - k) = (s : ℂ) + lam - 1 - k := fun s => by ring
    have hN : (N : ℝ) + (lam.re - 1 - k) = (N : ℝ) + lam.re - 1 - k := by ring
    simp only [hre, hs, hN]
    exact hpq.isBigO_amplitude k N
  have hd : ∀ k : ℕ, ∀ᶠ t in 𝓝[>] a,
      HasDerivAt (iteratedDeriv k q) (iteratedDeriv (k + 1) q t) t := by
    intro k
    filter_upwards [hpq.mem_nhdsGT] with t ht
    exact hpq.contDiffOn_amplitude.hasDerivAt_iteratedDeriv_of_isOpen
      (by exact_mod_cast ENat.natCast_lt_top k) hpq.isOpen ht
  have h := HasShiftedPowerJetExpansion.of_forall_hasDerivAt (G := fun k => iteratedDeriv k q)
    h0 hd n 0
  simpa only [Nat.cast_zero, sub_zero, iteratedDeriv_zero] using h

private lemma jetExpansion_phaseQuotient (hpq : HasEndpointPhaseExpansion J a μ lam p q pc qc)
    (s n : ℕ) : HasShiftedPowerJetExpansion a n (lam - μ - s * μ) (phaseQuotient p q s) := by
  have hL : ((μ * pc 0 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos hpq.mu_pos hpq.coeff_zero_pos).ne'
  have hinv := fun n => (hpq.jetExpansion_deriv_phase n).inv hL hpq.tendsto_deriv_phase_div
  induction s generalizing n with
  | zero =>
    have h := (hpq.jetExpansion_amplitude n).mul (hinv n)
    rw [show lam - 1 + -((μ : ℂ) - 1) = lam - μ - ((0 : ℕ) : ℂ) * μ by push_cast; ring] at h
    refine h.congr ?_
    filter_upwards with t
    rw [phaseQuotient_zero, div_eq_mul_inv]
  | succ s ih =>
    obtain ⟨-, g', hd, hg'⟩ := hasShiftedPowerJetExpansion_succ.1 (ih (n + 1))
    have h := hg'.mul (hinv n)
    rw [show lam - μ - s * μ - 1 + -((μ : ℂ) - 1) = lam - μ - ((s + 1 : ℕ) : ℂ) * μ by
      push_cast; ring] at h
    refine h.congr ?_
    filter_upwards [hd] with t ht
    rw [phaseQuotient_succ, ht.deriv, div_eq_mul_inv]

/-- As `t → a+`, `P_k(t) p′(t)` has an expansion in the powers `(t - a)^{s + (λ - kμ) - 1}`,
`s ≥ 0`. For `k = 0` this is the expansion of the amplitude `q = P₀ p′`. -/
theorem exists_isBigO_phaseQuotient_mul_deriv
    (hpq : HasEndpointPhaseExpansion J a μ lam p q pc qc) (k : ℕ) : ∃ d : ℕ → ℂ, ∀ N : ℕ,
      (fun t => phaseQuotient p q k t * ((deriv p t : ℝ) : ℂ) -
        ∑ s ∈ range N, d s * ((t - a : ℝ) : ℂ) ^ ((s : ℂ) + (lam - k * μ) - 1))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + (lam - k * μ).re - 1) := by
  have h := (hpq.jetExpansion_phaseQuotient k 0).hasShiftedPowerExpansion.mul
    (hpq.jetExpansion_deriv_phase 0).hasShiftedPowerExpansion
  rw [show lam - μ - k * μ + ((μ : ℂ) - 1) = lam - k * μ - 1 by ring] at h
  obtain ⟨d, hd⟩ := hasShiftedPowerExpansion_iff_exists_isBigO.1 h
  refine ⟨d, fun N => ?_⟩
  simpa only [add_sub_assoc, Complex.sub_re, Complex.one_re] using hd N

end HasEndpointPhaseExpansion

end Asymptotics
