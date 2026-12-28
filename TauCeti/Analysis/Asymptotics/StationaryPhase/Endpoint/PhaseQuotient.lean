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
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Topology.Algebra.Order.Group

/-!
# The functions `P_s` of stationary phase at an endpoint

Integrating `∫ e^{ixp(t)} q(t) dt` by parts repeatedly, where `p′ > 0`, produces the functions

`P₀ = q/p′`,   `P_{s+1} = P_s′/p′`,

that is `P_s = (p′⁻¹ d/dt)^s (q/p′)` (DLMF 2.3.21). They are `Asymptotics.phaseQuotient p q s`. In
the variable `v = p(t)` the function `P_s` is the `s`-th derivative of `q/p′`.

`Asymptotics.HasEndpointPhaseExpansion` collects the hypotheses (a) and (b) of DLMF §2.3(iv) on the
phase `p` and the amplitude `q`: both are smooth on an interval with left endpoint `a`, `p′ > 0`
there, and as `t → a+` the expansions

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
`p` and the amplitude `q` are smooth on `J`, an interval with left endpoint `a`, with `p′ > 0`
there, and as `t → a+`, for all `k` and `N`,

* `(d/dt)^k (p(t) - p(a)) - ∑_{s<N} p_s (d/dt)^k (t - a)^{s+μ} = O((t - a)^{N+μ-k})`, `p₀ > 0`;
* `(d/dt)^k q(t) - ∑_{s<N} q_s (d/dt)^k (t - a)^{s+λ-1} = O((t - a)^{N+Re λ-1-k})`,

where `μ > 0` and `Re λ > 0`, and the derivatives of the powers are written with falling
factorials. -/
structure HasEndpointPhaseExpansion (J : Set ℝ) (a μ : ℝ) (lam : ℂ) (p : ℝ → ℝ) (q : ℝ → ℂ)
    (pc : ℕ → ℝ) (qc : ℕ → ℂ) : Prop where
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

section PowExp

/-! ### Functions with expansions in shifted powers

`PowExp a κ g` says that `g(a + u) u^{-κ}` is an asymptotic power series in `u` as `u → 0+`, and
`JetExp a n κ g` that in addition the derivatives of `g` of order `k ≤ n` have such expansions with
exponent `κ - k`. These classes are closed under products and reciprocals, hence contain the `P_s`.
-/

/-- `g(a + u) = u^κ · (asymptotic power series in u)` as `u → 0+`. -/
private def PowExp (a : ℝ) (κ : ℂ) (g : ℝ → ℂ) : Prop :=
  ∃ P : ℂ⟦X⟧, HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n)
    (fun n => coeff n P) fun u => g (a + u) / (u : ℂ) ^ κ

/-- The derivatives `g^{(k)}`, `k ≤ n`, satisfy `PowExp a (κ - k)`. -/
private def JetExp (a : ℝ) : ℕ → ℂ → (ℝ → ℂ) → Prop
  | 0, κ, g => PowExp a κ g
  | n + 1, κ, g => PowExp a κ g ∧
      ∃ g' : ℝ → ℂ, (∀ᶠ t in 𝓝[>] a, HasDerivAt g (g' t) t) ∧ JetExp a n (κ - 1) g'

private lemma tendsto_ofReal_nhdsGT_zero : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) :=
  (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds

private lemma ofReal_ne_zero_of_mem {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) : (u : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (ne_of_gt hu)

variable {κ κ' : ℂ} {g h : ℝ → ℂ}

private lemma PowExp.congr (hg : PowExp a κ g) (hgh : g =ᶠ[𝓝[>] a] h) : PowExp a κ h := by
  obtain ⟨P, hP⟩ := hg
  refine ⟨P, hP.congr' ?_⟩
  filter_upwards [(TauCeti.tendsto_const_add_nhdsGT_zero a).eventually hgh] with u hu
  exact congrArg (· / (u : ℂ) ^ κ) hu

private lemma PowExp.add (hg : PowExp a κ g) (hh : PowExp a κ h) :
    PowExp a κ fun t => g t + h t := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨Q, hQ⟩ := hh
  refine ⟨P + Q, (hasAsymptoticExpansion_pow_add hP hQ).congr' ?_⟩
  filter_upwards with u
  simp only [Pi.add_apply, add_div]

private lemma PowExp.neg (hg : PowExp a κ g) : PowExp a κ fun t => -g t := by
  obtain ⟨P, hP⟩ := hg
  refine ⟨-P, (hasAsymptoticExpansion_pow_neg hP).congr' ?_⟩
  filter_upwards with u
  simp only [Pi.neg_apply, neg_div]

private lemma PowExp.mul (hg : PowExp a κ g) (hh : PowExp a κ' h) :
    PowExp a (κ + κ') fun t => g t * h t := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨Q, hQ⟩ := hh
  refine ⟨P * Q, (hasAsymptoticExpansion_pow_mul tendsto_ofReal_nhdsGT_zero hP hQ).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Pi.mul_apply, Complex.cpow_add _ _ (ofReal_ne_zero_of_mem hu), div_mul_div_comm]

private lemma PowExp.inv (hg : PowExp a κ g) {L : ℂ} (hL : L ≠ 0)
    (hlim : Tendsto (fun u : ℝ => g (a + u) / (u : ℂ) ^ κ) (𝓝[>] 0) (𝓝 L)) :
    PowExp a (-κ) fun t => (g t)⁻¹ := by
  obtain ⟨P, hP⟩ := hg
  have hP0 : constantCoeff P = L :=
    tendsto_nhds_unique (hP.tendsto_constantCoeff tendsto_ofReal_nhdsGT_zero) hlim
  refine ⟨P⁻¹, (hasAsymptoticExpansion_pow_inv tendsto_ofReal_nhdsGT_zero (hP0 ▸ hL)
    hP).congr' ?_⟩
  filter_upwards with u
  simp only [Pi.inv_apply, inv_div, Complex.cpow_neg, div_inv_eq_mul]
  rw [div_eq_mul_inv, mul_comm]

private lemma JetExp.powExp {n : ℕ} (hg : JetExp a n κ g) : PowExp a κ g := by
  cases n with
  | zero => exact hg
  | succ n => exact hg.1

private lemma JetExp.of_succ {n : ℕ} : ∀ {κ : ℂ} {g : ℝ → ℂ}, JetExp a (n + 1) κ g →
    JetExp a n κ g := by
  induction n with
  | zero => exact fun hg => hg.1
  | succ n ih =>
    rintro κ g ⟨h0, g', hd, hg'⟩
    exact ⟨h0, g', hd, ih hg'⟩

private lemma JetExp.congr {n : ℕ} (hg : JetExp a n κ g) (hgh : g =ᶠ[𝓝[>] a] h) :
    JetExp a n κ h := by
  cases n with
  | zero => exact PowExp.congr hg hgh
  | succ n =>
    obtain ⟨h0, g', hd, hg'⟩ := hg
    refine ⟨h0.congr hgh, g', ?_, hg'⟩
    -- `g = h` on some `(a, u)`, which is a neighbourhood of each of its points.
    obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hgh
    filter_upwards [hd, Ioo_mem_nhdsGT (mem_Ioi.1 hu)] with t ht htu
    refine ht.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htu.1 htu.2] with r hr
    have hghr : g r = h r := hs hr
    exact hghr.symm

private lemma JetExp.add {n : ℕ} : ∀ {κ : ℂ} {g h : ℝ → ℂ}, JetExp a n κ g → JetExp a n κ h →
    JetExp a n κ fun t => g t + h t := by
  induction n with
  | zero => exact fun hg hh => PowExp.add hg hh
  | succ n ih =>
    rintro κ g h ⟨hg0, g', hgd, hg'⟩ ⟨hh0, h', hhd, hh'⟩
    refine ⟨hg0.add hh0, fun t => g' t + h' t, ?_, ih hg' hh'⟩
    filter_upwards [hgd, hhd] with t h1 h2
    exact h1.add h2

private lemma JetExp.neg {n : ℕ} : ∀ {κ : ℂ} {g : ℝ → ℂ}, JetExp a n κ g →
    JetExp a n κ fun t => -g t := by
  induction n with
  | zero => exact fun hg => PowExp.neg hg
  | succ n ih =>
    rintro κ g ⟨hg0, g', hgd, hg'⟩
    refine ⟨hg0.neg, fun t => -g' t, ?_, ih hg'⟩
    filter_upwards [hgd] with t h1
    exact h1.neg

private lemma JetExp.mul {n : ℕ} : ∀ {κ κ' : ℂ} {g h : ℝ → ℂ}, JetExp a n κ g →
    JetExp a n κ' h → JetExp a n (κ + κ') fun t => g t * h t := by
  induction n with
  | zero => exact fun hg hh => PowExp.mul hg hh
  | succ n ih =>
    intro κ κ' g h hg hh
    have hgn := hg.of_succ
    have hhn := hh.of_succ
    obtain ⟨hg0, g', hgd, hg'⟩ := hg
    obtain ⟨hh0, h', hhd, hh'⟩ := hh
    refine ⟨hg0.mul hh0, fun t => g' t * h t + g t * h' t, ?_, ?_⟩
    · filter_upwards [hgd, hhd] with t h1 h2
      exact h1.mul h2
    · have h1 : JetExp a n (κ + κ' - 1) fun t => g' t * h t := by
        rw [show κ + κ' - 1 = κ - 1 + κ' by ring]
        exact ih hg' hhn
      have h2 : JetExp a n (κ + κ' - 1) fun t => g t * h' t := by
        rw [show κ + κ' - 1 = κ + (κ' - 1) by ring]
        exact ih hgn hh'
      exact h1.add h2

private lemma JetExp.inv {n : ℕ} (hg : JetExp a n κ g) {L : ℂ} (hL : L ≠ 0)
    (hlim : Tendsto (fun u : ℝ => g (a + u) / (u : ℂ) ^ κ) (𝓝[>] 0) (𝓝 L))
    (hne : ∀ᶠ t in 𝓝[>] a, g t ≠ 0) : JetExp a n (-κ) fun t => (g t)⁻¹ := by
  induction n with
  | zero => exact PowExp.inv hg hL hlim
  | succ n ih =>
    have hi := ih hg.of_succ
    obtain ⟨hg0, g', hgd, hg'⟩ := hg
    refine ⟨hg0.inv hL hlim, fun t => -(g' t * ((g t)⁻¹ * (g t)⁻¹)), ?_, ?_⟩
    · filter_upwards [hgd, hne] with t h1 h2
      refine (h1.inv h2).congr_deriv ?_
      field_simp
    · rw [show -κ - 1 = κ - 1 + (-κ + -κ) by ring]
      exact (hg'.mul (hi.mul hi)).neg

/-- A family of successive derivatives, each with an expansion in the right powers. -/
private lemma jetExp_of_forall {G : ℕ → ℝ → ℂ} (h0 : ∀ k : ℕ, PowExp a (κ - k) (G k))
    (hd : ∀ k, ∀ᶠ t in 𝓝[>] a, HasDerivAt (G k) (G (k + 1) t) t) (n : ℕ) :
    ∀ k : ℕ, JetExp a n (κ - k) (G k) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro k
    refine ⟨h0 k, G (k + 1), hd k, ?_⟩
    rw [show κ - k - 1 = κ - ((k + 1 : ℕ) : ℂ) by push_cast; ring]
    exact ih (k + 1)

/-- The expansion of a function in `PowExp a κ`, in the variable `t`. -/
private lemma PowExp.exists_isBigO (hg : PowExp a κ g) : ∃ d : ℕ → ℂ, ∀ N : ℕ,
    (fun t => g t - ∑ s ∈ range N, d s * ((t - a : ℝ) : ℂ) ^ ((s : ℂ) + κ))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + κ.re) := by
  obtain ⟨P, hP⟩ := hg
  refine ⟨fun s => coeff s P, fun N => ?_⟩
  have hsub : Tendsto (fun t : ℝ => t - a) (𝓝[>] a) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto' a 0
      (sub_self a)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : a < t) => mem_Ioi.2 (sub_pos.2 ht)⟩
  obtain ⟨C, hC⟩ := (hP.isBigO N).bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hsub.eventually hC, self_mem_nhdsWithin] with t ht hat
  have hu : 0 < t - a := sub_pos.2 hat
  have hu0 : ((t - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
  have hκ0 : ((t - a : ℝ) : ℂ) ^ κ ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl hu0)
  have hterm : ∀ s : ℕ, coeff s P * ((t - a : ℝ) : ℂ) ^ ((s : ℂ) + κ) =
      ((t - a : ℝ) : ℂ) ^ κ * (((t - a : ℝ) : ℂ) ^ s * coeff s P) := fun s => by
    rw [Complex.cpow_add _ _ hu0, Complex.cpow_natCast]
    ring
  have hrw : g t - ∑ s ∈ range N, coeff s P * ((t - a : ℝ) : ℂ) ^ ((s : ℂ) + κ) =
      ((t - a : ℝ) : ℂ) ^ κ * (g (a + (t - a)) / ((t - a : ℝ) : ℂ) ^ κ -
        ∑ s ∈ range N, ((t - a : ℝ) : ℂ) ^ s • coeff s P) := by
    simp only [hterm, smul_eq_mul]
    rw [← Finset.mul_sum, mul_sub, mul_div_cancel₀ _ hκ0, add_sub_cancel]
  have hnorm : ‖((t - a : ℝ) : ℂ) ^ N‖ = (t - a) ^ N := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le]
  simp only [hnorm] at ht
  rw [hrw, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu,
    Real.norm_of_nonneg (Real.rpow_nonneg hu.le _), Real.rpow_add hu, Real.rpow_natCast]
  calc (t - a) ^ κ.re * _ ≤ (t - a) ^ κ.re * (C * (t - a) ^ N) :=
        mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hu.le _)
    _ = C * ((t - a) ^ N * (t - a) ^ κ.re) := by ring

end PowExp

namespace HasEndpointPhaseExpansion

variable {μ : ℝ} {lam : ℂ} {pc : ℕ → ℝ} {qc : ℕ → ℂ}

/-- Derivatives of a function smooth on an open set, as unrestricted iterated derivatives. -/
private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} (hJ : IsOpen J) (hf : ContDiffOn ℝ ∞ f J) (k : ℕ) (ht : t ∈ J) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  have h := (contDiffWithinAt_univ.2
    (hf.contDiffAt (hJ.mem_nhds ht))).hasDerivAt_iteratedDerivWithin (k := k)
      (by exact_mod_cast ENat.natCast_lt_top k) univ_mem
  simpa only [iteratedDerivWithin_univ] using h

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
private lemma jetExp_deriv_phase (hpq : HasEndpointPhaseExpansion J a μ lam p q pc qc)
    (hJ : IsOpen J) (ha : J ∈ 𝓝[>] a) (n : ℕ) :
    JetExp a n ((μ : ℂ) - 1) fun t => ((deriv p t : ℝ) : ℂ) := by
  have h0 : ∀ k : ℕ, PowExp a ((μ : ℂ) - 1 - k)
      fun t => ((iteratedDeriv k (deriv p) t : ℝ) : ℂ) := by
    intro k
    have hk : ∀ N : ℕ, (fun t => iteratedDeriv k (deriv p) t - ∑ s ∈ range N,
        pc s * (descPochhammer ℝ (k + 1)).eval ((s : ℝ) + μ) *
          (t - a) ^ ((s : ℝ) + (μ - ((k + 1 : ℕ) : ℝ))))
        =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + (μ - ((k + 1 : ℕ) : ℝ))) := fun N => by
      have h := hpq.isBigO_phase (k + 1) N
      rw [iteratedDeriv_succ', deriv_sub_const_fun] at h
      simpa only [add_sub_assoc] using h
    refine ⟨_, (hasAsymptoticExpansion_div_rpow (g := iteratedDeriv k (deriv p))
      (κ := μ - ((k + 1 : ℕ) : ℝ))
      (c := fun s => pc s * (descPochhammer ℝ (k + 1)).eval ((s : ℝ) + μ)) hk).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [Complex.ofReal_div, Complex.ofReal_cpow (le_of_lt hu)]
    congr 2
    push_cast
    ring
  have hd : ∀ k : ℕ, ∀ᶠ t in 𝓝[>] a,
      HasDerivAt (fun t => ((iteratedDeriv k (deriv p) t : ℝ) : ℂ))
        ((iteratedDeriv (k + 1) (deriv p) t : ℝ) : ℂ) t := by
    intro k
    filter_upwards [ha] with t ht
    exact (hasDerivAt_iteratedDeriv_of_contDiffOn hJ
      ((contDiffOn_infty_iff_deriv_of_isOpen hJ).1 hpq.contDiffOn_phase).2 k ht).ofReal_comp
  have h := jetExp_of_forall (G := fun k t => ((iteratedDeriv k (deriv p) t : ℝ) : ℂ)) h0 hd n 0
  simpa only [Nat.cast_zero, sub_zero, iteratedDeriv_zero] using h

/-- `p′(a + u) / u^{μ-1} → μ p₀` as `u → 0+`. -/
private lemma tendsto_deriv_phase_div (hpq : HasEndpointPhaseExpansion J a μ lam p q pc qc) :
    Tendsto (fun u : ℝ => ((deriv p (a + u) : ℝ) : ℂ) / (u : ℂ) ^ ((μ : ℂ) - 1)) (𝓝[>] 0)
      (𝓝 ((μ * pc 0 : ℝ) : ℂ)) := by
  have h := (hasAsymptoticExpansion_div_rpow (g := deriv p) (κ := μ - 1)
    (c := fun s => ((s : ℝ) + μ) * pc s) fun N => by
      simpa only [add_sub_assoc] using hpq.isBigO_deriv_phase N).tendsto_constantCoeff
        tendsto_ofReal_nhdsGT_zero
  simp only [constantCoeff_mk, Nat.cast_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Complex.ofReal_div, Complex.ofReal_cpow (le_of_lt hu), Complex.ofReal_sub, Complex.ofReal_one]

/-- The derivatives of `q` have expansions in the powers `(t - a)^{s+λ-1-k}`. -/
private lemma jetExp_amplitude (hpq : HasEndpointPhaseExpansion J a μ lam p q pc qc)
    (hJ : IsOpen J) (ha : J ∈ 𝓝[>] a) (n : ℕ) : JetExp a n (lam - 1) q := by
  have h0 : ∀ k : ℕ, PowExp a (lam - 1 - k) (iteratedDeriv k q) := by
    intro k
    refine ⟨_, hasAsymptoticExpansion_div_cpow
      (c := fun s => qc s * (descPochhammer ℂ k).eval ((s : ℂ) + lam - 1)) fun N => ?_⟩
    have hre : (lam - 1 - (k : ℂ)).re = lam.re - 1 - k := by
      rw [Complex.sub_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
    have hs : ∀ s : ℕ, (s : ℂ) + (lam - 1 - k) = (s : ℂ) + lam - 1 - k := fun s => by ring
    have hN : (N : ℝ) + (lam.re - 1 - k) = (N : ℝ) + lam.re - 1 - k := by ring
    simp only [hre, hs, hN]
    exact hpq.isBigO_amplitude k N
  have hd : ∀ k : ℕ, ∀ᶠ t in 𝓝[>] a,
      HasDerivAt (iteratedDeriv k q) (iteratedDeriv (k + 1) q t) t := by
    intro k
    filter_upwards [ha] with t ht
    exact hasDerivAt_iteratedDeriv_of_contDiffOn hJ hpq.contDiffOn_amplitude k ht
  have h := jetExp_of_forall (G := fun k => iteratedDeriv k q) h0 hd n 0
  simpa only [Nat.cast_zero, sub_zero, iteratedDeriv_zero] using h

private lemma jetExp_phaseQuotient (hpq : HasEndpointPhaseExpansion J a μ lam p q pc qc)
    (hJ : IsOpen J) (ha : J ∈ 𝓝[>] a) (s : ℕ) :
    ∀ n, JetExp a n (lam - μ - s * μ) (phaseQuotient p q s) := by
  have hL : ((μ * pc 0 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos hpq.mu_pos hpq.coeff_zero_pos).ne'
  have hinv : ∀ n, JetExp a n (-((μ : ℂ) - 1)) fun t => ((deriv p t : ℝ) : ℂ)⁻¹ := fun n =>
    (hpq.jetExp_deriv_phase hJ ha n).inv hL hpq.tendsto_deriv_phase_div (by
      filter_upwards [ha] with t ht
      exact Complex.ofReal_ne_zero.2 (hpq.deriv_pos t ht).ne')
  induction s with
  | zero =>
    intro n
    have h := (hpq.jetExp_amplitude hJ ha n).mul (hinv n)
    rw [show lam - 1 + -((μ : ℂ) - 1) = lam - μ - ((0 : ℕ) : ℂ) * μ by push_cast; ring] at h
    refine h.congr ?_
    filter_upwards with t
    rw [phaseQuotient_zero, div_eq_mul_inv]
  | succ s ih =>
    intro n
    obtain ⟨-, g', hd, hg'⟩ := ih (n + 1)
    have h := hg'.mul (hinv n)
    rw [show lam - μ - s * μ - 1 + -((μ : ℂ) - 1) = lam - μ - ((s + 1 : ℕ) : ℂ) * μ by
      push_cast; ring] at h
    refine h.congr ?_
    filter_upwards [hd] with t ht
    rw [phaseQuotient_succ, ht.deriv, div_eq_mul_inv]

/-- As `t → a+`, `P_k(t) p′(t)` has an expansion in the powers `(t - a)^{s + (λ - kμ) - 1}`,
`s ≥ 0`. For `k = 0` this is the expansion of the amplitude `q = P₀ p′`. -/
theorem exists_isBigO_phaseQuotient_mul_deriv
    (hpq : HasEndpointPhaseExpansion J a μ lam p q pc qc) (hJ : IsOpen J) (ha : J ∈ 𝓝[>] a)
    (k : ℕ) : ∃ d : ℕ → ℂ, ∀ N : ℕ,
      (fun t => phaseQuotient p q k t * ((deriv p t : ℝ) : ℂ) -
        ∑ s ∈ range N, d s * ((t - a : ℝ) : ℂ) ^ ((s : ℂ) + (lam - k * μ) - 1))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + (lam - k * μ).re - 1) := by
  have h := ((hpq.jetExp_phaseQuotient hJ ha k 0).powExp).mul
    (hpq.jetExp_deriv_phase hJ ha 0).powExp
  rw [show lam - μ - k * μ + ((μ : ℂ) - 1) = lam - k * μ - 1 by ring] at h
  obtain ⟨d, hd⟩ := h.exists_isBigO
  refine ⟨d, fun N => ?_⟩
  simpa only [add_sub_assoc, Complex.sub_re, Complex.one_re] using hd N

end HasEndpointPhaseExpansion

end Asymptotics
