/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.LaplaceMethod.ChangeOfVariables
public import TauCeti.Analysis.Asymptotics.LaplaceMethod.Coefficients
import Mathlib.Analysis.Complex.Asymptotics
import TauCeti.Analysis.Asymptotics.Expansion.ComplexPowerLog
import TauCeti.Analysis.Asymptotics.Expansion.PowerSeries
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.LagrangeBurmann

/-!
# Laplace's method on the real line

Consider `I(x) = ∫_a^∞ e^{-x p(t)} q(t) dt` as `x → +∞`, where the phase `p` attains its infimum
only at the endpoint `a`, and as `t → a+`

`p(t) - p(a) ∼ ∑ pₛ (t - a) ^ (s + μ)`,   `q(t) ∼ ∑ qₛ (t - a) ^ (s + λ - 1)`,

with `μ > 0`, `p₀ > 0` and `Re λ > 0`, and with the expansion of `p` differentiable termwise. The
substitution `v = p(t) - p(a)` turns `I` into a Laplace transform with amplitude
`f(v) = q(t) / p′(t)`; this file shows that `f(v) ∼ ∑ bₛ v ^ ((s + λ - μ)/μ)` as `v → 0+`
(DLMF 2.3.16), with the coefficients `bₛ` of `Asymptotics.laplaceCoeff`, and then Watson's lemma
gives Laplace's method (DLMF 2.3.15):

`e^{x p(a)} I(x) ∼ ∑ Γ((s + λ)/μ) bₛ x ^ (-(s + λ)/μ)`   as `x → +∞`.

The proof of 2.3.16 works with asymptotic power series in `u = t - a`. The functions
`P̂(u) = (p(a + u) - p(a)) / u ^ μ`, `D̂(u) = p′(a + u) / u ^ (μ - 1)` and
`Q̂(u) = q(a + u) / u ^ (λ - 1)` have the asymptotic power series `P = ∑ pₛ Xˢ`, `μ P + X P′` and
`Q = ∑ qₛ Xˢ`. In the variable `w = v ^ (1/μ)` the equation `v = u ^ μ P̂(u)` reads
`w = u P̂(u) ^ (1/μ)`, which inverts to an asymptotic power series `u ∼ U(w)` with
`U = X P(U) ^ (-1/μ)`. Then `f(v) = v ^ ((λ - μ)/μ) K̂(u)` with
`K̂ = P̂ ^ (-(λ - μ)/μ) Q̂ / D̂`, and the coefficients of the composite series are identified by
`Asymptotics.coeff_subst_eq_laplaceCoeff`.

## Main results

* `Asymptotics.hasAsymptoticExpansion_laplace_amplitude`: DLMF 2.3.16, the expansion of
  `q(T(p(a) + v)) / p′(T(p(a) + v))` as `v → 0+`, where `T` is the inverse of `p` near `a`.
* `Asymptotics.hasAsymptoticExpansion_laplace_method`: Laplace's method on the real line,
  DLMF 2.3.13–2.3.15.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.3(iii),
  <https://dlmf.nist.gov/2.3#iii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 3, §§7–8.
-/

public section

open MeasureTheory Set Filter Finset PowerSeries
open scoped Topology

namespace Asymptotics

/-- An expansion `g(t) ∼ ∑ cₛ (t - a) ^ (s + κ)` as `t → a+` makes `g(a + u) / u ^ κ` an
asymptotic power series in `u` as `u → 0+`. -/
private lemma hasAsymptoticExpansion_div_cpow {g : ℝ → ℂ} {a : ℝ} {c : ℕ → ℂ} {κ : ℂ}
    (hg : ∀ N, (fun t => g t - ∑ s ∈ range N, c s * ((t - a : ℝ) : ℂ) ^ ((s : ℂ) + κ))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + κ.re)) :
    HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n) (fun n => coeff n (mk c))
      fun u => g (a + u) / (u : ℂ) ^ κ := by
  refine .of_isBigO fun N => ?_
  have htend : Tendsto (fun u : ℝ => a + u) (𝓝[>] 0) (𝓝[>] a) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 a
      (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun u (hu : 0 < u) => by simpa using hu⟩
  have hgN : (fun u : ℝ => g (a + u) - ∑ s ∈ range N, c s * (u : ℂ) ^ ((s : ℂ) + κ))
      =O[𝓝[>] 0] fun u => u ^ ((N : ℝ) + κ.re) := by
    simpa only [Function.comp_def, add_sub_cancel_left] using (hg N).comp_tendsto htend
  have h1 : (fun u : ℝ => (u : ℂ) ^ (-κ)) =O[𝓝[>] 0] fun u => u ^ (-κ.re) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _),
      one_mul, Complex.neg_re]
  refine ((hgN.mul h1).trans (IsBigO.of_bound 1 ?_)).congr' ?_ EventuallyEq.rfl
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [← Real.rpow_add hu, add_neg_cancel_right, Real.rpow_natCast, one_mul, norm_pow, norm_pow,
      Complex.norm_real]
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    simp only [coeff_mk, smul_eq_mul, sub_mul, Finset.sum_mul, Complex.cpow_neg,
      div_eq_mul_inv]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [Complex.cpow_add _ _ hu0, Complex.cpow_natCast]
    field_simp [Complex.cpow_ne_zero_iff, hu0]

/-- The real form of `hasAsymptoticExpansion_div_cpow`: an expansion
`g(t) ∼ ∑ cₛ (t - a) ^ (s + κ)` as `t → a+` with real data makes `g(a + u) / u ^ κ` an asymptotic
power series in `u` as `u → 0+`. -/
private lemma hasAsymptoticExpansion_div_rpow {g : ℝ → ℝ} {a : ℝ} {c : ℕ → ℝ} {κ : ℝ}
    (hg : ∀ N, (fun t => g t - ∑ s ∈ range N, c s * (t - a) ^ ((s : ℝ) + κ))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + κ)) :
    HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n)
      (fun n => coeff n (mk fun s => (c s : ℂ))) fun u => ((g (a + u) / u ^ κ : ℝ) : ℂ) := by
  refine (hasAsymptoticExpansion_div_cpow (g := fun t => (g t : ℂ)) (a := a) (κ := κ)
    fun N => ?_).congr' ?_
  · refine (Complex.isBigO_ofReal_left.2 (hg N)).congr' ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin] with t (ht : a < t)
    push_cast [Complex.ofReal_cpow (sub_pos.2 ht).le]
    rfl
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    push_cast [Complex.ofReal_cpow hu.le]
    rfl

/-- A continuous, strictly increasing `p` on `[a, b]` with a left inverse `T` there: for small
`v > 0`, `T (p a + v) - a` is the unique `u ∈ (0, b - a)` with `p (a + u) = p a + v`, and it tends
to `0+` with `v`. -/
private lemma eventually_apply_and_tendsto_of_leftInvOn {p T : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hpc : ContinuousOn p (Icc a b)) (hmono : StrictMonoOn p (Icc a b))
    (hT : ∀ t ∈ Icc a b, T (p t) = t) :
    (∀ᶠ v in 𝓝[>] (0 : ℝ), p (T (p a + v)) = p a + v) ∧
      Tendsto (fun v => T (p a + v) - a) (𝓝[>] 0) (𝓝[>] 0) := by
  -- For `c ∈ (a, b]` and `v ∈ (0, p c - p a)`, `T (p a + v) ∈ (a, c)` solves `p t = p a + v`.
  have key : ∀ c ∈ Ioc a b, ∀ᶠ v in 𝓝[>] (0 : ℝ),
      T (p a + v) ∈ Ioo a c ∧ p (T (p a + v)) = p a + v := by
    intro c hc
    have hpc' : p a < p c :=
      hmono (left_mem_Icc.2 hab.le) ⟨hc.1.le, hc.2⟩ hc.1
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hpc')] with v hv
    obtain ⟨t, ht, hpt⟩ := intermediate_value_Ioo hc.1.le (hpc.mono (Icc_subset_Icc_right hc.2))
      (show p a + v ∈ Ioo (p a) (p c) from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    rw [← hpt, hT t ⟨ht.1.le, ht.2.le.trans hc.2⟩]
    exact ⟨ht, rfl⟩
  refine ⟨(key b ⟨hab, le_rfl⟩).mono fun v hv => hv.2, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩⟩
  · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [key b ⟨hab, le_rfl⟩] with v hv
      linarith [hv.1.1]
    · filter_upwards [key (a + min c (b - a))
        ⟨by linarith [lt_min hc (sub_pos.2 hab)], by linarith [min_le_right c (b - a)]⟩] with v hv
      linarith [hv.1.2, min_le_left c (b - a)]
  · filter_upwards [key b ⟨hab, le_rfl⟩] with v hv
    exact sub_pos.2 hv.1.1

/-- Near the endpoint, the phase of Laplace's method is continuous and increasing: if
`p(t) - p(a) ∼ ∑ pₛ (t - a) ^ (s + μ)` and `p′(t) ∼ ∑ (s + μ) pₛ (t - a) ^ (s + μ - 1)` as
`t → a+` with `p₀ > 0`, and `p′` is the derivative of `p` on `(a, a + ε)`, then there is
`b ∈ (a, a + ε)` with `p` continuous on `[a, b]` and `p′ > 0` on `(a, b)`. -/
private lemma exists_continuousOn_Icc_and_deriv_pos {p p' : ℝ → ℝ} {a ε μ : ℝ} {pc : ℕ → ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hp0 : 0 < pc 0)
    (hp : ∀ N, (fun t => p t - p a - ∑ s ∈ range N, pc s * (t - a) ^ ((s : ℝ) + μ))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + μ))
    (hp' : ∀ N, (fun t => p' t - ∑ s ∈ range N, ((s : ℝ) + μ) * pc s * (t - a) ^ ((s : ℝ) + μ - 1))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + μ - 1))
    (hpd : ∀ t ∈ Ioo a (a + ε), HasDerivAt p (p' t) t) :
    ∃ b, a < b ∧ b < a + ε ∧ ContinuousOn p (Icc a b) ∧ ∀ t ∈ Ioo a b, 0 < p' t := by
  -- `p′(a + u) / u ^ (μ - 1) → μ p₀ > 0`, so `p′ > 0` on some `(a, a + δ)`.
  have hD := hasAsymptoticExpansion_div_rpow (g := p') (κ := μ - 1)
    (c := fun s => ((s : ℝ) + μ) * pc s) fun N => by simpa only [add_sub_assoc] using hp' N
  have hw : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  have hlim := (Complex.continuous_re.tendsto _).comp (hD.tendsto_constantCoeff hw)
  simp only [Function.comp_def, Complex.ofReal_re, constantCoeff_mk, CharP.cast_eq_zero,
    zero_add] at hlim
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hlim.eventually (lt_mem_nhds (mul_pos hμ hp0))).and self_mem_nhdsWithin)
  have hδ' : 0 < δ := hδ
  have hb := min_le_left (δ / 2) (ε / 2)
  have hb' := min_le_right (δ / 2) (ε / 2)
  refine ⟨a + min (δ / 2) (ε / 2), by simp [hδ', hε], by linarith, fun t ht => ?_,
    fun t ht => ?_⟩
  · obtain rfl | hat := ht.1.eq_or_lt
    · -- Continuity at `a` from the right: `p(t) - p(a) = O((t - a) ^ μ)`.
      have h0 : Tendsto (fun s => (s - a) ^ (((0 : ℕ) : ℝ) + μ)) (𝓝[>] a) (𝓝 0) := by
        have h : Tendsto (fun s : ℝ => s - a) (𝓝[>] a) (𝓝 0) :=
          ((continuous_id.sub continuous_const).tendsto' a 0 (sub_self a)).mono_left
            nhdsWithin_le_nhds
        simpa [Function.comp_def, Real.zero_rpow hμ.ne'] using
          (Real.continuousAt_rpow_const 0 μ (Or.inr hμ.le)).tendsto.comp h
      have h1 : Tendsto p (𝓝[>] a) (𝓝 (p a)) := by
        have h := (hp 0).trans_tendsto h0
        simp only [Finset.range_zero, sum_empty, sub_zero] at h
        exact tendsto_sub_nhds_zero_iff.1 h
      exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
    · exact (hpd t ⟨hat, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  · obtain ⟨hu, -⟩ := hδs ⟨sub_pos.2 ht.1, by linarith [ht.2]⟩
    rw [add_sub_cancel] at hu
    exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos (sub_pos.2 ht.1) _)).1 hu

/-- The inverse change of variables of Laplace's method as an asymptotic power series. If
`P̂(u) ∼ P` as `u → 0+` with `P(0) = p₀ > 0`, and `y(v) → 0+` solves `y(v) ^ μ P̂(y(v)) = v`, then
`y(v)` is an asymptotic power series `U` in `w = v ^ (1/μ)`, where `U = X P(U) ^ (-1/μ)`. -/
private lemma exists_hasAsymptoticExpansion_inverse {Pr y : ℝ → ℝ} {μ p₀ : ℝ} {P : ℂ⟦X⟧}
    (hμ : 0 < μ) (hp₀ : 0 < p₀) (hP : constantCoeff P = p₀)
    (hPr : HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n) (fun n => coeff n P)
      fun u => (Pr u : ℂ))
    (hy : Tendsto y (𝓝[>] 0) (𝓝[>] 0)) (hyv : ∀ᶠ v in 𝓝[>] 0, y v ^ μ * Pr (y v) = v) :
    ∃ U : ℂ⟦X⟧, U = X * (P.formalCpow (Real.log p₀ : ℂ) (-1 / μ)).subst U ∧
      HasAsymptoticExpansion (𝓝[>] 0) (fun n (v : ℝ) => ((v ^ μ⁻¹ : ℝ) : ℂ) ^ n)
        (fun n => coeff n U) fun v => (y v : ℂ) := by
  set ℓ : ℂ := (Real.log p₀ : ℂ)
  have hPℓ : constantCoeff P = Complex.exp ℓ := by
    rw [hP, ← Complex.ofReal_exp, Real.exp_log hp₀]
  have hlog : Complex.log (constantCoeff P) = ℓ := by rw [hP, ← Complex.ofReal_log hp₀.le]
  have hw0 : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < Pr u := by
    have h := (Complex.continuous_re.tendsto _).comp (hPr.tendsto_constantCoeff hw0)
    simp only [Function.comp_def, Complex.ofReal_re, hP] at h
    exact h.eventually (lt_mem_nhds hp₀)
  -- `H(u) = u P̂(u) ^ (1/μ) ∼ X P ^ (1/μ)`.
  set Ψ : ℂ⟦X⟧ := X * P.formalCpow ℓ ((μ⁻¹ : ℝ) : ℂ)
  have hH : HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n) (fun n => coeff n Ψ)
      fun u => ((u * Pr u ^ μ⁻¹ : ℝ) : ℂ) := by
    have hX := hasAsymptoticExpansion_pow_eval hw0 Polynomial.X
    have hc := hasAsymptoticExpansion_pow_cpow hw0
      (hP ▸ Complex.ofReal_mem_slitPlane.2 hp₀) hPr ((μ⁻¹ : ℝ) : ℂ)
    rw [hlog] at hc
    refine ((hasAsymptoticExpansion_pow_mul hw0 hX hc).congr_coeff fun n => by
      rw [Polynomial.coe_X]).congr' ?_
    filter_upwards [hPos] with u hu
    simp [Complex.ofReal_cpow hu.le]
  have hΨ0 : constantCoeff Ψ = 0 := by simp [Ψ]
  have hΨ1 : coeff 1 Ψ ≠ 0 := by
    simp [Ψ, coeff_succ_X_mul, constantCoeff_formalCpow hPℓ, Complex.exp_ne_zero]
  -- `H(y(v)) = v ^ (1/μ)`.
  have heq : ∀ᶠ v in 𝓝[>] (0 : ℝ), ((y v * Pr (y v) ^ μ⁻¹ : ℝ) : ℂ) = ((v ^ μ⁻¹ : ℝ) : ℂ) := by
    filter_upwards [hyv, hy.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with v hv
      (hyp : 0 < y v) (hvp : 0 < v)
    have hPy : 0 ≤ Pr (y v) := by
      by_contra h
      have := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hyp μ) (not_le.1 h)
      linarith
    have h : (y v ^ μ * Pr (y v)) ^ μ⁻¹ = y v * Pr (y v) ^ μ⁻¹ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hyp.le _) hPy, Real.rpow_rpow_inv hyp.le hμ.ne']
    rw [← h, hv]
  refine ⟨Ψ.substInvOfIsUnit hΨ1.isUnit, ?_,
    hasAsymptoticExpansion_pow_substInv hw0 hH hΨ0 hΨ1 hy heq⟩
  -- From `U P(U) ^ (1/μ) = X` and `P ^ (1/μ) P ^ (-1/μ) = 1`.
  set U := Ψ.substInvOfIsUnit hΨ1.isUnit
  have hS : HasSubst U := HasSubst.substInvOfIsUnit _ _
  have hU := subst_substInvOfIsUnit_right Ψ hΨ0 hΨ1.isUnit
  rw [subst_mul hS, subst_X hS] at hU
  have hone : P.formalCpow ℓ ((μ⁻¹ : ℝ) : ℂ) * P.formalCpow ℓ (-1 / μ) = 1 := by
    rw [← formalCpow_add hPℓ, show ((μ⁻¹ : ℝ) : ℂ) + -1 / μ = 0 by push_cast; ring,
      formalCpow_zero]
  rw [← hU, mul_assoc, ← subst_mul hS, hone, subst_one, mul_one]

/-- For positive reals with `y ^ μ P = v`, `y ^ z = v ^ (z/μ) P ^ (-z/μ)` with principal powers. -/
private lemma cpow_eq_cpow_div_mul_cpow {y P v μ : ℝ} (hy : 0 < y) (hP : 0 < P) (hμ : μ ≠ 0)
    (hv : y ^ μ * P = v) (z : ℂ) :
    (y : ℂ) ^ z = (v : ℂ) ^ (z / μ) * (P : ℂ) ^ (-z / μ) := by
  have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [← hv, Complex.ofReal_mul, Complex.ofReal_mul_cpow (Real.rpow_nonneg hy.le _),
    ← Complex.cpow_mul_ofReal_nonneg hy.le, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hμ),
    mul_assoc, ← Complex.cpow_add _ _ hP0, neg_div, add_neg_cancel, Complex.cpow_zero, mul_one]

/-- The scale of DLMF 2.3.16 in terms of `w = v ^ (1/μ)`:
`v ^ ((s + λ - μ)/μ) = v ^ ((λ - μ)/μ) w ^ s` for `v > 0`. -/
private lemma cpow_add_div_eq_mul_pow {v μ : ℝ} (hv : 0 < v) (lam : ℂ) (s : ℕ) :
    (v : ℂ) ^ (((s : ℂ) + lam - μ) / μ) = (v : ℂ) ^ ((lam - μ) / μ) * ((v ^ μ⁻¹ : ℝ) : ℂ) ^ s := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [Complex.ofReal_cpow hv.le, ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hv0]
  congr 1
  push_cast
  ring

/-- **DLMF 2.3.16 in the variable `u = t - a`.** Let `P̂(u) ∼ P`, `D̂(u) ∼ μ P + X P′` and
`Q̂(u) ∼ Q` as `u → 0+`, with `P(0) = p₀ > 0`, and let `y(v) → 0+` solve `y(v) ^ μ P̂(y(v)) = v`.
Then `y(v) ^ (λ - μ) Q̂(y(v)) / D̂(y(v)) ∼ ∑ bₛ v ^ ((s + λ - μ)/μ)` as `v → 0+`. -/
private lemma hasAsymptoticExpansion_amplitude_of_inverse {Pr Dr y : ℝ → ℝ} {Qc : ℝ → ℂ}
    {μ p₀ : ℝ} {lam : ℂ} {P Q : ℂ⟦X⟧} (hμ : 0 < μ) (hp₀ : 0 < p₀) (hP : constantCoeff P = p₀)
    (hPr : HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n) (fun n => coeff n P)
      fun u => (Pr u : ℂ))
    (hDr : HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n)
      (fun n => coeff n (C (μ : ℂ) * P + X * d⁄dX P)) fun u => (Dr u : ℂ))
    (hQc : HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n) (fun n => coeff n Q) Qc)
    (hy : Tendsto y (𝓝[>] 0) (𝓝[>] 0)) (hyv : ∀ᶠ v in 𝓝[>] 0, y v ^ μ * Pr (y v) = v) :
    HasAsymptoticExpansion (𝓝[>] 0) (fun s (v : ℝ) => (v : ℂ) ^ (((s : ℂ) + lam - μ) / μ))
      (laplaceCoeff μ lam (Real.log p₀) P Q)
      fun v => (y v : ℂ) ^ (lam - μ) * Qc (y v) / Dr (y v) := by
  have hPℓ : constantCoeff P = Complex.exp (Real.log p₀ : ℂ) := by
    rw [hP, ← Complex.ofReal_exp, Real.exp_log hp₀]
  have hw0 : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun v : ℝ => ((v ^ μ⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 μ⁻¹ (Or.inr (inv_nonneg.2 hμ.le))).tendsto.comp
      (tendsto_id (x := 𝓝[>] (0 : ℝ)) |>.mono_right nhdsWithin_le_nhds))
    rw [Real.zero_rpow (inv_ne_zero hμ.ne')] at h
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h
  obtain ⟨U, hU, hyU⟩ := exists_hasAsymptoticExpansion_inverse hμ hp₀ hP hPr hy hyv
  -- `K̂(u) = P̂(u) ^ (-(λ - μ)/μ) Q̂(u) / D̂(u) ∼ K`, hence `K̂(y(v)) ∼ K(U)` in `w = v ^ (1/μ)`.
  have hc := hasAsymptoticExpansion_pow_cpow hw0 (hP ▸ Complex.ofReal_mem_slitPlane.2 hp₀) hPr
    (-(lam - μ) / μ)
  rw [hP, ← Complex.ofReal_log hp₀.le] at hc
  have hK := hasAsymptoticExpansion_pow_div hw0 (by simp [hP, hμ.ne', hp₀.ne'])
    (hasAsymptoticExpansion_pow_mul hw0 hc hQc) hDr
  have hcomp := (hasAsymptoticExpansion_pow_subst hw hy
    (constantCoeff_eq_zero_of_eq_X_mul_subst hU) hK hyU).congr_coeff
    (coeff_subst_eq_laplaceCoeff hμ.ne' hPℓ hU)
  -- Multiply by `v ^ ((λ - μ)/μ)` and compare scales.
  refine .of_isBigO fun N => ?_
  refine (((isBigO_refl (fun v : ℝ => (v : ℂ) ^ ((lam - μ) / μ)) _).mul (hcomp.isBigO N)).congr' ?_
    ?_)
  · filter_upwards [hyv, hy.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with v hv
      (hyp : 0 < y v) (hvp : 0 < v)
    have hPy : 0 < Pr (y v) := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hyp.le μ) (not_lt.1 h)
      linarith
    simp only [Pi.div_apply, Pi.mul_apply, smul_eq_mul, mul_sub, Finset.mul_sum,
      cpow_add_div_eq_mul_pow hvp lam, cpow_eq_cpow_div_mul_cpow hyp hPy hμ.ne' hv]
    ring_nf
  · filter_upwards [self_mem_nhdsWithin] with v (hvp : 0 < v)
    rw [cpow_add_div_eq_mul_pow hvp lam]

variable {p p' : ℝ → ℝ} {q : ℝ → ℂ} {a ε μ : ℝ} {lam : ℂ} {pc : ℕ → ℝ} {qc : ℕ → ℂ}

/-- **DLMF 2.3.16: the amplitude of Laplace's method in the variable `v = p(t) - p(a)`.** Let
`μ > 0` and, as `t → a+` and for every `N`,
* `p(t) - p(a) - ∑_{s<N} pₛ (t - a) ^ (s + μ) = O((t - a) ^ (N + μ))`, with `p₀ > 0`;
* `p′(t) - ∑_{s<N} (s + μ) pₛ (t - a) ^ (s + μ - 1) = O((t - a) ^ (N + μ - 1))`, where `p′` is the
  derivative of `p` on `(a, a + ε)`;
* `q(t) - ∑_{s<N} qₛ (t - a) ^ (s + λ - 1) = O((t - a) ^ (N + Re λ - 1))`.

If `T` is the inverse of `p` on `[a, a + ε)`, then
`q(T(p(a) + v)) / p′(T(p(a) + v)) ∼ ∑ bₛ v ^ ((s + λ - μ)/μ)` as `v → 0+`, where `bₛ` are the
Laplace coefficients `Asymptotics.laplaceCoeff` for the branch `ℓ = log p₀`. -/
theorem hasAsymptoticExpansion_laplace_amplitude {T : ℝ → ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hp0 : 0 < pc 0)
    (hp : ∀ N, (fun t => p t - p a - ∑ s ∈ range N, pc s * (t - a) ^ ((s : ℝ) + μ))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + μ))
    (hp' : ∀ N, (fun t => p' t - ∑ s ∈ range N, ((s : ℝ) + μ) * pc s * (t - a) ^ ((s : ℝ) + μ - 1))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + μ - 1))
    (hq : ∀ N, (fun t => q t - ∑ s ∈ range N, qc s * ((t - a : ℝ) : ℂ) ^ ((s : ℂ) + lam - 1))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + lam.re - 1))
    (hpd : ∀ t ∈ Ioo a (a + ε), HasDerivAt p (p' t) t) (hT : ∀ t ∈ Ico a (a + ε), T (p t) = t) :
    HasAsymptoticExpansion (𝓝[>] 0) (fun s (v : ℝ) => (v : ℂ) ^ (((s : ℂ) + lam - μ) / μ))
      (laplaceCoeff μ lam (Real.log (pc 0)) (mk fun s => (pc s : ℂ)) (mk qc))
      fun v => q (T (p a + v)) / p' (T (p a + v)) := by
  obtain ⟨b, hab, hbε, hpc, hpos⟩ := exists_continuousOn_Icc_and_deriv_pos hε hμ hp0 hp hp' hpd
  have hmono := TauCeti.strictMonoOn_Icc_of_hasDerivAt_pos hpc
    (fun t ht => hpd t ⟨ht.1, ht.2.trans hbε⟩) hpos
  obtain ⟨hpT, hy⟩ := eventually_apply_and_tendsto_of_leftInvOn hab hpc hmono
    fun t ht => hT t ⟨ht.1, ht.2.trans_lt hbε⟩
  -- The expansions of `p(a + u) - p(a)`, `p′(a + u)` and `q(a + u)` in powers of `u`.
  have hPr := hasAsymptoticExpansion_div_rpow (g := fun t => p t - p a) hp
  have hDr : HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n)
      (fun n => coeff n (C (μ : ℂ) * mk (fun s => (pc s : ℂ)) +
        X * d⁄dX (mk fun s => (pc s : ℂ)))) fun u => ((p' (a + u) / u ^ (μ - 1) : ℝ) : ℂ) :=
    (hasAsymptoticExpansion_div_rpow (g := p') (κ := μ - 1)
      (c := fun s => ((s : ℝ) + μ) * pc s) fun N => by
        simpa only [add_sub_assoc] using hp' N).congr_coeff fun n => by
      simp only [coeff_mk, map_add, coeff_C_mul, coeff_X_mul_derivative]
      push_cast
      ring
  have hQc := hasAsymptoticExpansion_div_cpow (g := q) (κ := lam - 1) fun N => by
    simpa only [add_sub_assoc, Complex.sub_re, Complex.one_re] using hq N
  have hA := hasAsymptoticExpansion_amplitude_of_inverse (lam := lam) hμ hp0 (by simp) hPr hDr hQc
    hy (by
    filter_upwards [hpT, hy.eventually self_mem_nhdsWithin] with v hv (hyv : 0 < T (p a + v) - a)
    rw [add_sub_cancel, hv, add_sub_cancel_left]
    field_simp [(Real.rpow_pos_of_pos hyv μ).ne'])
  refine hA.congr' ?_
  filter_upwards [hy.eventually self_mem_nhdsWithin,
    hy.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hab)))]
    with v (hyv : 0 < T (p a + v) - a) (hyb : T (p a + v) - a < b - a)
  have hy0 : ((T (p a + v) - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hyv.ne'
  have hp'0 : (p' (T (p a + v)) : ℂ) ≠ 0 := by
    exact_mod_cast (hpos _ ⟨by linarith, by linarith⟩).ne'
  rw [add_sub_cancel, Complex.ofReal_div, Complex.ofReal_cpow hyv.le,
    show lam - μ = (lam - 1) - ((μ - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.cpow_sub _ _ hy0]
  have h1 : ((T (p a + v) - a : ℝ) : ℂ) ^ (lam - 1) ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl hy0)
  have h2 : ((T (p a + v) - a : ℝ) : ℂ) ^ ((μ - 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.2 (.inl hy0)
  field_simp

/-- **Laplace's method on the real line** (DLMF 2.3.13–2.3.15). Let `μ > 0` and `Re λ > 0`, and
let `p : ℝ → ℝ`, `q : ℝ → ℂ` satisfy, as `t → a+` and for every `N`,
* `p(t) - p(a) - ∑_{s<N} pₛ (t - a) ^ (s + μ) = O((t - a) ^ (N + μ))`, with `p₀ > 0`;
* `p′(t) - ∑_{s<N} (s + μ) pₛ (t - a) ^ (s + μ - 1) = O((t - a) ^ (N + μ - 1))`, where `p′` is the
  derivative of `p` on `(a, a + ε)`;
* `q(t) - ∑_{s<N} qₛ (t - a) ^ (s + λ - 1) = O((t - a) ^ (N + Re λ - 1))`.

Suppose also that for every `c > a` there is `η > 0` with `p(t) ≥ p(a) + η` for `t ≥ c`, that `p`
is almost everywhere measurable on `(a, ∞)`, and that `t ↦ e^{-x₀ p(t)} q(t)` is integrable on
`(a, ∞)`. Then, as `x → +∞`,

`e^{x p(a)} ∫_a^∞ e^{-x p(t)} q(t) dt ∼ ∑ Γ((s + λ)/μ) bₛ x ^ (-(s + λ)/μ)`,

where `bₛ` are the Laplace coefficients `Asymptotics.laplaceCoeff` for the branch `ℓ = log p₀`. -/
theorem hasAsymptoticExpansion_laplace_method {x₀ : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hlam : 0 < lam.re) (hp0 : 0 < pc 0)
    (hp : ∀ N, (fun t => p t - p a - ∑ s ∈ range N, pc s * (t - a) ^ ((s : ℝ) + μ))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + μ))
    (hp' : ∀ N, (fun t => p' t - ∑ s ∈ range N, ((s : ℝ) + μ) * pc s * (t - a) ^ ((s : ℝ) + μ - 1))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + μ - 1))
    (hq : ∀ N, (fun t => q t - ∑ s ∈ range N, qc s * ((t - a : ℝ) : ℂ) ^ ((s : ℂ) + lam - 1))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + lam.re - 1))
    (hpd : ∀ t ∈ Ioo a (a + ε), HasDerivAt p (p' t) t)
    (hpη : ∀ c > a, ∃ η > 0, ∀ t ≥ c, p a + η ≤ p t)
    (hpm : AEMeasurable p (volume.restrict (Ioi a)))
    (hint : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ioi a)) :
    HasAsymptoticExpansion atTop (fun s (x : ℝ) => (x : ℂ) ^ (-(((s : ℂ) + lam) / μ)))
      (fun s => Complex.Gamma (((s : ℂ) + lam) / μ) *
        laplaceCoeff μ lam (Real.log (pc 0)) (mk fun s => (pc s : ℂ)) (mk qc) s)
      fun x => Real.exp (x * p a) • ∫ t in Ioi a, Real.exp (-x * p t) • q t := by
  obtain ⟨b, hab, hbε, hpc, hpos⟩ := exists_continuousOn_Icc_and_deriv_pos hε hμ hp0 hp hp' hpd
  have hpd' : ∀ t ∈ Ioo a b, HasDerivAt p (p' t) t := fun t ht => hpd t ⟨ht.1, ht.2.trans hbε⟩
  have hinj := (TauCeti.strictMonoOn_Icc_of_hasDerivAt_pos hpc hpd' hpos).injOn
  -- The amplitude in the variable `v = p(t) - p(a)`, through the inverse of `p` on `[a, b]`.
  set T := Function.invFunOn p (Icc a b)
  have hT : ∀ t ∈ Icc a b, T (p t) = t := fun t ht => hinj.leftInvOn_invFunOn ht
  have hA := hasAsymptoticExpansion_laplace_amplitude (lam := lam) (ε := b - a) (T := T)
    (sub_pos.2 hab) hμ hp0 hp hp' hq (fun t ht => hpd' t ⟨ht.1, by linarith [ht.2]⟩)
    fun t ht => hT t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨η, hη, hpη⟩ := hpη b hab
  refine hasAsymptoticExpansion_laplace_method_of_eq_deriv_smul
    (f := fun v => q (T (p a + v)) / p' (T (p a + v))) (fun s => ?_) hab hpc hpd' hpos
    (fun t ht => ?_) hη (fun t ht => hpη t ht)
    (hpm.mono_measure (Measure.restrict_mono (Ici_subset_Ioi.2 hab) le_rfl)) hint fun N => ?_
  · rw [Complex.div_ofReal_re, Complex.add_re, Complex.natCast_re]
    positivity
  · have hp'0 : (p' t : ℂ) ≠ 0 := by exact_mod_cast (hpos t ht).ne'
    rw [add_sub_cancel, hT t (Ioo_subset_Icc_self ht), Complex.real_smul, mul_div_cancel₀ _ hp'0]
  · refine ((hA.isBigO N).congr' ?_ EventuallyEq.rfl).trans (IsBigO.of_bound 1 ?_)
    · filter_upwards with v
      simp only [smul_eq_mul]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      rw [mul_comm]
      congr 2
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hv, Real.norm_of_nonneg (Real.rpow_nonneg hv.le _),
        one_mul]
      refine le_of_eq (congrArg (v ^ ·) ?_)
      simp only [Complex.div_ofReal_re, Complex.sub_re, Complex.add_re, Complex.natCast_re,
        Complex.ofReal_re]
      field_simp

end Asymptotics
