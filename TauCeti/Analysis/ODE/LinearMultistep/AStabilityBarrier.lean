/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.AStability
public import TauCeti.Analysis.ODE.LinearMultistep.Order
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# The second Dahlquist barrier

A linear multistep method is A-stable if it damps every solution of `y' = λ y` with `re λ < 0`, for
every step size. Such methods are used for stiff problems. This file proves the two limits on them.

* A consistent explicit method is not A-stable
  (`TauCeti.LinearMultistepMethod.not_isAStable_of_isExplicit`).
* An A-stable method has order at most `2`: it does not satisfy the order conditions up to `3`
  (`TauCeti.LinearMultistepMethod.not_orderConditions_three_of_isAStable`).

Both use that all roots of the stability polynomial `ρ - μ σ` are in the unit disc for `μ` in the
region of absolute stability, so that its coefficients are at most its leading coefficient times
binomial coefficients. For an explicit method the leading coefficient does not depend on `μ`, and
`μ → -∞` gives a contradiction. For any consistent A-stable method, `μ → 0` gives `α k ≠ 0`.

For the second barrier let `ψ(z) = σ(ζ) / ρ(ζ) - z / 2` with `ζ = (z + 1) / (z - 1)`, which maps
`re z > 0` to `|ζ| > 1`. A-stability says that `ρ(ζ) ≠ μ σ(ζ)` for `re μ < 0`, hence
`re (σ(ζ) / ρ(ζ)) ≥ 0` and `re ψ(z) ≥ -(re z) / 2`. The Phragmén–Lindelöf principle for
`exp (-ψ(z + ε))` improves this to `re ψ ≥ -ε / 2` for `re z ≥ ε`, and `ε → 0` gives `ψ ≥ 0` on the
positive real axis. But for order `3` and `ζ = e^h` with `h → 0`, `ψ` is `-h / 12` up to terms of
higher order, which is negative.

## References

* G. Dahlquist, *A special stability problem for linear multistep methods*, BIT 3 (1963), 27–43.
* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 4.1, Theorem 16, which states both results without proof.
-/

public section

open Asymptotics Complex Filter Polynomial Set Topology

namespace TauCeti

namespace LinearMultistepMethod

variable {k : ℕ} {m : LinearMultistepMethod k}

/-! ### Coefficients and values of the stability polynomial -/

/-- `-t` is in the open left half-plane for `t > 0`. -/
private theorem IsAStable.neg_mem (hA : m.IsAStable) {t : ℝ} (ht : 0 < t) :
    -(t : ℂ) ∈ m.stabilityRegion :=
  m.isAStable_iff.1 hA _ (by simpa using ht)

private theorem norm_lt_one_of_mem_roots {μ z : ℂ} (hμ : μ ∈ m.stabilityRegion)
    (hz : z ∈ (m.stabilityPolynomial μ).roots) : ‖z‖ < 1 := by
  refine (m.mem_stabilityRegion_iff.1 hμ).2 z (sub_eq_zero.1 ?_)
  rw [← eval_stabilityPolynomial]
  exact isRoot_of_mem_roots hz

/-- For `μ` in the region of absolute stability the coefficients of `ρ - μ σ` are at most the
leading one times binomial coefficients. -/
theorem norm_sub_le_choose_mul_of_mem_stabilityRegion {μ : ℂ} (hμ : μ ∈ m.stabilityRegion)
    (j : Fin (k + 1)) :
    ‖(m.α j : ℂ) - μ * m.β j‖ ≤
      k.choose j * ‖(m.α (Fin.last k) : ℂ) - μ * m.β (Fin.last k)‖ := by
  set c := (m.α (Fin.last k) : ℂ) - μ * m.β (Fin.last k)
  have hc : c ≠ 0 := (m.mem_stabilityRegion_iff.1 hμ).1
  have hlead := m.leadingCoeff_stabilityPolynomial_of_ne_zero hc
  have hmonic : (C c⁻¹ * m.stabilityPolynomial μ).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlead, inv_mul_cancel₀ hc])
  have h := coeff_le_of_roots_le (f := RingHom.id ℂ) (B := 1) (j : ℕ) hmonic
    (IsAlgClosed.splits _) fun z hz ↦ by
      rw [Polynomial.map_id, roots_C_mul _ (inv_ne_zero hc)] at hz
      exact (norm_lt_one_of_mem_roots hμ hz).le
  rw [Polynomial.map_id, coeff_C_mul, natDegree_C_mul (inv_ne_zero hc),
    m.natDegree_stabilityPolynomial_of_ne_zero hc, coeff_stabilityPolynomial, one_pow, one_mul,
    norm_mul, norm_inv, ← div_eq_inv_mul, div_le_iff₀ (norm_pos_iff.2 hc)] at h
  exact h

/-- For `μ` in the region of absolute stability, the stability polynomial is bounded below outside
the unit disc. -/
private theorem norm_mul_pow_le_of_mem_stabilityRegion {μ : ℂ} (hμ : μ ∈ m.stabilityRegion)
    {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    ‖(m.α (Fin.last k) : ℂ) - μ * m.β (Fin.last k)‖ * (‖ζ‖ - 1) ^ k ≤
      ‖aeval ζ m.rho - μ * aeval ζ m.sigma‖ := by
  have hc := (m.mem_stabilityRegion_iff.1 hμ).1
  have hsplits : (m.stabilityPolynomial μ).Splits := IsAlgClosed.splits _
  rw [← eval_stabilityPolynomial, hsplits.eval_eq_prod_roots, norm_mul,
    m.leadingCoeff_stabilityPolynomial_of_ne_zero hc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hcard : (m.stabilityPolynomial μ).roots.card = k :=
    hsplits.natDegree_eq_card_roots.symm.trans (m.natDegree_stabilityPolynomial_of_ne_zero hc)
  have key (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ < 1) :
      (‖ζ‖ - 1) ^ s.card ≤ ‖(s.map (ζ - ·)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
      have hz := hs z (Multiset.mem_cons_self z s)
      refine mul_le_mul ?_ (ih fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw))
        (pow_nonneg (sub_nonneg.2 hζ.le) _) (norm_nonneg _)
      linarith [norm_sub_norm_le ζ z]
  simpa only [hcard] using key _ fun z hz ↦ norm_lt_one_of_mem_roots hμ hz

/-! ### Explicit methods -/

/-- **A consistent explicit linear multistep method is not A-stable.** -/
theorem not_isAStable_of_isExplicit (hm : m.IsExplicit) (hcons : m.IsConsistent) :
    ¬m.IsAStable := by
  intro hA
  -- All field coefficients vanish, since `β j t` is bounded for `t → ∞`.
  have hβ (j : Fin (k + 1)) : m.β j = 0 := by
    by_contra hj
    have hbound (t : ℝ) (ht : 0 < t) :
        |m.α j + t * m.β j| ≤ k.choose j * |m.α (Fin.last k)| := by
      have h := norm_sub_le_choose_mul_of_mem_stabilityRegion (hA.neg_mem ht) j
      rw [m.isExplicit_iff.1 hm] at h
      simp only [ofReal_zero, mul_zero, sub_zero, neg_mul, sub_neg_eq_add] at h
      exact_mod_cast h
    have htend : Tendsto (fun t : ℝ ↦ |m.α j + t * m.β j|) atTop atTop := by
      rcases lt_or_gt_of_ne hj with hj | hj
      · exact tendsto_abs_atBot_atTop.comp
          (tendsto_atBot_add_const_left _ _ (tendsto_id.atTop_mul_const_of_neg hj))
      · exact tendsto_abs_atTop_atTop.comp
          (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hj))
    obtain ⟨t, ht, ht₀⟩ := ((htend.eventually_gt_atTop _).and (eventually_gt_atTop 0)).exists
    exact (hbound t ht₀).not_gt ht
  -- So `1` is a root of the stability polynomial for every `μ`.
  have hroot := (m.mem_stabilityRegion_iff.1 (hA.neg_mem one_pos)).2 1 (by
    have h₁ : aeval (1 : ℂ) m.rho = 0 := by
      have := (m.isConsistent_iff.1 hcons).1
      rw [rho_eval_one] at this
      simp only [aeval_rho, one_pow, real_smul, mul_one]
      exact_mod_cast this
    rw [h₁]
    simp [aeval_sigma, hβ])
  simp at hroot

/-! ### A-stable methods -/

/-- The newest state coefficient of an A-stable method is not zero, unless `ρ = 0`. -/
theorem IsAStable.α_last_ne_zero (hA : m.IsAStable) (hρ : m.rho ≠ 0) : m.α (Fin.last k) ≠ 0 := by
  intro hk
  refine hρ ?_
  have hα (j : Fin (k + 1)) : m.α j = 0 := by
    have h₁ : Tendsto (fun t : ℝ ↦ |m.α j + t * m.β j|) (𝓝[>] 0) (𝓝 |m.α j|) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto (fun t : ℝ ↦ k.choose j * |t * m.β (Fin.last k)|) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    refine abs_nonpos_iff.1 (le_of_tendsto_of_tendsto h₁ h₂ ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := norm_sub_le_choose_mul_of_mem_stabilityRegion (hA.neg_mem ht) j
    simp only [hk, ofReal_zero, neg_mul, sub_neg_eq_add, zero_add] at h
    exact_mod_cast h
  simp [rho_eq_sum_monomial, hα]

/-- If the newest state coefficient of an A-stable method is not zero, then `ρ` has no root outside
the closed unit disc. -/
private theorem IsAStable.aeval_rho_ne_zero (hA : m.IsAStable) (hk : m.α (Fin.last k) ≠ 0) {ζ : ℂ}
    (hζ : 1 < ‖ζ‖) : aeval ζ m.rho ≠ 0 := by
  have h₁ : Tendsto (fun t : ℝ ↦ ‖(m.α (Fin.last k) : ℂ) - -(t : ℂ) * m.β (Fin.last k)‖ *
      (‖ζ‖ - 1) ^ k) (𝓝[>] 0) (𝓝 (‖(m.α (Fin.last k) : ℂ)‖ * (‖ζ‖ - 1) ^ k)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun t : ℝ ↦ ‖aeval ζ m.rho - -(t : ℂ) * aeval ζ m.sigma‖) (𝓝[>] 0)
      (𝓝 ‖aeval ζ m.rho‖) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine norm_pos_iff.1 (lt_of_lt_of_le ?_ (le_of_tendsto_of_tendsto h₁ h₂ ?_))
  · exact mul_pos (norm_pos_iff.2 (ofReal_ne_zero.2 hk)) (pow_pos (sub_pos.2 hζ) _)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact norm_mul_pow_le_of_mem_stabilityRegion (hA.neg_mem ht) hζ

/-! ### The Cayley transform -/

/-- The polynomial `(z - 1) ^ k p((z + 1) / (z - 1))` for `p = ∑ j, c j X ^ j`. -/
private noncomputable def cayley (c : Fin (k + 1) → ℝ) (z : ℂ) : ℂ :=
  ∑ j : Fin (k + 1), c j * (z + 1) ^ (j : ℕ) * (z - 1) ^ (k - j)

private theorem cayley_one (c : Fin (k + 1) → ℝ) : cayley c 1 = c (Fin.last k) * 2 ^ k := by
  rw [cayley, Finset.sum_eq_single (Fin.last k)]
  · norm_num
  · intro j _ hj
    have : k - (j : ℕ) ≠ 0 := by
      have := Fin.val_lt_last hj
      lia
    simp [this]
  · simp

private theorem cayley_eq {c : Fin (k + 1) → ℝ} {z : ℂ} (hz : z ≠ 1) :
    cayley c z = (z - 1) ^ k * ∑ j : Fin (k + 1), c j • ((z + 1) / (z - 1)) ^ (j : ℕ) := by
  have : z - 1 ≠ 0 := sub_ne_zero.2 hz
  rw [cayley, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_sub_mul_pow (z - 1) j.is_le, div_pow, real_smul]
  field_simp

private theorem differentiable_cayley (c : Fin (k + 1) → ℝ) : Differentiable ℂ (cayley c) := by
  unfold cayley
  fun_prop

/-- The Cayley map sends the right half-plane to the outside of the unit disc. -/
private theorem one_lt_norm_div {z : ℂ} (hz : 0 < z.re) (hz₁ : z ≠ 1) :
    1 < ‖(z + 1) / (z - 1)‖ := by
  rw [norm_div, one_lt_div (norm_pos_iff.2 (sub_ne_zero.2 hz₁)), ← sq_lt_sq₀ (norm_nonneg _)
    (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, add_re, add_im]
  nlinarith

private theorem cayley_rho_ne_zero (hA : m.IsAStable) (hk : m.α (Fin.last k) ≠ 0) {z : ℂ}
    (hz : 0 < z.re) : cayley m.α z ≠ 0 := by
  by_cases hz₁ : z = 1
  · rw [hz₁, cayley_one]
    exact mul_ne_zero (ofReal_ne_zero.2 hk) (by norm_num)
  · rw [cayley_eq hz₁, ← aeval_rho]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hz₁))
      (hA.aeval_rho_ne_zero hk (one_lt_norm_div hz hz₁))

private theorem cayley_ne_mul (hA : m.IsAStable) {z μ : ℂ} (hz : 0 < z.re) (hμ : μ.re < 0) :
    cayley m.α z ≠ μ * cayley m.β z := by
  obtain ⟨h₁, h₂⟩ := m.mem_stabilityRegion_iff.1 (m.isAStable_iff.1 hA _ hμ)
  by_cases hz₁ : z = 1
  · rw [hz₁, cayley_one, cayley_one, ← sub_ne_zero, ← mul_assoc, ← sub_mul]
    exact mul_ne_zero h₁ (by norm_num)
  · rw [cayley_eq hz₁, cayley_eq hz₁, ← aeval_rho, ← aeval_sigma, mul_left_comm]
    intro h
    exact (h₂ _ (mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 hz₁)) h)).not_gt
      (one_lt_norm_div hz hz₁)

/-- The function `σ(ζ) / ρ(ζ) - z / 2` for `ζ = (z + 1) / (z - 1)`. -/
private noncomputable def psi (m : LinearMultistepMethod k) (z : ℂ) : ℂ :=
  cayley m.β z / cayley m.α z - z / 2

private theorem neg_re_div_two_le_re_psi (hA : m.IsAStable) (hk : m.α (Fin.last k) ≠ 0) {z : ℂ}
    (hz : 0 < z.re) : -(z.re / 2) ≤ (psi m z).re := by
  have hρ := cayley_rho_ne_zero hA hk hz
  have h : 0 ≤ (cayley m.β z / cayley m.α z).re := by
    by_contra! h
    have hσ : cayley m.β z ≠ 0 := by
      intro h₀
      simp [h₀] at h
    refine cayley_ne_mul hA hz (μ := (cayley m.β z / cayley m.α z)⁻¹) ?_ ?_
    · rw [inv_re]
      exact div_neg_of_neg_of_pos h (normSq_pos.2 (div_ne_zero hσ hρ))
    · field_simp
  have h₂ : (z / 2).re = z.re / 2 := by simp
  rw [psi, sub_re, h₂]
  linarith

/-- The Phragmén–Lindelöf step: if `ψ` tends to `0` along the positive real axis, then its real part
is nonnegative there. -/
private theorem re_psi_nonneg (hA : m.IsAStable) (hk : m.α (Fin.last k) ≠ 0)
    (hψ : Tendsto (fun x : ℝ ↦ psi m x) atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    0 ≤ (psi m x).re := by
  suffices h : ∀ ε ∈ Ioo 0 x, -(ε / 2) ≤ (psi m x).re by
    have h₁ : Tendsto (fun ε : ℝ ↦ -(ε / 2)) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h₁ ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with ε hε using h ε hε
  intro ε hε
  set F : ℂ → ℂ := fun z ↦ exp (-psi m (z + ε))
  have hre {z : ℂ} (hz : 0 ≤ z.re) : 0 < (z + ε).re := by
    simpa using add_pos_of_nonneg_of_pos hz hε.1
  have hF {z : ℂ} (hz : 0 ≤ z.re) : ‖F z‖ ≤ Real.exp ((z.re + ε) / 2) := by
    rw [Complex.norm_exp, Real.exp_le_exp, neg_re, neg_le]
    simpa using neg_re_div_two_le_re_psi hA hk (hre hz)
  have hd : DiffContOnCl ℂ F {z | 0 < z.re} := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [closure_setOfPred_lt_re] at hz
    have h₁ (c : Fin (k + 1) → ℝ) : DifferentiableAt ℂ (fun z ↦ cayley c (z + ε)) z :=
      (differentiable_cayley c _).comp z (by fun_prop)
    exact (((((h₁ m.β).fun_div (h₁ m.α) (cayley_rho_ne_zero hA hk (hre hz))).fun_sub
      (by fun_prop)).fun_neg).cexp).differentiableWithinAt
  have h := PhragmenLindelof.right_half_plane_of_bounded_on_real hd (C := Real.exp (ε / 2))
    ⟨1, by norm_num, 1 / 2, ?_⟩ ?_ (fun y ↦ ?_) (z := ((x - ε : ℝ) : ℂ)) (by simpa using hε.2.le)
  · rw [Complex.norm_exp, Real.exp_le_exp, neg_re, ofReal_sub, sub_add_cancel] at h
    linarith
  · refine IsBigO.of_bound (Real.exp (ε / 2)) (eventually_inf_principal.2 (.of_forall ?_))
    intro z (hz : 0 < z.re)
    refine (hF hz.le).trans ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, Real.exp_le_exp, Real.rpow_one]
    linarith [re_le_norm z]
  · have h₂ : Tendsto (fun x : ℝ ↦ F x) atTop (𝓝 (exp (-0))) := by
      refine ((hψ.comp (tendsto_atTop_add_const_right _ ε tendsto_id)).neg.cexp).congr fun x ↦ ?_
      simp [F]
    exact h₂.norm.isBoundedUnder_le
  · simpa using hF (z := y * I) (by simp)

/-! ### The expansion at `ζ = 1` -/

/-- For order `3`, the error `ρ(e ^ h) - h σ(e ^ h)` is `o(h ^ 3)` as `h → 0`. -/
private theorem tendsto_rho_sub_div (h₃ : m.OrderConditions 3) :
    Tendsto (fun h : ℝ ↦ (m.rho.eval (Real.exp h) - h * m.sigma.eval (Real.exp h)) / h ^ 3) (𝓝[>] 0)
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := m.hasOrder_iff.1 h₃.hasOrder Real.exp Real.contDiff_exp 0 k
  have h₀ : Tendsto (fun h : ℝ ↦ C * h) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h₀
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with h hh
  have hh₀ : 0 < h := hh.1
  have := hC 0 h le_rfl hh₀.le (by nlinarith [hh.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  simp only [zero_add, Real.deriv_exp, Real.exp_natCast_mul] at this
  rw [norm_div, Real.norm_of_nonneg (pow_nonneg hh₀.le 3), div_le_iff₀ (by positivity), rho_eval,
    sigma_eval]
  exact this.trans_eq (by ring)

/-- `2 (e ^ h - 1) - h (e ^ h + 1)` is `-h ^ 3 / 6` up to terms of higher order. -/
private theorem tendsto_two_mul_exp_sub_one_sub_div :
    Tendsto (fun h : ℝ ↦ (2 * (Real.exp h - 1) - h * (Real.exp h + 1)) / h ^ 3) (𝓝[>] 0)
      (𝓝 (-(1 / 6))) := by
  have h₁ : Tendsto (fun h : ℝ ↦ (Real.exp h - ∑ i ∈ Finset.range 4, h ^ i / i.factorial) / h ^ 3)
      (𝓝[>] 0) (𝓝 0) :=
    (Real.exp_sub_sum_range_succ_isLittleO_pow 3).tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun h : ℝ ↦ (2 - h) *
      ((Real.exp h - ∑ i ∈ Finset.range 4, h ^ i / i.factorial) / h ^ 3) + (-(1 / 6) - h / 6))
      (𝓝[>] 0) (𝓝 ((2 - 0) * 0 + (-(1 / 6) - 0 / 6))) := by
    have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact ((hid.const_sub 2).mul h₁).add ((hid.div_const 6).const_sub _)
  simp only [mul_zero, zero_div, sub_zero, zero_add] at h₂
  refine h₂.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  field_simp
  ring

/-- For order `3` and `σ(1) ≠ 0`, the function `ψ` at the point with `ζ = e ^ h` is `-h / 12` up to
terms of higher order. -/
private theorem tendsto_div_sub_div (h₃ : m.OrderConditions 3) (hσ : m.sigma.eval 1 ≠ 0) :
    Tendsto (fun h : ℝ ↦ (m.sigma.eval (Real.exp h) / m.rho.eval (Real.exp h) -
      (Real.exp h + 1) / (Real.exp h - 1) / 2) / h) (𝓝[>] 0) (𝓝 (-(1 / 12))) := by
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hexp : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) :=
    (Real.continuous_exp.tendsto' 0 1 Real.exp_zero).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun h ↦ m.sigma.eval (Real.exp h)) (𝓝[>] 0) (𝓝 (m.sigma.eval 1)) :=
    (m.sigma.continuous.tendsto 1).comp hexp
  have hδ := tendsto_rho_sub_div h₃
  -- `ρ(e ^ h) / h` tends to `σ(1)`, and `(e ^ h - 1) / h` to `1`.
  have hr : Tendsto (fun h : ℝ ↦ m.rho.eval (Real.exp h) / h) (𝓝[>] 0) (𝓝 (m.sigma.eval 1)) := by
    have h := hs.add ((hid.pow 2).mul hδ)
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    field_simp
    ring
  have he : Tendsto (fun h : ℝ ↦ (Real.exp h - 1) / h) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_exp 0)).mono_left
      (nhdsGT_le_nhdsNE 0)
    simpa [slope_fun_def_field] using h
  have h := ((hs.mul tendsto_two_mul_exp_sub_one_sub_div).sub (hδ.mul (hexp.add_const 1))).div
    ((hr.const_mul 2).mul he) (by simpa using hσ)
  have hval : (m.sigma.eval 1 * -(1 / 6) - 0 * (1 + 1)) / (2 * m.sigma.eval 1 * 1) = -(1 / 12) := by
    field_simp
    norm_num [mul_assoc]
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hr.eventually_ne hσ] with h (hh : 0 < h) hρ
  have hρ₀ : m.rho.eval (Real.exp h) ≠ 0 := fun h₀ ↦ hρ (by rw [h₀, zero_div])
  have he₀ : Real.exp h - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_exp_iff.2 hh)).ne'
  simp only [Pi.div_apply]
  field_simp
  ring

/-- `ψ` at the point of the real axis with `ζ = e ^ h`. -/
private theorem psi_ofReal {x : ℝ} (hx : 1 < x) :
    psi m x = ((m.sigma.eval (Real.exp (Real.log ((x + 1) / (x - 1)))) /
      m.rho.eval (Real.exp (Real.log ((x + 1) / (x - 1)))) -
      (Real.exp (Real.log ((x + 1) / (x - 1))) + 1) /
        (Real.exp (Real.log ((x + 1) / (x - 1))) - 1) / 2 : ℝ) : ℂ) := by
  have hx₁ : x - 1 ≠ 0 := (sub_pos.2 hx).ne'
  have hxC : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
  have hz : ((x + 1) / (x - 1) + 1) / ((x + 1) / (x - 1) - 1) = x := by
    have h₂ : (x + 1) / (x - 1) - 1 = 2 / (x - 1) := by
      field_simp
      ring
    rw [h₂]
    field_simp
    ring
  rw [Real.exp_log (div_pos (by linarith) (sub_pos.2 hx)), hz, psi, cayley_eq hxC, cayley_eq hxC,
    mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.2 hxC)), rho_eval, sigma_eval]
  push_cast
  simp only [real_smul]

/-- **The second Dahlquist barrier.** An A-stable linear multistep method does not satisfy the order
conditions up to `3`, so its order is at most `2`. -/
theorem not_orderConditions_three_of_isAStable (hA : m.IsAStable) : ¬m.OrderConditions 3 := by
  intro h₃
  have hcons := m.isConsistent_iff.1
    (m.isConsistent_iff_orderConditions_one.2 (h₃.mono (by norm_num)))
  -- `ρ(1) = σ(1) = 0` would make `1` a root of the stability polynomial for every `μ`.
  have hσ : m.sigma.eval 1 ≠ 0 := by
    intro h₀
    have h := (m.mem_stabilityRegion_iff.1 (hA.neg_mem one_pos)).2 1 (by
      have h₁ (p : ℝ[X]) (hp : p.eval 1 = 0) : aeval (1 : ℂ) p = 0 := by
        rw [← map_one (algebraMap ℝ ℂ), aeval_algebraMap_apply, coe_aeval_eq_eval, hp, map_zero]
      rw [h₁ _ hcons.1, h₁ _ h₀, mul_zero])
    simp at h
  have hk := hA.α_last_ne_zero fun h ↦ hσ (by rw [← hcons.2, h, derivative_zero, eval_zero])
  -- The parameter `h` of the point `x` of the real axis tends to `0` as `x → ∞`.
  have hlog : Tendsto (fun x : ℝ ↦ Real.log ((x + 1) / (x - 1))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h₁ : Tendsto (fun x : ℝ ↦ 1 + 2 / (x - 1)) atTop (𝓝 (1 + 0)) :=
        ((tendsto_atTop_add_const_right _ (-1) tendsto_id).const_div_atTop 2).const_add 1
      rw [add_zero] at h₁
      rw [← Real.log_one]
      refine (h₁.log one_ne_zero).congr' ?_
      filter_upwards [eventually_gt_atTop 1] with x hx
      have : x - 1 ≠ 0 := (sub_pos.2 hx).ne'
      congr 1
      field_simp
      ring
    · filter_upwards [eventually_gt_atTop 1] with x hx
      exact Real.log_pos ((one_lt_div (sub_pos.2 hx)).2 (by linarith))
  have hlim := (tendsto_div_sub_div h₃ hσ).comp hlog
  have hψ : Tendsto (fun x : ℝ ↦ psi m x) atTop (𝓝 0) := by
    have h := (hlim.mul (hlog.mono_right nhdsWithin_le_nhds)).ofReal
    simp only [mul_zero, ofReal_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1, tendsto_nhdsWithin_iff.1 hlog |>.2] with x hx
      (hx' : 0 < _)
    rw [psi_ofReal hx, Function.comp_apply, div_mul_cancel₀ _ hx'.ne']
  obtain ⟨x, hx, hx', hneg⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_nhdsWithin_iff.1 hlog).2.and
      (hlim.eventually_lt_const (show (-(1 / 12) : ℝ) < 0 by norm_num)))).exists
  have h := re_psi_nonneg hA hk hψ (one_pos.trans hx)
  rw [psi_ofReal hx, ofReal_re] at h
  exact (div_nonneg h (le_of_lt hx')).not_gt hneg

end LinearMultistepMethod

end TauCeti
