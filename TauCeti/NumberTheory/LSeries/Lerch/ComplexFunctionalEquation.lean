/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Lerch.FunctionalEquation
public import TauCeti.NumberTheory.LSeries.Lerch.Principal
import Mathlib.Analysis.Complex.Convex
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean

/-!
# Functional equations of the Lerch zeta function for complex parameters

The *principal Lerch zeta function* `L(s, a, c) = Φ(e^{2πia}, s, c)` (`lerchZetaPrincipal`) is the
principal branch `TauCeti.lerchPrincipal` of the Lerch transcendent at `z = e^{2πia}`. It is
defined for every `s`, jointly analytic in `(s, a, c)` when `e^{2πia} ∉ [1, ∞)` (that is, when
`0 < im a` or `re a` is not an integer) and `c ∈ Complex.slitPlane`, and equals the Lerch series
`TauCeti.lerchZeta s a c` when `0 < im a`, and also on the real axis off the integers when
`1 < re s`.

On the fundamental polycylinder `0 < re a < 1`, `0 < re c < 1` put
`L₊(s, a, c) = L(s, a, c) + e^{-2πia} L(s, 1 - a, 1 - c)` and
`L₋(s, a, c) = L(s, a, c) - e^{-2πia} L(s, 1 - a, 1 - c)`. The completed functions
`completedLerchZetaEvenPrincipal s a c = π^{-s/2} Γ(s/2) L₊(s, a, c)` and
`completedLerchZetaOddPrincipal s a c = π^{-(s+1)/2} Γ((s+1)/2) L₋(s, a, c)` are jointly analytic
in `(s, a, c)` on `ℂ × {0 < re a < 1} × {0 < re c < 1}`: at the poles of the Gamma factor they take
the value of the removable holomorphic extension, not the product of totalized values. They satisfy
the functional equations
`Λ₊(s, a, c) = e^{-2πiac} Λ₊(1 - s, 1 - c, a)` and `Λ₋(s, a, c) = i e^{-2πiac} Λ₋(1 - s, 1 - c, a)`,
and for real `a, c ∈ (0, 1)` they are the Mellin transforms `TauCeti.completedLerchZetaEven` and
`TauCeti.completedLerchZetaOdd`.

For real parameters the equations are `TauCeti.completedLerchZetaEven_functional_equation` and
`TauCeti.completedLerchZetaOdd_functional_equation`. Comparing the Mellin transforms with
`L(s, a, c)` on `1 < re s`, where the Lerch series converges on the unit circle and equals the
principal branch (`TauCeti.lerchPrincipal_eq_lerchSeries_of_norm_le_one`), gives them for
`Γ_ℝ(s) L₊(s, a, c)` at every `s` off the Gamma poles. Both sides are analytic in `a` on the strip
`0 < re a < 1`, so the identity theorem extends the equation first to complex `a` at real `c`, and
then to complex `c`. The completed function is the Gamma product on `0 < re s` and the reflected
Gamma product on `re s ≤ 0`; the two agree on the overlap by the functional equation, so it has no
poles.

## Main definitions

* `TauCeti.lerchZetaPrincipal`: the principal Lerch zeta function `L(s, a, c)`.
* `TauCeti.completedLerchZetaEvenPrincipal`, `TauCeti.completedLerchZetaOddPrincipal`: the
  completed even and odd Lerch zeta functions with complex parameters.

## Main results

* `TauCeti.analyticAt_lerchZetaPrincipal`: joint analyticity of `L(s, a, c)`;
  `TauCeti.lerchZetaPrincipal_eq_lerchZeta_of_im_pos`, `TauCeti.lerchZetaPrincipal_eq_lerchZeta`:
  agreement with the Lerch series.
* `TauCeti.analyticOnNhd_completedLerchZetaEvenPrincipal`,
  `TauCeti.completedLerchZetaEvenPrincipal_eq_Gammaℝ_mul`,
  `TauCeti.completedLerchZetaEvenPrincipal_functional_equation`,
  `TauCeti.completedLerchZetaEvenPrincipal_ofReal`, and their odd counterparts.
* `TauCeti.lerch_completed_functional_equations`: both functional equations on the polycylinder,
  packaged with the analyticity of all functions involved.

## References

* J. C. Lagarias and W.-C. W. Li, *The Lerch zeta function I. Zeta integrals*, Forum Math. 24
  (2012), 1–48, Theorem 2.1, (2.7)–(2.10), and its proof in §3.
-/

public section

open Complex Filter Real Set
open scoped Topology

namespace TauCeti

attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-! ### The principal Lerch zeta function -/

/-- The principal Lerch zeta function `L(s, a, c) = Φ(e^{2πia}, s, c)`: the principal branch
`lerchPrincipal` of the Lerch transcendent at `z = e^{2πia}`. It is jointly analytic when
`e^{2πia} ∉ [1, ∞)` and `c ∈ Complex.slitPlane` (`analyticAt_lerchZetaPrincipal`), and equals the
Lerch series `lerchZeta s a c` when `0 < im a`, and on the real axis off the integers when
`1 < re s`. -/
noncomputable def lerchZetaPrincipal (s a c : ℂ) : ℂ :=
  lerchPrincipal (s, cexp (2 * π * I * a), c)

/-- The definition of `lerchZetaPrincipal` through `lerchPrincipal`. -/
theorem lerchZetaPrincipal_def (s a c : ℂ) :
    lerchZetaPrincipal s a c = lerchPrincipal (s, cexp (2 * π * I * a), c) := (rfl)

/-- The principal Lerch zeta function is jointly analytic in `(s, a, c)` when `0 < im a` or `re a`
is not an integer (that is, when `e^{2πia} ∉ [1, ∞)`), and `c ∈ Complex.slitPlane`. -/
theorem analyticAt_lerchZetaPrincipal {s a c : ℂ} (ha : 0 < a.im ∨ ∀ m : ℤ, a.re ≠ m)
    (hc : c ∈ slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => lerchZetaPrincipal p.1 p.2.1 p.2.2) (s, a, c) := by
  have hφ : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => (p.1, cexp (2 * π * I * p.2.1), p.2.2))
      (s, a, c) := by fun_prop
  exact (analyticOnNhd_lerchPrincipal _ (mem_lerchPrincipalDomain.mpr
    ⟨one_sub_exp_two_pi_mul_I_mul_mem_slitPlane_iff.mpr ha, hc⟩)).comp_of_eq hφ rfl

/-- On the upper half-plane `0 < im a` the principal Lerch zeta function is the Lerch series. -/
theorem lerchZetaPrincipal_eq_lerchZeta_of_im_pos (s : ℂ) {a : ℂ} (ha : 0 < a.im) (c : ℂ) :
    lerchZetaPrincipal s a c = lerchZeta s a c := by
  rw [lerchZetaPrincipal_def, lerchZeta_def]
  exact lerchPrincipal_eq_lerchSeries s
    (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.mpr ha) c

/-- For `1 < re s` the principal Lerch zeta function is the Lerch series on the closed upper
half-plane `0 ≤ im a` away from the integers. -/
theorem lerchZetaPrincipal_eq_lerchZeta {s a c : ℂ} (hs : 1 < s.re) (ha : 0 ≤ a.im)
    (ha' : ∀ m : ℤ, a ≠ m) (hc : c ∈ slitPlane) : lerchZetaPrincipal s a c = lerchZeta s a c := by
  rcases ha.lt_or_eq with ha | ha
  · exact lerchZetaPrincipal_eq_lerchZeta_of_im_pos s ha c
  -- on the real axis `e^{2πia}` is a point of the unit circle other than `1`
  have hre (m : ℤ) : a.re ≠ m := fun h => ha' m (Complex.ext (by simpa using h) (by simp [← ha]))
  rw [lerchZetaPrincipal_def, lerchZeta_def]
  exact lerchPrincipal_eq_lerchSeries_of_norm_le_one hs
    ((TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_le_iff (t := 0)).mpr ha.le |>.trans_eq (by simp))
    (one_sub_exp_two_pi_mul_I_mul_mem_slitPlane_iff.mpr (Or.inr hre)) hc

/-! ### The symmetrized functions and their real-parameter functional equations -/

/-- The symmetrized principal Lerch zeta function of parity `k`,
`L(s, a, c) + (-1)ᵏ e^{-2πia} L(s, 1 - a, 1 - c)`. -/
private noncomputable def lerchSym (k : ℕ) (s a c : ℂ) : ℂ :=
  lerchZetaPrincipal s a c +
    (-1) ^ k * cexp (-2 * π * I * a) * lerchZetaPrincipal s (1 - a) (1 - c)

private theorem mem_slitPlane_of_re_mem_Ioo {c : ℂ} (hc : c.re ∈ Ioo 0 1) : c ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl hc.1)

private theorem one_sub_re_mem_Ioo {a : ℂ} (ha : a.re ∈ Ioo 0 1) : (1 - a).re ∈ Ioo 0 1 := by
  simp only [sub_re, one_re, mem_Ioo] at ha ⊢
  constructor <;> linarith [ha.1, ha.2]

private theorem analyticAt_lerchSym (k : ℕ) {s a c : ℂ} (ha : a.re ∈ Ioo 0 1)
    (hc : c.re ∈ Ioo 0 1) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => lerchSym k p.1 p.2.1 p.2.2) (s, a, c) := by
  have h₁ := analyticAt_lerchZetaPrincipal (s := s) (Or.inr (ne_intCast_of_mem_Ioo_zero_one ha))
    (mem_slitPlane_of_re_mem_Ioo hc)
  have h₂ := analyticAt_lerchZetaPrincipal (s := s)
    (Or.inr (ne_intCast_of_mem_Ioo_zero_one (one_sub_re_mem_Ioo ha)))
    (mem_slitPlane_of_re_mem_Ioo (one_sub_re_mem_Ioo hc))
  have hφ : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => (p.1, 1 - p.2.1, 1 - p.2.2)) (s, a, c) := by
    fun_prop
  exact h₁.add ((analyticAt_const.mul (by fun_prop)).mul (h₂.comp_of_eq hφ rfl))

/-- The real-parameter input for the parity `k`: an entire completed function `Λr s a c` of real
`a, c ∈ (0, 1)`, equal to `Γ_ℝ(s + k) (L(s, a, c) + (-1)ᵏ e^{-2πia} L(s, 1 - a, 1 - c))` on
`1 < re s`, satisfying the functional equation with multiplier `iᵏ e^{-2πiac}`. -/
private structure RealData (k : ℕ) (Λr : ℂ → ℝ → ℝ → ℂ) : Prop where
  differentiable : ∀ a c : ℝ, a ∈ Ioo 0 1 → c ∈ Ioo 0 1 → Differentiable ℂ (Λr · a c)
  eq_mul : ∀ a c : ℝ, a ∈ Ioo 0 1 → c ∈ Ioo 0 1 → ∀ s : ℂ, 1 < s.re →
    Λr s a c = Gammaℝ (s + k) *
      (lerchZeta s a c + (-1) ^ k * cexp (-2 * π * I * a) * lerchZeta s (1 - a) (1 - c))
  functional_equation : ∀ (s : ℂ) (a c : ℝ),
    Λr s a c = I ^ k * cexp (-2 * π * I * a * c) * Λr (1 - s) (1 - c) a

private theorem realData_even : RealData 0 completedLerchZetaEven where
  differentiable a c ha hc := differentiable_completedLerchZetaEven
    (fun n h => neg_ne_intCast_of_mem_Ioo_zero_one ha n (by linarith))
    (fun n h => neg_ne_intCast_of_mem_Ioo_zero_one hc n (by linarith))
  eq_mul a c _ hc s hs := by simpa using completedLerchZetaEven_eq_Gammaℝ_mul a hc hs
  functional_equation s a c := by simpa using completedLerchZetaEven_functional_equation s a c

private theorem realData_odd : RealData 1 completedLerchZetaOdd where
  differentiable a c _ _ := differentiable_completedLerchZetaOdd a c
  eq_mul a c _ hc s hs := by
    rw [completedLerchZetaOdd_eq_Gammaℝ_mul a hc hs]
    push_cast
    ring
  functional_equation s a c := by simpa using completedLerchZetaOdd_functional_equation s a c

private theorem Gammaℝ_add_natCast_ne_zero {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    Gammaℝ (s + k) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by simp only [add_re, natCast_re]; positivity)

private theorem ofReal_ne_intCast {x : ℝ} (hx : x ∈ Ioo 0 1) (m : ℤ) : (x : ℂ) ≠ m := fun h =>
  ne_intCast_of_mem_Ioo_zero_one hx m (by exact_mod_cast h)

/-- For real `a, c ∈ (0, 1)` the symmetrized function is `Λr s a c / Γ_ℝ(s + k)` for every `s`. -/
private theorem lerchSym_ofReal_eq_mul_inv {k : ℕ} {Λr : ℂ → ℝ → ℝ → ℂ} (hΛ : RealData k Λr)
    {a c : ℝ} (ha : a ∈ Ioo 0 1) (hc : c ∈ Ioo 0 1) (s : ℂ) :
    lerchSym k s a c = Λr s a c * (Gammaℝ (s + k))⁻¹ := by
  have ha' : (a : ℂ).re ∈ Ioo 0 1 := by simpa using ha
  have hc' : (c : ℂ).re ∈ Ioo 0 1 := by simpa using hc
  have hsym : Differentiable ℂ fun s => lerchSym k s a c := fun s =>
    ((analyticAt_lerchSym k ha' hc').comp_of_eq (by fun_prop : AnalyticAt ℂ
      (fun s : ℂ => (s, (a : ℂ), (c : ℂ))) s) rfl).differentiableAt
  have hΛ' : Differentiable ℂ fun s => Λr s a c * (Gammaℝ (s + k))⁻¹ :=
    (hΛ.differentiable a c ha hc).mul (differentiable_Gammaℝ_inv.comp (by fun_prop))
  -- both sides are entire in `s`, and they agree for real `s > 1`
  refine congrFun (hsym.eq_of_ofReal_gt_eq hΛ' (a := 1) fun t ht => ?_) s
  have hts : 1 < (t : ℂ).re := by simpa using ht
  have hG : Gammaℝ (t + k) ≠ 0 := Gammaℝ_add_natCast_ne_zero (by linarith) k
  have h1a : (1 - a : ℝ) ∈ Ioo 0 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  rw [hΛ.eq_mul a c ha hc _ hts, mul_comm (Gammaℝ _), mul_assoc, mul_inv_cancel₀ hG, mul_one,
    lerchSym, lerchZetaPrincipal_eq_lerchZeta hts (by simp) (ofReal_ne_intCast ha)
      (mem_slitPlane_of_re_mem_Ioo hc'),
    lerchZetaPrincipal_eq_lerchZeta hts (by simp) (by exact_mod_cast ofReal_ne_intCast h1a)
      (mem_slitPlane_of_re_mem_Ioo (one_sub_re_mem_Ioo hc'))]

/-- The functional equation of the Gamma products for real `a, c ∈ (0, 1)`, off the poles. -/
private theorem fe_ofReal {k : ℕ} {Λr : ℂ → ℝ → ℝ → ℂ} (hΛ : RealData k Λr) {a c : ℝ}
    (ha : a ∈ Ioo 0 1) (hc : c ∈ Ioo 0 1) {s : ℂ} (hs : Gammaℝ (s + k) ≠ 0)
    (hs' : Gammaℝ (1 - s + k) ≠ 0) :
    Gammaℝ (s + k) * lerchSym k s a c =
      I ^ k * cexp (-2 * π * I * a * c) * (Gammaℝ (1 - s + k) * lerchSym k (1 - s) (1 - c) a) := by
  have h1c : (1 - c : ℝ) ∈ Ioo 0 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have h := lerchSym_ofReal_eq_mul_inv hΛ h1c ha (1 - s)
  push_cast at h
  rw [h, lerchSym_ofReal_eq_mul_inv hΛ ha hc, mul_comm (Λr _ _ _), ← mul_assoc, mul_inv_cancel₀ hs,
    one_mul, mul_comm (Λr _ _ _), ← mul_assoc (Gammaℝ _), mul_inv_cancel₀ hs', one_mul,
    hΛ.functional_equation]

/-- The open vertical strip `0 < re a < 1`. -/
private theorem isOpen_strip : IsOpen {a : ℂ | a.re ∈ Ioo 0 1} :=
  isOpen_Ioo.preimage continuous_re

private theorem isPreconnected_strip : IsPreconnected {a : ℂ | a.re ∈ Ioo 0 1} :=
  ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected

/-- Real points other than `1 / 2` accumulate at `1 / 2` inside `(0, 1)`. -/
private theorem frequently_mem_Ioo : ∃ᶠ t : ℝ in 𝓝[≠] (1 / 2), t ∈ Ioo (0 : ℝ) 1 :=
  (eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))).frequently

private theorem half_mem_strip : ((1 / 2 : ℝ) : ℂ) ∈ {a : ℂ | a.re ∈ Ioo 0 1} := by
  norm_num

/-- The functional equation of the Gamma products on the polycylinder, off the poles: the real
equation continued by the identity theorem, first in `a` at real `c` and then in `c`. -/
private theorem fe_of_realData {k : ℕ} {Λr : ℂ → ℝ → ℝ → ℂ} (hΛ : RealData k Λr) {s a c : ℂ}
    (ha : a.re ∈ Ioo 0 1) (hc : c.re ∈ Ioo 0 1) (hs : Gammaℝ (s + k) ≠ 0)
    (hs' : Gammaℝ (1 - s + k) ≠ 0) :
    Gammaℝ (s + k) * lerchSym k s a c =
      I ^ k * cexp (-2 * π * I * a * c) * (Gammaℝ (1 - s + k) * lerchSym k (1 - s) (1 - c) a) := by
  -- the two sides as functions of `(a, c)` are analytic on the polycylinder
  have hL {a c : ℂ} (ha : a.re ∈ Ioo 0 1) (hc : c.re ∈ Ioo 0 1) :
      AnalyticAt ℂ (fun q : ℂ × ℂ => Gammaℝ (s + k) * lerchSym k s q.1 q.2) (a, c) :=
    analyticAt_const.mul ((analyticAt_lerchSym k ha hc).comp_of_eq
      (by fun_prop : AnalyticAt ℂ (fun q : ℂ × ℂ => (s, q.1, q.2)) (a, c)) rfl)
  have hR {a c : ℂ} (ha : a.re ∈ Ioo 0 1) (hc : c.re ∈ Ioo 0 1) :
      AnalyticAt ℂ (fun q : ℂ × ℂ => I ^ k * cexp (-2 * π * I * q.1 * q.2) *
        (Gammaℝ (1 - s + k) * lerchSym k (1 - s) (1 - q.2) q.1)) (a, c) :=
    (analyticAt_const.mul (by fun_prop)).mul (analyticAt_const.mul
      ((analyticAt_lerchSym k (one_sub_re_mem_Ioo hc) ha).comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun q : ℂ × ℂ => (1 - s, 1 - q.2, q.1)) (a, c)) rfl))
  -- first complex `a` at real `c`, by the identity theorem in `a`
  have step₁ {c : ℝ} (hc : c ∈ Ioo 0 1) {a : ℂ} (ha : a.re ∈ Ioo 0 1) :
      Gammaℝ (s + k) * lerchSym k s a c = I ^ k * cexp (-2 * π * I * a * c) *
        (Gammaℝ (1 - s + k) * lerchSym k (1 - s) (1 - c) a) := by
    have hc' : (c : ℂ).re ∈ Ioo 0 1 := by simpa using hc
    refine DifferentiableOn.eqOn_of_frequently_ofReal_eq (f := fun a => Gammaℝ (s + k) *
        lerchSym k s a c) (g := fun a => I ^ k * cexp (-2 * π * I * a * c) *
        (Gammaℝ (1 - s + k) * lerchSym k (1 - s) (1 - c) a))
      (fun a ha => ((hL ha hc').comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun a : ℂ => (a, (c : ℂ))) a)
        rfl).differentiableAt.differentiableWithinAt)
      (fun a ha => ((hR ha hc').comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun a : ℂ => (a, (c : ℂ))) a)
        rfl).differentiableAt.differentiableWithinAt)
      isOpen_strip isPreconnected_strip half_mem_strip
      (frequently_mem_Ioo.mono fun t ht => fe_ofReal hΛ ht hc hs hs') ha
  -- then complex `c`, by the identity theorem in `c`
  exact DifferentiableOn.eqOn_of_frequently_ofReal_eq (f := fun c => Gammaℝ (s + k) *
      lerchSym k s a c) (g := fun c => I ^ k * cexp (-2 * π * I * a * c) *
      (Gammaℝ (1 - s + k) * lerchSym k (1 - s) (1 - c) a))
    (fun c hc => ((hL ha hc).comp_of_eq (by fun_prop : AnalyticAt ℂ (fun c : ℂ => (a, c)) c)
      rfl).differentiableAt.differentiableWithinAt)
    (fun c hc => ((hR ha hc).comp_of_eq (by fun_prop : AnalyticAt ℂ (fun c : ℂ => (a, c)) c)
      rfl).differentiableAt.differentiableWithinAt)
    isOpen_strip isPreconnected_strip half_mem_strip
    (frequently_mem_Ioo.mono fun t ht => step₁ ht ha) hc

/-- `e^{-2πia} L_k(s, 1 - a, 1 - c) = (-1)ᵏ L_k(s, a, c)` for the symmetrized function `L_k`. -/
private theorem exp_mul_lerchSym_one_sub_one_sub (k : ℕ) (s a c : ℂ) :
    cexp (-2 * π * I * a) * lerchSym k s (1 - a) (1 - c) = (-1) ^ k * lerchSym k s a c := by
  have hE : cexp (-2 * π * I * a) * cexp (-2 * π * I * (1 - a)) = 1 := by
    rw [← Complex.exp_add, show -2 * π * I * a + -2 * π * I * (1 - a) = (-1 : ℤ) * (2 * π * I) by
      push_cast; ring, exp_int_mul_two_pi_mul_I]
  have hσ : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  simp only [lerchSym, sub_sub_cancel]
  linear_combination ((-1) ^ k * lerchZetaPrincipal s a c) * hE -
    (cexp (-2 * π * I * a) * lerchZetaPrincipal s (1 - a) (1 - c)) * hσ

/-! ### The completed functions -/

/-- The completed Lerch zeta function of parity `k ∈ {0, 1}`: the Gamma product
`Γ_ℝ(s + k) L_k(s, a, c)` on `0 < re s`, and the reflected Gamma product
`iᵏ e^{-2πiac} Γ_ℝ(1 - s + k) L_k(1 - s, 1 - c, a)` on `re s ≤ 0`. -/
private noncomputable def completedAux (k : ℕ) (s a c : ℂ) : ℂ :=
  if 0 < s.re then Gammaℝ (s + k) * lerchSym k s a c
  else I ^ k * cexp (-2 * π * I * a * c) * (Gammaℝ (1 - s + k) * lerchSym k (1 - s) (1 - c) a)

private theorem completedAux_of_re_pos {k : ℕ} {s : ℂ} (hs : 0 < s.re) (a c : ℂ) :
    completedAux k s a c = Gammaℝ (s + k) * lerchSym k s a c := by
  simp [completedAux, hs]

private theorem completedAux_of_re_nonpos {k : ℕ} {s : ℂ} (hs : s.re ≤ 0) (a c : ℂ) :
    completedAux k s a c =
      I ^ k * cexp (-2 * π * I * a * c) * (Gammaℝ (1 - s + k) * lerchSym k (1 - s) (1 - c) a) := by
  simp [completedAux, not_lt.mpr hs]

private theorem completedAux_eq_mul {k : ℕ} {Λr : ℂ → ℝ → ℝ → ℂ} (hΛ : RealData k Λr)
    {s a c : ℂ} (ha : a.re ∈ Ioo 0 1) (hc : c.re ∈ Ioo 0 1) (hs : Gammaℝ (s + k) ≠ 0) :
    completedAux k s a c = Gammaℝ (s + k) * lerchSym k s a c := by
  rcases lt_or_ge 0 s.re with h | h
  · exact completedAux_of_re_pos h a c
  · rw [completedAux_of_re_nonpos h]
    exact (fe_of_realData hΛ ha hc hs
      (Gammaℝ_add_natCast_ne_zero (by simp only [sub_re, one_re]; linarith) k)).symm

private theorem completedAux_eq_reflected {k : ℕ} {Λr : ℂ → ℝ → ℝ → ℂ} (hΛ : RealData k Λr)
    {s a c : ℂ} (ha : a.re ∈ Ioo 0 1) (hc : c.re ∈ Ioo 0 1) (hs : s.re < 1) :
    completedAux k s a c =
      I ^ k * cexp (-2 * π * I * a * c) * (Gammaℝ (1 - s + k) * lerchSym k (1 - s) (1 - c) a) := by
  rcases lt_or_ge 0 s.re with h | h
  · rw [completedAux_of_re_pos h]
    exact fe_of_realData hΛ ha hc (Gammaℝ_add_natCast_ne_zero h k)
      (Gammaℝ_add_natCast_ne_zero (by simp only [sub_re, one_re]; linarith) k)
  · exact completedAux_of_re_nonpos h a c

/-- The polycylinder `ℂ × {0 < re a < 1} × {0 < re c < 1}` in coordinates `(s, a, c)` is open. -/
private theorem isOpen_polycylinder :
    IsOpen {p : ℂ × ℂ × ℂ | p.2.1.re ∈ Ioo 0 1 ∧ p.2.2.re ∈ Ioo 0 1} :=
  (isOpen_strip.preimage (by fun_prop)).inter (isOpen_strip.preimage (by fun_prop))

private theorem analyticOnNhd_completedAux {k : ℕ} {Λr : ℂ → ℝ → ℝ → ℂ} (hΛ : RealData k Λr) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => completedAux k p.1 p.2.1 p.2.2)
      {p : ℂ × ℂ × ℂ | p.2.1.re ∈ Ioo 0 1 ∧ p.2.2.re ∈ Ioo 0 1} := by
  rintro ⟨s, a, c⟩ ⟨ha, hc⟩
  rcases lt_or_ge 0 s.re with hs | hs
  · -- on `0 < re s` the completed function is the Gamma product
    have hG : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => Gammaℝ (p.1 + k)) (s, a, c) :=
      (analyticAt_Gammaℝ_of_ne_zero (Gammaℝ_add_natCast_ne_zero hs k)).comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1 + k) (s, a, c)) rfl
    have hP : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => Gammaℝ (p.1 + k) * lerchSym k p.1 p.2.1 p.2.2)
        (s, a, c) := hG.mul (analyticAt_lerchSym k ha hc)
    refine hP.congr ?_
    filter_upwards [(isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (show (s, a, c) ∈ {p : ℂ × ℂ × ℂ | 0 < p.1.re} from hs)] with p hp
    exact (completedAux_of_re_pos hp _ _).symm
  · -- on `re s < 1` it is the reflected Gamma product
    have hG : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => Gammaℝ (1 - p.1 + k)) (s, a, c) :=
      (analyticAt_Gammaℝ_of_ne_zero (Gammaℝ_add_natCast_ne_zero
        (s := 1 - s) (by simp only [sub_re, one_re]; linarith) k)).comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => 1 - p.1 + k) (s, a, c)) rfl
    have hφ : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => (1 - p.1, 1 - p.2.2, p.2.1)) (s, a, c) := by
      fun_prop
    have hP : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => I ^ k * cexp (-2 * π * I * p.2.1 * p.2.2) *
        (Gammaℝ (1 - p.1 + k) * lerchSym k (1 - p.1) (1 - p.2.2) p.2.1)) (s, a, c) :=
      (analyticAt_const.mul (by fun_prop)).mul
        (hG.mul ((analyticAt_lerchSym k (one_sub_re_mem_Ioo hc) ha).comp_of_eq hφ rfl))
    refine hP.congr ?_
    filter_upwards [isOpen_polycylinder.mem_nhds (show (s, a, c) ∈ _ from ⟨ha, hc⟩),
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (show (s, a, c) ∈ {p : ℂ × ℂ × ℂ | p.1.re < 1} from (by linarith : s.re < 1))]
      with p hp hp1
    exact (completedAux_eq_reflected hΛ hp.1 hp.2 hp1).symm

private theorem completedAux_functional_equation {k : ℕ} {Λr : ℂ → ℝ → ℝ → ℂ}
    (hΛ : RealData k Λr) (s : ℂ) {a c : ℂ} (ha : a.re ∈ Ioo 0 1) (hc : c.re ∈ Ioo 0 1) :
    completedAux k s a c =
      I ^ k * cexp (-2 * π * I * a * c) * completedAux k (1 - s) (1 - c) a := by
  rcases lt_or_ge s.re 1 with hs | hs
  · -- `re s < 1`: the left side is the reflected product
    rw [completedAux_eq_reflected hΛ ha hc hs,
      completedAux_of_re_pos (by simp only [sub_re, one_re]; linarith)]
  · -- `1 ≤ re s`: unfold both sides, and use the symmetry of `lerchSym`
    rw [completedAux_of_re_pos (by linarith), completedAux_of_re_nonpos
      (by simp only [sub_re, one_re]; linarith), sub_sub_cancel]
    have hJ : I ^ k * I ^ k = (-1) ^ k := by rw [← mul_pow, I_mul_I]
    have hE : cexp (-2 * π * I * a * c) * cexp (-2 * π * I * (1 - c) * a) =
        cexp (-2 * π * I * a) := by
      rw [← Complex.exp_add]
      ring_nf
    have hσ : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination (-(Gammaℝ (s + k) * lerchSym k s (1 - a) (1 - c) *
        cexp (-2 * π * I * a * c) * cexp (-2 * π * I * (1 - c) * a))) * hJ +
      (-((-1) ^ k * Gammaℝ (s + k) * lerchSym k s (1 - a) (1 - c))) * hE +
      (-((-1) ^ k * Gammaℝ (s + k))) * exp_mul_lerchSym_one_sub_one_sub k s a c +
      (-(Gammaℝ (s + k) * lerchSym k s a c)) * hσ

private theorem completedAux_ofReal {k : ℕ} {Λr : ℂ → ℝ → ℝ → ℂ} (hΛ : RealData k Λr) (s : ℂ)
    {a c : ℝ} (ha : a ∈ Ioo 0 1) (hc : c ∈ Ioo 0 1) : completedAux k s a c = Λr s a c := by
  rcases lt_or_ge 0 s.re with h | h
  · rw [completedAux_of_re_pos h, lerchSym_ofReal_eq_mul_inv hΛ ha hc, mul_comm (Λr _ _ _),
      ← mul_assoc, mul_inv_cancel₀ (Gammaℝ_add_natCast_ne_zero h k), one_mul]
  · have h1c : (1 - c : ℝ) ∈ Ioo 0 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
    have hG := Gammaℝ_add_natCast_ne_zero (s := 1 - s) (by simp only [sub_re, one_re]; linarith) k
    have h' := lerchSym_ofReal_eq_mul_inv hΛ h1c ha (1 - s)
    push_cast at h'
    rw [completedAux_of_re_nonpos h, h', hΛ.functional_equation s a c]
    field_simp

/-! ### The completed even and odd functions -/

/-- The completed even Lerch zeta function with complex parameters,
`Λ₊(s, a, c) = π^{-s/2} Γ(s/2) (L(s, a, c) + e^{-2πia} L(s, 1 - a, 1 - c))`, on the polycylinder
`0 < re a < 1`, `0 < re c < 1`. At the poles `s = -2n` of the Gamma factor it takes the value of the
removable holomorphic extension (`analyticOnNhd_completedLerchZetaEvenPrincipal`), given by the
reflected product `e^{-2πiac} π^{-(1-s)/2} Γ((1-s)/2) L₊(1 - s, 1 - c, a)`. Outside the polycylinder
its value carries no meaning. -/
noncomputable def completedLerchZetaEvenPrincipal (s a c : ℂ) : ℂ :=
  completedAux 0 s a c

/-- The completed odd Lerch zeta function with complex parameters,
`Λ₋(s, a, c) = π^{-(s+1)/2} Γ((s+1)/2) (L(s, a, c) - e^{-2πia} L(s, 1 - a, 1 - c))`, on the
polycylinder `0 < re a < 1`, `0 < re c < 1`. At the poles `s = -2n - 1` of the Gamma factor it takes
the value of the removable holomorphic extension (`analyticOnNhd_completedLerchZetaOddPrincipal`).
Outside the polycylinder its value carries no meaning. -/
noncomputable def completedLerchZetaOddPrincipal (s a c : ℂ) : ℂ :=
  completedAux 1 s a c

/-- The completed even Lerch zeta function is jointly analytic in `(s, a, c)` on
`ℂ × {0 < re a < 1} × {0 < re c < 1}`. -/
theorem analyticOnNhd_completedLerchZetaEvenPrincipal :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => completedLerchZetaEvenPrincipal p.1 p.2.1 p.2.2)
      {p : ℂ × ℂ × ℂ | p.2.1.re ∈ Ioo 0 1 ∧ p.2.2.re ∈ Ioo 0 1} :=
  fun p hp => (analyticOnNhd_completedAux realData_even p hp).congr
    (Eventually.of_forall fun _ => by dsimp only; rw [completedLerchZetaEvenPrincipal])

/-- The completed odd Lerch zeta function is jointly analytic in `(s, a, c)` on
`ℂ × {0 < re a < 1} × {0 < re c < 1}`. -/
theorem analyticOnNhd_completedLerchZetaOddPrincipal :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => completedLerchZetaOddPrincipal p.1 p.2.1 p.2.2)
      {p : ℂ × ℂ × ℂ | p.2.1.re ∈ Ioo 0 1 ∧ p.2.2.re ∈ Ioo 0 1} :=
  fun p hp => (analyticOnNhd_completedAux realData_odd p hp).congr
    (Eventually.of_forall fun _ => by dsimp only; rw [completedLerchZetaOddPrincipal])

/-- Off the poles of `Γ_ℝ(s)`, the completed even Lerch zeta function is the Gamma product
`Γ_ℝ(s) (L(s, a, c) + e^{-2πia} L(s, 1 - a, 1 - c))`. -/
theorem completedLerchZetaEvenPrincipal_eq_Gammaℝ_mul {s a c : ℂ} (hs : Gammaℝ s ≠ 0)
    (ha : a.re ∈ Ioo 0 1) (hc : c.re ∈ Ioo 0 1) :
    completedLerchZetaEvenPrincipal s a c = Gammaℝ s *
      (lerchZetaPrincipal s a c +
        cexp (-2 * π * I * a) * lerchZetaPrincipal s (1 - a) (1 - c)) := by
  rw [completedLerchZetaEvenPrincipal]
  simpa [lerchSym] using completedAux_eq_mul realData_even ha hc (by simpa using hs)

/-- Off the poles of `Γ_ℝ(s + 1)`, the completed odd Lerch zeta function is the Gamma product
`Γ_ℝ(s + 1) (L(s, a, c) - e^{-2πia} L(s, 1 - a, 1 - c))`. -/
theorem completedLerchZetaOddPrincipal_eq_Gammaℝ_mul {s a c : ℂ} (hs : Gammaℝ (s + 1) ≠ 0)
    (ha : a.re ∈ Ioo 0 1) (hc : c.re ∈ Ioo 0 1) :
    completedLerchZetaOddPrincipal s a c = Gammaℝ (s + 1) *
      (lerchZetaPrincipal s a c -
        cexp (-2 * π * I * a) * lerchZetaPrincipal s (1 - a) (1 - c)) := by
  rw [completedLerchZetaOddPrincipal,
    completedAux_eq_mul realData_odd ha hc (by simpa using hs), lerchSym]
  push_cast
  ring

/-- **The even Lerch functional equation** for complex parameters:
`Λ₊(s, a, c) = e^{-2πiac} Λ₊(1 - s, 1 - c, a)` for every `s` and `0 < re a, re c < 1`. -/
theorem completedLerchZetaEvenPrincipal_functional_equation (s : ℂ) {a c : ℂ}
    (ha : a.re ∈ Ioo 0 1) (hc : c.re ∈ Ioo 0 1) :
    completedLerchZetaEvenPrincipal s a c =
      cexp (-2 * π * I * a * c) * completedLerchZetaEvenPrincipal (1 - s) (1 - c) a := by
  rw [completedLerchZetaEvenPrincipal, completedLerchZetaEvenPrincipal]
  simpa using completedAux_functional_equation realData_even s ha hc

/-- **The odd Lerch functional equation** for complex parameters:
`Λ₋(s, a, c) = i e^{-2πiac} Λ₋(1 - s, 1 - c, a)` for every `s` and `0 < re a, re c < 1`. -/
theorem completedLerchZetaOddPrincipal_functional_equation (s : ℂ) {a c : ℂ}
    (ha : a.re ∈ Ioo 0 1) (hc : c.re ∈ Ioo 0 1) :
    completedLerchZetaOddPrincipal s a c =
      I * cexp (-2 * π * I * a * c) * completedLerchZetaOddPrincipal (1 - s) (1 - c) a := by
  rw [completedLerchZetaOddPrincipal, completedLerchZetaOddPrincipal]
  simpa using completedAux_functional_equation realData_odd s ha hc

/-- For real `a, c ∈ (0, 1)` the completed even Lerch zeta function is the Mellin transform
`completedLerchZetaEven`. -/
theorem completedLerchZetaEvenPrincipal_ofReal (s : ℂ) {a c : ℝ} (ha : a ∈ Ioo 0 1)
    (hc : c ∈ Ioo 0 1) : completedLerchZetaEvenPrincipal s a c = completedLerchZetaEven s a c := by
  rw [completedLerchZetaEvenPrincipal]
  exact completedAux_ofReal realData_even s ha hc

/-- For real `a, c ∈ (0, 1)` the completed odd Lerch zeta function is the Mellin transform
`completedLerchZetaOdd`. -/
theorem completedLerchZetaOddPrincipal_ofReal (s : ℂ) {a c : ℝ} (ha : a ∈ Ioo 0 1)
    (hc : c ∈ Ioo 0 1) : completedLerchZetaOddPrincipal s a c = completedLerchZetaOdd s a c := by
  rw [completedLerchZetaOddPrincipal]
  exact completedAux_ofReal realData_odd s ha hc

/-- **The even and odd Lerch functional equations** on the polycylinder
`D = ℂ × {0 < re a < 1} × {0 < re c < 1}`, in coordinates `p = (s, a, c)`: there are a function `L`,
analytic on `D` and equal to the Lerch series `Φ(e^{2πia}, s, c)` when `0 < im a`, and for each
parity `k ∈ {0, 1}` a function `Λ k`, analytic on `D`, equal to
`π^{-(s+k)/2} Γ((s+k)/2) (L(s, a, c) + (-1)ᵏ e^{-2πia} L(s, 1 - a, 1 - c))` off the poles of the
Gamma factor, and satisfying `Λ k (s, a, c) = iᵏ e^{-2πiac} Λ k (1 - s, 1 - c, a)` everywhere on
`D`. Here `L` is `lerchZetaPrincipal` and `Λ` is `completedLerchZetaEvenPrincipal` and
`completedLerchZetaOddPrincipal`. -/
theorem lerch_completed_functional_equations :
    let D : Set (ℂ × ℂ × ℂ) :=
      {p | 0 < p.2.1.re ∧ p.2.1.re < 1 ∧ 0 < p.2.2.re ∧ p.2.2.re < 1}
    ∃ L : ℂ × ℂ × ℂ → ℂ, ∃ Λ : Fin 2 → (ℂ × ℂ × ℂ) → ℂ,
      DifferentiableOn ℂ L D ∧
      (∀ p ∈ D, 0 < p.2.1.im →
        L p = lerchSeries (Complex.exp (2 * Real.pi * I * p.2.1)) p.1 p.2.2) ∧
      ∀ k : Fin 2, DifferentiableOn ℂ (Λ k) D ∧
        (∀ p ∈ D, (∀ n : ℕ, (p.1 + k.val) / 2 ≠ -(n : ℂ)) →
          Λ k p = (Real.pi : ℂ) ^ (-(p.1 + k.val) / 2) *
            Complex.Gamma ((p.1 + k.val) / 2) *
              (L p + (-1 : ℂ) ^ k.val * Complex.exp (-2 * Real.pi * I * p.2.1) *
                L (p.1, 1 - p.2.1, 1 - p.2.2))) ∧
        ∀ p ∈ D, Λ k p = I ^ k.val * Complex.exp (-2 * Real.pi * I * p.2.1 * p.2.2) *
          Λ k (1 - p.1, 1 - p.2.2, p.2.1) := by
  intro D
  have hD : D = {p : ℂ × ℂ × ℂ | p.2.1.re ∈ Ioo 0 1 ∧ p.2.2.re ∈ Ioo 0 1} := by
    ext p
    simp only [D, mem_Ioo, and_assoc]
  have hdata (k : Fin 2) : RealData k.val (if k = 0 then completedLerchZetaEven
      else completedLerchZetaOdd) := by
    fin_cases k
    · exact realData_even
    · exact realData_odd
  refine ⟨fun p => lerchZetaPrincipal p.1 p.2.1 p.2.2,
    fun k p => completedAux k.val p.1 p.2.1 p.2.2, ?_, ?_, fun k => ⟨?_, ?_, ?_⟩⟩
  · rw [hD]
    exact fun p hp => (analyticAt_lerchZetaPrincipal (Or.inr (ne_intCast_of_mem_Ioo_zero_one hp.1))
      (mem_slitPlane_of_re_mem_Ioo hp.2)).differentiableAt.differentiableWithinAt
  · exact fun p _ hp => (lerchZetaPrincipal_eq_lerchZeta_of_im_pos p.1 hp p.2.2).trans
      (lerchZeta_def _ _ _)
  · rw [hD]
    exact (analyticOnNhd_completedAux (hdata k)).differentiableOn
  · rintro ⟨s, a, c⟩ hp hn
    rw [hD] at hp
    have hG : Gammaℝ (s + k.val) ≠ 0 := by
      rw [Ne, Gammaℝ_eq_zero_iff]
      rintro ⟨n, hn'⟩
      exact hn n (by rw [hn']; ring)
    dsimp only
    rw [completedAux_eq_mul (hdata k) hp.1 hp.2 hG, Gammaℝ_def]
    simp only [lerchSym]
  · rintro ⟨s, a, c⟩ hp
    rw [hD] at hp
    exact completedAux_functional_equation (hdata k) s hp.1 hp.2

end TauCeti
