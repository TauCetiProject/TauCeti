/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.Orthogonality
public import TauCeti.Analysis.SpecialFunctions.Heun.Polynomial
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Double orthogonality of Heun polynomials

Fix real `a > 1` and `γ, δ, ε > 0`, and put
`ρ(x) = x ^ (γ - 1) |1 - x| ^ (δ - 1) |a - x| ^ (ε - 1)`.
Heun's operator `D` depends on `α, β` only through `αβ` once `ε = α + β + 1 - γ - δ` is fixed, so
two solutions `f`, `g` of Heun's equations with the same `γ, δ, ε` and with `(q₁, α₁β₁)`,
`(q₂, α₂β₂)` satisfy `g D₁ f - f D₁ g = ((q₁ - q₂) - (α₁β₁ - α₂β₂) x) f g`. Green's identity for
`D₁` on a segment between two singular points, where the bracket of the Lagrange identity
vanishes at both ends, then gives

`(q₁ - q₂) ∫ ρ f g = (α₁β₁ - α₂β₂) ∫ x ρ f g`,

on `[0, 1]` and on `[1, a]`. On `[1, a]` the principal power `(1 - x) ^ (δ - 1)` of Green's
identity is a constant multiple of `|1 - x| ^ (δ - 1)`.

For `n ∈ ℕ` put `βₙ = γ + δ + ε + n - 1`, so that `Hl(a, q; -n, βₙ, γ, δ; ·)` belongs to the
equation with these `γ, δ, ε`. When `q` is an eigenvalue of `Mₙ` it is a Heun polynomial, analytic
at both ends of both segments. For two such polynomials `w₁`, `w₂` with `(n₁, q₁) ≠ (n₂, q₂)`, the
vectors `(∫₀¹ ρ w₁ w₂, ∫₀¹ s ρ w₁ w₂)` and `(∫₁ᵃ ρ w₁ w₂, ∫₁ᵃ t ρ w₁ w₂)` are both orthogonal to
the nonzero vector `(q₁ - q₂, -(α₁β₁ - α₂β₂))` (`α₁β₁ - α₂β₂ = -(n₁ - n₂)(n₁ + n₂ + γ + δ + ε - 1)`
vanishes only for `n₁ = n₂`), so they are parallel. Their determinant is the double integral
`∫₀¹ ∫₁ᵃ (t - s) ρ(s) ρ(t) w₁(s) w₁(t) w₂(s) w₂(t) dt ds`, which therefore vanishes: the products
`w(s) w(t)` are orthogonal on `(0, 1) × (1, a)` for the weight `(t - s) ρ(s) ρ(t)`.

## Main results

* `TauCeti.heun_sub_mul_integral_zero_one`: for real `a ∉ [0, 1]`, `γ, δ > 0`, and `f`, `g`
  analytic on `[0, 1]`, `(q₁ - q₂) ∫₀¹ ρ f g = (α₁β₁ - α₂β₂) ∫₀¹ t ρ f g`.
* `TauCeti.heun_sub_mul_integral_one_a`: the same on `[1, a]` for real `a > 1` and `δ, ε > 0`.
* `TauCeti.heunPoly_double_orthogonal`: double orthogonality of Heun polynomials.
* `TauCeti.ofReal_image_Ioo_one_subset_compl`: the points of `(1, a)` avoid `0`, `1` and `a`.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §5.3, (5.3.1)–(5.3.7), pp. 63–64.
* *NIST Digital Library of Mathematical Functions*, 31.9.5–31.9.6.
-/

public section

open Complex MeasureTheory Set
open scoped Interval Real

namespace TauCeti

variable {a γ δ ε : ℝ} {q₁ q₂ α₁ β₁ α₂ β₂ : ℂ} {f g : ℂ → ℂ}

/-- Green's identity for two solutions with the same `γ, δ, ε`, once its boundary terms are known
to vanish: on a segment `[u, v]` avoiding `0`, `1` and `a` in its interior, on which the principal
weight of Green's identity is a nonzero constant `c` times
`ρ(t) = t ^ (γ - 1) |1 - t| ^ (δ - 1) |a - t| ^ (ε - 1)`, the vanishing of
`∫ᵤᵛ ρ (g D₁ f - f D₁ g)` gives `(q₁ - q₂) ∫ᵤᵛ ρ f g = (α₁β₁ - α₂β₂) ∫ᵤᵛ t ρ f g`. -/
private theorem sub_mul_integral_eq_of_integral_eq_zero {u v : ℝ} (huv : u ≤ v)
    (hs : ofReal '' Ioo u v ⊆ ({0, 1, (a : ℂ)}ᶜ : Set ℂ)) {c : ℂ} (hc : c ≠ 0)
    (hρ : ∀ t ∈ Ioo u v, (t : ℂ) ^ ((γ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1) *
      ((a : ℂ) - t) ^ ((ε : ℂ) - 1) =
        c * ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ))
    (hρi : IntervalIntegrable (fun t ↦ t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1))
      volume u v)
    (hfa : ∀ t ∈ Icc u v, AnalyticAt ℂ f t) (hga : ∀ t ∈ Icc u v, AnalyticAt ℂ g t)
    (hε₁ : heunEps α₁ β₁ γ δ = ε) (hε₂ : heunEps α₂ β₂ γ δ = ε)
    (hf : IsHeunSolutionOn a q₁ α₁ β₁ γ δ f (ofReal '' Ioo u v))
    (hg : IsHeunSolutionOn a q₂ α₂ β₂ γ δ g (ofReal '' Ioo u v))
    (h : ∫ t in u..v, (t : ℂ) ^ ((γ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1) *
      ((a : ℂ) - t) ^ (heunEps α₁ β₁ γ δ - 1) *
        (g t * heunOperator a α₁ β₁ γ δ f t - f t * heunOperator a α₁ β₁ γ δ g t) = 0) :
    (q₁ - q₂) * ∫ t in u..v,
        ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t =
      (α₁ * β₁ - α₂ * β₂) * ∫ t in u..v,
        (t : ℂ) * ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t := by
  rw [isHeunSolutionOn_iff_eq_mul hs] at hf hg
  have hρi' : IntervalIntegrable
      (fun t : ℝ ↦ ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ)) volume u v :=
    ⟨hρi.1.ofReal, hρi.2.ofReal⟩
  have hfg : ContinuousOn (fun t : ℝ ↦ f t * g t) (uIcc u v) := by
    rw [uIcc_of_le huv]
    exact (continuousOn_comp_ofReal_of_analyticAt hfa).mul
      (continuousOn_comp_ofReal_of_analyticAt hga)
  have hI₀ : IntervalIntegrable (fun t : ℝ ↦
      ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t) volume u v :=
    (hρi'.mul_continuousOn hfg).congr fun t _ ↦ (mul_assoc _ (f t) (g t)).symm
  have hI₁ : IntervalIntegrable (fun t : ℝ ↦
      (t : ℂ) * ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t)
      volume u v :=
    (hρi'.mul_continuousOn (continuous_ofReal.continuousOn.mul hfg)).congr fun t _ ↦ by
      simp only [Pi.mul_apply]
      ring
  -- On the open segment the integrand of Green's identity is
  -- `c ρ ((q₁ - q₂) - (α₁β₁ - α₂β₂) t) f g`.
  rw [hε₁, intervalIntegral.integral_congr_uIoo (g := fun t : ℝ ↦ c *
      ((q₁ - q₂) * (((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t) -
        (α₁ * β₁ - α₂ * β₂) * ((t : ℂ) *
          ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t)))
      fun t ht ↦ ?_, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hI₀.const_mul _) (hI₁.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hc)
  rw [uIoo_of_le huv] at ht
  have hz := mem_image_of_mem ofReal ht
  have hD : heunOperator a α₁ β₁ γ δ g t = q₂ * g t + (α₁ * β₁ - α₂ * β₂) * t * g t := by
    rw [← hg.2 _ hz, heunOperator_apply, heunOperator_apply, hε₁, hε₂]
    ring
  simp only
  rw [hf.2 _ hz, hD, hρ t ht]
  ring

/-- The weight `ρ(t) = t ^ (γ - 1) |1 - t| ^ (δ - 1) |a - t| ^ (ε - 1)` is integrable on `[0, 1]`
for `γ, δ > 0` and real `a ∉ [0, 1]`. -/
private theorem intervalIntegrable_weight_zero_one (ha : a ∉ Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hδ : 0 < δ) :
    IntervalIntegrable (fun t ↦ t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1))
      volume 0 1 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ |a - t| ^ (ε - 1)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub continuousOn_id).abs.rpow_const fun t ht ↦
      Or.inl (abs_ne_zero.2 (sub_ne_zero.2 fun h ↦ ha (by rw [show a = t from h]; exact ht)))
  refine ((intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 0) (q := 1)
    (by linarith : -1 < γ - 1) (by linarith : -1 < δ - 1)).mul_continuousOn hcont).congr
    fun t ht ↦ ?_
  rw [uIoc_of_le zero_le_one] at ht
  simp only [sub_zero, abs_of_pos ht.1, abs_sub_comm t 1]

/-- The weight `ρ(t) = t ^ (γ - 1) |1 - t| ^ (δ - 1) |a - t| ^ (ε - 1)` is integrable on `[1, a]`
for real `a > 1` and `δ, ε > 0`. -/
private theorem intervalIntegrable_weight_one_a (ha : 1 < a) (hδ : 0 < δ) (hε : 0 < ε) :
    IntervalIntegrable (fun t ↦ t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1))
      volume 1 a := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (γ - 1)) (uIcc 1 a) := by
    rw [uIcc_of_le ha.le]
    exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (zero_lt_one.trans_le ht.1).ne'
  refine ((intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 1) (q := a)
    (by linarith : -1 < δ - 1) (by linarith : -1 < ε - 1)).mul_continuousOn hcont).congr
    fun t _ ↦ ?_
  simp only [abs_sub_comm t 1, abs_sub_comm t a]
  ring

/-- **Green's identity for two solutions on `[0, 1]`.** Let `a ∉ [0, 1]` be real, `γ, δ > 0`, and
let `f`, `g` be analytic at every point of `[0, 1]` and solve, on `(0, 1)`, Heun's equations with
parameters `(a, q₁; α₁, β₁, γ, δ)` and `(a, q₂; α₂, β₂, γ, δ)` sharing the fifth exponent `ε`.
Then, with `ρ(t) = t ^ (γ - 1) |1 - t| ^ (δ - 1) |a - t| ^ (ε - 1)`,
`(q₁ - q₂) ∫₀¹ ρ f g = (α₁β₁ - α₂β₂) ∫₀¹ t ρ f g`. -/
theorem heun_sub_mul_integral_zero_one (ha : a ∉ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hε₁ : heunEps α₁ β₁ γ δ = ε) (hε₂ : heunEps α₂ β₂ γ δ = ε)
    (hfa : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f t) (hga : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g t)
    (hf : IsHeunSolutionOn a q₁ α₁ β₁ γ δ f (ofReal '' Ioo 0 1))
    (hg : IsHeunSolutionOn a q₂ α₂ β₂ γ δ g (ofReal '' Ioo 0 1)) :
    (q₁ - q₂) * ∫ t in (0 : ℝ)..1,
        ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t =
      (α₁ * β₁ - α₂ * β₂) * ∫ t in (0 : ℝ)..1,
        (t : ℂ) * ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t := by
  have ha' : ∀ t ∈ Icc (0 : ℝ) 1, (a : ℂ) ≠ t := fun t ht h ↦ ha (ofReal_injective h ▸ ht)
  -- The sign of `a - t` is constant on `(0, 1)`, so `(a - t) ^ (ε - 1)` is a constant multiple of
  -- `|a - t| ^ (ε - 1)` there.
  obtain ⟨c, hc, hac⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      ((a : ℂ) - t) ^ ((ε : ℂ) - 1) = c * ((|a - t| ^ (ε - 1) : ℝ) : ℂ) := by
    have hexp : (ε : ℂ) - 1 = ((ε - 1 : ℝ) : ℂ) := by push_cast; rfl
    have ha0 : a ≠ 0 := fun h ↦ ha (by rw [h]; exact ⟨le_rfl, zero_le_one⟩)
    rcases lt_or_gt_of_ne ha0 with h0 | h0
    · refine ⟨cexp (π * I * ((ε : ℂ) - 1)), exp_ne_zero _, fun t ht ↦ ?_⟩
      have hat : a - t ≤ 0 := by linarith [ht.1]
      rw [← ofReal_sub, hexp, ofReal_cpow_of_nonpos hat, ← ofReal_neg,
        ← ofReal_cpow (neg_nonneg.2 hat), ← abs_of_nonpos hat, mul_comm]
    · have h1 : 1 < a := lt_of_not_ge fun h ↦ ha ⟨h0.le, h⟩
      refine ⟨1, one_ne_zero, fun t ht ↦ ?_⟩
      have hat : 0 ≤ a - t := by linarith [ht.2]
      rw [← ofReal_sub, hexp, ← ofReal_cpow hat, abs_of_nonneg hat, one_mul]
  refine sub_mul_integral_eq_of_integral_eq_zero zero_le_one
    (ofReal_image_Ioo_zero_one_subset_compl ha') hc (fun t ht ↦ ?_)
    (intervalIntegrable_weight_zero_one ha hγ hδ) hfa hga hε₁ hε₂ hf hg
    (heun_green_identity_Icc (by simpa using hγ) (by simpa using hδ) ha' hfa hga)
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  rw [hac t ht, show (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    show (δ : ℂ) - 1 = ((δ - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (γ : ℂ) - 1 = ((γ - 1 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h1t,
    ← ofReal_cpow ht.1.le, abs_of_nonneg h1t]
  push_cast
  ring

/-- For real `a`, the points of the open real interval `(1, a)` avoid `0`, `1` and `a`. -/
theorem ofReal_image_Ioo_one_subset_compl :
    ofReal '' Ioo 1 a ⊆ ({0, 1, (a : ℂ)}ᶜ : Set ℂ) := by
  rintro _ ⟨t, ht, rfl⟩
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨by exact_mod_cast (zero_lt_one.trans ht.1).ne', by exact_mod_cast ht.1.ne',
    by exact_mod_cast ht.2.ne⟩

/-- On `(1, a)` the base `1 - t` is negative, so the principal weight of Green's identity is
`e^{iπ(δ - 1)}` times `ρ(t) = t ^ (γ - 1) |1 - t| ^ (δ - 1) |a - t| ^ (ε - 1)`. -/
private theorem cpow_mul_cpow_mul_cpow_eq_one_a {t : ℝ} (ht : t ∈ Ioo 1 a) :
    (t : ℂ) ^ ((γ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1) * ((a : ℂ) - t) ^ ((ε : ℂ) - 1) =
      cexp (π * I * ((δ : ℂ) - 1)) *
        ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) := by
  have h1t : 1 - t ≤ 0 := by linarith [ht.1]
  have hat : 0 ≤ a - t := by linarith [ht.2]
  have hexp (x : ℝ) : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hexp, hexp, hexp, show (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) by push_cast; rfl, ← ofReal_sub,
    ofReal_cpow_of_nonpos h1t, ← ofReal_neg, ← ofReal_cpow (neg_nonneg.2 h1t),
    ← ofReal_cpow hat, ← ofReal_cpow (by linarith [ht.1] : (0 : ℝ) ≤ t), ← abs_of_nonpos h1t,
    abs_of_nonneg hat]
  push_cast
  ring

/-- **Green's identity on `[1, a]`.** For real `a > 1`, `δ, ε > 0` with `ε = α + β + 1 - γ - δ`,
and `f`, `g` analytic at every point of `[1, a]`, `∫₁ᵃ ρ (g D f - f D g) = 0` with the principal
weight `ρ(t) = t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`: the bracket of the Lagrange
identity vanishes at both ends. -/
private theorem heun_green_identity_one_a {α β : ℂ} (ha : 1 < a) (hδ : 0 < δ) (hε : 0 < ε)
    (hεe : heunEps α β γ δ = ε) (hfa : ∀ t ∈ Icc 1 a, AnalyticAt ℂ f t)
    (hga : ∀ t ∈ Icc 1 a, AnalyticAt ℂ g t) :
    ∫ t in (1 : ℝ)..a, (t : ℂ) ^ ((γ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1) *
      ((a : ℂ) - t) ^ (heunEps α β γ δ - 1) *
        (g t * heunOperator a α β γ δ f t - f t * heunOperator a α β γ δ g t) = 0 := by
  have hIoo {φ : ℂ → ℂ} (hφ : ∀ t ∈ Icc 1 a, AnalyticAt ℂ φ t) : ∀ t ∈ uIoo 1 a,
      AnalyticAt ℂ φ t := fun t ht ↦ hφ t (Ioo_subset_Icc_self (uIoo_of_le ha.le ▸ ht))
  -- The bracket `t ^ γ (1 - t) ^ δ (a - t) ^ ε (g f' - g' f)` is continuous on `[1, a]`.
  have hP : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (γ : ℂ) * (1 - (x : ℂ)) ^ (δ : ℂ) *
      ((a : ℂ) - x) ^ heunEps α β γ δ * (g x * deriv f x - deriv g x * f x)) [[1, a]] := by
    rw [uIcc_of_le ha.le, hεe]
    refine ((ContinuousOn.mul (fun x (hx : x ∈ Icc 1 a) ↦ (continuousAt_ofReal_cpow_const x _
      (Or.inr (zero_lt_one.trans_le hx.1).ne')).continuousWithinAt) ?_).mul ?_).mul ?_
    · simpa [Function.comp_def] using ((continuous_ofReal_cpow_const (y := (δ : ℂ))
        (by simpa using hδ)).comp (continuous_sub_left (1 : ℝ))).continuousOn
    · simpa [Function.comp_def] using ((continuous_ofReal_cpow_const (y := (ε : ℂ))
        (by simpa using hε)).comp (continuous_sub_left a)).continuousOn
    · exact ((continuousOn_comp_ofReal_of_analyticAt hga).mul
          (continuousOn_comp_ofReal_of_analyticAt fun t ht ↦ (hfa t ht).deriv)).sub
        ((continuousOn_comp_ofReal_of_analyticAt fun t ht ↦ (hga t ht).deriv).mul
          (continuousOn_comp_ofReal_of_analyticAt hfa))
  -- The integrand is `e^{iπ(δ - 1)} ρ` times a function continuous on `[1, a]`, so integrable.
  have hcont : ContinuousOn (fun x : ℝ ↦ g x * heunOperator a α β γ δ f x -
      f x * heunOperator a α β γ δ g x) (uIcc 1 a) := by
    rw [uIcc_of_le ha.le]
    exact ((continuousOn_comp_ofReal_of_analyticAt hga).mul
        (continuousOn_comp_ofReal_of_analyticAt fun t ht ↦ (hfa t ht).heunOperator)).sub
      ((continuousOn_comp_ofReal_of_analyticAt hfa).mul
        (continuousOn_comp_ofReal_of_analyticAt fun t ht ↦ (hga t ht).heunOperator))
  have hρi := intervalIntegrable_weight_one_a (γ := γ) ha hδ hε
  have hρi' : IntervalIntegrable (fun t : ℝ ↦
      ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ)) volume 1 a :=
    ⟨hρi.1.ofReal, hρi.2.ofReal⟩
  have hint := ((hρi'.const_mul (cexp (π * I * ((δ : ℂ) - 1)))).mul_continuousOn hcont).congr_uIoo
    (g := fun x : ℝ ↦ (x : ℂ) ^ ((γ : ℂ) - 1) * (1 - (x : ℂ)) ^ ((δ : ℂ) - 1) *
      ((a : ℂ) - x) ^ (heunEps α β γ δ - 1) *
        (g x * heunOperator a α β γ δ f x - f x * heunOperator a α β γ δ g x)) fun t ht ↦ by
    simp only [hεe, cpow_mul_cpow_mul_cpow_eq_one_a (uIoo_of_le ha.le ▸ ht)]
  refine (heun_green_identity (by rw [uIoo_of_le ha.le]; exact ofReal_image_Ioo_one_subset_compl)
    (hIoo hfa) (hIoo hga) hP hint).trans ?_
  simp [hεe, zero_cpow (ofReal_ne_zero.2 hδ.ne'), zero_cpow (ofReal_ne_zero.2 hε.ne')]

/-- **Green's identity for two solutions on `[1, a]`.** Let `a > 1` be real, `δ, ε > 0`, and let
`f`, `g` be analytic at every point of `[1, a]` and solve, on `(1, a)`, Heun's equations with
parameters `(a, q₁; α₁, β₁, γ, δ)` and `(a, q₂; α₂, β₂, γ, δ)` sharing the fifth exponent `ε`.
Then, with `ρ(t) = t ^ (γ - 1) |1 - t| ^ (δ - 1) |a - t| ^ (ε - 1)`,
`(q₁ - q₂) ∫₁ᵃ ρ f g = (α₁β₁ - α₂β₂) ∫₁ᵃ t ρ f g`. -/
theorem heun_sub_mul_integral_one_a (ha : 1 < a) (hδ : 0 < δ) (hε : 0 < ε)
    (hε₁ : heunEps α₁ β₁ γ δ = ε) (hε₂ : heunEps α₂ β₂ γ δ = ε)
    (hfa : ∀ t ∈ Icc 1 a, AnalyticAt ℂ f t) (hga : ∀ t ∈ Icc 1 a, AnalyticAt ℂ g t)
    (hf : IsHeunSolutionOn a q₁ α₁ β₁ γ δ f (ofReal '' Ioo 1 a))
    (hg : IsHeunSolutionOn a q₂ α₂ β₂ γ δ g (ofReal '' Ioo 1 a)) :
    (q₁ - q₂) * ∫ t in (1 : ℝ)..a,
        ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t =
      (α₁ * β₁ - α₂ * β₂) * ∫ t in (1 : ℝ)..a,
        (t : ℂ) * ((t ^ (γ - 1) * |1 - t| ^ (δ - 1) * |a - t| ^ (ε - 1) : ℝ) : ℂ) * f t * g t :=
  sub_mul_integral_eq_of_integral_eq_zero ha.le ofReal_image_Ioo_one_subset_compl (exp_ne_zero _)
    (fun _ ↦ cpow_mul_cpow_mul_cpow_eq_one_a) (intervalIntegrable_weight_one_a ha hδ hε) hfa hga
    hε₁ hε₂ hf hg (heun_green_identity_one_a ha hδ hε hε₁ hfa hga)

/-- The double integral `∫ᵤᵛ ∫ᵤ'ᵛ' (t - s) ρ(s) ρ(t) h(s) h(t) dt ds`, for `ρ` integrable on both
segments and `h` continuous, is the determinant `I₀ J₁ - I₁ J₀` of the moments
`I_k = ∫ᵤᵛ sᵏ ρ h` and `J_k = ∫ᵤ'ᵛ' tᵏ ρ h`. -/
private theorem integral_integral_sub_mul_mul {ρ : ℝ → ℝ} {h : ℝ → ℂ} {u v u' v' : ℝ}
    (hρ : IntervalIntegrable ρ volume u v) (hρ' : IntervalIntegrable ρ volume u' v')
    (hh : Continuous h) :
    ∫ s in u..v, ∫ t in u'..v', (((t - s) * ρ s * ρ t : ℝ) : ℂ) * (h s * h t) =
      (∫ s in u..v, (ρ s : ℂ) * h s) * (∫ t in u'..v', (t : ℂ) * (ρ t : ℂ) * h t) -
        (∫ s in u..v, (s : ℂ) * (ρ s : ℂ) * h s) * ∫ t in u'..v', (ρ t : ℂ) * h t := by
  have hint {x y : ℝ} (hρi : IntervalIntegrable ρ volume x y) :
      IntervalIntegrable (fun t : ℝ ↦ (ρ t : ℂ) * h t) volume x y ∧
        IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) * (ρ t : ℂ) * h t) volume x y := by
    have hρi' : IntervalIntegrable (fun t : ℝ ↦ (ρ t : ℂ)) volume x y :=
      ⟨hρi.1.ofReal, hρi.2.ofReal⟩
    exact ⟨hρi'.mul_continuousOn hh.continuousOn,
      (hρi'.mul_continuousOn (continuous_ofReal.mul hh).continuousOn).congr
        fun t _ ↦ by simp only [Pi.mul_apply]; ring⟩
  obtain ⟨hI₀, hI₁⟩ := hint hρ
  obtain ⟨hJ₀, hJ₁⟩ := hint hρ'
  have hinner (s : ℝ) : ∫ t in u'..v', (((t - s) * ρ s * ρ t : ℝ) : ℂ) * (h s * h t) =
      ((ρ s : ℂ) * h s) * (∫ t in u'..v', (t : ℂ) * (ρ t : ℂ) * h t) -
        ((s : ℂ) * (ρ s : ℂ) * h s) * ∫ t in u'..v', (ρ t : ℂ) * h t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hJ₁.const_mul _) (hJ₀.const_mul _)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    push_cast
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub (hI₀.mul_const _) (hI₁.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

/-- Two vectors `(I₀, I₁)`, `(J₀, J₁)` orthogonal to the same nonzero vector `(c, -d)` are
parallel: `I₀ J₁ - I₁ J₀ = 0`. -/
private theorem mul_sub_mul_eq_zero_of_mul_eq_mul {c d I₀ I₁ J₀ J₁ : ℂ} (hcd : c ≠ 0 ∨ d ≠ 0)
    (hI : c * I₀ = d * I₁) (hJ : c * J₀ = d * J₁) : I₀ * J₁ - I₁ * J₀ = 0 := by
  rcases hcd with hc | hd
  · exact (mul_eq_zero.1 (by linear_combination J₁ * hI - I₁ * hJ :
      c * (I₀ * J₁ - I₁ * J₀) = 0)).resolve_left hc
  · exact (mul_eq_zero.1 (by linear_combination J₀ * hI - I₀ * hJ :
      d * (I₀ * J₁ - I₁ * J₀) = 0)).resolve_left hd

/-- **Double orthogonality of Heun polynomials** (DLMF 31.9.5–31.9.6; Ronveaux Part A, §5.3,
(5.3.1)–(5.3.7)). Fix real `a > 1` and `γ, δ, ε > 0`, and for `n ∈ ℕ` put
`βₙ = γ + δ + ε + n - 1`, so that `Hl(a, q; -n, βₙ, γ, δ; ·)` belongs to the equation with these
`γ, δ, ε`. If `q₁`, `q₂` are eigenvalues of `M_{n₁}`, `M_{n₂}` and `(n₁, q₁) ≠ (n₂, q₂)`, the
products `w_k(s) w_k(t)` of the Heun polynomials `w_k = Hl(a, q_k; -n_k, β_{n_k}, γ, δ; ·)` are
orthogonal on `(0, 1) × (1, a)` with the weight `(t - s) ρ(s) ρ(t)`, where
`ρ(x) = x ^ (γ - 1) |1 - x| ^ (δ - 1) |a - x| ^ (ε - 1)`. -/
theorem heunPoly_double_orthogonal (ha : 1 < a) (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε)
    {n₁ n₂ : ℕ}
    (h₁ : (heunPolyMatrix a (-n₁) (γ + δ + ε + n₁ - 1) γ δ n₁).charpoly.eval q₁ = 0)
    (h₂ : (heunPolyMatrix a (-n₂) (γ + δ + ε + n₂ - 1) γ δ n₂).charpoly.eval q₂ = 0)
    (hne : (n₁, q₁) ≠ (n₂, q₂)) :
    let ρ : ℝ → ℝ := fun x => x ^ (γ - 1) * |1 - x| ^ (δ - 1) * |a - x| ^ (ε - 1)
    let w₁ := heunLocal a q₁ (-n₁) (γ + δ + ε + n₁ - 1) γ δ
    let w₂ := heunLocal a q₂ (-n₂) (γ + δ + ε + n₂ - 1) γ δ
    ∫ s in (0 : ℝ)..1, ∫ t in (1 : ℝ)..a,
      ((t - s) * ρ s * ρ t : ℝ) * (w₁ s * w₁ t * w₂ s * w₂ t) = 0 := by
  intro ρ w₁ w₂
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 (zero_lt_one.trans ha).ne'
  have hγn (n : ℕ) : ∀ j ≤ n, (γ : ℂ) ≠ -(j : ℂ) := fun j _ ↦
    ne_neg_natCast_of_re_pos (by simpa using hγ) j
  have hεn (n : ℕ) : heunEps (-n) (γ + δ + ε + n - 1) γ δ = ε := by
    rw [heunEps]
    ring
  -- Both Heun polynomials are entire and solve their equations off `0`, `1` and `a`.
  have hw₁ := differentiable_heunLocal_of_eval_charpoly_eq_zero (hγn n₁) (Or.inl rfl) h₁
  have hw₂ := differentiable_heunLocal_of_eval_charpoly_eq_zero (hγn n₂) (Or.inl rfl) h₂
  have hsol {U : Set ℂ} (hU : U ⊆ ({0, 1, (a : ℂ)}ᶜ : Set ℂ)) :
      IsHeunSolutionOn a q₁ (-n₁) (γ + δ + ε + n₁ - 1) γ δ w₁ U ∧
        IsHeunSolutionOn a q₂ (-n₂) (γ + δ + ε + n₂ - 1) γ δ w₂ U :=
    ⟨isHeunSolutionOn_heunLocal_of_eval_charpoly_eq_zero ha0 (hγn n₁) (Or.inl rfl) h₁
        (fun h ↦ hU h (by simp)) (fun h ↦ hU h (by simp)) (fun h ↦ hU h (by simp)),
      isHeunSolutionOn_heunLocal_of_eval_charpoly_eq_zero ha0 (hγn n₂) (Or.inl rfl) h₂
        (fun h ↦ hU h (by simp)) (fun h ↦ hU h (by simp)) (fun h ↦ hU h (by simp))⟩
  have ha₀₁ : a ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
  have hs₀ := ofReal_image_Ioo_zero_one_subset_compl (a := a) fun t ht h ↦
    ha₀₁ (ofReal_injective h ▸ ht)
  have hs₁ := ofReal_image_Ioo_one_subset_compl (a := a)
  -- The relations `c I₀ = d I₁` on `[0, 1]` and `c J₀ = d J₁` on `[1, a]`.
  have hI := heun_sub_mul_integral_zero_one ha₀₁ hγ hδ (hεn n₁) (hεn n₂)
    (fun t _ ↦ hw₁.analyticAt _) (fun t _ ↦ hw₂.analyticAt _) (hsol hs₀).1 (hsol hs₀).2
  have hJ := heun_sub_mul_integral_one_a ha hδ hε (hεn n₁) (hεn n₂)
    (fun t _ ↦ hw₁.analyticAt _) (fun t _ ↦ hw₂.analyticAt _) (hsol hs₁).1 (hsol hs₁).2
  -- The double integral is the determinant `I₀ J₁ - I₁ J₀`.
  simp_rw [show ∀ s t : ℝ, w₁ s * w₁ t * w₂ s * w₂ t = (w₁ s * w₂ s) * (w₁ t * w₂ t) from
    fun _ _ ↦ by ring]
  rw [integral_integral_sub_mul_mul (ρ := ρ) (h := fun t : ℝ ↦ w₁ t * w₂ t)
    (intervalIntegrable_weight_zero_one ha₀₁ hγ hδ)
    (intervalIntegrable_weight_one_a ha hδ hε)
    ((hw₁.continuous.comp continuous_ofReal).mul (hw₂.continuous.comp continuous_ofReal))]
  simp_rw [← mul_assoc]
  refine mul_sub_mul_eq_zero_of_mul_eq_mul ?_ hI hJ
  -- `(c, d) = (q₁ - q₂, α₁β₁ - α₂β₂)` is nonzero: `d = -(n₁ - n₂)(n₁ + n₂ + γ + δ + ε - 1)`.
  by_cases hn : n₁ = n₂
  · subst hn
    exact Or.inl (sub_ne_zero.2 fun h ↦ hne (h ▸ rfl))
  refine Or.inr ?_
  rw [show -(n₁ : ℂ) * (γ + δ + ε + n₁ - 1) - -(n₂ : ℂ) * (γ + δ + ε + n₂ - 1) =
    ((-((n₁ : ℝ) - n₂) * (n₁ + n₂ + γ + δ + ε - 1) : ℝ) : ℂ) by push_cast; ring, ofReal_ne_zero]
  refine mul_ne_zero (neg_ne_zero.2 (sub_ne_zero.2 (Nat.cast_injective.ne hn))) ?_
  have : (1 : ℝ) ≤ n₁ + n₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by omega)
  linarith

end TauCeti
