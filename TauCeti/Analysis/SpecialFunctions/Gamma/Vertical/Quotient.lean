/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.PhragmenLindelof.ProductEdge
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical

/-!
# Gamma quotients on vertical lines

For real `0 ≤ a ≤ 1` and `s = σ + it` with `-1/2 ≤ σ ≤ 1/2`, Rademacher's inequality

`|Γ((1 - s + a)/2) / Γ((s + a)/2)| ≤ |(1 + s)/2| ^ (1/2 - σ)`

bounds the gamma quotient that the functional equation of the Riemann zeta function (`a = 0`) and
of a Dirichlet `L`-function (`a = 0` for even, `a = 1` for odd characters) introduces when a point
`s` is reflected to `1 - s`. In terms of Deligne's archimedean factors it reads
`|Γℝ(1 - s + a) / Γℝ(s + a)| ≤ (|1 + s| / (2π)) ^ (1/2 - σ)`, and, since
`Γℂ(s) = Γℝ(s) Γℝ(s + 1)`, `|Γℂ(1 - s) / Γℂ(s)| ≤ (|1 + s| / (2π)) ^ (1 - 2σ)`. These are the
inputs of the convexity bounds for `ζ` and `L(s, χ)` in the critical strip.

The bound is attained on both edges of the strip. With `w = (s + a)/2`, on the line `σ = 1/2` the
numerator is `Γ(conj w)`, so the quotient has modulus `1` by `Γ(conj w) = conj Γ(w)`; on the line
`σ = -1/2` the numerator is `Γ(conj w + 1) = conj w · Γ(conj w)`, so the quotient has modulus
`|w|`, which is `|(1 + s)/2|` for `a ∈ {0, 1}` and at most that for `0 ≤ a ≤ 1`. The quotient is
holomorphic on a neighbourhood of the closed strip and grows at most polynomially in `|t|` there
(by Stirling's formula on vertical strips, `TauCeti.exists_norm_Gamma_le_of_pos` and
`TauCeti.exists_norm_inv_Gamma_vertical_strip_le`), and `σ ↦ |(1 + s)/2|` increases on
`[-1/2, 1/2]`. The Phragmén–Lindelöf principle with products of powers on the edges
(`TauCeti.PhragmenLindelof.norm_le_prod_rpow_interp`), applied with the single factor
`(1 + s)/2` and the exponents `1` on the left edge and `0` on the right edge, interpolates the
exponent linearly to `1/2 - σ`.

## Main results

* `TauCeti.norm_Gamma_one_sub_add_div_two_div_Gamma_add_div_two_le`: Rademacher's inequality above.
* `TauCeti.norm_Gammaℝ_one_sub_add_div_Gammaℝ_add_le`,
  `TauCeti.norm_Gammaℂ_one_sub_div_Gammaℂ_le`: its forms for the archimedean factors `Γℝ` and `Γℂ`.
* `TauCeti.norm_Gamma_one_sub_add_div_two_div_Gamma_add_div_two_of_re_eq_one_half`,
  `TauCeti.norm_Gamma_one_sub_add_div_two_div_Gamma_add_div_two_of_re_eq_neg_one_half`: the values
  on the two edges, which show that the bound is attained for `a ∈ {0, 1}`.

## References

* H. Rademacher, *On the Phragmén–Lindelöf theorem and some applications*, Math. Z. 72
  (1959), 192–204, doi:10.1007/BF01162949, Lemmas 1 and 2 (the statement).
* A. Fiori, *A Note on the Phragmen-Lindelof Theorem*, 2025, arXiv:2502.13282, Theorem 1 (the
  interpolation principle used in the proof).
-/

public section

open Complex Filter Set
open scoped Real ComplexConjugate

namespace TauCeti

/-- Reflecting `s` to `1 - s` conjugates `(s + a)/2` up to the real shift `1/2 - Re s`. -/
private theorem one_sub_add_div_two_eq (s : ℂ) (a : ℝ) :
    (1 - s + a) / 2 = conj ((s + a) / 2) + ((1 / 2 - s.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [add_re, conj_re, div_ofNat_re, sub_re, one_re, ofReal_re]
    ring
  · simp [map_div₀, map_ofNat]

/-- On the line `Re s = 1/2` the gamma quotient of the functional equation has modulus `1`:
there `(1 - s + a)/2` is the complex conjugate of `(s + a)/2`. -/
theorem norm_Gamma_one_sub_add_div_two_div_Gamma_add_div_two_of_re_eq_one_half {s : ℂ} {a : ℝ}
    (hs : s.re = 1 / 2) (ha : -1 / 2 < a) :
    ‖Gamma ((1 - s + a) / 2) / Gamma ((s + a) / 2)‖ = 1 := by
  have hne : Gamma ((s + a) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [one_sub_add_div_two_eq, hs, sub_self, ofReal_zero, add_zero, Gamma_conj, norm_div,
    RCLike.norm_conj, div_self (norm_ne_zero_iff.2 hne)]

/-- On the line `Re s = -1/2` the gamma quotient of the functional equation has modulus
`|(s + a)/2|`: there `(1 - s + a)/2 = conj ((s + a)/2) + 1`. -/
theorem norm_Gamma_one_sub_add_div_two_div_Gamma_add_div_two_of_re_eq_neg_one_half {s : ℂ}
    {a : ℝ} (hs : s.re = -1 / 2) (ha : -3 / 2 < a) :
    ‖Gamma ((1 - s + a) / 2) / Gamma ((s + a) / 2)‖ = ‖(s + a) / 2‖ := by
  set w := (s + a) / 2 with hw
  have hconj : (1 - s + a) / 2 = conj w + 1 := by
    rw [one_sub_add_div_two_eq, hs, show (1 / 2 - -1 / 2 : ℝ) = 1 by norm_num, ofReal_one]
  rcases eq_or_ne w 0 with h0 | h0
  · simp [h0]
  have hne : Gamma w ≠ 0 := by
    refine Gamma_ne_zero fun m hm ↦ ?_
    rcases m with _ | m
    · exact h0 (by simpa using hm)
    · have hre := congrArg re hm
      simp only [hw, div_ofNat_re, add_re, ofReal_re, hs, neg_re, natCast_re] at hre
      push_cast at hre
      linarith
  rw [hconj, Gamma_add_one _ ((map_ne_zero _).2 h0), Gamma_conj, norm_div, norm_mul,
    RCLike.norm_conj, RCLike.norm_conj, mul_div_assoc, div_self (norm_ne_zero_iff.2 hne), mul_one]

/-- Polynomial growth of the gamma quotient on the strip `-1/2 ≤ Re s ≤ 1/2`, for `0 ≤ a ≤ 1`:
the exponential factors of Stirling's formula for the numerator and the denominator cancel. -/
private theorem exists_norm_Gamma_one_sub_div_Gamma_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    ∃ C, ∀ s : ℂ, s.re ∈ Icc (-1 / 2) (1 / 2) →
      ‖Gamma ((1 - s + a) / 2) / Gamma ((s + a) / 2)‖ ≤ C * (1 + |s.im|) := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    TauCeti.exists_norm_Gamma_le_of_pos (u := 1 / 4) (v := 5 / 4) (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := TauCeti.exists_norm_inv_Gamma_vertical_strip_le (-1 / 4) (3 / 4)
  refine ⟨C₁ * C₂, fun s ⟨hσ₁, hσ₂⟩ ↦ ?_⟩
  set σ := s.re
  set t := s.im
  have hnum : (1 - s + a) / 2 = (((1 - σ + a) / 2 : ℝ) : ℂ) + ((-t / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [σ, t]
  have hden_re : ((s + a) / 2).re = (σ + a) / 2 := by simp [σ]
  have hden_im : |((s + a) / 2).im| = |t| / 2 := by simp [t, abs_div]
  have hA := h₁ ((1 - σ + a) / 2) (-t / 2) (by linarith) (by linarith)
  rw [← hnum] at hA
  have hB := h₂ ((s + a) / 2) (by rw [hden_re]; constructor <;> linarith)
  rw [hden_re, hden_im] at hB
  have habs : |(-t / 2)| = |t| / 2 := by rw [neg_div, abs_neg, abs_div, abs_two]
  rw [habs] at hA
  have hbase : 1 ≤ 1 + |t| / 2 := by have := abs_nonneg t; linarith
  -- The powers of `1 + |t|/2` combine to `(1 + |t|/2) ^ (1/2 - σ) ≤ 1 + |t|/2`, and the
  -- exponentials cancel.
  have hpow : (1 + |t| / 2) ^ ((1 - σ + a) / 2 - 1 / 2) * (1 + |t| / 2) ^ (1 / 2 - (σ + a) / 2) ≤
      1 + |t| := by
    rw [← Real.rpow_add (by linarith)]
    calc (1 + |t| / 2) ^ ((1 - σ + a) / 2 - 1 / 2 + (1 / 2 - (σ + a) / 2))
        ≤ (1 + |t| / 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
      _ ≤ 1 + |t| := by rw [Real.rpow_one]; linarith [abs_nonneg t]
  have hexp : Real.exp (-(π / 2) * (|t| / 2)) * Real.exp ((π / 2) * (|t| / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [div_eq_mul_inv, norm_mul]
  calc ‖Gamma ((1 - s + a) / 2)‖ * ‖(Gamma ((s + a) / 2))⁻¹‖
      ≤ (C₁ * (1 + |t| / 2) ^ ((1 - σ + a) / 2 - 1 / 2) * Real.exp (-(π / 2) * (|t| / 2))) *
          (C₂ * (1 + |t| / 2) ^ (1 / 2 - (σ + a) / 2) * Real.exp ((π / 2) * (|t| / 2))) :=
        mul_le_mul hA hB (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((1 + |t| / 2) ^ ((1 - σ + a) / 2 - 1 / 2) *
          (1 + |t| / 2) ^ (1 / 2 - (σ + a) / 2)) *
          (Real.exp (-(π / 2) * (|t| / 2)) * Real.exp ((π / 2) * (|t| / 2))) := by ring
    _ ≤ C₁ * C₂ * (1 + |t|) := by
        rw [hexp, mul_one]; exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The gamma quotient is holomorphic on a neighbourhood of the closed strip
`-1/2 ≤ Re s ≤ 1/2` for `a ≥ 0`, since there `Re ((1 - s + a)/2) > 0`. -/
private theorem diffContOnCl_Gamma_one_sub_div_Gamma {a : ℝ} (ha₀ : 0 ≤ a) :
    DiffContOnCl ℂ (fun z ↦ Gamma ((1 - z + a) / 2) / Gamma ((z + a) / 2))
      (re ⁻¹' Ioo (-1 / 2) (1 / 2)) := by
  refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
  rw [closure_preimage_re, closure_Ioo (by norm_num)] at hz
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ Gamma ((1 - z + a) / 2)) z := by
    refine (differentiableAt_Gamma _ fun m hm ↦ ?_).comp z (by fun_prop)
    have hre := congrArg re hm
    simp only [div_ofNat_re, add_re, sub_re, one_re, ofReal_re, neg_re, natCast_re] at hre
    linarith [hz.2, m.cast_nonneg (α := ℝ)]
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ (Gamma ((z + a) / 2))⁻¹) z :=
    (differentiable_one_div_Gamma _).comp z (by fun_prop)
  simp only [div_eq_mul_inv]
  exact (hnum.mul hden).differentiableWithinAt

/-- The growth hypothesis of the Phragmén–Lindelöf principle for the gamma quotient, from its
polynomial growth `exists_norm_Gamma_one_sub_div_Gamma_le`. -/
private theorem isBigO_Gamma_one_sub_div_Gamma {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (fun z ↦ Gamma ((1 - z + a) / 2) / Gamma ((z + a) / 2)) =O[comap (_root_.abs ∘ im) atTop ⊓
      𝓟 (re ⁻¹' Ioo (-1 / 2) (1 / 2))] fun z ↦ Real.exp (1 * Real.exp (1 * |z.im|)) := by
  obtain ⟨C, hC⟩ := exists_norm_Gamma_one_sub_div_Gamma_le ha₀ ha₁
  refine Asymptotics.IsBigO.of_bound |C| (eventually_inf_principal.2
    (Eventually.of_forall fun z hz ↦ ?_))
  have h1 : 1 + |z.im| ≤ Real.exp |z.im| := by linarith [Real.add_one_le_exp |z.im|]
  have h2 : |z.im| ≤ Real.exp |z.im| := by linarith
  calc ‖Gamma ((1 - z + a) / 2) / Gamma ((z + a) / 2)‖ ≤ C * (1 + |z.im|) :=
        hC z (Ioo_subset_Icc_self hz)
    _ ≤ |C| * ‖Real.exp (1 * Real.exp (1 * |z.im|))‖ := by
      rw [Real.norm_eq_abs, Real.abs_exp, one_mul, one_mul]
      exact mul_le_mul (le_abs_self C) (h1.trans (Real.exp_le_exp.2 h2)) (by positivity)
        (abs_nonneg C)

/-- On the half-plane `-1/2 ≤ Re z` the factor `(1 + z)/2` has real part at least `1/4`. -/
private theorem one_fourth_le_re_one_add_div_two {z : ℂ} (hz : -1 / 2 ≤ z.re) :
    1 / 4 ≤ ((1 + z) / 2).re := by
  simp only [div_ofNat_re, add_re, one_re]
  linarith

/-- The factor `(1 + z)/2` does not vanish on the half-plane `-1/2 ≤ Re z`. -/
private theorem one_add_div_two_ne_zero {z : ℂ} (hz : -1 / 2 ≤ z.re) : (1 + z) / 2 ≠ 0 :=
  fun h ↦ by
    have := one_fourth_le_re_one_add_div_two hz
    rw [h, zero_re] at this
    norm_num at this

/-- A complex number has norm at most that of one with the same imaginary part and a real part
of at least the same absolute value. -/
private theorem norm_le_norm_of_im_eq {z w : ℂ} (him : z.im = w.im) (hre : |z.re| ≤ |w.re|) :
    ‖z‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
    normSq_apply, him]
  nlinarith [sq_le_sq.2 hre]

/-- The factor `(1 + s)/2` has modulus at least `1/4` on the strip `-1/2 < Re s < 1/2`, so its
reciprocal is bounded there. -/
private theorem isBigO_inv_one_add_div_two :
    (fun z : ℂ ↦ ((1 + z) / 2)⁻¹) =O[comap (_root_.abs ∘ im) atTop ⊓
      𝓟 (re ⁻¹' Ioo (-1 / 2) (1 / 2))] fun z ↦ Real.exp (0 * Real.exp (0 * |z.im|)) := by
  refine Asymptotics.IsBigO.of_bound 4 (eventually_inf_principal.2
    (Eventually.of_forall fun z hz ↦ ?_))
  have hre : 1 / 4 ≤ ‖(1 + z) / 2‖ :=
    (one_fourth_le_re_one_add_div_two hz.1.le).trans (re_le_norm _)
  simp only [zero_mul, Real.exp_zero, norm_one, mul_one, norm_inv]
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- The norm `‖(1 + s)/2‖` increases with `Re s` for `-1/2 ≤ Re s ≤ 1/2`. -/
private theorem monotoneOn_norm_one_add_div_two (t : ℝ) :
    MonotoneOn (fun σ : ℝ ↦ ‖(1 + (σ + t * I)) / 2‖) (Icc (-1 / 2) (1 / 2)) := by
  intro σ₁ hσ₁ σ₂ _ h
  refine norm_le_norm_of_im_eq (by simp) ?_
  simp only [div_ofNat_re, add_re, one_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
  exact abs_le_abs (by linarith) (by linarith [hσ₁.1])

/-- **Rademacher's gamma quotient bound.** For real `0 ≤ a ≤ 1` and `-1/2 ≤ Re s ≤ 1/2`,
`|Γ((1 - s + a)/2) / Γ((s + a)/2)| ≤ |(1 + s)/2| ^ (1/2 - Re s)`. -/
theorem norm_Gamma_one_sub_add_div_two_div_Gamma_add_div_two_le {s : ℂ} {a : ℝ} (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1) (hσ₁ : -1 / 2 ≤ s.re) (hσ₂ : s.re ≤ 1 / 2) :
    ‖Gamma ((1 - s + a) / 2) / Gamma ((s + a) / 2)‖ ≤ ‖(1 + s) / 2‖ ^ (1 / 2 - s.re) := by
  -- The Phragmén–Lindelöf principle with the single factor `(1 + z)/2`, exponent `1` on the
  -- left edge and `0` on the right edge.
  have key := TauCeti.PhragmenLindelof.norm_le_prod_rpow_interp (s := ({()} : Finset Unit))
    (G := fun _ z ↦ (1 + z) / 2) (α := fun _ ↦ 1) (β := fun _ ↦ 0) (by norm_num)
    (diffContOnCl_Gamma_one_sub_div_Gamma ha₀)
    ⟨1, by norm_num; linarith [Real.two_le_pi], 1, isBigO_Gamma_one_sub_div_Gamma ha₀ ha₁⟩
    (fun _ _ ↦ (by fun_prop : Differentiable ℂ fun z : ℂ ↦ (1 + z) / 2).diffContOnCl)
    (fun _ _ z hz ↦ one_add_div_two_ne_zero hz.1)
    (fun _ _ _ ↦ ⟨0, by positivity, 0, isBigO_inv_one_add_div_two⟩)
    (fun _ _ h ↦ by norm_num at h) (fun _ _ _ t ↦ monotoneOn_norm_one_add_div_two t)
    (fun _ _ h ↦ by norm_num at h) (fun t ↦ ?_) (fun t ↦ ?_) (z := s) hσ₁ hσ₂
  · -- The interpolated exponent is `1/2 - Re s`.
    rw [Finset.prod_singleton] at key
    convert key using 2
    ring
  · -- The left edge: the quotient has modulus `|(s + a)/2| ≤ |(1 + s)/2|`.
    have hre : (((-1 / 2 : ℝ) : ℂ) + t * I).re = -1 / 2 := by simp
    simp only [Finset.prod_singleton, Real.rpow_one]
    rw [norm_Gamma_one_sub_add_div_two_div_Gamma_add_div_two_of_re_eq_neg_one_half hre
      (by linarith)]
    refine norm_le_norm_of_im_eq (by simp) ?_
    simp only [div_ofNat_re, add_re, one_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
    exact abs_le_abs (by linarith) (by linarith)
  · -- The right edge: the quotient has modulus `1`.
    have hre : (((1 / 2 : ℝ) : ℂ) + t * I).re = 1 / 2 := by simp
    simp only [Finset.prod_singleton, Real.rpow_zero]
    rw [norm_Gamma_one_sub_add_div_two_div_Gamma_add_div_two_of_re_eq_one_half hre (by linarith)]

/-- Rademacher's gamma quotient bound for Deligne's real archimedean factor: for real
`0 ≤ a ≤ 1` and `-1/2 ≤ Re s ≤ 1/2`,
`|Γℝ(1 - s + a) / Γℝ(s + a)| ≤ (|1 + s| / (2π)) ^ (1/2 - Re s)`. -/
theorem norm_Gammaℝ_one_sub_add_div_Gammaℝ_add_le {s : ℂ} {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hσ₁ : -1 / 2 ≤ s.re) (hσ₂ : s.re ≤ 1 / 2) :
    ‖Gammaℝ (1 - s + a) / Gammaℝ (s + a)‖ ≤ (‖1 + s‖ / (2 * π)) ^ (1 / 2 - s.re) := by
  -- The powers of `π` contribute `π ^ (Re s - 1/2)`.
  have hpi : ‖(π : ℂ) ^ (-(1 - s + a) / 2)‖ / ‖(π : ℂ) ^ (-(s + a) / 2)‖ =
      π⁻¹ ^ (1 / 2 - s.re) := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      ← Real.rpow_sub Real.pi_pos, Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le]
    congr 1
    simp only [div_ofNat_re, neg_re, add_re, sub_re, one_re, ofReal_re]
    ring
  have hrhs : (‖1 + s‖ / (2 * π)) ^ (1 / 2 - s.re) =
      π⁻¹ ^ (1 / 2 - s.re) * ‖(1 + s) / 2‖ ^ (1 / 2 - s.re) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), norm_div, RCLike.norm_ofNat]
    congr 1
    field_simp
  rw [Gammaℝ_def, Gammaℝ_def, norm_div, norm_mul, norm_mul, mul_div_mul_comm, hpi, ← norm_div,
    hrhs]
  exact mul_le_mul_of_nonneg_left
    (norm_Gamma_one_sub_add_div_two_div_Gamma_add_div_two_le ha₀ ha₁ hσ₁ hσ₂) (by positivity)

/-- Rademacher's gamma quotient bound for Deligne's complex archimedean factor: for
`-1/2 ≤ Re s ≤ 1/2`, `|Γℂ(1 - s) / Γℂ(s)| ≤ (|1 + s| / (2π)) ^ (1 - 2 Re s)`. -/
theorem norm_Gammaℂ_one_sub_div_Gammaℂ_le {s : ℂ} (hσ₁ : -1 / 2 ≤ s.re) (hσ₂ : s.re ≤ 1 / 2) :
    ‖Gammaℂ (1 - s) / Gammaℂ s‖ ≤ (‖1 + s‖ / (2 * π)) ^ (1 - 2 * s.re) := by
  have h₀ := norm_Gammaℝ_one_sub_add_div_Gammaℝ_add_le le_rfl zero_le_one hσ₁ hσ₂
  have h₁ := norm_Gammaℝ_one_sub_add_div_Gammaℝ_add_le zero_le_one le_rfl hσ₁ hσ₂
  push_cast at h₀ h₁
  simp only [add_zero] at h₀
  have hpos : 0 < ‖1 + s‖ / (2 * π) :=
    div_pos (norm_pos_iff.2 (div_ne_zero_iff.1 (one_add_div_two_ne_zero hσ₁)).1) (by positivity)
  rw [← Gammaℝ_mul_Gammaℝ_add_one, ← Gammaℝ_mul_Gammaℝ_add_one, mul_div_mul_comm, norm_mul,
    show 1 - 2 * s.re = (1 / 2 - s.re) + (1 / 2 - s.re) by ring, Real.rpow_add hpos]
  exact mul_le_mul h₀ h₁ (norm_nonneg _) (by positivity)

end TauCeti
