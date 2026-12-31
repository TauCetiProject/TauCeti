/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.AddCircle

/-!
# Normalising a real angle into `[0, 2π)`

`Real.Angle` is `ℝ` modulo `2π`, and `toIcoMod Real.two_pi_pos 0` is the section of the quotient
map picking the representative in `[0, 2π)`. Mathlib records one direction of the relationship
between the two, as `Real.Angle.coe_toIcoMod`: normalising and then projecting to `Real.Angle`
changes nothing.

This file records that the section is *injective on angles* — the normalisations of two reals
agree exactly when the reals agree in `Real.Angle`. That is the transport step behind any
computation of a normalised angle: the identity is proved in `Real.Angle`, where `2π` is
invisible, and then read back as an equality of representatives.

It also records how the representative `Real.Angle.toReal ∈ (-π, π]` behaves on differences of
angles of the same sign, the difference counterpart of Mathlib's `toReal_add_of_sign_eq_neg_sign`,
and on sums of two angles that add up to a third angle plus `π`.

For integers `m ≠ 0` and `n`, the cosine of `2 n π / m` is one exactly when `m ∣ n`; this bounds
the order of the rank-two rotations in the geometric representation of a Coxeter group.

Finally, it records polar coordinates with the angle in an interval of length `2π`: they are
injective on `(0, ∞) × [a, a + 2π)`, and each point of the plane has such a representation. The
complex polar form `z = ‖z‖ e^{iθ}` is the same as the pair of real equations for the coordinates
of `z`.

The circle of angles is compact and has more than one point, as `AddCircle (2π)` does; recorded
as instances, these make `C(Real.Angle, ℝ)` a space of continuous functions on a compact space,
with the supremum norm.

## Main results

* `Real.injOn_cos_sin_Ico`, `Real.injOn_mul_cos_mul_sin`: `φ ↦ (cos φ, sin φ)` is injective on
  an interval `[a, b)` with `b - a ≤ 2π`, and polar coordinates `(r, φ) ↦ (r cos φ, r sin φ)` are
  injective on `(0, ∞) × [a, b)`.
* `Real.exists_mem_Ico_sqrt_mul_cos_eq_and_sqrt_mul_sin_eq`: each point `(u, v)` of the plane is
  `√(u² + v²) (cos φ, sin φ)` for some `φ ∈ [a, a + 2π)`.
* `Complex.ofReal_add_ofReal_mul_I_eq_norm_mul_exp_iff`: `z = x + y i` satisfies
  `z = ‖z‖ e^{iθ}` exactly when `(x, y) = √(x² + y²) (cos θ, sin θ)`.
* `Real.exists_mem_Ico_mul_sqrt_mul_cos_eq_and_mul_sqrt_mul_sin_eq`: a point `(u, v)` of the
  plane with `u² + v² = c² q` is `c √q (cos φ, sin φ)` for some `φ ∈ [a, a + 2π)`.
* `Real.mul_cos_ne_zero_or_mul_sin_ne_zero`: for `r ≠ 0`, `r cos φ` and `r sin φ` are not both
  zero.
* `Real.exists_int_eq_add_of_cos_sin_eq`: reals whose `cos` and `sin` at `2π` times them agree
  differ by an integer.
* `Real.cos_two_mul_pi_div_eq_one_iff_dvd`: for integers `m ≠ 0` and `n`,
  `cos (2 n (π / m)) = 1` exactly when `m ∣ n`.
* `Real.Angle.toIcoMod_eq_toIcoMod_iff_coe_eq`: two reals have the same `[0, 2π)` representative
  exactly when they are equal in `Real.Angle`.
* `AddCircle.coe_neg_pi`: the points `-π` and `π` of `AddCircle (2π)` agree.
* `Real.Angle.toReal_sub_of_sign_eq`: for angles of the same sign, the subtracted one not `π`,
  `toReal` of the difference is the difference of the `toReal`s.
* `Real.Angle.sign_sub_pos_iff_toReal_lt_of_sign_eq`: for angles of the same nonzero sign, the
  difference has positive sign exactly when the representatives increase.
* `Real.Angle.toReal_add_toReal_eq_add_pi_or_eq_sub_pi`: if `θ₁ + θ₂ = θ + π`, then the sum of the
  representatives of `θ₁` and `θ₂` is that of `θ` plus or minus `π`; the sign is `+` exactly when
  this sum is positive (`Real.Angle.toReal_add_toReal_eq_add_pi_iff`) and `-` exactly when it is
  nonpositive (`Real.Angle.toReal_add_toReal_eq_sub_pi_iff`).
* `Real.Angle.eq_two_mul_of_abs_toReal_eq`: if `θ + α = β ∈ (0, 2π)` with `|θ| = α`, then
  `β = 2α`.
* `Real.Angle.instCompactSpace`, `Real.Angle.instNontrivial`: the circle of angles is compact
  and has more than one point, as `AddCircle (2π)` does.
-/

public section

/-- The circle of angles is compact, as `AddCircle (2π)` is. -/
instance Real.Angle.instCompactSpace : CompactSpace Real.Angle :=
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))

/-- The circle of angles has more than one point, as `AddCircle (2π)` does. -/
instance Real.Angle.instNontrivial : Nontrivial Real.Angle :=
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  inferInstanceAs (Nontrivial (AddCircle (2 * Real.pi)))

/-- **Equal angles are exactly equal normalisations.** Two reals agree in `Real.Angle` — that is,
differ by an integer multiple of `2π` — exactly when their representatives in `[0, 2π)` agree,
since the normalisation discards precisely such a multiple.

The forward direction is Mathlib's `Real.Angle.coe_toIcoMod` applied on both sides; the reverse
shifts one argument by the multiple and uses `toIcoMod_add_zsmul`. -/
theorem Real.Angle.toIcoMod_eq_toIcoMod_iff_coe_eq {x y : ℝ} :
    toIcoMod Real.two_pi_pos 0 x = toIcoMod Real.two_pi_pos 0 y ↔
      (x : Real.Angle) = (y : Real.Angle) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← Real.Angle.coe_toIcoMod x 0, ← Real.Angle.coe_toIcoMod y 0, h]
  · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
    have hshift : x = y + k • (2 * Real.pi) := by rw [zsmul_eq_mul]; linarith
    rw [hshift, toIcoMod_add_zsmul]

/-- The points `-π` and `π` of the circle `AddCircle (2π)` agree: this is
`AddCircle.coe_neg_period_div_two` for the period `2π`. -/
theorem AddCircle.coe_neg_pi : ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (Real.pi : ℝ) := by
  simpa using AddCircle.coe_neg_period_div_two (2 * Real.pi)

/-- The representative of a difference of two angles of the same sign is the difference of the
representatives, provided the subtracted angle is not `π`. -/
theorem Real.Angle.toReal_sub_of_sign_eq {θ ψ : Real.Angle} (hψ : ψ ≠ ↑Real.pi)
    (hs : θ.sign = ψ.sign) : (θ - ψ).toReal = θ.toReal - ψ.toReal := by
  have hψ' : -ψ ≠ ↑Real.pi := fun h ↦ hψ (by rw [← neg_neg ψ, h, Real.Angle.neg_coe_pi])
  rw [sub_eq_add_neg, Real.Angle.toReal_add_of_sign_eq_neg_sign (.inr hψ')
    (by rw [Real.Angle.sign_neg, neg_neg, hs]), Real.Angle.toReal_neg_eq_neg_toReal_iff.2 hψ,
    ← sub_eq_add_neg]

/-- For two angles of the same nonzero sign, their difference has positive sign exactly when their
representatives are in increasing order. -/
theorem Real.Angle.sign_sub_pos_iff_toReal_lt_of_sign_eq {θ ψ : Real.Angle}
    (hs : θ.sign = ψ.sign) (h0 : θ.sign ≠ 0) : (ψ - θ).sign = 1 ↔ θ.toReal < ψ.toReal := by
  rw [← Real.Angle.sign_toReal (Real.Angle.sub_ne_pi_of_sign_eq_of_sign_ne_zero ψ θ hs.symm h0),
    Real.Angle.toReal_sub_of_sign_eq (Real.Angle.sign_ne_zero_iff.1 h0).2 hs.symm, sign_eq_one_iff,
    sub_pos]

/-- If two angles add up to a third one plus `π`, the sum of their representatives is the
representative of the third angle plus `π` exactly when this sum is positive. -/
theorem Real.Angle.toReal_add_toReal_eq_add_pi_iff {θ₁ θ₂ θ : Real.Angle}
    (h : θ₁ + θ₂ = θ + Real.pi) :
    θ₁.toReal + θ₂.toReal = θ.toReal + Real.pi ↔ 0 < θ₁.toReal + θ₂.toReal := by
  refine ⟨fun he ↦ by linarith [θ.neg_pi_lt_toReal], fun hpos ↦ ?_⟩
  have hθ : θ = ((θ₁.toReal + θ₂.toReal - Real.pi : ℝ) : Real.Angle) := by simp [h]
  rw [hθ, Real.Angle.toReal_coe_eq_self_iff.2
    ⟨by linarith, by linarith [θ₁.toReal_le_pi, θ₂.toReal_le_pi]⟩]
  ring

/-- If two angles add up to a third one plus `π`, the sum of their representatives is the
representative of the third angle minus `π` exactly when this sum is nonpositive. -/
theorem Real.Angle.toReal_add_toReal_eq_sub_pi_iff {θ₁ θ₂ θ : Real.Angle}
    (h : θ₁ + θ₂ = θ + Real.pi) :
    θ₁.toReal + θ₂.toReal = θ.toReal - Real.pi ↔ θ₁.toReal + θ₂.toReal ≤ 0 := by
  refine ⟨fun he ↦ by linarith [θ.toReal_le_pi], fun hnonpos ↦ ?_⟩
  have hθ : θ = ((θ₁.toReal + θ₂.toReal + Real.pi : ℝ) : Real.Angle) := by
    rw [← add_zero θ, ← Real.Angle.coe_pi_add_coe_pi, ← add_assoc, ← h]
    simp
  rw [hθ, Real.Angle.toReal_coe_eq_self_iff.2
    ⟨by linarith [θ₁.neg_pi_lt_toReal, θ₂.neg_pi_lt_toReal], by linarith⟩]
  ring

/-- If two angles add up to a third one plus `π`, the sum of their representatives is the
representative of the third angle plus `π` or minus `π`. -/
theorem Real.Angle.toReal_add_toReal_eq_add_pi_or_eq_sub_pi {θ₁ θ₂ θ : Real.Angle}
    (h : θ₁ + θ₂ = θ + Real.pi) :
    θ₁.toReal + θ₂.toReal = θ.toReal + Real.pi ∨ θ₁.toReal + θ₂.toReal = θ.toReal - Real.pi :=
  (lt_or_ge 0 (θ₁.toReal + θ₂.toReal)).imp (Real.Angle.toReal_add_toReal_eq_add_pi_iff h).2
    (Real.Angle.toReal_add_toReal_eq_sub_pi_iff h).2

/-- If `cos` and `sin` agree at `2πa` and `2πb`, then `a` and `b` differ by an integer: this is
Mathlib's `Real.Angle.cos_sin_inj` read through `Real.Angle.angle_eq_iff_two_pi_dvd_sub`. -/
theorem Real.exists_int_eq_add_of_cos_sin_eq {a b : ℝ}
    (hc : Real.cos (2 * Real.pi * a) = Real.cos (2 * Real.pi * b))
    (hs : Real.sin (2 * Real.pi * a) = Real.sin (2 * Real.pi * b)) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨n, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩

/-- The cosine of `2 * n * (π / m)` is one, for an integer `m ≠ 0`, exactly when `m` divides `n`.
So a rotation through the angle `2 π / m` has `n`-th power the identity exactly when `m ∣ n`. -/
theorem Real.cos_two_mul_pi_div_eq_one_iff_dvd {m n : ℤ} (hm : m ≠ 0) :
    Real.cos (2 * (n : ℝ) * (Real.pi / m)) = 1 ↔ m ∣ n := by
  have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  -- `2 * n * (π / m)` is `n / m` turns of `2π`
  have hturn : 2 * (n : ℝ) * (Real.pi / m) = n / m * (2 * Real.pi) := by field_simp
  rw [hturn, Real.cos_eq_one_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, by subst hj; push_cast; field_simp⟩⟩
  have hjn : (j : ℝ) = n / m := mul_right_cancel₀ Real.two_pi_pos.ne' hj
  have hnj : (n : ℝ) = m * j := by rw [hjn]; field_simp
  exact_mod_cast hnj

/-- If the oriented angles `θ` and `α` add up to `β ∈ (0, 2π)`, where `|θ| = α`,
then `β = 2α`: the other possibility `θ = -α` would force `β` to be a multiple of `2π`. -/
theorem Real.Angle.eq_two_mul_of_abs_toReal_eq {θ : Real.Angle} {α β : ℝ}
    (hθ : |θ.toReal| = α) (hβ : θ + α = β) (hβ₀ : 0 < β) (hβ2π : β < 2 * Real.pi) :
    β = 2 * α := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hα₀ : 0 ≤ α := hθ ▸ abs_nonneg _
  have hαπ : α ≤ Real.pi := hθ ▸ θ.abs_toReal_le_pi
  have hsum : ((θ.toReal + α : ℝ) : Real.Angle) = β := by
    rw [Real.Angle.coe_add, θ.coe_toReal, hβ]
  -- `β ∈ (0, 2π)` is not a multiple of `2π`, so `θ.toReal + α` is not zero
  have h0 : θ.toReal + α ≠ 0 := fun h ↦ hβ₀.ne <|
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2 * Real.pi) (a := 0) (x := 0) (y := β)
      ⟨le_rfl, by linarith⟩ ⟨hβ₀.le, by linarith⟩).1 (by rwa [h] at hsum)
  -- hence `θ.toReal = α`, and `2α ∈ (0, 2π]` and `β ∈ (0, 2π)` represent the same angle
  have hθα : θ.toReal = α := ((abs_eq hα₀).1 hθ).resolve_right fun h ↦ h0 (by linarith)
  rw [hθα] at hsum h0
  linarith [(AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2 * Real.pi) (a := 0) (x := α + α)
    (y := β) ⟨lt_of_le_of_ne (by linarith) h0.symm, by linarith⟩ ⟨hβ₀, by linarith⟩).1 hsum]

/-- The map `φ ↦ (cos φ, sin φ)` is injective on each interval `[a, b)` of length at most
`2π`. -/
theorem Real.injOn_cos_sin_Ico {a b : ℝ} (hab : b - a ≤ 2 * Real.pi) :
    Set.InjOn (fun φ ↦ (Real.cos φ, Real.sin φ)) (Set.Ico a b) := by
  intro φ hφ ψ hψ h
  simp only [Prod.mk.injEq] at h
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2 * Real.pi) (a := a)
    ⟨hφ.1, by linarith [hφ.2]⟩ ⟨hψ.1, by linarith [hψ.2]⟩).1 (Real.Angle.cos_sin_inj h.1 h.2)

/-- Polar coordinates `(r, φ) ↦ (r cos φ, r sin φ)` are injective on `(0, ∞) × [a, b)` for each
interval `[a, b)` of length at most `2π`. -/
theorem Real.injOn_mul_cos_mul_sin {a b : ℝ} (hab : b - a ≤ 2 * Real.pi) :
    Set.InjOn (fun p : ℝ × ℝ ↦ (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      (Set.Ioi 0 ×ˢ Set.Ico a b) := by
  rintro ⟨r, φ⟩ ⟨hr, hφ⟩ ⟨r', φ'⟩ ⟨hr', hφ'⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨h0, h1⟩ := h
  have hsq : r ^ 2 = r' ^ 2 := by
    linear_combination (r * cos φ + r' * cos φ') * h0 + (r * sin φ + r' * sin φ') * h1 -
      r ^ 2 * sin_sq_add_cos_sq φ + r' ^ 2 * sin_sq_add_cos_sq φ'
  obtain rfl : r = r' := (pow_left_inj₀ (le_of_lt hr) (le_of_lt hr') two_ne_zero).1 hsq
  have hr0 : r ≠ 0 := ne_of_gt hr
  exact ⟨rfl, injOn_cos_sin_Ico hab hφ hφ'
    (Prod.ext (mul_left_cancel₀ hr0 h0) (mul_left_cancel₀ hr0 h1))⟩

/-- Polar form with the angle in `[a, a + 2π)`: for all reals `a`, `u` and `v` there is
`φ ∈ [a, a + 2π)` with `√(u ^ 2 + v ^ 2) * cos φ = u` and `√(u ^ 2 + v ^ 2) * sin φ = v`. -/
theorem Real.exists_mem_Ico_sqrt_mul_cos_eq_and_sqrt_mul_sin_eq (a u v : ℝ) :
    ∃ φ ∈ Set.Ico a (a + 2 * Real.pi),
      √(u ^ 2 + v ^ 2) * Real.cos φ = u ∧ √(u ^ 2 + v ^ 2) * Real.sin φ = v := by
  have hper : Function.Periodic (fun t ↦ (cos t, sin t)) (2 * Real.pi) := fun t ↦ by
    simp only [cos_add_two_pi, sin_add_two_pi]
  obtain ⟨φ, hφ, h⟩ := hper.exists_mem_Ico two_pi_pos (Complex.arg ⟨u, v⟩) a
  simp only [Prod.mk.injEq] at h
  have hnorm : ‖(⟨u, v⟩ : ℂ)‖ = √(u ^ 2 + v ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [← hnorm, ← h.1, Complex.norm_mul_cos_arg]
  · rw [← hnorm, ← h.2, Complex.norm_mul_sin_arg]

/-- `θ` is an argument of `x + y * I`, in the form `z = ‖z‖ * exp (I * θ)`, exactly when
`x = √(x ^ 2 + y ^ 2) * cos θ` and `y = √(x ^ 2 + y ^ 2) * sin θ`. -/
theorem Complex.ofReal_add_ofReal_mul_I_eq_norm_mul_exp_iff {x y θ : ℝ} :
    (x + y * Complex.I : ℂ) = ‖(x + y * Complex.I : ℂ)‖ * Complex.exp (Complex.I * θ) ↔
      x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧ y = √(x ^ 2 + y ^ 2) * Real.sin θ := by
  rw [Complex.norm_add_mul_I, mul_comm Complex.I, Complex.ext_iff]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Polar form with a scaled radius: a point `(u, v)` of the plane with `u ^ 2 + v ^ 2 = c ^ 2 * q`
is `c * √q * (cos φ, sin φ)` for some `φ ∈ [a, a + 2π)`. -/
theorem Real.exists_mem_Ico_mul_sqrt_mul_cos_eq_and_mul_sqrt_mul_sin_eq {c q u v : ℝ} (a : ℝ)
    (h : u ^ 2 + v ^ 2 = c ^ 2 * q) :
    ∃ φ ∈ Set.Ico a (a + 2 * Real.pi), c * √q * Real.cos φ = u ∧ c * √q * Real.sin φ = v := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_pow two_ne_zero, zero_mul] at h
    obtain ⟨hu, hv⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg u) (sq_nonneg v)).1 h
    exact ⟨a, Set.left_mem_Ico.2 (by linarith [Real.two_pi_pos]),
      by simp [pow_eq_zero_iff two_ne_zero |>.1 hu], by simp [pow_eq_zero_iff two_ne_zero |>.1 hv]⟩
  obtain ⟨φ, hφ, hu, hv⟩ := exists_mem_Ico_sqrt_mul_cos_eq_and_sqrt_mul_sin_eq a (u / c) (v / c)
  have hq : (u / c) ^ 2 + (v / c) ^ 2 = q := by
    rw [div_pow, div_pow, ← add_div, h, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
  rw [hq] at hu hv
  exact ⟨φ, hφ, by rw [mul_assoc, hu, mul_div_cancel₀ _ hc],
    by rw [mul_assoc, hv, mul_div_cancel₀ _ hc]⟩

/-- If `r ≠ 0`, then `r cos φ` and `r sin φ` are not both zero. -/
theorem Real.mul_cos_ne_zero_or_mul_sin_ne_zero {r : ℝ} (hr : r ≠ 0) (φ : ℝ) :
    r * Real.cos φ ≠ 0 ∨ r * Real.sin φ ≠ 0 := by
  by_contra! h
  have hc := (mul_eq_zero.1 h.1).resolve_left hr
  have hs := (mul_eq_zero.1 h.2).resolve_left hr
  simpa [hc, hs] using sin_sq_add_cos_sq φ
