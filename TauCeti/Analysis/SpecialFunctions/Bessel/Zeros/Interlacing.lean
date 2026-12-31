/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zeros.Basic
import TauCeti.Analysis.ODE.Sturm
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic

/-!
# The interlacing of the zeros of Bessel functions

For the positive zeros `j_{ν,m}` of `J_ν` this file proves

* `j_{ν,m} < j_{ν+1,m} < j_{ν,m+1}` for `ν > -1` and `m ≥ 1` (DLMF 10.21.2),
* `j_{ν,m} < j_{ν+2,m} < j_{ν,m+1}` for `ν > -1` and `m ≥ 1`.

The upper bounds hold for every real `ν`. For real cylinder functions `𝒞_ν = α J_ν + β Y_ν`, with
`α`, `β` real and independent of `ν`, it proves that, for every real `ν`, between consecutive
positive zeros of one of `𝒞_ν`, `𝒞_{ν+1}` lies exactly one zero of the other; that the same holds
for `𝒞_ν`, `𝒞_{ν+2}` if `ν ≠ -1`; and that it holds for two linearly independent real cylinder
functions of the same order, in particular for `J_ν` and `Y_ν`. On the positive axis `Y_ν` is
written as the real part of `Complex.besselY ν`.

If `y' = p y + s z`, then `(e^{-P} y)' = e^{-P} s z` for an antiderivative `P` of `p`. So Rolle's
theorem gives a zero of `z` between two zeros of `y`, if `s` has no zero. The recurrences for `𝒞_ν′`
have this form with `z = 𝒞_{ν±1}` and, after elimination of `𝒞_{ν+1}`, with `z = 𝒞_{ν±2}`. For the
first zero, Rolle's theorem is applied to `x^{ν+1} J_{ν+1}(x)`, which vanishes at `0` if `ν > -1`.
For two cylinder functions of the same order, the Wronskian has no zero.

## Main results

* `TauCeti.exists_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul`,
  `TauCeti.existsUnique_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul`: zeros of two functions linked
  by first-order equations.
* `Real.hasDerivAt_cylinder`, `Real.hasDerivAt_cylinder_add_one`,
  `Real.cylinder_sub_one_add_cylinder_add_one`, `Real.cylinder_mul_deriv_cylinder_sub`: the
  derivatives, the recurrence and the Wronskian of real cylinder functions.
* `Real.existsUnique_cylinder_add_one_eq_zero`, `Real.existsUnique_cylinder_eq_zero_of_add_one`:
  the zeros of `𝒞_ν` and `𝒞_{ν+1}`.
* `Real.existsUnique_cylinder_add_two_eq_zero`, `Real.existsUnique_cylinder_eq_zero_of_add_two`:
  the zeros of `𝒞_ν` and `𝒞_{ν+2}`, for `ν ≠ -1`.
* `Real.existsUnique_cylinder_eq_zero_of_det_ne_zero`: the zeros of two cylinder functions of the
  same order.
* `Real.exists_besselJ_add_one_eq_zero`, `Real.exists_besselJ_eq_zero_of_add_one`: a zero of
  `J_{ν+1}` between two positive zeros of `J_ν`, and a zero of `J_ν` between `0` and a positive zero
  of `J_{ν+1}`, for `ν > -1`.
* `Real.besselJZero_interlace`, with `Real.besselJZero_lt_besselJZero_add_one_left` and
  `Real.besselJZero_add_one_left_lt`: the interlacing of `j_{ν,m}` and `j_{ν+1,m}`.
* `Real.besselJZero_interlace_add_two`, with `Real.besselJZero_add_two_left_lt`: the interlacing of
  `j_{ν,m}` and `j_{ν+2,m}`.

## References

* NIST *Digital Library of Mathematical Functions*, §10.21(i), <https://dlmf.nist.gov/10.21>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 7, Theorem 7.1,
  p. 248, and Exercise 7.1, p. 249.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.14.1), p. 226.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>: `DLMF/Bessel/SturmZeros.lean`
  and `DLMF/Bessel/OrderAndZeroProperties.lean`; the proof for two cylinder functions of the same
  order follows the one there.
-/

public section

open Set

/-! ### Zeros of a pair of functions linked by first-order equations -/

namespace TauCeti

variable {a b : ℝ} {y z p q r s P Q : ℝ → ℝ}

/-- Let `y' = p y + s z` on `[a, b]`, where `p` has an antiderivative and `s` has no zero in
`(a, b)`. Then between two zeros of `y` lies a zero of `z`. -/
theorem exists_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul (hab : a < b)
    (hP : ∀ x ∈ Icc a b, HasDerivAt P (p x) x)
    (hy : ∀ x ∈ Icc a b, HasDerivAt y (p x * y x + s x * z x) x)
    (hs : ∀ x ∈ Ioo a b, s x ≠ 0) (hya : y a = 0) (hyb : y b = 0) :
    ∃ x ∈ Ioo a b, z x = 0 := by
  have h (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (fun t ↦ Real.exp (-P t) * y t)
      (Real.exp (-P x) * (s x * z x)) x :=
    ((hP x hx).neg.exp.mul (hy x hx)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  obtain ⟨x, hx, h₀⟩ := exists_hasDerivAt_eq_zero hab
    (fun x hx ↦ (h x hx).continuousAt.continuousWithinAt) (by simp [hya, hyb])
    fun x hx ↦ h x (Ioo_subset_Icc_self hx)
  exact ⟨x, hx, by simpa [Real.exp_ne_zero, hs x hx] using h₀⟩

/-- Let `y' = p y + s z` and `z' = q z + r y` on `[a, b]`, where `p` and `q` have antiderivatives
and `s` and `r` have no zero in `(a, b)`. If `a < b` are consecutive zeros of `y`, then `z` has
exactly one zero in `(a, b)`. -/
theorem existsUnique_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul (hab : a < b)
    (hP : ∀ x ∈ Icc a b, HasDerivAt P (p x) x) (hQ : ∀ x ∈ Ioo a b, HasDerivAt Q (q x) x)
    (hy : ∀ x ∈ Icc a b, HasDerivAt y (p x * y x + s x * z x) x)
    (hz : ∀ x ∈ Ioo a b, HasDerivAt z (q x * z x + r x * y x) x)
    (hs : ∀ x ∈ Ioo a b, s x ≠ 0) (hr : ∀ x ∈ Ioo a b, r x ≠ 0)
    (hya : y a = 0) (hyb : y b = 0) (hy₀ : ∀ x ∈ Ioo a b, y x ≠ 0) :
    ∃! x, x ∈ Ioo a b ∧ z x = 0 := by
  have key {c d : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b) (hzc : z c = 0) (hzd : z d = 0) :
      ¬c < d := fun hcd ↦ by
    have hsub : Icc c d ⊆ Ioo a b := Icc_subset_Ioo hc.1 hd.2
    obtain ⟨x, hx, h₀⟩ := exists_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul hcd
      (fun x hx ↦ hQ x (hsub hx)) (fun x hx ↦ hz x (hsub hx))
      (fun x hx ↦ hr x (hsub (Ioo_subset_Icc_self hx))) hzc hzd
    exact hy₀ x (hsub (Ioo_subset_Icc_self hx)) h₀
  obtain ⟨c, hc, hzc⟩ := exists_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul hab hP hy hs hya hyb
  exact ⟨c, ⟨hc, hzc⟩, fun d ⟨hd, hzd⟩ ↦
    le_antisymm (not_lt.1 (key hc hd hzc hzd)) (not_lt.1 (key hd hc hzd hzc))⟩

end TauCeti

namespace Real

variable {ν α β γ δ a b x : ℝ}

/-! ### Real cylinder functions -/

/-- The derivative `𝒞_ν′ = (ν / x) 𝒞_ν − 𝒞_{ν+1}` of the real cylinder function
`𝒞_ν = α J_ν + β Y_ν` (DLMF 10.6.2). -/
theorem hasDerivAt_cylinder (ν α β : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ α * besselJ ν t + β * (Complex.besselY ν t).re)
      (ν / x * (α * besselJ ν x + β * (Complex.besselY ν x).re) -
        (α * besselJ (ν + 1) x + β * (Complex.besselY (ν + 1 : ℝ) x).re)) x := by
  have hY := (Complex.hasDerivAt_besselY ν (Or.inl (by simpa using hx))).real_of_complex (z := x)
  refine (((hasDerivAt_besselJ ν hx.ne').const_mul α).add (hY.const_mul β)).congr_deriv ?_
  rw [Complex.sub_re, ← Complex.ofReal_div, Complex.re_ofReal_mul]
  push_cast
  ring

/-- The recurrence `𝒞_{ν−1} + 𝒞_{ν+1} = (2ν / x) 𝒞_ν` for the real cylinder function
`𝒞_ν = α J_ν + β Y_ν` (DLMF 10.6.1). -/
theorem cylinder_sub_one_add_cylinder_add_one (ν α β : ℝ) (hx : x ≠ 0) :
    (α * besselJ (ν - 1) x + β * (Complex.besselY (ν - 1 : ℝ) x).re) +
        (α * besselJ (ν + 1) x + β * (Complex.besselY (ν + 1 : ℝ) x).re) =
      2 * ν / x * (α * besselJ ν x + β * (Complex.besselY ν x).re) := by
  have hY := congrArg Complex.re (Complex.besselY_sub_one_add_besselY_add_one ν x)
  have hc : 2 * (ν : ℂ) / x = ((2 * ν / x : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, Complex.add_re] at hY
  push_cast
  linear_combination α * besselJ_sub_one_add_besselJ_add_one ν hx + β * hY

/-- The derivative `𝒞_{ν+1}′ = 𝒞_ν − ((ν + 1) / x) 𝒞_{ν+1}` of the real cylinder function
`𝒞_{ν+1} = α J_{ν+1} + β Y_{ν+1}` (DLMF 10.6.2). -/
theorem hasDerivAt_cylinder_add_one (ν α β : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ α * besselJ (ν + 1) t + β * (Complex.besselY (ν + 1 : ℝ) t).re)
      ((α * besselJ ν x + β * (Complex.besselY ν x).re) -
        (ν + 1) / x * (α * besselJ (ν + 1) x + β * (Complex.besselY (ν + 1 : ℝ) x).re)) x := by
  refine (hasDerivAt_cylinder (ν + 1) α β hx).congr_deriv ?_
  have h := cylinder_sub_one_add_cylinder_add_one (ν + 1) α β hx.ne'
  rw [add_sub_cancel_right] at h
  linear_combination -h

/-- The Wronskian of two real cylinder functions of the same order `ν`. -/
theorem cylinder_mul_deriv_cylinder_sub (ν α β γ δ : ℝ) (hx : 0 < x) :
    (α * besselJ ν x + β * (Complex.besselY ν x).re) *
          deriv (fun t : ℝ ↦ γ * besselJ ν t + δ * (Complex.besselY ν t).re) x -
        deriv (fun t : ℝ ↦ α * besselJ ν t + β * (Complex.besselY ν t).re) x *
          (γ * besselJ ν x + δ * (Complex.besselY ν x).re) =
      (α * δ - β * γ) * (2 / (π * x)) := by
  have h := congrArg Complex.re (Complex.besselJ_add_one_mul_besselY_sub ν x)
  have hc : 2 / ((π : ℂ) * x) = ((2 / (π * x) : ℝ) : ℂ) := by push_cast; rfl
  have h₁ : Complex.besselJ (ν + 1) x = (besselJ (ν + 1) x : ℂ) := by
    rw [ofReal_besselJ _ hx.le]; push_cast; rfl
  rw [hc, Complex.ofReal_re, h₁, ← ofReal_besselJ ν hx.le, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at h
  rw [(hasDerivAt_cylinder ν α β hx).deriv, (hasDerivAt_cylinder ν γ δ hx).deriv]
  push_cast
  linear_combination (α * δ - β * γ) * h

private theorem hasDerivAt_mul_log (ν : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ ν * log t) (ν / x) x :=
  ((hasDerivAt_log hx).const_mul ν).congr_deriv (div_eq_mul_inv ν x).symm

private theorem hasDerivAt_mul_log_add (ν μ : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ ν * log t + μ / 2 * t ^ 2) (ν / x + μ * x) x :=
  ((hasDerivAt_mul_log ν hx).add ((hasDerivAt_pow 2 x).const_mul (μ / 2))).congr_deriv
    (by simp; ring)

/-- Between consecutive positive zeros of the real cylinder function `𝒞_ν = α J_ν + β Y_ν` lies
exactly one zero of `𝒞_{ν+1} = α J_{ν+1} + β Y_{ν+1}`. -/
theorem existsUnique_cylinder_add_one_eq_zero (ha : 0 < a) (hab : a < b)
    (hya : α * besselJ ν a + β * (Complex.besselY ν a).re = 0)
    (hyb : α * besselJ ν b + β * (Complex.besselY ν b).re = 0)
    (hy₀ : ∀ x ∈ Ioo a b, α * besselJ ν x + β * (Complex.besselY ν x).re ≠ 0) :
    ∃! x, x ∈ Ioo a b ∧
      α * besselJ (ν + 1) x + β * (Complex.besselY (ν + 1 : ℝ) x).re = 0 :=
  TauCeti.existsUnique_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul (s := fun _ ↦ -1) (r := fun _ ↦ 1)
    hab (fun _ hx ↦ hasDerivAt_mul_log ν (ha.trans_le hx.1).ne')
    (fun _ hx ↦ hasDerivAt_mul_log (-(ν + 1)) (ha.trans hx.1).ne')
    (fun _ hx ↦ (hasDerivAt_cylinder ν α β (ha.trans_le hx.1)).congr_deriv (by ring))
    (fun _ hx ↦ (hasDerivAt_cylinder_add_one ν α β (ha.trans hx.1)).congr_deriv (by ring))
    (by simp) (by simp) hya hyb hy₀

/-- Between consecutive positive zeros of the real cylinder function
`𝒞_{ν+1} = α J_{ν+1} + β Y_{ν+1}` lies exactly one zero of `𝒞_ν = α J_ν + β Y_ν`. -/
theorem existsUnique_cylinder_eq_zero_of_add_one (ha : 0 < a) (hab : a < b)
    (hya : α * besselJ (ν + 1) a + β * (Complex.besselY (ν + 1 : ℝ) a).re = 0)
    (hyb : α * besselJ (ν + 1) b + β * (Complex.besselY (ν + 1 : ℝ) b).re = 0)
    (hy₀ : ∀ x ∈ Ioo a b,
      α * besselJ (ν + 1) x + β * (Complex.besselY (ν + 1 : ℝ) x).re ≠ 0) :
    ∃! x, x ∈ Ioo a b ∧ α * besselJ ν x + β * (Complex.besselY ν x).re = 0 :=
  TauCeti.existsUnique_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul (s := fun _ ↦ 1) (r := fun _ ↦ -1)
    hab (fun _ hx ↦ hasDerivAt_mul_log (-(ν + 1)) (ha.trans_le hx.1).ne')
    (fun _ hx ↦ hasDerivAt_mul_log ν (ha.trans hx.1).ne')
    (fun _ hx ↦ (hasDerivAt_cylinder_add_one ν α β (ha.trans_le hx.1)).congr_deriv (by ring))
    (fun _ hx ↦ (hasDerivAt_cylinder ν α β (ha.trans hx.1)).congr_deriv (by ring))
    (by simp) (by simp) hya hyb hy₀

/-- `𝒞_ν′` in terms of `𝒞_ν` and `𝒞_{ν+2}`. -/
private theorem hasDerivAt_cylinder_of_add_two (α β : ℝ) (hν : ν + 1 ≠ 0) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ α * besselJ ν t + β * (Complex.besselY ν t).re)
      ((ν / x + -(2 * (ν + 1))⁻¹ * x) * (α * besselJ ν x + β * (Complex.besselY ν x).re) +
        -((2 * (ν + 1))⁻¹ * x) *
          (α * besselJ (ν + 2) x + β * (Complex.besselY (ν + 2 : ℝ) x).re)) x := by
  refine (hasDerivAt_cylinder ν α β hx).congr_deriv ?_
  have h := cylinder_sub_one_add_cylinder_add_one (ν + 1) α β hx.ne'
  rw [add_sub_cancel_right, add_assoc ν, one_add_one_eq_two] at h
  have hx₀ := hx.ne'
  field_simp at h ⊢
  linear_combination x * h

/-- `𝒞_{ν+2}′` in terms of `𝒞_{ν+2}` and `𝒞_ν`. -/
private theorem hasDerivAt_cylinder_add_two (α β : ℝ) (hν : ν + 1 ≠ 0) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ α * besselJ (ν + 2) t + β * (Complex.besselY (ν + 2 : ℝ) t).re)
      ((-(ν + 2) / x + (2 * (ν + 1))⁻¹ * x) *
          (α * besselJ (ν + 2) x + β * (Complex.besselY (ν + 2 : ℝ) x).re) +
        (2 * (ν + 1))⁻¹ * x * (α * besselJ ν x + β * (Complex.besselY ν x).re)) x := by
  have h := cylinder_sub_one_add_cylinder_add_one (ν + 1) α β hx.ne'
  have h' := hasDerivAt_cylinder_add_one (ν + 1) α β hx
  rw [add_sub_cancel_right] at h
  rw [add_assoc ν, one_add_one_eq_two] at h h'
  refine h'.congr_deriv ?_
  have hx₀ := hx.ne'
  field_simp at h ⊢
  linear_combination -x * h

/-- For `ν ≠ -1`, between consecutive positive zeros of the real cylinder function
`𝒞_ν = α J_ν + β Y_ν` lies exactly one zero of `𝒞_{ν+2} = α J_{ν+2} + β Y_{ν+2}`. -/
theorem existsUnique_cylinder_add_two_eq_zero (hν : ν ≠ -1) (ha : 0 < a) (hab : a < b)
    (hya : α * besselJ ν a + β * (Complex.besselY ν a).re = 0)
    (hyb : α * besselJ ν b + β * (Complex.besselY ν b).re = 0)
    (hy₀ : ∀ x ∈ Ioo a b, α * besselJ ν x + β * (Complex.besselY ν x).re ≠ 0) :
    ∃! x, x ∈ Ioo a b ∧
      α * besselJ (ν + 2) x + β * (Complex.besselY (ν + 2 : ℝ) x).re = 0 := by
  have hν' : ν + 1 ≠ 0 := fun h ↦ hν (eq_neg_of_add_eq_zero_left h)
  have hc (x : ℝ) (hx : x ∈ Ioo a b) : (2 * (ν + 1))⁻¹ * x ≠ 0 := by
    simp [hν', (ha.trans hx.1).ne']
  exact TauCeti.existsUnique_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul hab
    (fun _ hx ↦ hasDerivAt_mul_log_add ν _ (ha.trans_le hx.1).ne')
    (fun _ hx ↦ hasDerivAt_mul_log_add (-(ν + 2)) _ (ha.trans hx.1).ne')
    (fun _ hx ↦ hasDerivAt_cylinder_of_add_two α β hν' (ha.trans_le hx.1))
    (fun _ hx ↦ hasDerivAt_cylinder_add_two α β hν' (ha.trans hx.1))
    (fun x hx ↦ neg_ne_zero.2 (hc x hx)) hc hya hyb hy₀

/-- For `ν ≠ -1`, between consecutive positive zeros of the real cylinder function
`𝒞_{ν+2} = α J_{ν+2} + β Y_{ν+2}` lies exactly one zero of `𝒞_ν = α J_ν + β Y_ν`. -/
theorem existsUnique_cylinder_eq_zero_of_add_two (hν : ν ≠ -1) (ha : 0 < a) (hab : a < b)
    (hya : α * besselJ (ν + 2) a + β * (Complex.besselY (ν + 2 : ℝ) a).re = 0)
    (hyb : α * besselJ (ν + 2) b + β * (Complex.besselY (ν + 2 : ℝ) b).re = 0)
    (hy₀ : ∀ x ∈ Ioo a b,
      α * besselJ (ν + 2) x + β * (Complex.besselY (ν + 2 : ℝ) x).re ≠ 0) :
    ∃! x, x ∈ Ioo a b ∧ α * besselJ ν x + β * (Complex.besselY ν x).re = 0 := by
  have hν' : ν + 1 ≠ 0 := fun h ↦ hν (eq_neg_of_add_eq_zero_left h)
  have hc (x : ℝ) (hx : x ∈ Ioo a b) : (2 * (ν + 1))⁻¹ * x ≠ 0 := by
    simp [hν', (ha.trans hx.1).ne']
  exact TauCeti.existsUnique_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul hab
    (fun _ hx ↦ hasDerivAt_mul_log_add (-(ν + 2)) _ (ha.trans_le hx.1).ne')
    (fun _ hx ↦ hasDerivAt_mul_log_add ν _ (ha.trans hx.1).ne')
    (fun _ hx ↦ hasDerivAt_cylinder_add_two α β hν' (ha.trans_le hx.1))
    (fun _ hx ↦ hasDerivAt_cylinder_of_add_two α β hν' (ha.trans hx.1))
    hc (fun x hx ↦ neg_ne_zero.2 (hc x hx)) hya hyb hy₀

/-- **The zeros of two real cylinder functions of the same order interlace.** If
`α δ - β γ ≠ 0`, then between consecutive positive zeros of `α J_ν + β Y_ν` lies exactly one zero
of `γ J_ν + δ Y_ν`. For `(α, β) = (1, 0)` and `(γ, δ) = (0, 1)`, and conversely, these are the
zeros of `J_ν` and `Y_ν`. -/
theorem existsUnique_cylinder_eq_zero_of_det_ne_zero (hdet : α * δ - β * γ ≠ 0) (ha : 0 < a)
    (hab : a < b) (hya : α * besselJ ν a + β * (Complex.besselY ν a).re = 0)
    (hyb : α * besselJ ν b + β * (Complex.besselY ν b).re = 0)
    (hy₀ : ∀ x ∈ Ioo a b, α * besselJ ν x + β * (Complex.besselY ν x).re ≠ 0) :
    ∃! x, x ∈ Ioo a b ∧ γ * besselJ ν x + δ * (Complex.besselY ν x).re = 0 := by
  have hex {α β γ δ c d : ℝ} (hdet : α * δ - β * γ ≠ 0) (hc : 0 < c) (hcd : c < d)
      (hyc : α * besselJ ν c + β * (Complex.besselY ν c).re = 0)
      (hyd : α * besselJ ν d + β * (Complex.besselY ν d).re = 0) :
      ∃ x ∈ Ioo c d, γ * besselJ ν x + δ * (Complex.besselY ν x).re = 0 := by
    refine TauCeti.exists_mem_Ioo_eq_zero_of_wronskian_ne_zero hcd
      (fun x hx ↦ (hasDerivAt_cylinder ν γ δ (hc.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦
        (hasDerivAt_cylinder ν γ δ (hc.trans hx.1)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hasDerivAt_cylinder ν α β (hc.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦
        (hasDerivAt_cylinder ν α β (hc.trans hx.1)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_) hyc hyd
    have hx₀ := hc.trans_le hx.1
    rw [cylinder_mul_deriv_cylinder_sub ν γ δ α β hx₀]
    exact mul_ne_zero (fun h ↦ hdet (by linear_combination -h)) (by positivity)
  have key {c d : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
      (hzc : γ * besselJ ν c + δ * (Complex.besselY ν c).re = 0)
      (hzd : γ * besselJ ν d + δ * (Complex.besselY ν d).re = 0) : ¬c < d := fun hcd ↦ by
    obtain ⟨x, hx, h₀⟩ := hex (γ := α) (δ := β) (fun h ↦ hdet (by linear_combination -h))
      (ha.trans hc.1) hcd hzc hzd
    exact hy₀ x ⟨hc.1.trans hx.1, hx.2.trans hd.2⟩ h₀
  obtain ⟨c, hc, hzc⟩ := hex hdet ha hab hya hyb
  exact ⟨c, ⟨hc, hzc⟩, fun d ⟨hd, hzd⟩ ↦
    le_antisymm (not_lt.1 (key hc hd hzc hzd)) (not_lt.1 (key hd hc hzd hzc))⟩

/-! ### The zeros `j_{ν,m}` -/

/-- Between two positive zeros of `J_ν` lies a zero of `J_{ν+1}`. -/
theorem exists_besselJ_add_one_eq_zero (ha : 0 < a) (hab : a < b) (hya : besselJ ν a = 0)
    (hyb : besselJ ν b = 0) : ∃ x ∈ Ioo a b, besselJ (ν + 1) x = 0 :=
  TauCeti.exists_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul (s := fun _ ↦ -1) hab
    (fun _ hx ↦ hasDerivAt_mul_log ν (ha.trans_le hx.1).ne')
    (fun _ hx ↦ (hasDerivAt_besselJ ν (ha.trans_le hx.1).ne').congr_deriv (by ring))
    (by simp) hya hyb

/-- For `ν > -1`, a zero of `J_ν` lies between `0` and each positive zero of `J_{ν+1}`. -/
theorem exists_besselJ_eq_zero_of_add_one (hν : -1 < ν) (hb : 0 < b)
    (hyb : besselJ (ν + 1) b = 0) : ∃ x ∈ Ioo 0 b, besselJ ν x = 0 := by
  have hν₀ : 0 < ν + 1 := by linarith
  have h (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t ↦ t ^ (ν + 1) * besselJ (ν + 1) t)
      (x ^ (ν + 1) * besselJ ν x) x := by
    refine ((hasDerivAt_rpow_const (Or.inl hx.ne')).mul
      (hasDerivAt_besselJ (ν + 1) hx.ne')).congr_deriv ?_
    have hrec := besselJ_sub_one_add_besselJ_add_one (ν + 1) hx.ne'
    rw [add_sub_cancel_right] at hrec
    rw [rpow_sub_one hx.ne']
    linear_combination -x ^ (ν + 1) * hrec
  have hcont : Continuous fun t ↦ t ^ (ν + 1) * besselJ (ν + 1) t := by
    have hF : Continuous fun t : ℝ ↦
        (Complex.regularizedHGFun 0 {((ν + 1 + 1 : ℝ) : ℂ)} (-(t / 2) ^ 2 : ℝ)).re :=
      Complex.continuous_re.comp ((Differentiable.regularizedHGFun_zero_singleton
        (differentiable_const _) differentiable_id).continuous.comp
          (Complex.continuous_ofReal.comp (by fun_prop)))
    simp only [besselJ_eq_rpow_mul]
    exact (continuous_id.rpow_const fun _ ↦ Or.inr hν₀.le).mul
      (((continuous_id.div_const 2).rpow_const fun _ ↦ Or.inr hν₀.le).mul hF)
  obtain ⟨x, hx, h₀⟩ := exists_hasDerivAt_eq_zero hb hcont.continuousOn
    (by simp [hyb, zero_rpow hν₀.ne']) fun x hx ↦ h x hx.1
  exact ⟨x, hx, (mul_eq_zero.1 h₀).resolve_left (rpow_pos_of_pos hx.1 _).ne'⟩

/-- `j_{ν+1,m} < j_{ν,m+1}` for every real `ν` and `m ≥ 1`. -/
theorem besselJZero_add_one_left_lt (ν : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    besselJZero (ν + 1) m < besselJZero ν (m + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [besselJZero_def (ν + 1)]
  refine positiveZero_add_one_lt (t := fun n ↦ besselJZero ν (n + 1))
    (finite_setOf_pos_and_le_and_besselJ_eq_zero _) (fun n ↦ ?_) n
  obtain ⟨x, hx, h₀⟩ := exists_besselJ_add_one_eq_zero (besselJZero_pos ν (n + 1))
    (besselJZero_lt_besselJZero_add_one ν n.succ_pos) (besselJ_besselJZero ν _)
    (besselJ_besselJZero ν _)
  exact ⟨x, hx, (besselJZero_pos ν _).trans hx.1, h₀⟩

/-- `j_{ν,m} < j_{ν+1,m}` for `ν > -1`. -/
theorem besselJZero_lt_besselJZero_add_one_left (hν : -1 < ν) (m : ℕ) :
    besselJZero ν m < besselJZero (ν + 1) m := by
  suffices h : ∀ n, besselJZero ν (n + 1) < besselJZero (ν + 1) (n + 1) by
    cases m with
    | zero => simpa using h 0
    | succ n => exact h n
  simp only [besselJZero_def ν]
  refine positiveZero_add_one_lt (t := fun n ↦ n.casesOn 0 fun k ↦ besselJZero (ν + 1) (k + 1))
    (finite_setOf_pos_and_le_and_besselJ_eq_zero _) fun n ↦ ?_
  cases n with
  | zero =>
    obtain ⟨x, hx, h₀⟩ := exists_besselJ_eq_zero_of_add_one hν (besselJZero_pos (ν + 1) 1)
      (besselJ_besselJZero _ _)
    exact ⟨x, hx, hx.1, h₀⟩
  | succ n =>
    have hpos := besselJZero_pos (ν + 1) (n + 1)
    have hJ (x : ℝ) (hx : 0 < x) : HasDerivAt (besselJ (ν + 1))
        (-(ν + 1) / x * besselJ (ν + 1) x + 1 * besselJ ν x) x := by
      have h := hasDerivAt_cylinder_add_one ν 1 0 hx
      simp only [one_mul, zero_mul, add_zero] at h
      exact h.congr_deriv (by ring)
    obtain ⟨x, hx, h₀⟩ := TauCeti.exists_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul
      (besselJZero_lt_besselJZero_add_one (ν + 1) n.succ_pos)
      (fun _ hx ↦ hasDerivAt_mul_log (-(ν + 1)) (hpos.trans_le hx.1).ne')
      (fun x hx ↦ hJ x (hpos.trans_le hx.1)) (by simp) (besselJ_besselJZero _ _)
      (besselJ_besselJZero _ _)
    exact ⟨x, hx, hpos.trans hx.1, h₀⟩

/-- **The interlacing `j_{ν,m} < j_{ν+1,m} < j_{ν,m+1}`** for `ν > -1` and `m ≥ 1`
(DLMF 10.21.2, there for `ν ≥ 0`). -/
theorem besselJZero_interlace (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    besselJZero ν m < besselJZero (ν + 1) m ∧ besselJZero (ν + 1) m < besselJZero ν (m + 1) :=
  ⟨besselJZero_lt_besselJZero_add_one_left hν m, besselJZero_add_one_left_lt ν hm⟩

/-- `j_{ν+2,m} < j_{ν,m+1}` for every real `ν` and `m ≥ 1`. -/
theorem besselJZero_add_two_left_lt (ν : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    besselJZero (ν + 2) m < besselJZero ν (m + 1) := by
  rcases eq_or_ne ν (-1) with rfl | hν
  · -- `J_{-1} = -J_1`, so the two functions have the same zeros.
    have h := besselJZero_neg_intCast 1
    rw [Int.cast_one] at h
    rw [h, show (-1 + 2 : ℝ) = 1 by norm_num]
    exact besselJZero_lt_besselJZero_add_one 1 hm
  have hν' : ν + 1 ≠ 0 := fun h ↦ hν (eq_neg_of_add_eq_zero_left h)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [besselJZero_def (ν + 2)]
  refine positiveZero_add_one_lt (t := fun n ↦ besselJZero ν (n + 1))
    (finite_setOf_pos_and_le_and_besselJ_eq_zero _) (fun n ↦ ?_) n
  have hpos := besselJZero_pos ν (n + 1)
  obtain ⟨x, hx, h₀⟩ := TauCeti.exists_mem_Ioo_eq_zero_of_hasDerivAt_mul_add_mul
    (z := besselJ (ν + 2)) (besselJZero_lt_besselJZero_add_one ν n.succ_pos)
    (fun _ hx ↦ hasDerivAt_mul_log_add ν (-(2 * (ν + 1))⁻¹) (hpos.trans_le hx.1).ne')
    (fun x hx ↦ by simpa only [one_mul, zero_mul, add_zero] using
      hasDerivAt_cylinder_of_add_two 1 0 hν' (hpos.trans_le hx.1))
    (fun x hx ↦ neg_ne_zero.2 (mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hν'))
      (hpos.trans hx.1).ne')) (besselJ_besselJZero _ _) (besselJ_besselJZero _ _)
  exact ⟨x, hx, hpos.trans hx.1, h₀⟩

/-- **The interlacing `j_{ν,m} < j_{ν+2,m} < j_{ν,m+1}`** for `ν > -1` and `m ≥ 1`. -/
theorem besselJZero_interlace_add_two (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    besselJZero ν m < besselJZero (ν + 2) m ∧ besselJZero (ν + 2) m < besselJZero ν (m + 1) := by
  refine ⟨(besselJZero_lt_besselJZero_add_one_left hν m).trans ?_, besselJZero_add_two_left_lt ν hm⟩
  have h := besselJZero_lt_besselJZero_add_one_left (ν := ν + 1) (by linarith) m
  rwa [add_assoc, one_add_one_eq_two] at h

end Real
