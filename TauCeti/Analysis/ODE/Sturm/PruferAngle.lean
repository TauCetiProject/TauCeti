/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.ODE.Sturm.Regular
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Int.Interval
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.Contour.Argument.Deriv
import TauCeti.Analysis.Contour.Argument.Lift

/-!
# Prüfer angles and the zeros of Sturm–Liouville solutions

A **Prüfer angle** of a pair of real functions `(u, w)` on `[a, b]` is a continuous `θ` with
`u = ρ sin θ` and `w = ρ cos θ`, where `ρ = √(u² + w²)`: it is a continuous argument of the plane
curve `w + i u`. For a nontrivial solution `u` of the homogeneous Sturm–Liouville equation
`-(p u')' + q u = λ r u` with quasi-derivative `w = p u'`, the angle satisfies the first-order
equation

  `θ' = cos² θ / p + (λ r - q) sin² θ`.

At a zero of `u` the angle is a multiple of `π` and `θ' = 1 / p > 0`, so `θ` passes each multiple of
`π` at most once, and upwards. Hence the zeros of `u` in `(a, b)` correspond to the multiples of `π`
strictly between `θ(a)` and `θ(b)`, and there are `⌈θ(b) / π⌉ - ⌊θ(a) / π⌋ - 1` of them.

## Main definitions

* `TauCeti.IsPruferAngle a b u w θ`: `θ` is a Prüfer angle of `(u, w)` on `[a, b]`.

## Main results

* `TauCeti.exists_isPruferAngle_eq`: a continuous pair without common zero has a Prüfer angle with
  any prescribed admissible value at a given point. `TauCeti.IsPruferAngle.eqOn` is uniqueness.
* `TauCeti.IsPruferAngle.hasDerivWithinAt`: the derivative of a Prüfer angle.
* `TauCeti.SLCoeffs.IsSolution.hasDerivWithinAt_pruferAngle`: the Prüfer equation.
* `TauCeti.SLCoeffs.IsSolution.int_mul_pi_lt_pruferAngle`: once a Prüfer angle has reached a
  multiple of `π`, it stays strictly above it.
* `TauCeti.SLCoeffs.IsSolution.bijOn_floor_pruferAngle`: the bijection between the zeros of a
  nontrivial solution in `(a, b)` and the integers `k` with `θ(a) < k π < θ(b)`.
* `TauCeti.SLCoeffs.IsSolution.finite_setOf_eq_zero`: a nontrivial solution has finitely many zeros
  in `[a, b]`.
* `TauCeti.SLCoeffs.IsSolution.ncard_setOf_eq_zero_eq_ceil_sub_floor`: it has
  `⌈θ(b) / π⌉ - ⌊θ(a) / π⌋ - 1` zeros in `(a, b)`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §5.5, (5.81)–(5.87), Lemma 5.14 and
  Problem 5.24.
-/

public section

open Set
open scoped Real

namespace TauCeti

variable {a b : ℝ} {u w θ : ℝ → ℝ}

/-- `θ` is a **Prüfer angle** of `(u, w)` on `[a, b]`: it is continuous on `[a, b]` and satisfies
`u = ρ sin θ` and `w = ρ cos θ` there, with `ρ = √(u² + w²)`. -/
def IsPruferAngle (a b : ℝ) (u w θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc a b) ∧ ∀ x ∈ Icc a b,
    u x = √(u x ^ 2 + w x ^ 2) * Real.sin (θ x) ∧ w x = √(u x ^ 2 + w x ^ 2) * Real.cos (θ x)

theorem isPruferAngle_iff :
    IsPruferAngle a b u w θ ↔ ContinuousOn θ (Icc a b) ∧ ∀ x ∈ Icc a b,
      u x = √(u x ^ 2 + w x ^ 2) * Real.sin (θ x) ∧
        w x = √(u x ^ 2 + w x ^ 2) * Real.cos (θ x) := Iff.rfl

/-- The polar form of `w + i u` in real coordinates. -/
private theorem eq_norm_mul_exp_iff {u w θ : ℝ} :
    (w + u * Complex.I : ℂ) = ‖(w + u * Complex.I : ℂ)‖ * Complex.exp (Complex.I * θ) ↔
      u = √(u ^ 2 + w ^ 2) * Real.sin θ ∧ w = √(u ^ 2 + w ^ 2) * Real.cos θ := by
  rw [Complex.norm_add_mul_I, mul_comm Complex.I, add_comm (w ^ 2), Complex.ext_iff, and_comm]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem add_mul_I_ne_zero {u w : ℝ} (h : 0 < u ^ 2 + w ^ 2) :
    (w + u * Complex.I : ℂ) ≠ 0 := by
  rw [← norm_pos_iff, Complex.norm_add_mul_I, add_comm]
  exact Real.sqrt_pos.2 h

/-- A Prüfer angle of `(u, w)` is a continuous argument of the plane curve `w + i u`. -/
theorem isPruferAngle_iff_eq_norm_mul_exp :
    IsPruferAngle a b u w θ ↔ ContinuousOn θ (Icc a b) ∧ ∀ x ∈ Icc a b,
      (w x + u x * Complex.I : ℂ) =
        ‖(w x + u x * Complex.I : ℂ)‖ * Complex.exp (Complex.I * θ x) := by
  simp only [isPruferAngle_iff, eq_norm_mul_exp_iff]

/-! ### Existence and uniqueness -/

/-- A pair of continuous functions without common zero on `[a, b]` has a Prüfer angle. -/
theorem exists_isPruferAngle (hu : ContinuousOn u (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < u x ^ 2 + w x ^ 2) : ∃ θ, IsPruferAngle a b u w θ := by
  obtain ⟨θ, hθ, h⟩ := Contour.exists_continuousOn_eq_norm_mul_exp
    (c := fun x ↦ (w x + u x * Complex.I : ℂ)) (by fun_prop)
    fun x hx ↦ add_mul_I_ne_zero (hpos x hx)
  exact ⟨θ, isPruferAngle_iff_eq_norm_mul_exp.2 ⟨hθ, h⟩⟩

namespace IsPruferAngle

theorem continuousOn (h : IsPruferAngle a b u w θ) : ContinuousOn θ (Icc a b) := h.1

theorem eq_sqrt_mul_sin (h : IsPruferAngle a b u w θ) {x : ℝ} (hx : x ∈ Icc a b) :
    u x = √(u x ^ 2 + w x ^ 2) * Real.sin (θ x) := (h.2 x hx).1

theorem eq_sqrt_mul_cos (h : IsPruferAngle a b u w θ) {x : ℝ} (hx : x ∈ Icc a b) :
    w x = √(u x ^ 2 + w x ^ 2) * Real.cos (θ x) := (h.2 x hx).2

/-- Adding a multiple of `2π` to a Prüfer angle gives a Prüfer angle. -/
theorem add_int_mul_two_pi (h : IsPruferAngle a b u w θ) (k : ℤ) :
    IsPruferAngle a b u w (fun x ↦ θ x + k * (2 * π)) := by
  refine ⟨h.continuousOn.add continuousOn_const, fun x hx ↦ ?_⟩
  rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  exact h.2 x hx

/-- **Uniqueness of the Prüfer angle.** Two Prüfer angles of a pair without common zero that agree
at one point of `[a, b]` agree on `[a, b]`. -/
theorem eqOn {θ' : ℝ → ℝ} (h : IsPruferAngle a b u w θ) (h' : IsPruferAngle a b u w θ')
    (hpos : ∀ x ∈ Icc a b, 0 < u x ^ 2 + w x ^ 2) {c : ℝ} (hc : c ∈ Icc a b) (hcc : θ c = θ' c) :
    EqOn θ θ' (Icc a b) := fun x hx ↦ by
  have := Contour.sub_eq_sub_of_eq_norm_mul_exp (f := fun x ↦ (w x + u x * Complex.I : ℂ))
    isPreconnected_Icc hc hx (fun y hy ↦ add_mul_I_ne_zero (hpos y hy)) h.continuousOn
    h'.continuousOn (isPruferAngle_iff_eq_norm_mul_exp.1 h).2
    (isPruferAngle_iff_eq_norm_mul_exp.1 h').2
  linarith

/-- Where `(u, w) ≠ 0`, the zeros of `u` are the points at which the Prüfer angle is a multiple of
`π`. -/
theorem eq_zero_iff (h : IsPruferAngle a b u w θ) {x : ℝ} (hx : x ∈ Icc a b)
    (hpos : 0 < u x ^ 2 + w x ^ 2) : u x = 0 ↔ ∃ k : ℤ, k * π = θ x := by
  rw [h.eq_sqrt_mul_sin hx, mul_eq_zero, or_iff_right (Real.sqrt_pos.2 hpos).ne',
    Real.sin_eq_zero_iff]

/-- **The derivative of a Prüfer angle.** Where `(u, w) ≠ 0` has derivatives `u'` and `w'` within
`[a, b]`, a Prüfer angle has the derivative `(u' w - u w') / (u² + w²)`. -/
theorem hasDerivWithinAt (h : IsPruferAngle a b u w θ) {x u' w' : ℝ} (hx : x ∈ Icc a b)
    (hpos : 0 < u x ^ 2 + w x ^ 2) (hu : HasDerivWithinAt u u' (Icc a b) x)
    (hw : HasDerivWithinAt w w' (Icc a b) x) :
    HasDerivWithinAt θ ((u' * w x - u x * w') / (u x ^ 2 + w x ^ 2)) (Icc a b) x := by
  have hz : HasDerivWithinAt (fun y ↦ (w y + u y * Complex.I : ℂ)) (w' + u' * Complex.I)
      (Icc a b) x := hw.ofReal_comp.add (hu.ofReal_comp.mul_const _)
  convert hz.of_eq_norm_mul_exp hx (add_mul_I_ne_zero hpos) (h.continuousOn x hx)
    (eventually_mem_nhdsWithin.mono (isPruferAngle_iff_eq_norm_mul_exp.1 h).2) using 1
  rw [Complex.div_im, Complex.normSq_add_mul_I]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im]
  ring

end IsPruferAngle

/-- **Existence of Prüfer angles.** A pair of continuous functions without common zero on `[a, b]`
has a Prüfer angle with any admissible value `θc` at a given point `c ∈ [a, b]`. -/
theorem exists_isPruferAngle_eq (hu : ContinuousOn u (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < u x ^ 2 + w x ^ 2) {c θc : ℝ} (hc : c ∈ Icc a b)
    (huc : u c = √(u c ^ 2 + w c ^ 2) * Real.sin θc)
    (hwc : w c = √(u c ^ 2 + w c ^ 2) * Real.cos θc) :
    ∃ θ, IsPruferAngle a b u w θ ∧ θ c = θc := by
  obtain ⟨θ, hθ⟩ := exists_isPruferAngle hu hw hpos
  have hρ := (Real.sqrt_pos.2 (hpos c hc)).ne'
  have hsin : Real.sin θc = Real.sin (θ c) :=
    mul_left_cancel₀ hρ (huc.symm.trans (hθ.eq_sqrt_mul_sin hc))
  have hcos : Real.cos θc = Real.cos (θ c) :=
    mul_left_cancel₀ hρ (hwc.symm.trans (hθ.eq_sqrt_mul_cos hc))
  -- Two admissible values at `c` differ by a multiple of `2π`.
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  exact ⟨_, hθ.add_int_mul_two_pi k, by linarith⟩

/-! ### Prüfer angles of Sturm–Liouville solutions -/

namespace SLCoeffs.IsSolution

variable {C : SLCoeffs a b} {lam : ℝ}

/-- A nontrivial solution of the homogeneous equation has a Prüfer angle with any admissible value
`θc` at a given point `c ∈ [a, b]`. -/
theorem exists_isPruferAngle_eq (h : C.IsSolution lam 0 u w)
    (hne : ∃ x ∈ Icc a b, u x ≠ 0 ∨ w x ≠ 0) {c θc : ℝ} (hc : c ∈ Icc a b)
    (huc : u c = √(u c ^ 2 + w c ^ 2) * Real.sin θc)
    (hwc : w c = √(u c ^ 2 + w c ^ 2) * Real.cos θc) :
    ∃ θ, IsPruferAngle a b u w θ ∧ θ c = θc :=
  TauCeti.exists_isPruferAngle_eq h.continuousOn_left h.continuousOn_right
    (fun _ ↦ h.sq_add_sq_pos hne) hc huc hwc

/-- **The Prüfer equation.** Every Prüfer angle of a nontrivial solution of the homogeneous
equation satisfies `θ' = cos² θ / p + (λ r - q) sin² θ` within `[a, b]`. -/
theorem hasDerivWithinAt_pruferAngle (h : C.IsSolution lam 0 u w)
    (hne : ∃ x ∈ Icc a b, u x ≠ 0 ∨ w x ≠ 0) (hθ : IsPruferAngle a b u w θ) {x : ℝ}
    (hx : x ∈ Icc a b) :
    HasDerivWithinAt θ
      (Real.cos (θ x) ^ 2 / C.p x + (lam * C.r x - C.q x) * Real.sin (θ x) ^ 2) (Icc a b) x := by
  have hpos := h.sq_add_sq_pos hne hx
  convert hθ.hasDerivWithinAt hx hpos (h.hasDerivWithinAt_left hx) (h.hasDerivWithinAt_right hx)
    using 1
  have hs : √(u x ^ 2 + w x ^ 2) ^ 2 = u x ^ 2 + w x ^ 2 := Real.sq_sqrt hpos.le
  have hsin : u x ^ 2 = (u x ^ 2 + w x ^ 2) * Real.sin (θ x) ^ 2 := by
    rw [← hs, ← mul_pow, ← hθ.eq_sqrt_mul_sin hx]
  have hcos : w x ^ 2 = (u x ^ 2 + w x ^ 2) * Real.cos (θ x) ^ 2 := by
    rw [← hs, ← mul_pow, ← hθ.eq_sqrt_mul_cos hx]
  rw [eq_div_iff hpos.ne', Pi.zero_apply]
  linear_combination (-(C.p x)⁻¹) * hcos - (lam * C.r x - C.q x) * hsin

/-- **A Prüfer angle passes the multiples of `π` only upwards.** If a Prüfer angle of a nontrivial
solution of the homogeneous equation is at least `k π` at `x ∈ [a, b]`, then it is larger than
`k π` on `(x, b]`. -/
theorem int_mul_pi_lt_pruferAngle (h : C.IsSolution lam 0 u w)
    (hne : ∃ x ∈ Icc a b, u x ≠ 0 ∨ w x ≠ 0) (hθ : IsPruferAngle a b u w θ) {k : ℤ} {x y : ℝ}
    (hx : x ∈ Icc a b) (hk : k * π ≤ θ x) (hy : y ∈ Ioc x b) : k * π < θ y := by
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
  refine lt_image_of_derivWithin_pos_boundary (hθ.continuousOn.mono hsub) (fun t ht htk ↦
    ⟨(h.hasDerivWithinAt_pruferAngle hne hθ (hsub ht)).mono hsub, ?_⟩) hk hy
  -- On a multiple of `π` the Prüfer equation reads `θ' = 1 / p`.
  have hsin : Real.sin (θ t) = 0 := htk ▸ Real.sin_int_mul_pi k
  have hcos : Real.cos (θ t) ^ 2 = 1 := by rw [Real.cos_sq', hsin]; norm_num
  simpa [hsin, hcos] using C.pos_p t (hsub ht)

/-- **The zeros correspond to the multiples of `π` between `θ(a)` and `θ(b)`.** For a nontrivial
solution of the homogeneous equation with Prüfer angle `θ`, the map `x ↦ ⌊θ x / π⌋` is a bijection
from the zeros of `u` in `(a, b)` to the integers `k` with `⌊θ a / π⌋ < k < ⌈θ b / π⌉`, that is with
`θ a < k π < θ b`. At a zero `x` it gives the integer `k` with `θ x = k π`. -/
theorem bijOn_floor_pruferAngle (h : C.IsSolution lam 0 u w)
    (hne : ∃ x ∈ Icc a b, u x ≠ 0 ∨ w x ≠ 0) (hθ : IsPruferAngle a b u w θ) :
    BijOn (fun x ↦ ⌊θ x / π⌋) {x | x ∈ Ioo a b ∧ u x = 0} (Ioo ⌊θ a / π⌋ ⌈θ b / π⌉) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 C.lt.le
  have hfloor {k : ℤ} {x : ℝ} (hk : k * π = θ x) : ⌊θ x / π⌋ = k := by
    rw [← hk, mul_div_cancel_right₀ _ Real.pi_ne_zero, Int.floor_intCast]
  have hzero {x : ℝ} (hx : x ∈ Ioo a b) : u x = 0 ↔ ∃ k : ℤ, k * π = θ x :=
    hθ.eq_zero_iff (Ioo_subset_Icc_self hx) (h.sq_add_sq_pos hne (Ioo_subset_Icc_self hx))
  refine ⟨fun x ⟨hx, hux⟩ ↦ ?_, fun x ⟨hx, hux⟩ y ⟨hy, huy⟩ hxy ↦ ?_, fun k ⟨hka, hkb⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (hzero hx).1 hux
    beta_reduce
    rw [hfloor hk, mem_Ioo, Int.floor_lt, Int.lt_ceil, div_lt_iff₀ Real.pi_pos,
      lt_div_iff₀ Real.pi_pos]
    refine ⟨lt_of_not_ge fun hka ↦ ?_, ?_⟩
    · exact (h.int_mul_pi_lt_pruferAngle hne hθ ha hka ⟨hx.1, hx.2.le⟩).ne hk
    · exact h.int_mul_pi_lt_pruferAngle hne hθ (Ioo_subset_Icc_self hx) hk.le ⟨hx.2, le_rfl⟩
  · obtain ⟨k, hk⟩ := (hzero hx).1 hux
    obtain ⟨l, hl⟩ := (hzero hy).1 huy
    obtain rfl : k = l := (hfloor hk).symm.trans (hxy.trans (hfloor hl))
    rcases lt_trichotomy x y with hlt | rfl | hlt
    · exact absurd hl
        (h.int_mul_pi_lt_pruferAngle hne hθ (Ioo_subset_Icc_self hx) hk.le ⟨hlt, hy.2.le⟩).ne
    · rfl
    · exact absurd hk
        (h.int_mul_pi_lt_pruferAngle hne hθ (Ioo_subset_Icc_self hy) hl.le ⟨hlt, hx.2.le⟩).ne
  · rw [Int.floor_lt, div_lt_iff₀ Real.pi_pos] at hka
    rw [Int.lt_ceil, lt_div_iff₀ Real.pi_pos] at hkb
    obtain ⟨x, hx, hxk⟩ := intermediate_value_Ioo C.lt.le hθ.continuousOn ⟨hka, hkb⟩
    exact ⟨x, ⟨hx, (hzero hx).2 ⟨k, hxk.symm⟩⟩, hfloor hxk.symm⟩

/-- A nontrivial solution of the homogeneous equation has finitely many zeros in `[a, b]`. -/
theorem finite_setOf_eq_zero (h : C.IsSolution lam 0 u w)
    (hne : ∃ x ∈ Icc a b, u x ≠ 0 ∨ w x ≠ 0) : {x | x ∈ Icc a b ∧ u x = 0}.Finite := by
  obtain ⟨θ, hθ⟩ := exists_isPruferAngle h.continuousOn_left h.continuousOn_right
    fun _ ↦ h.sq_add_sq_pos hne
  have hfin := (h.bijOn_floor_pruferAngle hne hθ).finite_iff_finite.2 (finite_Ioo _ _)
  -- The closed interval adds only the two endpoints.
  refine ((hfin.insert b).insert a).subset fun x ⟨hx, hux⟩ ↦ ?_
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx'
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨hx', hux⟩)]

/-- **The zero count.** A nontrivial solution of the homogeneous equation with Prüfer angle `θ` has
`⌈θ(b) / π⌉ - ⌊θ(a) / π⌋ - 1` zeros in `(a, b)`. -/
theorem ncard_setOf_eq_zero_eq_ceil_sub_floor (h : C.IsSolution lam 0 u w)
    (hne : ∃ x ∈ Icc a b, u x ≠ 0 ∨ w x ≠ 0) (hθ : IsPruferAngle a b u w θ) :
    ({x | x ∈ Ioo a b ∧ u x = 0}.ncard : ℤ) = ⌈θ b / π⌉ - ⌊θ a / π⌋ - 1 := by
  -- The right-hand side is not negative, since `θ(b)` is above `⌊θ(a) / π⌋ π`.
  have hlt : ⌊θ a / π⌋ < ⌈θ b / π⌉ := by
    rw [Int.lt_ceil, lt_div_iff₀ Real.pi_pos]
    exact h.int_mul_pi_lt_pruferAngle hne hθ (left_mem_Icc.2 C.lt.le)
      ((le_div_iff₀ Real.pi_pos).1 (Int.floor_le _)) ⟨C.lt, le_rfl⟩
  rw [(h.bijOn_floor_pruferAngle hne hθ).ncard_eq, ← Finset.coe_Ioo, ncard_coe_finset,
    Int.card_Ioo, Int.toNat_of_nonneg (by lia)]

end SLCoeffs.IsSolution

end TauCeti
