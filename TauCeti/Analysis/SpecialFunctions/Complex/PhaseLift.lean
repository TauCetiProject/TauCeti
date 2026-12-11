/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Complex
import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Phase lifts of real-linear maps of the plane

Write the ray of `ℂ` through `exp (iπφ)` as the *phase* `φ`, so that phases are read modulo `2`
and `φ + 1` is the opposite ray. A *phase lift* of a real-linear map `L : ℂ → ℂ` is a lift `f` of
degree one of a circle map (Mathlib's `CircleDeg1Lift`: monotone, with `f (φ + 1) = f φ + 1`)
which is strictly increasing and sends the phase of each ray to a phase of its image under `L`:
`L (exp (iπφ))` is a positive real multiple of `exp (iπ f φ)`. Bridgeland's model of the universal
cover of `GL⁺(2, ℝ)` consists of the pairs of a matrix and a phase lift of the map it defines.

A map with a phase lift is injective, since it does not vanish on the unit circle, and a phase lift
is onto, hence continuous and invertible. Phase lifts compose, the inverse of a phase lift is a
phase lift of the inverse map, and the phase lifts of the identity are the translations by even
integers. Multiplication by `exp (-iπλ)` has the phase lift `φ ↦ φ - Re λ`.

## Main definitions

* `TauCeti.IsPhaseLift L f`: `f` is a phase lift of `L`.
* `TauCeti.beltramiLift μ`: the phase lift of `z ↦ z + μ conj z` (`wirtingerPartsCLM 1 μ`), for
  `‖μ‖ < 1`.
* `TauCeti.complexCoeff L`, `TauCeti.beltramiCoeff L hL`: the coefficients `a` and `b / a` of
  `L z = a z + b conj z`.

## Main statements

* `TauCeti.IsPhaseLift.mul`, `TauCeti.isPhaseLift_one`: phase lifts compose, and the identity
  lifts the identity.
* `TauCeti.IsPhaseLift.injective`: a map with a phase lift is injective.
* `TauCeti.IsPhaseLift.surjective`, `TauCeti.IsPhaseLift.continuous`: a phase lift is onto and
  continuous.
* `TauCeti.IsPhaseLift.inv`: the inverse of a phase lift lifts a left inverse of the map.
* `TauCeti.isPhaseLift_one_iff`: the phase lifts of the identity are the translations by even
  integers.
* `TauCeti.isPhaseLift_lmul_exp`: multiplication by `exp (-iπλ)` has the phase lift
  `φ ↦ φ - Re λ`.
* `TauCeti.isPhaseLift_beltramiLift`: for `‖μ‖ < 1`, the map `z ↦ z + μ conj z` has the phase lift
  `φ ↦ φ + arg (1 + μ exp (-2πiφ)) / π`.
* `TauCeti.exists_isPhaseLift`: every real-linear map of positive determinant has a phase lift.

## References

* T. Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  proof of Lemma 8.2.
-/

public section

noncomputable section

open Complex ComplexConjugate Real

namespace TauCeti

/-- `f` is a *phase lift* of the real-linear map `L : ℂ → ℂ`: it is strictly increasing, and for
every phase `φ`, `L (exp (iπφ))` is a positive real multiple of `exp (iπ f φ)`. -/
structure IsPhaseLift (L : ℂ →ₗ[ℝ] ℂ) (f : CircleDeg1Lift) : Prop where
  /-- A phase lift is strictly increasing. -/
  strictMono : StrictMono f
  /-- `L` maps the ray of phase `φ` into the ray of phase `f φ`. -/
  exists_pos_mul_exp (φ : ℝ) :
    ∃ m : ℝ, 0 < m ∧ L (exp (↑(π * φ) * I)) = m * exp (↑(π * f φ) * I)

/-- A nonzero complex number is a positive real multiple of `exp (iπφ)` for some phase `φ`. -/
private theorem exists_pos_mul_exp_eq {z : ℂ} (hz : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ φ : ℝ, (r : ℂ) * exp (↑(π * φ) * I) = z :=
  ⟨‖z‖, norm_pos_iff.2 hz, arg z / π, by
    rw [mul_div_cancel₀ _ pi_ne_zero, norm_mul_exp_arg_mul_I]⟩

/-- Positive real multiples of `exp (iπa)` and `exp (iπb)` agree only if `a` and `b` differ by an
even integer. -/
private theorem exists_int_eq_add_of_ofReal_mul_exp_eq {m m' a b : ℝ} (hm : 0 < m) (hm' : 0 < m')
    (h : (m : ℂ) * exp (↑(π * a) * I) = m' * exp (↑(π * b) * I)) :
    ∃ n : ℤ, a = b + 2 * n := by
  have hmm : m = m' := by
    have hnorm := congrArg norm h
    rwa [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, norm_real, norm_real,
      Real.norm_of_nonneg hm.le, Real.norm_of_nonneg hm'.le, mul_one, mul_one] at hnorm
  subst hmm
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (ofReal_ne_zero.2 hm.ne') h)
  have hab : ((π * a : ℝ) : ℂ) = ((π * (b + 2 * n) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ I_ne_zero
    rw [hn]
    push_cast
    ring
  exact ⟨n, mul_left_cancel₀ pi_ne_zero (ofReal_injective hab)⟩

namespace IsPhaseLift

variable {L M : ℂ →ₗ[ℝ] ℂ} {f g : CircleDeg1Lift}

/-- A map with a phase lift is injective: it vanishes at no point of the unit circle. -/
theorem injective (h : IsPhaseLift L f) : Function.Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun z hz ↦ by_contra fun hz0 ↦ ?_
  obtain ⟨r, hr, φ, rfl⟩ := exists_pos_mul_exp_eq hz0
  obtain ⟨m, hm, hLφ⟩ := h.exists_pos_mul_exp φ
  rw [← real_smul, map_smul, hLφ, real_smul] at hz
  simp [hr.ne', hm.ne', Complex.exp_ne_zero] at hz

/-- A phase lift is onto. -/
theorem surjective (h : IsPhaseLift L f) : Function.Surjective f := by
  intro ψ
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 h.injective (exp (↑(π * ψ) * I))
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact Complex.exp_ne_zero (↑(π * ψ) * I) (by simpa using hz.symm)
  obtain ⟨r, hr, φ, rfl⟩ := exists_pos_mul_exp_eq hz0
  obtain ⟨m, hm, hLφ⟩ := h.exists_pos_mul_exp φ
  rw [← real_smul, map_smul, hLφ, real_smul, ← mul_assoc, ← ofReal_mul,
    ← one_mul (exp (↑(π * ψ) * I)), ← ofReal_one] at hz
  obtain ⟨n, hn⟩ := exists_int_eq_add_of_ofReal_mul_exp_eq (mul_pos hr hm) one_pos hz
  refine ⟨φ - ((2 * n : ℤ) : ℝ), ?_⟩
  rw [f.map_sub_int, hn]
  push_cast
  ring

/-- A phase lift is continuous. -/
theorem continuous (h : IsPhaseLift L f) : Continuous f :=
  (f.continuous_iff_surjective).2 h.surjective

/-- A phase lift is invertible. -/
theorem isUnit (h : IsPhaseLift L f) : IsUnit f :=
  CircleDeg1Lift.isUnit_iff_bijective.2 ⟨h.strictMono.injective, h.surjective⟩

/-- Phase lifts compose: if `f` lifts `L` and `g` lifts `M`, then `f ∘ g` lifts `L ∘ M`. -/
theorem mul (hL : IsPhaseLift L f) (hM : IsPhaseLift M g) : IsPhaseLift (L * M) (f * g) where
  strictMono := hL.strictMono.comp hM.strictMono
  exists_pos_mul_exp φ := by
    obtain ⟨m, hm, hMφ⟩ := hM.exists_pos_mul_exp φ
    obtain ⟨m', hm', hLφ⟩ := hL.exists_pos_mul_exp (g φ)
    refine ⟨m * m', mul_pos hm hm', ?_⟩
    rw [mul_apply_eq_comp, hMφ, ← real_smul, map_smul, hLφ, CircleDeg1Lift.mul_apply,
      real_smul, ofReal_mul, mul_assoc]
    push_cast
    ring

/-- The inverse of a phase lift of `L` is a phase lift of every left inverse `M` of `L`. -/
theorem inv (h : IsPhaseLift L f) (hML : M * L = 1) :
    IsPhaseLift M ↑h.isUnit.unit⁻¹ where
  strictMono := (CircleDeg1Lift.toOrderIso h.isUnit.unit⁻¹).strictMono
  exists_pos_mul_exp ψ := by
    obtain ⟨m, hm, hLφ⟩ := h.exists_pos_mul_exp ((h.isUnit.unit⁻¹ : CircleDeg1Liftˣ) ψ)
    -- `f` applied to `f⁻¹ ψ` is `ψ`: the unit of `h.isUnit` has underlying lift `f`.
    have key (u : CircleDeg1Liftˣ) (hu : (u : CircleDeg1Lift) = f) :
        f ((u⁻¹ : CircleDeg1Liftˣ) ψ) = ψ := by
      subst hu
      exact CircleDeg1Lift.units_apply_inv_apply u ψ
    rw [key _ h.isUnit.unit_spec] at hLφ
    refine ⟨m⁻¹, inv_pos.2 hm, ?_⟩
    have hM : M (L (exp (↑(π * (h.isUnit.unit⁻¹ : CircleDeg1Liftˣ) ψ) * I))) =
        M ((m : ℝ) • exp (↑(π * ψ) * I)) := by
      rw [hLφ, real_smul]
    rw [← mul_apply_eq_comp, hML, one_apply_eq_self, map_smul, real_smul] at hM
    rw [hM, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hm.ne', ofReal_one, one_mul]

end IsPhaseLift

/-- The identity lift is a phase lift of the identity. -/
theorem isPhaseLift_one : IsPhaseLift 1 1 where
  strictMono := strictMono_id
  exists_pos_mul_exp φ := ⟨1, one_pos, by simp⟩

/-- The translation of phases by `x` is strictly increasing. -/
private theorem strictMono_translate (x : ℝ) :
    StrictMono (CircleDeg1Lift.translate (Multiplicative.ofAdd x) : CircleDeg1Lift) :=
  fun a b hab ↦ by simpa using hab

/-- The phase lifts of the identity are the translations by even integers. -/
theorem isPhaseLift_one_iff {f : CircleDeg1Lift} :
    IsPhaseLift 1 f ↔
      ∃ n : ℤ, f = CircleDeg1Lift.translate (Multiplicative.ofAdd (2 * n : ℝ)) := by
  constructor
  · intro h
    -- At each phase, `f φ - φ` is an even integer.
    have hint (φ : ℝ) : (f φ - φ) / 2 ∈ Set.range ((↑) : ℤ → ℝ) := by
      obtain ⟨m, hm, hφ⟩ := h.exists_pos_mul_exp φ
      rw [one_apply_eq_self, ← one_mul (exp (↑(π * φ) * I)), ← ofReal_one] at hφ
      obtain ⟨n, hn⟩ := exists_int_eq_add_of_ofReal_mul_exp_eq one_pos hm hφ
      exact ⟨-n, by push_cast; linarith⟩
    -- A continuous function with values in the discrete set `ℤ` is constant.
    have hconst (φ : ℝ) : (f φ - φ) / 2 = (f 0 - 0) / 2 :=
      isPreconnected_univ.constant_of_mapsTo
        Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
        ((h.continuous.sub continuous_id).div_const 2).continuousOn (fun φ _ ↦ hint φ)
        (Set.mem_univ φ) (Set.mem_univ 0)
    obtain ⟨n, hn⟩ := hint 0
    refine ⟨n, CircleDeg1Lift.ext fun φ ↦ ?_⟩
    have := hconst φ
    rw [← hn] at this
    simp only [CircleDeg1Lift.translate_apply]
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨strictMono_translate _, fun φ ↦ ⟨1, one_pos, ?_⟩⟩
    rw [CircleDeg1Lift.translate_apply, one_apply_eq_self, ofReal_one, one_mul,
      exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩

/-- Multiplication by `exp (-iπλ)` has the phase lift `φ ↦ φ - Re λ`. -/
theorem isPhaseLift_lmul_exp (l : ℂ) :
    IsPhaseLift (Algebra.lmul ℝ ℂ (exp (-(π : ℂ) * l * I)))
      (CircleDeg1Lift.translate (Multiplicative.ofAdd (-l.re))) where
  strictMono := strictMono_translate _
  exists_pos_mul_exp φ := by
    refine ⟨Real.exp (π * l.im), Real.exp_pos _, ?_⟩
    rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', CircleDeg1Lift.translate_apply, ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    apply Complex.ext
    · simp
    · simp
      ring

/-! ### Existence of phase lifts -/

/-- For `‖c‖ < 1`, the point `c exp (ix)` lies in the open unit disc. -/
private theorem norm_mul_exp_lt_one {c : ℂ} (hc : ‖c‖ < 1) (x : ℝ) : ‖c * exp (↑x * I)‖ < 1 := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  exact hc

/-- For `‖c‖ < 1`, the point `1 + c exp (ix)` lies in the slit plane. -/
private theorem one_add_mul_exp_mem_slitPlane {c : ℂ} (hc : ‖c‖ < 1) (x : ℝ) :
    1 + c * exp (↑x * I) ∈ slitPlane :=
  mem_slitPlane_of_norm_lt_one (norm_mul_exp_lt_one hc x)

/-- For `‖c‖ < 1`, the phase `φ + arg (1 + c exp (-2πiφ)) / π` of `exp (iπφ) + c exp (-iπφ)` is
strictly increasing in `φ`. -/
private theorem strictMono_add_arg_div_pi {c : ℂ} (hc : ‖c‖ < 1) :
    StrictMono fun φ : ℝ ↦ φ + arg (1 + c * exp (↑(-(2 * π * φ)) * I)) / π := by
  refine strictMono_of_deriv_pos fun φ ↦ ?_
  set u := c * exp (↑(-(2 * π * φ)) * I) with hu
  have hw : 1 + u ∈ slitPlane := one_add_mul_exp_mem_slitPlane hc _
  have hu' : HasDerivAt (fun φ : ℝ ↦ 1 + c * exp (↑(-(2 * π * φ)) * I))
      (u * (↑(-(2 * π)) * I)) φ := by
    have h := (((((hasDerivAt_id φ).const_mul (-(2 * π))).ofReal_comp.mul_const I).cexp).const_mul
      c).const_add 1
    simpa [hu, mul_assoc] using h
  have hF : HasDerivAt (fun φ : ℝ ↦ φ + arg (1 + c * exp (↑(-(2 * π * φ)) * I)) / π)
      (1 + imMulCLM (1 + u)⁻¹ (u * (↑(-(2 * π)) * I)) / π) φ :=
    (hasDerivAt_id' φ).add (((hasFDerivAt_arg hw).comp_hasDerivAt φ hu').div_const π)
  rw [hF.deriv]
  -- The derivative is `(1 - |u|²) / |1 + u|²`.
  have hD : 0 < normSq (1 + u) := normSq_pos.2 (slitPlane_ne_zero hw)
  have hu2 : normSq u < 1 := by
    have hu1 : ‖u‖ < 1 := by
      rw [hu]
      exact norm_mul_exp_lt_one hc _
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg u]
  have key : 1 + imMulCLM (1 + u)⁻¹ (u * (↑(-(2 * π)) * I)) / π =
      (1 - normSq u) / normSq (1 + u) := by
    clear_value u
    obtain ⟨x, y⟩ := u
    rw [imMulCLM_apply, inv_def]
    simp only [normSq_apply, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im,
      add_re, add_im, one_re, one_im, zero_add] at hD ⊢
    have hD' : (1 + x) ^ 2 + y ^ 2 ≠ 0 := by rw [sq, sq]; exact hD.ne'
    field_simp
    ring
  rw [key]
  exact div_pos (by linarith) hD

/-- `z ↦ z + μ conj z` has positive determinant `1 - |μ|²` for `‖μ‖ < 1`. -/
theorem det_wirtingerPartsCLM_one_pos (μ : Metric.ball (0 : ℂ) 1) :
    0 < (wirtingerPartsCLM 1 (μ : ℂ) : ℂ →ₗ[ℝ] ℂ).det := by
  rw [det_wirtingerPartsCLM, norm_one, one_pow, sub_pos]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 μ.property) two_ne_zero

/-- `z ↦ a (z + μ conj z)` has positive determinant for `a ≠ 0` and `‖μ‖ < 1`. -/
theorem det_lmul_mul_wirtingerPartsCLM_one_pos {a : ℂ} (ha : a ≠ 0) (μ : Metric.ball (0 : ℂ) 1) :
    0 < (Algebra.lmul ℝ ℂ a * wirtingerPartsCLM 1 (μ : ℂ)).det := by
  rw [map_mul, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  exact mul_pos (normSq_pos.2 ha) (det_wirtingerPartsCLM_one_pos μ)

/-- The phase lift `φ ↦ φ + arg (1 + μ exp (-2πiφ)) / π` of `z ↦ z + μ conj z`, for `‖μ‖ < 1`. -/
def beltramiLift (μ : Metric.ball (0 : ℂ) 1) : CircleDeg1Lift where
  toFun φ := φ + arg (1 + μ * exp (↑(-(2 * π * φ)) * I)) / π
  monotone' := (strictMono_add_arg_div_pi (mem_ball_zero_iff.1 μ.property)).monotone
  map_add_one' φ := by
    have h : exp (↑(-(2 * π * (φ + 1))) * I) = exp (↑(-(2 * π * φ)) * I) :=
      exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩
    simp only [h]
    ring

theorem beltramiLift_def (μ : Metric.ball (0 : ℂ) 1) (φ : ℝ) :
    beltramiLift μ φ = φ + arg (1 + μ * exp (↑(-(2 * π * φ)) * I)) / π :=
  (rfl)

/-- `beltramiLift μ φ` depends continuously on `μ` and `φ` together. -/
theorem continuous_beltramiLift_apply :
    Continuous fun q : Metric.ball (0 : ℂ) 1 × ℝ ↦ beltramiLift q.1 q.2 := by
  simp_rw [beltramiLift_def]
  refine continuous_snd.add (Continuous.div_const ?_ _)
  -- `ContinuousAt.comp` composes `arg` with `q ↦ 1 + μ exp (-2πiφ)` up to beta reduction.
  exact continuous_iff_continuousAt.2 fun q ↦ ContinuousAt.comp (g := arg)
    (f := fun q : Metric.ball (0 : ℂ) 1 × ℝ ↦ 1 + (q.1 : ℂ) * exp (↑(-(2 * π * q.2)) * I))
    (continuousAt_arg (one_add_mul_exp_mem_slitPlane (mem_ball_zero_iff.1 q.1.property) _))
    (by fun_prop : Continuous _).continuousAt

/-- `beltramiLift μ` is a phase lift of `z ↦ z + μ conj z`. -/
theorem isPhaseLift_beltramiLift (μ : Metric.ball (0 : ℂ) 1) :
    IsPhaseLift (wirtingerPartsCLM 1 (μ : ℂ)) (beltramiLift μ) where
  strictMono := strictMono_add_arg_div_pi (mem_ball_zero_iff.1 μ.property)
  exists_pos_mul_exp φ := by
    set w := 1 + (μ : ℂ) * exp (↑(-(2 * π * φ)) * I) with hw
    have hw0 : w ≠ 0 :=
      slitPlane_ne_zero (one_add_mul_exp_mem_slitPlane (mem_ball_zero_iff.1 μ.property) _)
    refine ⟨‖w‖, norm_pos_iff.2 hw0, ?_⟩
    -- The map sends `exp (iπφ)` to `w exp (iπφ)`, and `w` is `‖w‖ exp (i arg w)`.
    have hconj : conj (exp (↑(π * φ) * I)) =
        exp (↑(π * φ) * I) * exp (↑(-(2 * π * φ)) * I) := by
      rw [← exp_conj, ← Complex.exp_add, map_mul, conj_ofReal, conj_I]
      congr 1
      push_cast
      ring
    have hphase : (↑(π * beltramiLift μ φ) : ℂ) * I = ↑(π * φ) * I + arg w * I := by
      rw [beltramiLift_def, ← hw]
      push_cast
      field_simp
    rw [ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply, hphase, Complex.exp_add, hconj,
      smul_eq_mul, smul_eq_mul, mul_one, mul_comm _ (μ : ℂ)]
    calc exp (↑(π * φ) * I) + μ * (exp (↑(π * φ) * I) * exp (↑(-(2 * π * φ)) * I))
        = (‖w‖ * exp (arg w * I)) * exp (↑(π * φ) * I) := by
          rw [norm_mul_exp_arg_mul_I, hw]
          ring
      _ = ↑‖w‖ * (exp (↑(π * φ) * I) * exp (↑(arg w) * I)) := by ring

/-- The coefficient `a` of `L z = a z + b conj z`: the complex-linear part of `L`. -/
def complexCoeff (L : ℂ →ₗ[ℝ] ℂ) : ℂ :=
  (L 1 - I * L I) / 2

theorem complexCoeff_def (L : ℂ →ₗ[ℝ] ℂ) : complexCoeff L = (L 1 - I * L I) / 2 :=
  (rfl)

/-- Every real-linear map of the plane is `z ↦ a z + b conj z`, with `a = complexCoeff L` and
`b = (L 1 + I L I) / 2`. -/
theorem eq_wirtingerPartsCLM (L : ℂ →ₗ[ℝ] ℂ) :
    L = wirtingerPartsCLM (complexCoeff L) ((L 1 + I * L I) / 2) := by
  obtain ⟨a, b, h⟩ := exists_eq_wirtingerPartsCLM (LinearMap.toContinuousLinearMap L)
  rw [← LinearMap.coe_toContinuousLinearMap L, h, complexCoeff_def]
  congr 2
  · simp
    linear_combination ((a - b) / 2) * I_sq
  · simp
    linear_combination (-(a - b) / 2) * I_sq

/-- If `L z = a z + b conj z` has positive determinant, then `|b| < |a|`: the determinant is
`|a|² - |b|²`. -/
theorem normSq_lt_normSq_complexCoeff {L : ℂ →ₗ[ℝ] ℂ} (hL : 0 < L.det) :
    normSq ((L 1 + I * L I) / 2) < normSq (complexCoeff L) := by
  rw [eq_wirtingerPartsCLM L, det_wirtingerPartsCLM] at hL
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
  linarith

theorem complexCoeff_ne_zero {L : ℂ →ₗ[ℝ] ℂ} (hL : 0 < L.det) : complexCoeff L ≠ 0 := by
  intro h
  have h' := normSq_lt_normSq_complexCoeff hL
  rw [h, map_zero] at h'
  exact (normSq_nonneg _).not_gt h'

/-- The Beltrami coefficient `b / a` of a map `L z = a z + b conj z` of positive determinant; it
has norm less than one. -/
def beltramiCoeff (L : ℂ →ₗ[ℝ] ℂ) (hL : 0 < L.det) : Metric.ball (0 : ℂ) 1 :=
  ⟨(L 1 + I * L I) / 2 / complexCoeff L, by
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 (complexCoeff_ne_zero hL)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    exact normSq_lt_normSq_complexCoeff hL⟩

theorem beltramiCoeff_def (L : ℂ →ₗ[ℝ] ℂ) (hL : 0 < L.det) :
    (beltramiCoeff L hL : ℂ) = (L 1 + I * L I) / 2 / complexCoeff L :=
  (rfl)

/-- A map of positive determinant is `z ↦ z + μ conj z`, for its Beltrami coefficient `μ`,
followed by multiplication by its complex coefficient. -/
theorem lmul_complexCoeff_mul_wirtingerPartsCLM_beltramiCoeff {L : ℂ →ₗ[ℝ] ℂ} (hL : 0 < L.det) :
    Algebra.lmul ℝ ℂ (complexCoeff L) * wirtingerPartsCLM 1 (beltramiCoeff L hL : ℂ) = L := by
  refine LinearMap.ext fun z ↦ ?_
  conv_rhs => rw [eq_wirtingerPartsCLM L]
  have ha := complexCoeff_ne_zero hL
  simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply,
    Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', beltramiCoeff_def, smul_eq_mul]
  field_simp

/-- If `L` is `z ↦ a (z + μ conj z)`, then `a` and `μ` are its coefficients. -/
theorem complexCoeff_eq_and_beltramiCoeff_eq {L : ℂ →ₗ[ℝ] ℂ} (hL : 0 < L.det) {a μ : ℂ}
    (h : L = Algebra.lmul ℝ ℂ a * wirtingerPartsCLM 1 μ) :
    complexCoeff L = a ∧ (beltramiCoeff L hL : ℂ) = μ := by
  have h1 : L 1 = a * (1 + μ) := by simp [h]
  have hI : L I = a * (I - μ * I) := by
    rw [h, mul_apply_eq_comp, ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply, conj_I,
      Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', smul_eq_mul, smul_eq_mul]
    ring
  have ha : complexCoeff L = a := by
    rw [complexCoeff_def, h1, hI]
    linear_combination (-(a * (1 - μ)) / 2) * I_sq
  refine ⟨ha, ?_⟩
  have ha0 : a ≠ 0 := by
    rw [← ha]
    exact complexCoeff_ne_zero hL
  rw [beltramiCoeff_def, ha, h1, hI, div_eq_iff ha0]
  linear_combination (a * (1 - μ) / 2) * I_sq

/-- Every nonzero complex number is `exp (-iπλ)` for some `λ ∈ ℂ`. -/
theorem exists_exp_neg_pi_mul_mul_I_eq {a : ℂ} (ha : a ≠ 0) :
    ∃ l : ℂ, exp (-(π : ℂ) * l * I) = a := by
  refine ⟨I * log a / π, ?_⟩
  have h : -(π : ℂ) * (I * log a / π) * I = log a := by
    field_simp
    rw [I_sq]
    ring
  rw [h, exp_log ha]

/-- **Phase lifts exist.** Every real-linear map of `ℂ` of positive determinant has a phase lift. -/
theorem exists_isPhaseLift {L : ℂ →ₗ[ℝ] ℂ} (hL : 0 < L.det) :
    ∃ f : CircleDeg1Lift, IsPhaseLift L f := by
  obtain ⟨l, hl⟩ := exists_exp_neg_pi_mul_mul_I_eq (complexCoeff_ne_zero hL)
  have h := (isPhaseLift_lmul_exp l).mul (isPhaseLift_beltramiLift (beltramiCoeff L hL))
  rw [hl, lmul_complexCoeff_mul_wirtingerPartsCLM_beltramiCoeff hL] at h
  exact ⟨_, h⟩

end TauCeti
