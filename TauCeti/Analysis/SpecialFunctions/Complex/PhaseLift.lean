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
import TauCeti.Dynamics.Circle.RotationNumber.Displacement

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

## Main statements

* `TauCeti.IsPhaseLift.mul`, `TauCeti.isPhaseLift_one`: phase lifts compose, and the identity
  lifts the identity.
* `TauCeti.isPhaseLift_iff`: the ray condition alone makes a `CircleDeg1Lift` a phase lift; it is
  then strictly increasing.
* `TauCeti.IsPhaseLift.injective`, `TauCeti.injective_of_exists_pos_mul_exp`: a map with a phase
  lift is injective.
* `TauCeti.IsPhaseLift.surjective`, `TauCeti.IsPhaseLift.continuous`: a phase lift is onto and
  continuous.
* `TauCeti.IsPhaseLift.inv`: the inverse of a phase lift lifts a left inverse of the map.
* `TauCeti.isPhaseLift_one_iff`: the phase lifts of the identity are the translations by even
  integers.
* `TauCeti.isPhaseLift_lmul_exp`: multiplication by `exp (-iπλ)` has the phase lift
  `φ ↦ φ - Re λ`.
* `TauCeti.isPhaseLift_beltramiLift`: for `‖μ‖ < 1`, the map `z ↦ z + μ conj z` has the phase lift
  `φ ↦ φ + arg (1 + μ exp (-2πiφ)) / π`.
* `TauCeti.exists_isPhaseLift`: every real-linear map of positive determinant has a phase lift,
  through its coefficients `a` and `μ = b / a` (`LinearMap.complexCoeff`,
  `LinearMap.beltramiCoeff`).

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

/-- A real-linear map of `ℂ` that sends the ray of each phase `φ` into the ray of a phase `f φ` is
injective: it vanishes at no point of the unit circle. -/
theorem injective_of_exists_pos_mul_exp {L : ℂ →ₗ[ℝ] ℂ} {f : ℝ → ℝ}
    (h : ∀ φ : ℝ, ∃ m : ℝ, 0 < m ∧ L (exp (↑(π * φ) * I)) = m * exp (↑(π * f φ) * I)) :
    Function.Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun z hz ↦ by_contra fun hz0 ↦ ?_
  obtain ⟨r, hr, φ, rfl⟩ := exists_pos_mul_exp_eq hz0
  obtain ⟨m, hm, hLφ⟩ := h φ
  rw [← real_smul, map_smul, hLφ, real_smul] at hz
  simp [hr.ne', hm.ne', Complex.exp_ne_zero] at hz

/-- The ray condition alone makes `f` a phase lift of `L`: a `CircleDeg1Lift` that sends the phase
of each ray to a phase of its image under `L` is strictly increasing. -/
theorem isPhaseLift_iff {L : ℂ →ₗ[ℝ] ℂ} {f : CircleDeg1Lift} :
    IsPhaseLift L f ↔
      ∀ φ : ℝ, ∃ m : ℝ, 0 < m ∧ L (exp (↑(π * φ) * I)) = m * exp (↑(π * f φ) * I) := by
  refine ⟨fun h ↦ h.exists_pos_mul_exp, fun h ↦ ⟨f.monotone.strictMono_of_injective ?_, h⟩⟩
  intro a b hab
  obtain ⟨m, hm, ha⟩ := h a
  obtain ⟨m', hm', hb⟩ := h b
  -- `L` sends `m' exp (iπa)` and `m exp (iπb)` to the same point, so they are equal.
  have hL : L ((m' : ℝ) • exp (↑(π * a) * I)) = L ((m : ℝ) • exp (↑(π * b) * I)) := by
    rw [map_smul, map_smul, ha, hb, hab]
    simp only [real_smul]
    ring
  obtain ⟨n, hn⟩ := exists_int_eq_add_of_ofReal_mul_exp_eq hm' hm
    (by simpa only [real_smul] using injective_of_exists_pos_mul_exp h hL)
  -- Then `f a = f b + 2n`, so `f a = f b` forces `n = 0`.
  have h2n := f.map_add_int b (2 * n)
  push_cast at h2n
  rw [← hn, hab] at h2n
  linarith

namespace IsPhaseLift

variable {L M : ℂ →ₗ[ℝ] ℂ} {f g : CircleDeg1Lift}

/-- A map with a phase lift is injective: it vanishes at no point of the unit circle. -/
theorem injective (h : IsPhaseLift L f) : Function.Injective L :=
  injective_of_exists_pos_mul_exp h.exists_pos_mul_exp

/-- A phase lift is onto. -/
theorem surjective (h : IsPhaseLift L f) : Function.Surjective f := by
  intro ψ
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 h.injective (exp (↑(π * ψ) * I))
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact Complex.exp_ne_zero (↑(π * ψ) * I) (by simpa using hz.symm)
  obtain ⟨r, hr, φ, rfl⟩ := exists_pos_mul_exp_eq hz0
  obtain ⟨m, hm, hLφ⟩ := h.exists_pos_mul_exp φ
  have hrL : L (↑r * exp (↑(π * φ) * I)) = ↑r * L (exp (↑(π * φ) * I)) := by
    simpa using L.map_smul r (exp (↑(π * φ) * I))
  obtain ⟨n, hn⟩ := exists_int_eq_add_of_ofReal_mul_exp_eq (a := f φ) (b := ψ)
    (mul_pos hr hm) one_pos
    (by rw [ofReal_mul, ofReal_one]; linear_combination hz - hrL - (r : ℂ) * hLφ)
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
    calc (L * M) (exp (↑(π * φ) * I)) = m • L (exp (↑(π * g φ) * I)) := by
          rw [mul_apply_eq_comp, hMφ, ← real_smul, map_smul]
      _ = ↑(m * m') * exp (↑(π * (f * g) φ) * I) := by
          rw [hLφ, real_smul, CircleDeg1Lift.mul_apply]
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
    rw [hM, ofReal_inv, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hm.ne')]

end IsPhaseLift

/-- The identity lift is a phase lift of the identity. -/
theorem isPhaseLift_one : IsPhaseLift 1 1 where
  strictMono := strictMono_id
  exists_pos_mul_exp φ := ⟨1, one_pos, by simp⟩

/-- The phase lifts of the identity are the translations by even integers. -/
theorem isPhaseLift_one_iff {f : CircleDeg1Lift} :
    IsPhaseLift 1 f ↔
      ∃ n : ℤ, f = CircleDeg1Lift.translate (Multiplicative.ofAdd (2 * n : ℝ)) := by
  constructor
  · intro h
    -- At each phase, `f φ - φ` is an even integer.
    have hint (φ : ℝ) : (f φ - φ) / 2 ∈ Set.range ((↑) : ℤ → ℝ) := by
      obtain ⟨m, hm, hφ⟩ := h.exists_pos_mul_exp φ
      obtain ⟨n, hn⟩ := exists_int_eq_add_of_ofReal_mul_exp_eq one_pos hm (by simpa using hφ)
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
    refine ⟨CircleDeg1Lift.strictMono_translate _, fun φ ↦ ⟨1, one_pos, ?_⟩⟩
    rw [CircleDeg1Lift.translate_apply, one_apply_eq_self, ofReal_one, one_mul,
      exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩

/-- Multiplication by `exp (-iπλ)` has the phase lift `φ ↦ φ - Re λ`. -/
theorem isPhaseLift_lmul_exp (l : ℂ) :
    IsPhaseLift (Algebra.lmul ℝ ℂ (exp (-(π : ℂ) * l * I)))
      (CircleDeg1Lift.translate (Multiplicative.ofAdd (-l.re))) where
  strictMono := CircleDeg1Lift.strictMono_translate _
  exists_pos_mul_exp φ := by
    refine ⟨Real.exp (π * l.im), Real.exp_pos _, ?_⟩
    rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    apply Complex.ext
    · simp
    · simp
      ring

/-! ### Existence of phase lifts -/

/-- For `‖c‖ < 1`, the phase `φ + arg (1 + c exp (-2πiφ)) / π` of `exp (iπφ) + c exp (-iπφ)` is
strictly increasing in `φ`. -/
private theorem strictMono_add_arg_div_pi {c : ℂ} (hc : ‖c‖ < 1) :
    StrictMono fun φ : ℝ ↦ φ + arg (1 + c * exp (↑(-(2 * π * φ)) * I)) / π := by
  refine strictMono_of_deriv_pos fun φ ↦ ?_
  set u := c * exp (↑(-(2 * π * φ)) * I) with hu
  have hw : 1 + u ∈ slitPlane := one_add_mul_exp_ofReal_mul_I_mem_slitPlane hc _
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
      exact (norm_mul_exp_ofReal_mul_I c _).trans_lt hc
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
  exact continuous_snd.add (Continuous.div_const (continuousOn_arg.comp_continuous (by fun_prop)
    fun q ↦ one_add_mul_exp_ofReal_mul_I_mem_slitPlane (mem_ball_zero_iff.1 q.1.property) _) _)

/-- `beltramiLift μ` is a phase lift of `z ↦ z + μ conj z`. -/
theorem isPhaseLift_beltramiLift (μ : Metric.ball (0 : ℂ) 1) :
    IsPhaseLift (wirtingerPartsCLM 1 (μ : ℂ)) (beltramiLift μ) where
  strictMono := strictMono_add_arg_div_pi (mem_ball_zero_iff.1 μ.property)
  exists_pos_mul_exp φ := by
    set w := 1 + (μ : ℂ) * exp (↑(-(2 * π * φ)) * I) with hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero
      (one_add_mul_exp_ofReal_mul_I_mem_slitPlane (mem_ball_zero_iff.1 μ.property) _)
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
    rw [ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply, hphase, Complex.exp_add, hconj]
    simp only [smul_eq_mul]
    linear_combination -exp (↑(π * φ) * I) * (hw + norm_mul_exp_arg_mul_I w)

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
  obtain ⟨l, hl⟩ := exists_exp_neg_pi_mul_mul_I_eq (L.complexCoeff_ne_zero hL)
  have h := (isPhaseLift_lmul_exp l).mul (isPhaseLift_beltramiLift (L.beltramiCoeff hL))
  rw [hl, L.lmul_complexCoeff_mul_wirtingerPartsCLM_beltramiCoeff hL] at h
  exact ⟨_, h⟩

end TauCeti
