/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.DiscontinuousTimeStep
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.RingTheory.PowerSeries.Exp.Trunc

/-!
# The discrete adjoint of a scalar discontinuous Galerkin step

For polynomial degree at most m, the discrete adjoint represents evaluation at the
right endpoint in the upwind form. When a reaction load is orthogonal to degrees
less than m, the squared outgoing value is bounded by the squared incoming value
plus a constant times z^(2m+1) times the squared integral norm of the load.
Here 0 < z ≤ 1 is the scaled reaction parameter.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed.,
  Springer, 2006, Theorem 12.3, pp. 211–213, for the adjoint and orthogonality argument.
* The scalar upwind form used here comes from the prior formalization
  [lean-NASC](https://github.com/bjbraams/lean-NASC) in
  NASC/TimeDependentGalerkin/DiscontinuousTime.lean.
-/

public section

noncomputable section

open Polynomial MeasureTheory Set
open PowerSeries (trunc rescale)

namespace TauCeti

/-- For 0 ≤ z ≤ 1 and degree bound m + 1 with m > 0, the adjoint polynomial representing
right endpoint evaluation has squared left endpoint value at most 1 - z / 2. -/
theorem sq_eval_zero_le_of_forall_dgHeatForm_eq_eval_one {m : ℕ} (hm : 0 < m)
    {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) (Q : degreeLT ℝ (m + 1))
    (hQ : ∀ p : degreeLT ℝ (m + 1), dgHeatForm z p Q = (p : ℝ[X]).eval 1) :
    (Q : ℝ[X]).eval 0 ^ 2 ≤ 1 - z / 2 := by
  -- The trial polynomial X bounds the integral norm of the adjoint from below.
  let Xq : degreeLT ℝ (m + 1) :=
    ⟨X, mem_degreeLT_succ_iff_natDegree_le.2 (by simpa using Nat.succ_le_of_lt hm)⟩
  have hone := hQ Xq
  simp only [Xq, dgHeatForm_apply, derivative_X, eval_one, eval_X, zero_mul, add_zero] at hone
  have hc : Continuous (fun t : ℝ ↦ 1 + z * t) := by fun_prop
  have hCS := sq_intervalIntegral_mul_le (μ := volume) (a := 0) (b := 1) zero_le_one
    (hc.memLp_restrict_Ioc (p := 2)) ((Q : ℝ[X]).continuous.memLp_restrict_Ioc (p := 2))
  rw [hone, one_pow] at hCS
  have hfour : (∫ t in (0 : ℝ)..1, (1 + z * t) ^ 2) ≤ 4 := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, (4 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one ((hc.pow 2).intervalIntegrable 0 1)
          intervalIntegrable_const fun t ht ↦ by
          have ht' := mul_le_of_le_one_right hz ht.2
          have hpt : 1 + z * t ≤ 2 := by linarith
          have hnon : 0 ≤ 1 + z * t := by linarith [mul_nonneg hz ht.1]
          simpa only [Pi.pow_apply] using
            (pow_le_pow_left₀ hnon hpt 2).trans_eq (by norm_num : (2 : ℝ) ^ 2 = 4)
      _ = _ := by simp
  have hnon := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (f := fun t ↦ (Q : ℝ[X]).eval t ^ 2) fun _ _ ↦ sq_nonneg _
  have hmass := hCS.trans (mul_le_mul_of_nonneg_right hfour hnon)
  have henergy := hQ Q
  rw [dgHeatForm_self] at henergy
  nlinarith only [henergy, sq_nonneg ((Q : ℝ[X]).eval 1 - 1),
    mul_le_mul_of_nonneg_left hmass hz]

/-- In the upwind form, the scaled difference between the discrete adjoint and any
test polynomial has self-pairing equal to the integral of that difference times the
adjoint residual of the test polynomial. -/
theorem dgHeatForm_self_scaled_adjoint_sub {q : ℕ} {z : ℝ} (Q : degreeLT ℝ q)
    (hQ : ∀ p : degreeLT ℝ q, dgHeatForm z p Q = (p : ℝ[X]).eval 1)
    (T : degreeLT ℝ q) :
    let E : ℝ[X] := (T : ℝ[X]).eval 1 • (Q : ℝ[X]) - T
    dgHeatForm z E E =
      ∫ t in (0 : ℝ)..1, E.eval t * ((T : ℝ[X]).derivative.eval t - z * (T : ℝ[X]).eval t) := by
  dsimp only
  let E : degreeLT ℝ q := (T : ℝ[X]).eval 1 • Q - T
  have h := hQ E
  rw [Submodule.coe_sub, Submodule.coe_smul] at h
  have hparts := dgHeatForm_eq_eval_one_sub_integral z (E : ℝ[X]) (T : ℝ[X])
  simp only [E, Submodule.coe_sub, Submodule.coe_smul] at hparts
  let B := dgHeatForm z (E : ℝ[X])
  have hlin : B ((T : ℝ[X]).eval 1 • (Q : ℝ[X]) - T) =
      (T : ℝ[X]).eval 1 * B Q - B T := by
    simp only [map_sub, map_smul, smul_eq_mul]
  calc
    _ = (T : ℝ[X]).eval 1 * B Q - B T := by
      simpa only [B, E, Submodule.coe_sub, Submodule.coe_smul] using hlin
    _ = _ := by
      simp only [B, E, Submodule.coe_sub, Submodule.coe_smul]
      rw [h, hparts]
      ring

/-- The scaled difference between the discrete adjoint and the exponential Taylor polynomial
has squared integral norm at most z^(2m) for positive z and degree bound m + 1. -/
private theorem integral_sq_adjoint_taylor_error_le {m : ℕ} {z : ℝ} (hz : 0 < z)
    (Q : degreeLT ℝ (m + 1))
    (hQ : ∀ p : degreeLT ℝ (m + 1), dgHeatForm z p Q = (p : ℝ[X]).eval 1) :
    let T := trunc (m + 1) (rescale z (PowerSeries.exp ℝ))
    (∫ t in (0 : ℝ)..1, (T.eval 1 * (Q : ℝ[X]).eval t - T.eval t) ^ 2) ≤ z ^ (2 * m) := by
  dsimp only
  let T := trunc (m + 1) (rescale z (PowerSeries.exp ℝ))
  let E := T.eval 1 • (Q : ℝ[X]) - T
  let R := fun t ↦ (T.derivative.eval t - z * T.eval t) / z
  have hT : T ∈ degreeLT ℝ (m + 1) :=
    (mem_degreeLT_iff_natDegree_lt (Nat.succ_ne_zero m)).2 (PowerSeries.natDegree_trunc_lt _ _)
  have hB := dgHeatForm_self_scaled_adjoint_sub Q hQ ⟨T, hT⟩
  have hscale : z * (∫ t in (0 : ℝ)..1, E.eval t * R t) =
      ∫ t in (0 : ℝ)..1, E.eval t * (T.derivative.eval t - z * T.eval t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [R]
    field_simp
  have hBE : dgHeatForm z E E = z * ∫ t in (0 : ℝ)..1, E.eval t * R t := by
    rw [hscale]
    simpa only [E] using hB
  have hR : Continuous R := by dsimp only [R]; fun_prop
  have hRbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |R t| ≤ z ^ m := by
    simp only [R, abs_div, abs_of_pos hz]
    rw [div_le_iff₀ hz, ← pow_succ]
    simpa only [T, abs_of_pos hz] using
      abs_eval_derivative_sub_mul_eval_trunc_rescale_exp_le z
        ((abs_of_nonneg ht.1).trans_le ht.2) m
  have hR₂ : (∫ t in (0 : ℝ)..1, R t ^ 2) ≤ z ^ (2 * m) := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, (z ^ m) ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one ((hR.pow 2).intervalIntegrable 0 1)
          intervalIntegrable_const fun t ht ↦
            (sq_abs (R t)).symm.trans_le
              (pow_le_pow_left₀ (abs_nonneg _) (hRbound t ht) 2)
      _ = _ := by simp [← pow_mul, Nat.mul_comm m]
  have hCS := sq_intervalIntegral_mul_le (μ := volume) (a := 0) (b := 1) zero_le_one
    (E.continuous.memLp_restrict_Ioc (p := 2)) (hR.memLp_restrict_Ioc (p := 2))
  rw [dgHeatForm_self] at hBE
  set I := (∫ t in (0 : ℝ)..1, E.eval t ^ 2)
  have hlin : I ≤ ∫ t in (0 : ℝ)..1, E.eval t * R t := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [hBE, sq_nonneg (E.eval 0), sq_nonneg (E.eval 1)]
  have hbound : I ≤ z ^ (2 * m) := by
    by_cases hI : 0 < I
    · apply le_of_mul_le_mul_left _ hI
      calc
        I * I = I ^ 2 := (pow_two _).symm
        _ ≤ _ := (pow_le_pow_left₀ hI.le hlin 2).trans
          (hCS.trans (mul_le_mul_of_nonneg_left hR₂ hI.le))
    · exact (le_of_not_gt hI).trans (by positivity)
  simpa only [I, E, eval_sub, eval_smul, smul_eq_mul] using hbound

/-- For positive z, the squared integral distance from the scaled discrete adjoint
to the exponential Taylor polynomial of degree less than m is at most 4 z^(2m). -/
private theorem integral_sq_adjoint_sub_trunc_le {m : ℕ} {z : ℝ} (hz : 0 < z)
    (Q : degreeLT ℝ (m + 1))
    (hQ : ∀ p : degreeLT ℝ (m + 1), dgHeatForm z p Q = (p : ℝ[X]).eval 1) :
    let F := rescale z (PowerSeries.exp ℝ)
    let T := trunc (m + 1) F
    ∫ t in (0 : ℝ)..1, (T.eval 1 * (Q : ℝ[X]).eval t - (trunc m F).eval t) ^ 2 ≤
      4 * z ^ (2 * m) := by
  intro F T
  let L := trunc m F
  let e := fun t ↦ T.eval 1 * (Q : ℝ[X]).eval t - L.eval t
  have hT := integral_sq_adjoint_taylor_error_le hz Q hQ
  have he : Continuous e := by dsimp only [e]; fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      e t ^ 2 ≤ 2 * ((T.eval 1 * (Q : ℝ[X]).eval t - T.eval t) ^ 2 + z ^ (2 * m)) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_eval_trunc_succ_sub_trunc_rescale_exp_le z m
      ((abs_of_nonneg ht.1).trans_le ht.2)) 2
    rw [sq_abs, abs_of_pos hz, ← pow_mul, Nat.mul_comm m] at h
    calc
      e t ^ 2 = ((T.eval 1 * (Q : ℝ[X]).eval t - T.eval t) + (T.eval t - L.eval t)) ^ 2 := by
        dsimp only [e]
        ring
      _ ≤ _ := add_sq_le
      _ ≤ _ := by gcongr
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((he.pow 2).intervalIntegrable 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1) hpoint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const] at h
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, Pi.pow_apply] at h
  dsimp only [F, T] at h
  dsimp only at hT
  linarith only [h, hT]

/-- Against a square-integrable load orthogonal to all degrees less than m, the adjoint
polynomial for positive z has squared pairing at most 4 z^(2m) times the squared integral
norm of the load. -/
theorem sq_integral_mul_eval_le_of_forall_dgHeatForm_eq_eval_one {m : ℕ}
    {z : ℝ} (hz : 0 < z) (Q : degreeLT ℝ (m + 1))
    (hQ : ∀ p : degreeLT ℝ (m + 1), dgHeatForm z p Q = (p : ℝ[X]).eval 1)
    {d : ℝ → ℝ} (hd : MemLp d 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (horth : ∀ p ∈ degreeLT ℝ m, ∫ t in (0 : ℝ)..1, d t * p.eval t = 0) :
    (∫ t in (0 : ℝ)..1, d t * (Q : ℝ[X]).eval t) ^ 2 ≤
      4 * z ^ (2 * m) * ∫ t in (0 : ℝ)..1, d t ^ 2 := by
  let F := rescale z (PowerSeries.exp ℝ)
  let T := trunc (m + 1) F
  let L := trunc m F
  let e := fun t ↦ T.eval 1 * (Q : ℝ[X]).eval t - L.eval t
  have hL : L ∈ degreeLT ℝ m := by
    cases m with
    | zero => simp [L]
    | succ n =>
      exact (mem_degreeLT_iff_natDegree_lt (Nat.succ_ne_zero n)).2
        (PowerSeries.natDegree_trunc_lt _ _)
  have he : Continuous e := by dsimp only [e]; fun_prop
  have hsplit : (∫ t in (0 : ℝ)..1, e t ^ 2) ≤ 4 * z ^ (2 * m) :=
    integral_sq_adjoint_sub_trunc_le hz Q hQ
  have hpair : (∫ t in (0 : ℝ)..1, d t * e t) =
      T.eval 1 * ∫ t in (0 : ℝ)..1, d t * (Q : ℝ[X]).eval t := by
    have hInt (p : ℝ[X]) : IntervalIntegrable (fun t ↦ d t * p.eval t) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn]
      exact (hd.integrable_mul (p.continuous.memLp_restrict_Ioc (p := 2))).congr
        (Filter.Eventually.of_forall fun t ↦ Pi.mul_apply d p.eval t)
    rw [intervalIntegral.integral_congr (g := fun t ↦
      T.eval 1 * (d t * (Q : ℝ[X]).eval t) - d t * L.eval t) (fun t _ ↦ by dsimp only [e]; ring),
      intervalIntegral.integral_sub ((hInt Q).const_mul _) (hInt L)]
    simp only [intervalIntegral.integral_const_mul, horth L hL, sub_zero]
  have hp : 1 ≤ T.eval 1 := one_le_eval_trunc_rescale_exp (by simpa using hz.le) m
  have hCS := sq_intervalIntegral_mul_le (μ := volume) (a := 0) (b := 1) zero_le_one
    hd (he.memLp_restrict_Ioc (p := 2))
  calc
    _ ≤ (T.eval 1 * ∫ t in (0 : ℝ)..1, d t * (Q : ℝ[X]).eval t) ^ 2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hp)
    _ ≤ _ := by
      rw [← hpair]
      calc
        _ ≤ _ := hCS
        _ ≤ _ := by
          rw [mul_comm (4 * z ^ (2 * m))]
          exact mul_le_mul_of_nonneg_left hsplit
            (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)

/-- For degree at most m with m > 0, scaled reaction parameter 0 < z ≤ 1, and a
square-integrable reaction load orthogonal to polynomials of degree less than m, the squared
outgoing value is at most the squared incoming value plus 8 z^(2m+1) times the squared
integral norm of the load. -/
theorem sq_eval_one_le_of_dgHeatForm_eq_orthogonal {m : ℕ} (hm : 0 < m)
    {z x : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) (W : degreeLT ℝ (m + 1))
    {d : ℝ → ℝ} (hd : MemLp d 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (horth : ∀ p ∈ degreeLT ℝ m, ∫ t in (0 : ℝ)..1, d t * p.eval t = 0)
    (hW : ∀ p : degreeLT ℝ (m + 1),
      dgHeatForm z W p = x * (p : ℝ[X]).eval 0 + z * ∫ t in (0 : ℝ)..1, d t * (p : ℝ[X]).eval t) :
    (W : ℝ[X]).eval 1 ^ 2 ≤ x ^ 2 + 8 * z ^ (2 * m + 1) * ∫ t in (0 : ℝ)..1, d t ^ 2 := by
  obtain ⟨Q, hQ, _⟩ := existsUnique_forall_dgHeatForm_flip_eq hz.le
    ((leval 1).comp (degreeLT ℝ (m + 1)).subtype)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, leval_apply] at hQ
  have hgap := sq_eval_zero_le_of_forall_dgHeatForm_eq_eval_one hm hz.le hz₁ Q hQ
  have hload := sq_integral_mul_eval_le_of_forall_dgHeatForm_eq_eval_one hz Q hQ hd horth
  have heq := (hQ W).symm.trans (hW Q)
  set r := (Q : ℝ[X]).eval 0
  set J := (∫ t in (0 : ℝ)..1, d t * (Q : ℝ[X]).eval t)
  set I := (∫ t in (0 : ℝ)..1, d t ^ 2)
  rw [heq, pow_succ z]
  -- Weighted Cauchy–Schwarz for the incoming value and the load pairing.
  nlinarith only [mul_le_mul_of_nonneg_left hload (by positivity : 0 ≤ 2 * z),
    mul_nonneg hz.le (sq_nonneg (x - 2 * r * J)),
    mul_nonneg (sub_nonneg.2 hgap) (by positivity : 0 ≤ x ^ 2 + 2 * z * J ^ 2)]

end TauCeti
