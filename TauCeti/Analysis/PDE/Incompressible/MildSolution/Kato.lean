/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.ODE.WeaklySingular.Quadratic
import TauCeti.Analysis.PDE.HeatKernel.OffDiagonal

/-!
# Kato's theorem on mild solutions of the Navier–Stokes equations

Let `E` be a real inner product space of finite dimension `d ≥ 1`. The norm of `L^d(E; E)` is
invariant under the scaling of the Navier–Stokes equations. This file proves Kato's theorem for
initial data `u₀ ∈ L^d`: mild solutions exist locally in time, they exist on `[0, T]` for every
`T` when `‖u₀‖_d ≤ c ν`, and they are unique in the class of paths `u : (0, T] → L^{2d}` that are
continuous and satisfy `t^(1/4) ‖u(t)‖_{2d} → 0` as `t → 0⁺`. Such a solution is also continuous
from `[0, T]` to `L^d` and takes the value `u₀` at `t = 0`. For `d = 3` this is the theorem in `L³`
with the auxiliary space `L⁶`.

In the statements `p` is the exponent `d`, given by `(finrank ℝ E : ℝ≥0∞) = p`, and `r` is the
exponent `2d`, given by `ENNReal.HolderTriple r r p`, that is `1/r + 1/r = 1/p`. The class is
expressed by the single condition that `t ↦ t^(1/4) • u(t)` is continuous on `[0, T]`. Since
`0^(1/4) = 0`, this is continuity on `(0, T]` together with the limit at `0`. The datum `u₀` is
not assumed to be solenoidal: the integral equation makes sense for every `u₀ ∈ L^d`.

The weight `t^(1/4)` comes from the heat semigroup, which maps `L^d` to `L^{2d}` with norm
`(4πνt)^(-1/4)`. The operator `e^{νtΔ} ℙ div` maps `L^d` to `L^{2d}` with norm at most
`C (νt)^(-3/4)`, and `L^d` to `L^d` with norm at most `C (νt)^(-1/2)`. If `u` and `v` are in the
class, then `‖(u ⊗ v)(s)‖_d` is at most a multiple of `s^(-1/2)`, so the two Duhamel integrals are
weakly singular and scale invariant, and the abstract theory of
`TauCeti.Analysis.ODE.WeaklySingular.Quadratic` applies.

## Main results

* `TauCeti.exists_norm_oseenDuhamel_le`: the bilinear estimates in `L^{2d}` and `L^d`, with the
  constants `C ν^(-3/4)` and `C ν^(-1/2)`.
* `TauCeti.exists_isNavierStokesMildSolution`: local existence.
* `TauCeti.exists_isNavierStokesMildSolution_of_norm_le`: existence on `[0, T]` for every `T` for
  small data.
* `TauCeti.IsNavierStokesMildSolution.eqOn`: uniqueness.
* `TauCeti.IsNavierStokesMildSolution.exists_continuousOn`: continuity into `L^d` up to the initial
  time.

## References

* T. Kato, *Strong `Lᵖ`-solutions of the Navier–Stokes equation in `ℝᵐ`, with applications to weak
  solutions*, Math. Z. 187 (1984), 471–480.
* P. G. Lemarié-Rieusset, *The Navier–Stokes Problem in the 21st Century*, 2nd ed., CRC Press,
  2023, Theorem 7.5.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderTriple r r p] {ν T t : ℝ}

/-! ### Exponents and operator bounds -/

omit [Fact (1 ≤ r)] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- For `p = d` and `r = 2d` the exponent `(d/2)(1/p - 1/r)` is `1/4`. -/
private theorem finrank_div_two_mul_sub (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) :
    (Module.finrank ℝ E : ℝ) / 2 * (1 / p.toReal - 1 / r.toReal) = 1 / 4 := by
  have hp : p.toReal = Module.finrank ℝ E := by rw [← hd, ENNReal.toReal_natCast]
  have hp₀ : p.toReal ≠ 0 :=
    (ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      (hd ▸ ENNReal.natCast_ne_top _)).ne'
  have hpinv : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr : r.toReal⁻¹ + r.toReal⁻¹ = p.toReal⁻¹ := by
    have h := ENNReal.HolderTriple.inv_add_inv_eq_inv r r p
    have hrinv : r⁻¹ ≠ ∞ := ne_top_of_le_ne_top hpinv (h ▸ le_self_add)
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_add hrinv hrinv, h]
  rw [← hp, one_div, one_div, show r.toReal⁻¹ = p.toReal⁻¹ / 2 by linarith]
  field_simp
  norm_num

omit [Fact (1 ≤ p)] [Fact (1 ≤ r)] in
/-- If `1/p = 2/r` and `p < ∞`, then `r < ∞`. -/
private theorem ne_top_of_holderTriple (hp : p ≠ ∞) : r ≠ ∞ := by
  rintro rfl
  have h := ENNReal.HolderTriple.inv_add_inv_eq_inv ∞ ∞ p
  rw [ENNReal.inv_top, add_zero] at h
  exact hp (ENNReal.inv_eq_zero.1 h.symm)

variable (E p r) in
/-- The operator bounds that drive the two Duhamel estimates, with one constant. -/
private theorem exists_norm_oseenConvolutionL_mul_le (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ t, 0 < t →
      ‖oseenConvolutionL (E := E) (ENNReal.HolderTriple.le r r p) (ν * t)‖ ≤
          C * ν ^ (-(3 / 4) : ℝ) * t ^ (-(1 - 1 / 4) : ℝ) ∧
      ‖oseenConvolutionL (E := E) (le_refl p) (ν * t)‖ ≤
          C * ν ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionL_le E
  refine ⟨C, hC, fun ν hν t ht ↦ ⟨?_, ?_⟩⟩
  · refine (hb (mul_pos hν ht) (ENNReal.HolderTriple.le r r p)).trans_eq ?_
    rw [finrank_div_two_mul_sub hd, Real.mul_rpow hν.le ht.le, mul_assoc]
    norm_num
  · refine (hb (mul_pos hν ht) (le_refl p)).trans_eq ?_
    rw [sub_self, mul_zero, sub_zero, Real.mul_rpow hν.le ht.le, mul_assoc]

omit [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p] in
/-- The Oseen convolution with viscosity is strongly continuous at positive times. -/
private theorem continuousOn_oseenConvolutionL_mul_apply {q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) (hq : q ≠ ∞) (hν : 0 < ν)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) :
    ContinuousOn (fun t ↦ oseenConvolutionL hpq (ν * t) F) (Ioi 0) :=
  ((continuousOn_oseenConvolutionL hpq hq).comp (by fun_prop) fun _ ht ↦
    mul_pos hν ht).clm_apply continuousOn_const

/-! ### The bilinear estimates -/

variable (E p r) in
/-- **The bilinear estimates in Kato's class.** Let `p = d` and `r = 2d`, where `d` is the dimension
of `E`. There is a constant `C`, independent of `ν`, `t`, `u` and `v`, such that, if
`s^(1/4) ‖u(s)‖_r ≤ M` and `s^(1/4) ‖v(s)‖_r ≤ N` for `0 ≤ s ≤ t`, the Duhamel term
`D(t) = ∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u ⊗ v)(s) ds` satisfies
`t^(1/4) ‖D(t)‖_r ≤ C ν^(-3/4) M N` and `‖D(t)‖_p ≤ C ν^(-1/2) M N`. -/
theorem exists_norm_oseenDuhamel_le (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ν t : ℝ⦄, 0 < ν → 0 ≤ t →
      ∀ ⦃u v : ℝ → Lp E r (volume : Measure E)⦄ ⦃M N : ℝ⦄,
        (∀ s ∈ Icc 0 t, ‖s ^ (1 / 4 : ℝ) • u s‖ ≤ M) →
        (∀ s ∈ Icc 0 t, ‖s ^ (1 / 4 : ℝ) • v s‖ ≤ N) →
          ‖t ^ (1 / 4 : ℝ) • oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u v t‖ ≤
              C * ν ^ (-(3 / 4) : ℝ) * M * N ∧
          ‖oseenDuhamel (le_refl p) ν u v t‖ ≤ C * ν ^ (-(1 / 2) : ℝ) * M * N := by
  obtain ⟨C, hC, hS⟩ := exists_norm_oseenConvolutionL_mul_le E p r hd
  have hβ₁ : 0 < beta (1 - 2 * (1 / 4)) (1 / 4) := beta_pos (by norm_num) (by norm_num)
  have hβ₂ : 0 < beta (1 - 2 * (1 / 4)) (1 - 1 / 2) := beta_pos (by norm_num) (by norm_num)
  refine ⟨C * (beta (1 - 2 * (1 / 4)) (1 / 4) + beta (1 - 2 * (1 / 4)) (1 - 1 / 2)),
    by positivity, fun ν t hν ht u v M N hM hN ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.2 ht
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0)
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hN 0 h0)
  rw [oseenDuhamel_def, oseenDuhamel_def]
  constructor
  · refine (norm_rpow_smul_integral_clm_apply_bilin_le (X := Lp E r (volume : Measure E))
      (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (B := tensorLpL p) (κ := 1 / 4) (K := 1)
      (S := fun t ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t))
      (by norm_num) (by norm_num) (fun t ht ↦ (hS hν t ht).1) zero_le_one
      (fun x y ↦ by simpa only [one_mul] using norm_tensorLpL_le x y) ht hM hN).trans ?_
    rw [mul_one, mul_right_comm C]
    gcongr
    exact le_add_of_nonneg_right hβ₂.le
  · have h := norm_rpow_smul_integral_clm_apply_le_beta (X := Lp E p (volume : Measure E))
      (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (a := 1 / 2) (b := 2 * (1 / 4))
      (S := fun t ↦ oseenConvolutionL (le_refl p) (ν * t))
      (f := fun s ↦ tensorLpL p (u s) (v s)) (M := M * N)
      (by norm_num) (by norm_num) (fun t ht ↦ (hS hν t ht).2) ht fun s hs ↦ by
        rw [rpow_two_mul_smul_bilin (X := Lp E r (volume : Measure E))
          (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (tensorLpL p) (by norm_num) hs.1]
        exact (norm_tensorLpL_le _ _).trans (mul_le_mul (hM s hs) (hN s hs) (norm_nonneg _) hM₀)
    rw [show (1 / 2 + 2 * (1 / 4) - 1 : ℝ) = 0 by norm_num, Real.rpow_zero, one_smul] at h
    refine h.trans ?_
    rw [mul_right_comm C, ← mul_assoc]
    gcongr
    exact le_add_of_nonneg_left hβ₁.le

/-- In Kato's class the Duhamel term converges in `L^r`, `r = 2d`. -/
theorem intervalIntegrable_oseenDuhamel (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hν : 0 < ν)
    {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 T))
    (hv : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • v s) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * (t - s))
      (tensorLpL p (u s) (v s))) volume 0 t := by
  have hp : p ≠ ∞ := hd ▸ ENNReal.natCast_ne_top _
  obtain ⟨C, -, hS⟩ := exists_norm_oseenConvolutionL_mul_le E p r hd
  exact intervalIntegrable_clm_apply_bilin (X := Lp E r (volume : Measure E))
    (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (B := tensorLpL p) (κ := 1 / 4)
    (S := fun t ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t))
    (by norm_num) (by norm_num)
    (continuousOn_oseenConvolutionL_mul_apply _ (ne_top_of_holderTriple hp) hν)
    (fun t ht ↦ (hS hν t ht).1) hu hv ht

/-- In Kato's class the Duhamel term converges in `L^d`. -/
theorem intervalIntegrable_oseenDuhamel_self (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hν : 0 < ν)
    {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 T))
    (hv : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • v s) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ oseenConvolutionL (le_refl p) (ν * (t - s))
      (tensorLpL p (u s) (v s))) volume 0 t := by
  have hp : p ≠ ∞ := hd ▸ ENNReal.natCast_ne_top _
  obtain ⟨C, -, hS⟩ := exists_norm_oseenConvolutionL_mul_le E p r hd
  exact intervalIntegrable_clm_apply_of_norm_le_rpow (X := Lp E p (volume : Measure E))
    (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (a := 1 / 2)
    (S := fun t ↦ oseenConvolutionL (le_refl p) (ν * t))
    (continuousOn_oseenConvolutionL_mul_apply _ hp hν) (fun t ht ↦ (hS hν t ht).2)
    (continuousOn_rpow_two_mul_smul_bilin (X := Lp E r (volume : Measure E))
      (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (tensorLpL p) (by norm_num) hu hv)
    (by norm_num) (by norm_num) ht

/-- **In Kato's class the Duhamel term is continuous into `L^d`**, up to the initial time. -/
theorem continuousOn_oseenDuhamel_self (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hν : 0 < ν)
    {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 T))
    (hv : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • v s) (Icc 0 T)) :
    ContinuousOn (oseenDuhamel (le_refl p) ν u v) (Icc 0 T) := by
  have hp : p ≠ ∞ := hd ▸ ENNReal.natCast_ne_top _
  obtain ⟨C, -, hS⟩ := exists_norm_oseenConvolutionL_mul_le E p r hd
  have h := continuousOn_rpow_smul_integral_clm_apply (X := Lp E p (volume : Measure E))
    (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (a := 1 / 2)
    (S := fun t ↦ oseenConvolutionL (le_refl p) (ν * t))
    (continuousOn_oseenConvolutionL_mul_apply _ hp hν) (fun t ht ↦ (hS hν t ht).2)
    (continuousOn_rpow_two_mul_smul_bilin (X := Lp E r (volume : Measure E))
      (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (tensorLpL p) (by norm_num) hu hv)
    (by norm_num) (by norm_num) (by norm_num)
  refine h.congr fun t _ ↦ ?_
  dsimp only
  rw [show (1 / 2 + 2 * (1 / 4) - 1 : ℝ) = 0 by norm_num, Real.rpow_zero, one_smul,
    oseenDuhamel_def]

/-! ### The free term -/

/-- The heat flow `e^{νtΔ} u₀` as an element of `Lʳ`, or `0` where it does not lie in `Lʳ`. -/
private def freeTerm (r : ℝ≥0∞) (hp : p ≠ ∞) (ν : ℝ) (u₀ : Lp E p (volume : Measure E)) (t : ℝ) :
    Lp E r (volume : Measure E) :=
  open Classical in
  if h : MemLp ((heatSemigroup hp).realOperator (ν * t) u₀) r volume then h.toLp _ else 0

omit [Fact (1 ≤ r)] in
/-- At positive times the heat flow of a function in `Lᵖ` lies in `Lʳ`. -/
private theorem memLp_realOperator (hp : p ≠ ∞) (hνt : 0 < ν * t)
    (u₀ : Lp E p (volume : Measure E)) :
    MemLp ((heatSemigroup hp).realOperator (ν * t) u₀) r volume := by
  rw [Semigroups.StronglyContinuousSemigroup.realOperator_def]
  exact memLp_heatSemigroup hp (ENNReal.HolderTriple.le r r p) (Real.toNNReal_pos.2 hνt).ne' u₀

omit [Fact (1 ≤ r)] in
/-- At positive times the free term is represented by the heat flow. -/
private theorem coeFn_freeTerm (hp : p ≠ ∞) (hνt : 0 < ν * t)
    (u₀ : Lp E p (volume : Measure E)) :
    freeTerm r hp ν u₀ t =ᵐ[volume] (heatSemigroup hp).realOperator (ν * t) u₀ := by
  rw [freeTerm, dite_eq_left (memLp_realOperator hp hνt u₀)]
  exact MemLp.coeFn_toLp _

/-- The linear estimate in Kato's class: `t^(1/4) ‖e^{νtΔ} u₀‖_{2d} ≤ (4πν)^(-1/4) ‖u₀‖_d`. -/
private theorem norm_rpow_smul_freeTerm_le (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hp : p ≠ ∞)
    (hν : 0 < ν) (u₀ : Lp E p (volume : Measure E)) (ht : 0 ≤ t) :
    ‖t ^ (1 / 4 : ℝ) • freeTerm r hp ν u₀ t‖ ≤ (4 * Real.pi * ν) ^ (-(1 / 4) : ℝ) * ‖u₀‖ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), zero_smul, norm_zero]
    positivity
  have hνt : 0 < ν * t := mul_pos hν ht
  have h := eLpNorm_heatSemigroup_le hp (ENNReal.HolderTriple.le r r p)
    (Real.toNNReal_pos.2 hνt).ne' u₀
  rw [Real.coe_toNNReal _ hνt.le, neg_div, neg_mul, finrank_div_two_mul_sub hd,
    ← Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ← Semigroups.StronglyContinuousSemigroup.realOperator_def] at h
  have h' : ‖freeTerm r hp ν u₀ t‖ ≤ (4 * Real.pi * (ν * t)) ^ (-(1 / 4) : ℝ) * ‖u₀‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_freeTerm hp hνt u₀), Lp.norm_def,
      ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (4 * Real.pi * (ν * t)) ^ (-(1 / 4) : ℝ)),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u₀)) h
  rw [norm_smul_of_nonneg (by positivity)]
  calc t ^ (1 / 4 : ℝ) * ‖freeTerm r hp ν u₀ t‖
      ≤ t ^ (1 / 4 : ℝ) * ((4 * Real.pi * (ν * t)) ^ (-(1 / 4) : ℝ) * ‖u₀‖) := by gcongr
    _ = _ := by
      rw [← mul_assoc (4 * Real.pi), Real.mul_rpow (by positivity) ht.le, Real.rpow_neg ht.le]
      field_simp

/-- At a positive time the free term is continuous: it is the orbit, under the heat semigroup on
`Lʳ`, of its value at an earlier positive time. -/
private theorem continuousAt_freeTerm (hp : p ≠ ∞) (hν : 0 < ν)
    (u₀ : Lp E p (volume : Measure E)) (ht : 0 < t) :
    ContinuousAt (freeTerm r hp ν u₀) t := by
  have hr : r ≠ ∞ := ne_top_of_holderTriple hp
  have ha : 0 < ν * (t / 2) := mul_pos hν (half_pos ht)
  have hcont : Continuous fun s ↦ (heatSemigroup hr).realOperator (ν * (s - t / 2))
      (freeTerm r hp ν u₀ (t / 2)) :=
    ((heatSemigroup hr).continuous_realOperator_apply _).comp (by fun_prop)
  refine hcont.continuousAt.congr ?_
  filter_upwards [lt_mem_nhds (half_lt_self ht)] with s hs
  have hs' : 0 < ν * (s - t / 2) := mul_pos hν (sub_pos.2 hs)
  have hsν : (ν * (s - t / 2)).toNNReal ≠ 0 := (Real.toNNReal_pos.2 hs').ne'
  have hadd : (heatSemigroup hp).realOperator (ν * s) u₀ =
      heatSemigroup hp (ν * (s - t / 2)).toNNReal
        ((heatSemigroup hp).realOperator (ν * (t / 2)) u₀) := by
    rw [show ν * s = ν * (s - t / 2) + ν * (t / 2) by ring,
      Semigroups.StronglyContinuousSemigroup.realOperator_add_apply _ _ _ hs'.le ha.le,
      Semigroups.StronglyContinuousSemigroup.realOperator_def _ (ν * (s - t / 2)),
      Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  refine Lp.ext ?_
  rw [freeTerm, dite_eq_left (memLp_realOperator hp ha u₀),
    Semigroups.StronglyContinuousSemigroup.realOperator_def]
  refine (heatSemigroup_ae_eq_convolution hr hsν (memLp_realOperator hp ha u₀)).trans ?_
  refine .trans ?_ (coeFn_freeTerm hp (mul_pos hν ((half_pos ht).trans hs)) u₀).symm
  rw [hadd]
  exact (heatSemigroup_ae_eq_convolution_coeFn hp hsν _).symm

/-- The weighted free term vanishes at the initial time. -/
private theorem continuousWithinAt_rpow_smul_freeTerm_zero
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hp : p ≠ ∞) (hν : 0 < ν)
    (u₀ : Lp E p (volume : Measure E)) (T : ℝ) :
    ContinuousWithinAt (fun t ↦ t ^ (1 / 4 : ℝ) • freeTerm r hp ν u₀ t) (Icc 0 T) 0 := by
  have hd₀ : Module.finrank ℝ E ≠ 0 := by
    rintro h
    have h1 : 1 ≤ p := Fact.out
    simp [← hd, h] at h1
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.pos_of_ne_zero hd₀)
  have hexp := finrank_div_two_mul_sub (E := E) (r := r) hd
  have hpr : p < r := (ENNReal.HolderTriple.le r r p).lt_of_ne fun h ↦ by
    rw [← h, sub_self, mul_zero] at hexp
    norm_num at hexp
  have hlim := tendsto_rpow_mul_eLpNorm_heatSemigroup_nhdsGT_zero hp hpr u₀
  rw [hexp] at hlim
  have hmap : Tendsto (fun t : ℝ ↦ (ν * t).toNNReal) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht ↦
      Real.toNNReal_pos.2 (mul_pos hν ht)⟩
    have h : Continuous fun t : ℝ ↦ (ν * t).toNNReal := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hreal := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim.comp hmap)).const_mul
    (ν ^ (-(1 / 4) : ℝ))
  rw [ENNReal.toReal_zero, mul_zero] at hreal
  refine ContinuousWithinAt.mono (continuousWithinAt_Ioi_iff_Ici.1 ?_) Icc_subset_Ici_self
  rw [ContinuousWithinAt, Real.zero_rpow (by norm_num), zero_smul]
  refine tendsto_zero_iff_norm_tendsto_zero.2 (hreal.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hνt : 0 < ν * t := mul_pos hν ht
  rw [norm_smul_of_nonneg (by positivity), Lp.norm_def,
    eLpNorm_congr_ae (coeFn_freeTerm hp hνt u₀),
    Semigroups.StronglyContinuousSemigroup.realOperator_def]
  simp only [Function.comp_apply, Real.coe_toNNReal _ hνt.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hνt.le _),
    Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  rw [Real.mul_rpow hν.le ht.le, Real.rpow_neg hν.le]
  field_simp

/-- The free term lies in Kato's class. -/
private theorem continuousOn_rpow_smul_freeTerm (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hp : p ≠ ∞) (hν : 0 < ν) (u₀ : Lp E p (volume : Measure E)) (T : ℝ) :
    ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • freeTerm r hp ν u₀ t) (Icc 0 T) := by
  intro t₀ ht₀
  rcases ht₀.1.eq_or_lt with rfl | hpos
  · exact continuousWithinAt_rpow_smul_freeTerm_zero hd hp hν u₀ T
  exact (Real.continuousAt_rpow_const _ _ (.inl hpos.ne')).smul
    (continuousAt_freeTerm hp hν u₀ hpos) |>.continuousWithinAt

/-- Hölder's inequality for `-(u ⊗ v)`, the form of the nonlinearity in the abstract equation. -/
private theorem norm_neg_tensorLpL_le (u v : Lp E r (volume : Measure E)) :
    ‖(-tensorLpL p) u v‖ ≤ 1 * ‖u‖ * ‖v‖ := by
  rw [neg_apply, neg_apply, norm_neg, one_mul]
  exact norm_tensorLpL_le u v

/-- For `ν > 0`, a path is a mild solution if and only if it solves the abstract quadratic Duhamel
equation. -/
private theorem isNavierStokesMildSolution_iff_eq_add_integral (hp : p ≠ ∞) (hν : 0 < ν)
    {u₀ : Lp E p (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)} :
    IsNavierStokesMildSolution hp ν T u₀ u ↔ ∀ t ∈ Ioc 0 T, u t = freeTerm r hp ν u₀ t +
      ∫ s in 0..t, oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * (t - s))
        ((-tensorLpL p) (u s) (u s)) := by
  rw [isNavierStokesMildSolution_iff]
  refine forall₂_congr fun t ht ↦ ?_
  simp only [neg_apply, map_neg, intervalIntegral.integral_neg, ← oseenDuhamel_def,
    ← sub_eq_add_neg]
  have hfree := coeFn_freeTerm (r := r) hp (mul_pos hν ht.1) u₀
  rw [Lp.ext_iff]
  constructor <;> intro h
  · exact h.trans ((hfree.symm.sub .rfl).trans (Lp.coeFn_sub _ _).symm)
  · exact h.trans ((Lp.coeFn_sub _ _).trans (hfree.sub .rfl))

/-! ### Existence and uniqueness -/

/-- **Uniqueness in Kato's theorem.** Let `p = d`, the dimension of `E`, `r = 2d` and `ν > 0`. Two
mild solutions `u`, `v` on `[0, T]` with the same initial datum in `L^d`, for which
`t^(1/4) u(t)` and `t^(1/4) v(t)` are continuous from `[0, T]` to `L^{2d}`, agree on `(0, T]`. -/
theorem IsNavierStokesMildSolution.eqOn {hp : p ≠ ∞} {u₀ : Lp E p (volume : Measure E)}
    {u v : ℝ → Lp E r (volume : Measure E)} (hu : IsNavierStokesMildSolution hp ν T u₀ u)
    (hv : IsNavierStokesMildSolution hp ν T u₀ v) (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hν : 0 < ν)
    (hu' : ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • u t) (Icc 0 T))
    (hv' : ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • v t) (Icc 0 T)) :
    EqOn u v (Ioc 0 T) := by
  obtain ⟨C, -, hS⟩ := exists_norm_oseenConvolutionL_mul_le E p r hd
  exact eqOn_of_eq_add_integral_clm_apply_bilin (X := Lp E r (volume : Measure E))
    (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (B := -tensorLpL p) (κ := 1 / 4)
    (S := fun t ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t))
    (by norm_num) (by norm_num)
    (continuousOn_oseenConvolutionL_mul_apply _ (ne_top_of_holderTriple hp) hν)
    (fun t ht ↦ (hS hν t ht).1) hu' hv'
    ((isNavierStokesMildSolution_iff_eq_add_integral hp hν).1 hu)
    ((isNavierStokesMildSolution_iff_eq_add_integral hp hν).1 hv)

variable (E p r) in
/-- **Kato's theorem for small data.** Let `p = d`, the dimension of `E`, and `r = 2d`. There is a
constant `c > 0`, independent of `ν`, `u₀` and `T`, such that for every `ν > 0` and every
`u₀ ∈ L^d` with `‖u₀‖_d ≤ c ν` there is, for every `T`, a mild solution `u` on `[0, T]` such that
`t^(1/4) u(t)` is continuous from `[0, T]` to `L^{2d}` and
`t^(1/4) ‖u(t)‖_{2d} ≤ 2 (4πν)^(-1/4) ‖u₀‖_d`. -/
theorem exists_isNavierStokesMildSolution_of_norm_le (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hp : p ≠ ∞) :
    ∃ c, 0 < c ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ u₀ : Lp E p (volume : Measure E), ‖u₀‖ ≤ c * ν →
      ∀ T : ℝ, ∃ u : ℝ → Lp E r (volume : Measure E), IsNavierStokesMildSolution hp ν T u₀ u ∧
        ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • u t) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, ‖t ^ (1 / 4 : ℝ) • u t‖ ≤
          2 * ((4 * Real.pi * ν) ^ (-(1 / 4) : ℝ) * ‖u₀‖) := by
  obtain ⟨C, hC, hS⟩ := exists_norm_oseenConvolutionL_mul_le E p r hd
  have hβ : 0 < beta (1 - 2 * (1 / 4)) (1 / 4) := beta_pos (by norm_num) (by norm_num)
  set A := 4 * (C * beta (1 - 2 * (1 / 4)) (1 / 4)) * (4 * Real.pi) ^ (-(1 / 4) : ℝ)
  have hA : 0 ≤ A := by positivity
  refine ⟨(A + 1)⁻¹, by positivity, fun ν hν u₀ hu₀ T ↦ ?_⟩
  -- The powers of `ν` in the linear and bilinear estimates combine to `ν⁻¹`.
  have hsmall : 4 * (C * ν ^ (-(3 / 4) : ℝ) * beta (1 - 2 * (1 / 4)) (1 / 4) * 1) *
      ((4 * Real.pi * ν) ^ (-(1 / 4) : ℝ) * ‖u₀‖) < 1 := by
    have hpow : ν ^ (-(3 / 4) : ℝ) * ν ^ (-(1 / 4) : ℝ) = ν⁻¹ := by
      rw [← Real.rpow_add hν, ← Real.rpow_neg_one]
      norm_num
    calc _ = A * (ν ^ (-(3 / 4) : ℝ) * ν ^ (-(1 / 4) : ℝ)) * ‖u₀‖ := by
          rw [Real.mul_rpow (by positivity) hν.le]
          ring
      _ ≤ A * ν⁻¹ * ((A + 1)⁻¹ * ν) := by
          rw [hpow]
          gcongr
      _ = A / (A + 1) := by field_simp
      _ < 1 := (div_lt_one (by positivity)).2 (lt_add_one A)
  obtain ⟨u, hu, hub, hu'⟩ := exists_eq_add_integral_clm_apply_bilin
    (X := Lp E r (volume : Measure E)) (Y := Lp (E →L[ℝ] E) p (volume : Measure E))
    (B := -tensorLpL p) (κ := 1 / 4) (K := 1)
    (S := fun t ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t))
    (by norm_num) (by norm_num)
    (continuousOn_oseenConvolutionL_mul_apply _ (ne_top_of_holderTriple hp) hν)
    (fun t ht ↦ (hS hν t ht).1) zero_le_one
    norm_neg_tensorLpL_le
    (continuousOn_rpow_smul_freeTerm hd hp hν u₀ T)
    (fun t ht ↦ norm_rpow_smul_freeTerm_le hd hp hν u₀ ht.1) hsmall
  exact ⟨u, (isNavierStokesMildSolution_iff_eq_add_integral hp hν).2 hu', hu, hub⟩

/-- **Local existence in Kato's theorem.** Let `p = d`, the dimension of `E`, `r = 2d` and `ν > 0`.
For every `u₀ ∈ L^d` there are `T > 0` and a mild solution `u` on `[0, T]` such that
`t^(1/4) u(t)` is continuous from `[0, T]` to `L^{2d}`. -/
theorem exists_isNavierStokesMildSolution (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hp : p ≠ ∞) (hν : 0 < ν)
    (u₀ : Lp E p (volume : Measure E)) :
    ∃ T > 0, ∃ u : ℝ → Lp E r (volume : Measure E), IsNavierStokesMildSolution hp ν T u₀ u ∧
      ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • u t) (Icc 0 T) := by
  obtain ⟨C, -, hS⟩ := exists_norm_oseenConvolutionL_mul_le E p r hd
  obtain ⟨T, hT, u, hu, hu'⟩ := exists_pos_eq_add_integral_clm_apply_bilin
    (X := Lp E r (volume : Measure E)) (Y := Lp (E →L[ℝ] E) p (volume : Measure E))
    (B := -tensorLpL p) (κ := 1 / 4) (K := 1)
    (S := fun t ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t))
    (by norm_num) (by norm_num)
    (continuousOn_oseenConvolutionL_mul_apply _ (ne_top_of_holderTriple hp) hν)
    (fun t ht ↦ (hS hν t ht).1) zero_le_one
    norm_neg_tensorLpL_le
    one_pos (continuousOn_rpow_smul_freeTerm hd hp hν u₀ 1)
  exact ⟨T, hT.1, u, (isNavierStokesMildSolution_iff_eq_add_integral hp hν).2 hu', hu⟩

/-- **Kato solutions are continuous into `L^d`.** Let `p = d`, the dimension of `E`, `r = 2d` and
`ν > 0`. Let `u` be a mild solution on `[0, T]` with initial datum `u₀ ∈ L^d` such that
`t^(1/4) u(t)` is continuous from `[0, T]` to `L^{2d}`. Then `u` agrees on `(0, T]` with a
continuous path `w` from `[0, T]` to `L^d` such that `w(0) = u₀`. -/
theorem IsNavierStokesMildSolution.exists_continuousOn {hp : p ≠ ∞}
    {u₀ : Lp E p (volume : Measure E)}
    {u : ℝ → Lp E r (volume : Measure E)} (hu : IsNavierStokesMildSolution hp ν T u₀ u)
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hν : 0 < ν)
    (hu' : ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • u t) (Icc 0 T)) :
    ∃ w : ℝ → Lp E p (volume : Measure E), ContinuousOn w (Icc 0 T) ∧ w 0 = u₀ ∧
      ∀ t ∈ Ioc 0 T, w t =ᵐ[volume] u t := by
  refine ⟨fun t ↦ (heatSemigroup hp).realOperator (ν * t) u₀ -
    oseenDuhamel (le_refl p) ν u u t, ?_, ?_, fun t ht ↦ ?_⟩
  · exact (((heatSemigroup hp).continuous_realOperator_apply u₀).comp
      (by fun_prop)).continuousOn.sub (continuousOn_oseenDuhamel_self hd hν hu' hu')
  · simp
  · have ht' := Ioc_subset_Icc_self ht
    exact (Lp.coeFn_sub _ _).trans <| ((EventuallyEq.refl _ _).sub <|
      oseenDuhamel_ae_eq _ _ ht.1.le (intervalIntegrable_oseenDuhamel_self hd hν hu' hu' ht')
        (intervalIntegrable_oseenDuhamel hd hν hu' hu' ht')).trans
          ((isNavierStokesMildSolution_iff hp).1 hu t ht).symm

end TauCeti
