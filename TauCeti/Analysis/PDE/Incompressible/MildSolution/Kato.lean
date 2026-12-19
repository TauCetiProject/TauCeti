/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import TauCeti.Analysis.PDE.HeatKernel.OffDiagonal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.ODE.WeaklySingular.Quadratic
import TauCeti.Data.ENNReal.Holder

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
* `TauCeti.norm_rpow_smul_heatConvolutionL_mul_apply_le`,
  `TauCeti.continuousOn_rpow_smul_heatConvolutionL_mul_apply`: the linear estimate with the constant
  `(4πν)^(-1/4)`, and the heat flow of `u₀ ∈ L^d` lies in the class.
* `TauCeti.exists_isNavierStokesMildSolution`: local existence.
* `TauCeti.exists_isNavierStokesMildSolution_of_norm_le`: existence on `[0, T]` for every `T` for
  small data.
* `TauCeti.IsNavierStokesMildSolution.eqOn`: uniqueness.
* `TauCeti.IsNavierStokesMildSolution.exists_continuousOn`: continuity into `L^d` up to the initial
  time.

* `TauCeti.exists_isNavierStokesMildSolution_lipschitzWith`: local Lipschitz dependence on
  the datum in the critical and time-weighted auxiliary spaces on a common time interval.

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

omit [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The exponent `p = d` is finite. -/
private theorem ne_top_of_finrank_eq (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) : p ≠ ∞ :=
  hd ▸ ENNReal.natCast_ne_top _

omit [Fact (1 ≤ r)] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- For `p = d` and `r = 2d` the exponent `(d/2)(1/p - 1/r)` is `1/4`. -/
private theorem finrank_div_two_mul_sub (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) :
    (Module.finrank ℝ E : ℝ) / 2 * (1 / p.toReal - 1 / r.toReal) = 1 / 4 := by
  have hp : p.toReal = Module.finrank ℝ E := by rw [← hd, ENNReal.toReal_natCast]
  have hp₀ : p.toReal ≠ 0 :=
    (ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' (ne_top_of_finrank_eq hd)).ne'
  have hpinv : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr : r.toReal⁻¹ + r.toReal⁻¹ = p.toReal⁻¹ := by
    have h := ENNReal.HolderTriple.inv_add_inv_eq_inv r r p
    have hrinv : r⁻¹ ≠ ∞ := ne_top_of_le_ne_top hpinv (h ▸ le_self_add)
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_add hrinv hrinv, h]
  rw [← hp, one_div, one_div, show r.toReal⁻¹ = p.toReal⁻¹ / 2 by linarith]
  field_simp
  norm_num

variable (E p r) in
/-- The hypotheses of the abstract theory of weakly singular Duhamel integrals, with one constant:
strong continuity and the singular bound for `t ↦ e^{νtΔ} ℙ div`, as an operator from `L^d` to
`L^{2d}` and from `L^d` to `L^d`. -/
private theorem exists_oseenConvolutionL_mul_bounds (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ν : ℝ⦄, 0 < ν →
      ((∀ F, ContinuousOn (fun t ↦
          oseenConvolutionL (E := E) (ENNReal.HolderTriple.le r r p) (ν * t) F) (Ioi 0)) ∧
        ∀ t, 0 < t → ‖oseenConvolutionL (E := E) (ENNReal.HolderTriple.le r r p) (ν * t)‖ ≤
          C * ν ^ (-(3 / 4) : ℝ) * t ^ (-(1 - 1 / 4) : ℝ)) ∧
      ((∀ F, ContinuousOn (fun t ↦ oseenConvolutionL (E := E) (le_refl p) (ν * t) F) (Ioi 0)) ∧
        ∀ t, 0 < t → ‖oseenConvolutionL (E := E) (le_refl p) (ν * t)‖ ≤
          C * ν ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) := by
  have hp := ne_top_of_finrank_eq hd
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionL_le E
  refine ⟨C, hC, fun ν hν ↦ ⟨⟨continuousOn_oseenConvolutionL_mul_apply _
    (ENNReal.HolderTriple.ne_top_of_self hp) hν, fun t ht ↦ ?_⟩,
    continuousOn_oseenConvolutionL_mul_apply _ hp hν, fun t ht ↦ ?_⟩⟩
  · refine (hb (mul_pos hν ht) (ENNReal.HolderTriple.le r r p)).trans_eq ?_
    rw [finrank_div_two_mul_sub hd, Real.mul_rpow hν.le ht.le, mul_assoc]
    norm_num
  · refine (hb (mul_pos hν ht) (le_refl p)).trans_eq ?_
    rw [sub_self, mul_zero, sub_zero, Real.mul_rpow hν.le ht.le, mul_assoc]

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
  obtain ⟨C, hC, hS⟩ := exists_oseenConvolutionL_mul_bounds E p r hd
  have hβ₁ : 0 < beta (1 - 2 * (1 / 4)) (1 / 4) := beta_pos (by norm_num) (by norm_num)
  have hβ₂ : 0 < beta (1 - 2 * (1 / 4)) (1 - 1 / 2) := beta_pos (by norm_num) (by norm_num)
  refine ⟨C * (beta (1 - 2 * (1 / 4)) (1 / 4) + beta (1 - 2 * (1 / 4)) (1 - 1 / 2)),
    by positivity, fun ν t hν ht u v M N hM hN ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.2 ht
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0)
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hN 0 h0)
  obtain ⟨⟨-, hSr⟩, -, hSp⟩ := hS hν
  rw [oseenDuhamel_def, oseenDuhamel_def]
  constructor
  · refine (norm_rpow_smul_integral_clm_apply_bilin_le (X := Lp E r (volume : Measure E))
      (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (B := tensorLpL p) (K := 1)
      (by norm_num) (by norm_num) hSr zero_le_one
      (fun x y ↦ by simpa only [one_mul] using norm_tensorLpL_le x y) ht hM hN).trans ?_
    rw [mul_one, mul_right_comm C]
    gcongr
    exact le_add_of_nonneg_right hβ₂.le
  · have h := norm_rpow_smul_integral_clm_apply_le_beta (b := 2 * (1 / 4))
      (f := fun s ↦ tensorLpL p (u s) (v s)) (M := M * N)
      (by norm_num) (by norm_num) hSp ht fun s hs ↦ by
        rw [rpow_two_mul_smul_bilin (X := Lp E r (volume : Measure E))
          (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (tensorLpL p) hs.1]
        exact (norm_tensorLpL_le _ _).trans (mul_le_mul (hM s hs) (hN s hs) (norm_nonneg _) hM₀)
    rw [show (1 / 2 + 2 * (1 / 4) - 1 : ℝ) = 0 by norm_num, Real.rpow_zero, one_smul] at h
    refine h.trans ?_
    rw [mul_right_comm C, ← mul_assoc]
    gcongr
    exact le_add_of_nonneg_left hβ₁.le

/-- If `u` and `v` are in Kato's class, then `s^(1/2) (u ⊗ v)(s)` is continuous into `L^d`. The
spaces are given explicitly because their unification is slow. -/
private theorem continuousOn_rpow_smul_tensorLpL {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 T))
    (hv : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • v s) (Icc 0 T)) :
    ContinuousOn (fun s ↦ s ^ (2 * (1 / 4) : ℝ) • tensorLpL p (u s) (v s)) (Icc 0 T) :=
  continuousOn_rpow_two_mul_smul_bilin (X := Lp E r (volume : Measure E))
    (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (tensorLpL p) hu hv

/-- In Kato's class the Duhamel integral converges in `L^r`, `r = 2d`. -/
theorem intervalIntegrable_oseenConvolutionL_tensorLpL
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hν : 0 < ν) {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 T))
    (hv : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • v s) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * (t - s))
      (tensorLpL p (u s) (v s))) volume 0 t := by
  obtain ⟨C, -, hS⟩ := exists_oseenConvolutionL_mul_bounds E p r hd
  obtain ⟨⟨hSr, hSCr⟩, -⟩ := hS hν
  exact intervalIntegrable_clm_apply_bilin (by norm_num) (by norm_num) hSr hSCr hu hv ht

/-- In Kato's class the Duhamel integral converges in `L^d`. -/
theorem intervalIntegrable_oseenConvolutionL_tensorLpL_self
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hν : 0 < ν) {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 T))
    (hv : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • v s) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ oseenConvolutionL (le_refl p) (ν * (t - s))
      (tensorLpL p (u s) (v s))) volume 0 t := by
  obtain ⟨C, -, hS⟩ := exists_oseenConvolutionL_mul_bounds E p r hd
  obtain ⟨-, hSp, hSCp⟩ := hS hν
  exact intervalIntegrable_clm_apply_of_norm_le_rpow hSp hSCp
    (continuousOn_rpow_smul_tensorLpL hu hv) (by norm_num) (by norm_num) ht

/-- **In Kato's class the Duhamel term is continuous into `L^d`**, up to the initial time. -/
theorem continuousOn_oseenDuhamel_self (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hν : 0 < ν)
    {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 T))
    (hv : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • v s) (Icc 0 T)) :
    ContinuousOn (oseenDuhamel (le_refl p) ν u v) (Icc 0 T) := by
  obtain ⟨C, -, hS⟩ := exists_oseenConvolutionL_mul_bounds E p r hd
  obtain ⟨-, hSp, hSCp⟩ := hS hν
  have h := continuousOn_rpow_smul_integral_clm_apply hSp hSCp
    (continuousOn_rpow_smul_tensorLpL hu hv)
    (by norm_num) (by norm_num) (by norm_num)
  refine h.congr fun t _ ↦ ?_
  dsimp only
  rw [show (1 / 2 + 2 * (1 / 4) - 1 : ℝ) = 0 by norm_num, Real.rpow_zero, one_smul,
    oseenDuhamel_def]

/-! ### The linear estimates -/

/-- **The linear estimate in Kato's class.** Let `p = d` and `r = 2d`, where `d` is the dimension of
`E`. Then `t^(1/4) ‖e^{νtΔ} u₀‖_{2d} ≤ (4πν)^(-1/4) ‖u₀‖_d` for `u₀ ∈ L^d` and `t ≥ 0`. -/
theorem norm_rpow_smul_heatConvolutionL_mul_apply_le (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hν : 0 < ν) (u₀ : Lp E p (volume : Measure E)) (ht : 0 ≤ t) :
    ‖t ^ (1 / 4 : ℝ) • heatConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t) u₀‖ ≤
      (4 * Real.pi * ν) ^ (-(1 / 4) : ℝ) * ‖u₀‖ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), zero_smul, norm_zero]
    positivity
  have h := norm_heatConvolutionL_le (E := E) (F := E) (ENNReal.HolderTriple.le r r p)
    (mul_pos hν ht)
  rw [neg_div, neg_mul, finrank_div_two_mul_sub hd] at h
  rw [norm_smul_of_nonneg (by positivity)]
  calc t ^ (1 / 4 : ℝ) * ‖heatConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t) u₀‖
      ≤ t ^ (1 / 4 : ℝ) * ((4 * Real.pi * (ν * t)) ^ (-(1 / 4) : ℝ) * ‖u₀‖) := by
        gcongr
        exact ContinuousLinearMap.le_of_opNorm_le _ h u₀
    _ = _ := by
      rw [← mul_assoc (4 * Real.pi), Real.mul_rpow (by positivity) ht.le, Real.rpow_neg ht.le]
      field_simp

/-- **The heat flow of `u₀ ∈ L^d` lies in Kato's class.** Let `p = d` and `r = 2d`, where `d` is the
dimension of `E`. The map `t ↦ t^(1/4) e^{νtΔ} u₀` is continuous from `[0, ∞)` to `L^{2d}`, with
value `0` at `t = 0`. -/
theorem continuousOn_rpow_smul_heatConvolutionL_mul_apply (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hν : 0 < ν) (u₀ : Lp E p (volume : Measure E)) :
    ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) •
      heatConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t) u₀) (Ici 0) := by
  have hd₀ : Module.finrank ℝ E ≠ 0 := by
    rintro h
    have h1 : 1 ≤ p := Fact.out
    simp [← hd, h] at h1
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.pos_of_ne_zero hd₀)
  have hexp := finrank_div_two_mul_sub (E := E) (r := r) hd
  have hpr : p < r := (ENNReal.HolderTriple.le r r p).lt_of_ne fun h ↦ by
    rw [← h, sub_self, mul_zero] at hexp
    norm_num at hexp
  have h := continuousOn_rpow_smul_heatConvolutionL_apply hpr
    (ENNReal.HolderTriple.ne_top_of_self (ne_top_of_finrank_eq hd)) u₀
  rw [hexp] at h
  refine ((h.comp (f := (ν * ·)) (by fun_prop) fun t ht ↦ mul_nonneg hν.le ht).const_smul
    (ν ^ (-(1 / 4) : ℝ))).congr fun t (ht : 0 ≤ t) ↦ ?_
  rw [Pi.smul_apply, Function.comp_apply, smul_smul, Real.mul_rpow hν.le ht, ← mul_assoc,
    ← Real.rpow_add hν, neg_add_cancel, Real.rpow_zero, one_mul]

/-! ### The abstract integral equation -/

/-- Hölder's inequality for `-(u ⊗ v)`, the form of the nonlinearity in the abstract equation. -/
private theorem norm_neg_tensorLpL_le (u v : Lp E r (volume : Measure E)) :
    ‖(-tensorLpL p) u v‖ ≤ 1 * ‖u‖ * ‖v‖ := by
  rw [neg_apply, neg_apply, norm_neg, one_mul]
  exact norm_tensorLpL_le u v

/-- `isNavierStokesMildSolution_iff_eq_sub_oseenDuhamel` for `p₀ = p`, in the form of the abstract
quadratic Duhamel equation with the nonlinearity `-(u ⊗ u)`. -/
private theorem isNavierStokesMildSolution_iff_eq_add_integral (hp : p ≠ ∞) (hν : 0 < ν)
    {u₀ : Lp E p (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)} :
    IsNavierStokesMildSolution p hp ν T u₀ u ↔ ∀ t ∈ Ioc 0 T,
      u t = heatConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t) u₀ +
        ∫ s in 0..t, oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * (t - s))
          ((-tensorLpL p) (u s) (u s)) := by
  simp only [isNavierStokesMildSolution_iff_eq_sub_oseenDuhamel hp (ENNReal.HolderTriple.le r r p)
    hν, neg_apply, map_neg, intervalIntegral.integral_neg, ← oseenDuhamel_def, ← sub_eq_add_neg]

/-! ### Existence and uniqueness -/

/-- **Uniqueness in Kato's class.** Let `p = d`, the dimension of `E`, `r = 2d` and `ν > 0`.
Two mild solutions with the same initial datum in any `L^p₀`, `1 ≤ p₀ < ∞`, agree on `(0, T]`
if their time-weighted paths `t^(1/4) u(t)` and `t^(1/4) v(t)` are continuous on `[0, T]` in
`L^{2d}`. -/
theorem IsNavierStokesMildSolution.eqOn {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] {hp : p₀ ≠ ∞}
    {u₀ : Lp E p₀ (volume : Measure E)}
    {u v : ℝ → Lp E r (volume : Measure E)} (hu : IsNavierStokesMildSolution p hp ν T u₀ u)
    (hv : IsNavierStokesMildSolution p hp ν T u₀ v) (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hν : 0 < ν)
    (hu' : ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • u t) (Icc 0 T))
    (hv' : ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • v t) (Icc 0 T)) :
    EqOn u v (Ioc 0 T) := by
  let hpr := ENNReal.HolderTriple.le r r p
  let U := fun t ↦ u t + oseenDuhamel hpr ν u u t
  have heq (w : ℝ → Lp E r (volume : Measure E)) (hw : IsNavierStokesMildSolution p hp ν T u₀ w)
      (t : ℝ) (ht : t ∈ Ioc 0 T) : w t + oseenDuhamel hpr ν w w t = U t :=
    Lp.ext ((hw.add_oseenDuhamel_ae_eq ht).trans (hu.add_oseenDuhamel_ae_eq ht).symm)
  have eqIntegral (w : ℝ → Lp E r (volume : Measure E))
      (hw : IsNavierStokesMildSolution p hp ν T u₀ w)
      (t : ℝ) (ht : t ∈ Ioc 0 T) : w t = U t +
        ∫ s in 0..t, oseenConvolutionL hpr (ν * (t - s)) ((-tensorLpL p) (w s) (w s)) := by
    simpa only [neg_apply, map_neg, intervalIntegral.integral_neg, sub_eq_add_neg, oseenDuhamel_def]
      using eq_sub_of_add_eq (heq w hw t ht)
  obtain ⟨C, -, hS⟩ := exists_oseenConvolutionL_mul_bounds E p r hd
  obtain ⟨⟨hSr, hSCr⟩, -⟩ := hS hν
  apply eqOn_of_eq_add_integral_clm_apply_bilin (U := U) (B := -tensorLpL p)
    (by norm_num) (by norm_num) hSr hSCr hu' hv'
  · exact eqIntegral u hu
  · exact eqIntegral v hv

variable (E p r) in
/-- **Kato's theorem for small data.** Let `p = d`, the dimension of `E`, and `r = 2d`. There is a
constant `c > 0`, independent of `ν`, `u₀` and `T`, such that for every `ν > 0` and every
`u₀ ∈ L^d` with `‖u₀‖_d ≤ c ν` there is, for every `T`, a mild solution `u` on `[0, T]` such that
`t^(1/4) u(t)` is continuous from `[0, T]` to `L^{2d}` and
`t^(1/4) ‖u(t)‖_{2d} ≤ 2 (4πν)^(-1/4) ‖u₀‖_d`. -/
theorem exists_isNavierStokesMildSolution_of_norm_le (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hp : p ≠ ∞) :
    ∃ c, 0 < c ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ u₀ : Lp E p (volume : Measure E), ‖u₀‖ ≤ c * ν →
      ∀ T : ℝ, ∃ u : ℝ → Lp E r (volume : Measure E), IsNavierStokesMildSolution p hp ν T u₀ u ∧
        ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • u t) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, ‖t ^ (1 / 4 : ℝ) • u t‖ ≤
          2 * ((4 * Real.pi * ν) ^ (-(1 / 4) : ℝ) * ‖u₀‖) := by
  obtain ⟨C, hC, hS⟩ := exists_oseenConvolutionL_mul_bounds E p r hd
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
  obtain ⟨⟨hSr, hSCr⟩, -⟩ := hS hν
  obtain ⟨u, hu, hub, hu'⟩ := exists_eq_add_integral_clm_apply_bilin (by norm_num) (by norm_num)
    hSr hSCr zero_le_one norm_neg_tensorLpL_le
    ((continuousOn_rpow_smul_heatConvolutionL_mul_apply hd hν u₀).mono Icc_subset_Ici_self)
    (fun t ht ↦ norm_rpow_smul_heatConvolutionL_mul_apply_le hd hν u₀ ht.1) hsmall
  exact ⟨u, (isNavierStokesMildSolution_iff_eq_add_integral hp hν).2 hu', hu, hub⟩

/-- **Local existence in Kato's theorem.** Let `p = d`, the dimension of `E`, `r = 2d` and `ν > 0`.
For every `u₀ ∈ L^d` there are `T > 0` and a mild solution `u` on `[0, T]` such that
`t^(1/4) u(t)` is continuous from `[0, T]` to `L^{2d}`. -/
theorem exists_isNavierStokesMildSolution (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hp : p ≠ ∞) (hν : 0 < ν)
    (u₀ : Lp E p (volume : Measure E)) :
    ∃ T > 0, ∃ u : ℝ → Lp E r (volume : Measure E), IsNavierStokesMildSolution p hp ν T u₀ u ∧
      ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • u t) (Icc 0 T) := by
  obtain ⟨C, -, hS⟩ := exists_oseenConvolutionL_mul_bounds E p r hd
  obtain ⟨⟨hSr, hSCr⟩, -⟩ := hS hν
  obtain ⟨T, hT, u, hu, hu'⟩ := exists_pos_eq_add_integral_clm_apply_bilin
    (by norm_num) (by norm_num) hSr hSCr zero_le_one norm_neg_tensorLpL_le one_pos
    ((continuousOn_rpow_smul_heatConvolutionL_mul_apply hd hν u₀).mono Icc_subset_Ici_self)
  exact ⟨T, hT.1, u, (isNavierStokesMildSolution_iff_eq_add_integral hp hν).2 hu', hu⟩

/-- The critical-space path given by the heat term minus the Oseen integral. -/
private noncomputable def criticalPath (hp : p ≠ ∞) (ν : ℝ)
    (u₀ : Lp E p (volume : Measure E)) (u : ℝ → Lp E r (volume : Measure E)) (t : ℝ) :
    Lp E p (volume : Measure E) :=
  (heatSemigroup hp).realOperator (ν * t) u₀ - oseenDuhamel (le_refl p) ν u u t

private theorem criticalPath_apply (hp : p ≠ ∞) (ν : ℝ)
    (u₀ : Lp E p (volume : Measure E)) (u : ℝ → Lp E r (volume : Measure E)) (t : ℝ) :
    criticalPath hp ν u₀ u t = (heatSemigroup hp).realOperator (ν * t) u₀ -
      oseenDuhamel (le_refl p) ν u u t := rfl

/-- Properties of the critical-space representative supplied by the integral equation. -/
private theorem IsNavierStokesMildSolution.criticalPath_spec {hp : p ≠ ∞}
    {u₀ : Lp E p (volume : Measure E)}
    {u : ℝ → Lp E r (volume : Measure E)} (hu : IsNavierStokesMildSolution p hp ν T u₀ u)
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hν : 0 < ν)
    (hu' : ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • u t) (Icc 0 T)) :
    ContinuousOn (criticalPath hp ν u₀ u) (Icc 0 T) ∧ criticalPath hp ν u₀ u 0 = u₀ ∧
      ∀ t ∈ Ioc 0 T, criticalPath hp ν u₀ u t =ᵐ[volume] u t := by
  simp only [criticalPath_apply]
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · exact (((heatSemigroup hp).continuous_realOperator_apply u₀).comp
      (by fun_prop)).continuousOn.sub (continuousOn_oseenDuhamel_self hd hν hu' hu')
  · simp
  · have ht' := Ioc_subset_Icc_self ht
    exact (Lp.coeFn_sub _ _).trans <| ((EventuallyEq.refl _ _).sub <|
      oseenDuhamel_ae_eq _ _ ht.1.le
        (intervalIntegrable_oseenConvolutionL_tensorLpL_self hd hν hu' hu' ht')
        (intervalIntegrable_oseenConvolutionL_tensorLpL hd hν hu' hu' ht')).trans
          ((isNavierStokesMildSolution_iff hp).1 hu t ht).symm

/-- **Kato solutions are continuous into `L^d`.** Let `p = d`, the dimension of `E`, `r = 2d` and
`ν > 0`. Let `u` be a mild solution on `[0, T]` with initial datum `u₀ ∈ L^d` such that
`t^(1/4) u(t)` is continuous from `[0, T]` to `L^{2d}`. Then `u` agrees on `(0, T]` with a
continuous path `w` from `[0, T]` to `L^d` such that `w(0) = u₀`. -/
theorem IsNavierStokesMildSolution.exists_continuousOn {hp : p ≠ ∞}
    {u₀ : Lp E p (volume : Measure E)}
    {u : ℝ → Lp E r (volume : Measure E)} (hu : IsNavierStokesMildSolution p hp ν T u₀ u)
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hν : 0 < ν)
    (hu' : ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • u t) (Icc 0 T)) :
    ∃ w : ℝ → Lp E p (volume : Measure E), ContinuousOn w (Icc 0 T) ∧ w 0 = u₀ ∧
      ∀ t ∈ Ioc 0 T, w t =ᵐ[volume] u t := by
  exact ⟨criticalPath hp ν u₀ u, hu.criticalPath_spec hd hν hu'⟩

/-- Every critical datum has a neighborhood on which the weighted heat term is uniformly
small on a common positive time interval. -/
private theorem exists_pos_forall_norm_rpow_smul_heatConvolutionL_le
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hν : 0 < ν) (u₀ : Lp E p (volume : Measure E))
    {M : ℝ} (hM : 0 < M) :
    ∃ T > 0, ∃ ε > 0, ∀ v₀ ∈ Metric.ball u₀ ε, ∀ t ∈ Icc 0 T,
      ‖t ^ (1 / 4 : ℝ) • heatConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t) v₀‖ ≤ M := by
  let C := (4 * Real.pi * ν) ^ (-(1 / 4) : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  let H := fun t : ℝ ↦ heatConvolutionL (E := E) (F := E)
    (ENNReal.HolderTriple.le r r p) (ν * t)
  have hlim : Tendsto (fun t ↦ ‖t ^ (1 / 4 : ℝ) • H t u₀‖) (𝓝[Ici 0] 0) (𝓝 0) := by
    simpa [H, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
      ((continuousOn_rpow_smul_heatConvolutionL_mul_apply (r := r) hd hν u₀)
        0 (le_refl 0)).tendsto.norm
  obtain ⟨η, hη, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim.eventually_le_const (half_pos hM))
  refine ⟨η / 2, half_pos hη, (M / 2) / C, div_pos (half_pos hM) hC, ?_⟩
  intro v₀ hv t ht
  have hnear : ‖v₀ - u₀‖ < (M / 2) / C := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  have htime : t ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hbase : ‖t ^ (1 / 4 : ℝ) • H t u₀‖ ≤ M / 2 := hsmall ⟨htime, ht.1⟩
  have hdiff : ‖t ^ (1 / 4 : ℝ) • H t (v₀ - u₀)‖ ≤ C * ‖v₀ - u₀‖ :=
    norm_rpow_smul_heatConvolutionL_mul_apply_le hd hν _ ht.1
  -- Express the common heat operator in the goal using the same function as in the two bounds.
  change ‖t ^ (1 / 4 : ℝ) • H t v₀‖ ≤ M
  rw [← sub_add_cancel v₀ u₀, map_add, smul_add]
  calc _ ≤ _ := norm_add_le _ _
       _ ≤ C * ‖v₀ - u₀‖ + M / 2 := add_le_add hdiff hbase
       _ ≤ M := by linarith [((lt_div_iff₀ hC).mp hnear)]

/-- On a ball of critical data, choose solutions on a common interval with continuous weighted
paths and a uniform bound `R`. Their weighted differences are bounded by twice the heat
estimate applied to the difference of the initial velocities. -/
private theorem exists_bounded_solution_family
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hp : p ≠ ∞) (hν : 0 < ν)
    (u₀ : Lp E p (volume : Measure E)) :
    ∃ T > 0, ∃ ε > 0, ∃ R ≥ 0, ∃ u : Metric.ball u₀ ε → ℝ → Lp E r (volume : Measure E),
      (∀ a, IsNavierStokesMildSolution p hp ν T a.val (u a) ∧
        ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • u a t) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, ‖t ^ (1 / 4 : ℝ) • u a t‖ ≤ R) ∧
      ∀ a b, ∀ t ∈ Icc 0 T, ‖t ^ (1 / 4 : ℝ) • (u a t - u b t)‖ ≤
        2 * ((4 * Real.pi * ν) ^ (-(1 / 4) : ℝ) * ‖a.val - b.val‖) := by
  obtain ⟨C, hC, hS⟩ := exists_oseenConvolutionL_mul_bounds E p r hd
  obtain ⟨⟨hSr, hSCr⟩, -⟩ := hS hν
  let A := C * ν ^ (-(3 / 4) : ℝ) * beta (1 - 2 * (1 / 4)) (1 / 4) * 1
  have hβ : 0 < beta (1 - 2 * (1 / 4)) (1 / 4) := beta_pos (by norm_num) (by norm_num)
  have hA_def : C * ν ^ (-(3 / 4) : ℝ) * beta (1 - 2 * (1 / 4)) (1 / 4) * 1 = A := rfl
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let M := (8 * (A + 1))⁻¹
  have hM : 0 < M := by dsimp [M]; positivity
  have hAM : 8 * A * M < 1 := by
    calc 8 * A * M = A / (A + 1) := by dsimp [M]; field_simp
         _ < 1 := (div_lt_one (by positivity)).2 (lt_add_one A)
  obtain ⟨T, hT, ε, hε, hb⟩ := exists_pos_forall_norm_rpow_smul_heatConvolutionL_le
    (r := r) hd hν u₀ hM
  have hex (a : Metric.ball u₀ ε) := exists_eq_add_integral_clm_apply_bilin
    (by norm_num) (by norm_num) hSr hSCr zero_le_one norm_neg_tensorLpL_le
    ((continuousOn_rpow_smul_heatConvolutionL_mul_apply hd hν a.val).mono Icc_subset_Ici_self)
    (hb a.val a.property) (by rw [hA_def]; linarith)
  choose u hu hbound heq using hex
  refine ⟨T, hT, ε, hε, 2 * M, by positivity, u, fun a ↦
    ⟨(isNavierStokesMildSolution_iff_eq_add_integral hp hν).2 (heq a), hu a, hbound a⟩, ?_⟩
  intro a b
  refine norm_rpow_smul_sub_le_of_eq_add_integral_clm_apply_bilin (by norm_num) (by norm_num)
    hSr hSCr zero_le_one norm_neg_tensorLpL_le (hu a) (hu b) (hbound a) (hbound b) ?_
    (heq a) (heq b) ?_
  · intro s hs
    rw [← map_sub]
    exact norm_rpow_smul_heatConvolutionL_mul_apply_le hd hν (a.val - b.val) hs.1
  · rw [hA_def]
    linarith

/-- On a common weighted ball, the critical-space reconstructions of two paths differ by the
initial-data distance plus the product of the ball radius and the weighted path distance. -/
private theorem exists_norm_heatSemigroup_sub_oseenDuhamel_sub_le
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hp : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν T M D : ℝ}, 0 < ν →
      ∀ (a b : Lp E p (volume : Measure E)) {u v : ℝ → Lp E r (volume : Measure E)},
      ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 T) →
      ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • v s) (Icc 0 T) →
      (∀ s ∈ Icc 0 T, ‖s ^ (1 / 4 : ℝ) • u s‖ ≤ M) →
      (∀ s ∈ Icc 0 T, ‖s ^ (1 / 4 : ℝ) • v s‖ ≤ M) →
      (∀ s ∈ Icc 0 T, ‖s ^ (1 / 4 : ℝ) • (u s - v s)‖ ≤ D) →
      ∀ t ∈ Icc 0 T, ‖((heatSemigroup hp).realOperator (ν * t) a -
          oseenDuhamel (le_refl p) ν u u t) - ((heatSemigroup hp).realOperator (ν * t) b -
          oseenDuhamel (le_refl p) ν v v t)‖ ≤ ‖a - b‖ + 2 * C * ν ^ (-(1 / 2) : ℝ) * M * D := by
  obtain ⟨C, hC, hBD⟩ := exists_norm_oseenDuhamel_le E p r hd
  refine ⟨C, hC, fun {ν T M D} hν a b {u v} hu hv huM hvM hD t ht ↦ ?_⟩
  let w := fun s ↦ u s - v s
  have hw : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • w s) (Icc 0 T) := by
    simp only [w, smul_sub]
    exact hu.sub hv
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have huw := (hBD hν ht.1 (fun s hs ↦ huM s (hsub hs)) (fun s hs ↦ hD s (hsub hs))).2
  have hwv := (hBD hν ht.1 (fun s hs ↦ hD s (hsub hs)) (fun s hs ↦ hvM s (hsub hs))).2
  have hnonlin : oseenDuhamel (le_refl p) ν u u t - oseenDuhamel (le_refl p) ν v v t =
      oseenDuhamel (le_refl p) ν u w t + oseenDuhamel (le_refl p) ν w v t := by
    simp only [oseenDuhamel_def]
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_oseenConvolutionL_tensorLpL_self hd hν hu hu ht)
      (intervalIntegrable_oseenConvolutionL_tensorLpL_self hd hν hv hv ht),
      ← intervalIntegral.integral_add (intervalIntegrable_oseenConvolutionL_tensorLpL_self
        hd hν hu hw ht) (intervalIntegrable_oseenConvolutionL_tensorLpL_self hd hν hw hv ht)]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [w, map_sub, sub_apply]
    abel
  have hheat : ‖(heatSemigroup hp).realOperator (ν * t) (a - b)‖ ≤ ‖a - b‖ := by
    simpa only [one_mul] using ((heatSemigroup hp).realOperator (ν * t)).le_of_opNorm_le
      ((heatSemigroup hp).contracting_real (ν * t)) (a - b)
  rw [sub_sub_sub_comm, ← map_sub, hnonlin]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ‖a - b‖ + (C * ν ^ (-(1 / 2) : ℝ) * M * D +
        C * ν ^ (-(1 / 2) : ℝ) * D * M) := add_le_add hheat (norm_add_le_of_le huw hwv)
    _ = _ := by ring

open scoped NNReal in
/-- **Local Lipschitz dependence of Kato solutions.** Around any critical datum there is a
ball of data with a common existence time. Both the continuous critical-space path and the
time-weighted path in the auxiliary space depend Lipschitz continuously on the datum,
uniformly over that interval. The two paths represent the same field at positive times. -/
theorem exists_isNavierStokesMildSolution_lipschitzWith
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hν : 0 < ν)
    (u₀ : Lp E p (volume : Measure E)) :
    ∃ T > 0, ∃ ε > 0, ∃ L : ℝ≥0,
      ∃ (u : Metric.ball u₀ ε → ℝ → Lp E r (volume : Measure E))
        (w : Metric.ball u₀ ε → ℝ → Lp E p (volume : Measure E)),
      (∀ a, IsNavierStokesMildSolution p (hd ▸ ENNReal.natCast_ne_top _) ν T a.val (u a) ∧
        ContinuousOn (fun t ↦ t ^ (1 / 4 : ℝ) • u a t) (Icc 0 T) ∧
        ContinuousOn (w a) (Icc 0 T) ∧ w a 0 = a.val ∧ ∀ t ∈ Ioc 0 T, w a t =ᵐ[volume] u a t) ∧
      ∀ t ∈ Icc 0 T, LipschitzWith L (fun a ↦ w a t) ∧
        LipschitzWith (2 * (4 * Real.pi * ν) ^ (-(1 / 4) : ℝ)).toNNReal
          (fun a ↦ t ^ (1 / 4 : ℝ) • u a t) := by
  have hp := ne_top_of_finrank_eq hd
  obtain ⟨T, hT, ε, hε, R, hR, u, hu, hdist⟩ := exists_bounded_solution_family
    (r := r) hd hp hν u₀
  obtain ⟨C, hC, hD⟩ := exists_norm_heatSemigroup_sub_oseenDuhamel_sub_le (r := r) hd hp
  let k := (4 * Real.pi * ν) ^ (-(1 / 4) : ℝ)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let w := fun (a : Metric.ball u₀ ε) ↦ criticalPath hp ν a.val (u a)
  let L : ℝ≥0 := ⟨1 + 2 * C * ν ^ (-(1 / 2) : ℝ) * R * (2 * k), by positivity⟩
  refine ⟨T, hT, ε, hε, L, u, w, fun a ↦ ⟨(hu a).1, (hu a).2.1, ?_⟩, fun t ht ↦
    ⟨LipschitzWith.of_dist_le_mul fun a b ↦ ?_, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩⟩
  · exact (hu a).1.criticalPath_spec hd hν (hu a).2.1
  · rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hL : (L : ℝ) = 1 + 2 * C * ν ^ (-(1 / 2) : ℝ) * R * (2 * k) := rfl
    rw [hL]
    simp only [w, criticalPath_apply]
    exact (hD hν a.val b.val (hu a).2.1 (hu b).2.1 (hu a).2.2 (hu b).2.2
      (hdist a b) t ht).trans_eq (by dsimp only [k]; ring)
  · rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← smul_sub,
      Real.coe_toNNReal _ (mul_nonneg (by norm_num) hk)]
    simpa only [k, mul_assoc] using hdist a b t ht

end TauCeti
