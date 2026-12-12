/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.BilinearFixedPoint
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.IntervalIndicator
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Duhamel
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic

/-!
# Quadratic Duhamel equations in `L^q` in time

Let `X` be a Banach space and `Y` a normed space, let `B : X →L[ℝ] X →L[ℝ] Y` be bilinear, and let
`S t : Y →L[ℝ] X`, `t > 0`, be strongly continuous. This file solves the integral equation

`u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))` for almost every `t ∈ (0, T)`

in `L^q(0, T; X)`, `2 < q < ∞`, when `S t (B x y)` is bounded by `C t ^ (-(1 - 1 / q)) ‖x‖ ‖y‖`.

If `u, v ∈ L^q`, then `‖u‖ ‖v‖ ∈ L^{q/2}`. Convolution with `t ^ (-(1 - 1 / q))` maps `L^{q/2}` to
`L^q` by the Hardy–Littlewood–Sobolev inequality in dimension one, so the Duhamel integral is again
in `L^q`. The estimate is scale invariant: its constant `TauCeti.duhamelConst q` depends neither on
`S` nor on `T`. The Duhamel integral converges at almost every time, but not in general at every
time, so the equation is imposed almost everywhere. The theory of
`TauCeti.Analysis.ODE.WeaklySingular.Quadratic` treats the same equation for continuous functions
with a time weight.

## Smallness in a seminorm

Existence on `(0, T)` for every `T` requires a small free term `U`. In applications only part of the
norm of `X` can be small for all `T`. If `X` is a Sobolev space `H¹`, for example, the norm of
`∇U` in `L^q(0, T; L²)` may be bounded in `T` while the norm of `U` in `L^q(0, T; L²)` grows. The
existence theorems therefore involve a continuous linear map `D` on `X`, in the example the
gradient, with three estimates for `t > 0`:

* `‖S t (B x y)‖ ≤ C t ^ (-(1 - 1 / q)) ‖D x‖ ‖y‖`,
* `‖S t (B x y)‖ ≤ C t ^ (-(1 - 1 / q)) ‖x‖ ‖D y‖`,
* `‖D (S t (B x y))‖ ≤ C t ^ (-(1 - 1 / q)) ‖D x‖ ‖D y‖`.

A solution then exists as soon as `4 C K ‖D U‖_q < 1`, where `K = TauCeti.duhamelConst q`
(`TauCeti.exists_memLp_eq_add_integral_clm_apply_bilin`, which applies the fixed-point lemma
`ContinuousLinearMap.exists_add_apply_apply_eq_of_seminorm`). Since the norm of `D U` in
`L^q(0, T')` tends to `0` as `T' → 0`, a solution exists on a short interval for every `U`. For
`D = id` the three estimates coincide, and smallness is measured in the norm of `X`.

## Main results

* `TauCeti.duhamelConst`, `TauCeti.eLpNorm_le_of_le_setLIntegral_rpow_mul`: the
  Hardy–Littlewood–Sobolev inequality for products on a time interval.
* `TauCeti.ae_eq_zero_of_enorm_le_setLIntegral_rpow_mul`: the uniqueness statement for the
  corresponding integral inequality, with no smallness assumption.
* `TauCeti.ae_intervalIntegrable_clm_apply_bilin`,
  `TauCeti.eLpNorm_clm_integral_clm_apply_bilin_le`: convergence of the bilinear Duhamel integral,
  and its estimate in `L^q`.
* `TauCeti.ae_eq_of_ae_eq_add_integral_clm_apply_bilin`: uniqueness.
* `TauCeti.eLpNorm_clm_sub_le_of_ae_eq_add_integral_clm_apply_bilin`: the difference of two
  solutions is bounded by the difference of their free terms, when the solutions are small.
* `TauCeti.exists_memLp_eq_add_integral_clm_apply_bilin`: existence if `D U` is small.
* `TauCeti.eLpNorm_clm_le_two_mul_of_ae_eq_add_integral_clm_apply_bilin`: every solution then has
  `‖D u‖_q ≤ 2 ‖D U‖_q`.
* `TauCeti.eLpNorm_sub_le_of_ae_eq_add_integral_clm_apply_bilin`: Lipschitz dependence of the
  solution on a small free term.
* `TauCeti.exists_pos_memLp_eq_add_integral_clm_apply_bilin`: existence on a short interval.

## References

* E. B. Fabes, B. F. Jones, N. M. Rivière, *The initial value problem for the Navier–Stokes
  equations with data in `Lᵖ`*, Arch. Rational Mech. Anal. 45 (1972), 222–240: integral equations of
  this kind in mixed Lebesgue spaces.
* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Chapter 5: the fixed-point argument in `L⁴(0, T; \dot H^1)`.
-/

public section

namespace TauCeti

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### The Hardy–Littlewood–Sobolev inequality on a time interval -/

section Scalar

variable {q C : ℝ≥0} {T t : ℝ}

/-- For `f, g ∈ L^q(0, T)`, `2 < q`, the Riesz potential of order `1 / q` of the product `f g`,
extended by zero, is in `L^q`. The constant depends only on `q`. This is Hölder's inequality
followed by the Hardy–Littlewood–Sobolev inequality. -/
private theorem exists_eLpNorm_rieszPotential_indicator_mul_le (hq : 2 < q) :
    ∃ K : ℝ≥0, ∀ (T : ℝ) (f g : ℝ → ℝ≥0∞),
      eLpNorm (rieszPotential volume (q : ℝ)⁻¹ ((Ioo 0 T).indicator (f * g))) q volume ≤
        K * (eLpNorm f q (volume.restrict (Ioo 0 T)) *
          eLpNorm g q (volume.restrict (Ioo 0 T))) := by
  have hq' : (2 : ℝ) < q := by exact_mod_cast hq
  have hp : 1 < q / 2 := by rwa [lt_div_iff₀ two_pos, one_mul]
  obtain ⟨K, hK⟩ := exists_eLpNorm_rieszPotential_le (F := ℝ≥0∞) (volume : Measure ℝ)
    (α := (q : ℝ)⁻¹) (p := q / 2) (q := q) (by positivity) hp (by
      push_cast
      rw [Module.finrank_self]
      field_simp
      norm_num)
  refine ⟨K, fun T f g ↦ (hK _).trans ?_⟩
  have : ENNReal.HolderTriple (q : ℝ≥0∞) q (q / 2 : ℝ≥0) := by
    refine ⟨?_⟩
    rw [← two_mul, ENNReal.coe_div two_ne_zero, ENNReal.inv_div (by simp) (by simp),
      ENNReal.coe_ofNat, div_eq_mul_inv]
  gcongr
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
  exact eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (by exact_mod_cast one_pos.trans hp)

/-- On a time interval, the weakly singular integral of `f g` up to the time `t` is at most the
Riesz potential of the extension of `f g` by zero. -/
private theorem setLIntegral_rpow_mul_le_rieszPotential (ht : t ≤ T) (f g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo 0 t, ‖t - s‖ₑ ^ (-(1 - (q : ℝ)⁻¹)) * (f s * g s) ≤
      rieszPotential volume (q : ℝ)⁻¹ ((Ioo 0 T).indicator (f * g)) t := by
  rw [rieszPotential_def, Module.finrank_self]
  refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  rw [indicator_of_mem (Ioo_subset_Ioo_right ht hs), eNorm_eq_self, Pi.mul_apply, Nat.cast_one,
    neg_sub]

/-- The constant of the Hardy–Littlewood–Sobolev inequality on a time interval in the form
`TauCeti.eLpNorm_le_of_le_setLIntegral_rpow_mul`. It depends only on `q`, and it is meaningful for
`2 < q`. -/
noncomputable def duhamelConst (q : ℝ≥0) : ℝ≥0 :=
  open scoped Classical in
  if hq : 2 < q then (exists_eLpNorm_rieszPotential_indicator_mul_le hq).choose else 0

/-- **The Hardy–Littlewood–Sobolev inequality for products on a time interval.** Let `2 < q`. If
`φ t ≤ C ∫ s in (0, t), (t - s) ^ (-(1 - 1 / q)) f(s) g(s)` for almost every `t ∈ (0, T)`, then
`‖φ‖_q ≤ K C ‖f‖_q ‖g‖_q` in `L^q(0, T)`, where `K = TauCeti.duhamelConst q` depends only on
`q`. The inequality is scale invariant, so `K` does not depend on `T`. -/
theorem eLpNorm_le_of_le_setLIntegral_rpow_mul (hq : 2 < q) {φ f g : ℝ → ℝ≥0∞}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 T)))
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      φ t ≤ C * ∫⁻ s in Ioo 0 t, ‖t - s‖ₑ ^ (-(1 - (q : ℝ)⁻¹)) * (f s * g s)) :
    eLpNorm φ q (volume.restrict (Ioo 0 T)) ≤
      duhamelConst q * C * (eLpNorm f q (volume.restrict (Ioo 0 T)) *
        eLpNorm g q (volume.restrict (Ioo 0 T))) := by
  have hK := (exists_eLpNorm_rieszPotential_indicator_mul_le hq).choose_spec
  rw [duhamelConst, dite_eq_left hq]
  set K := (exists_eLpNorm_rieszPotential_indicator_mul_le hq).choose
  calc eLpNorm φ q (volume.restrict (Ioo 0 T))
      ≤ C * eLpNorm (rieszPotential volume (q : ℝ)⁻¹ ((Ioo 0 T).indicator (f * g))) q
          (volume.restrict (Ioo 0 T)) := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hφ ?_
        filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htT
        rw [eNorm_eq_self, eNorm_eq_self]
        exact ht.trans (by gcongr; exact setLIntegral_rpow_mul_le_rieszPotential htT.2.le f g)
    _ ≤ C * (K * (eLpNorm f q (volume.restrict (Ioo 0 T)) *
          eLpNorm g q (volume.restrict (Ioo 0 T)))) := by
        gcongr
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hK T f g)
    _ = _ := by ring

/-- For `f, g ∈ L^q(0, T)`, `2 < q`, the weakly singular integral
`∫ s in (0, t), (t - s) ^ (-(1 - 1 / q)) f(s) g(s)` is finite for almost every `t ∈ (0, T)`. -/
theorem ae_setLIntegral_rpow_mul_lt_top (hq : 2 < q) {f g : ℝ → ℝ≥0∞}
    (hf : eLpNorm f q (volume.restrict (Ioo 0 T)) ≠ ∞)
    (hg : eLpNorm g q (volume.restrict (Ioo 0 T)) ≠ ∞) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∫⁻ s in Ioo 0 t, ‖t - s‖ₑ ^ (-(1 - (q : ℝ)⁻¹)) * (f s * g s) < ∞ := by
  obtain ⟨K, hK⟩ := exists_eLpNorm_rieszPotential_indicator_mul_le hq
  have hfin := ((hK T f g).trans_lt (by finiteness)).ne
  filter_upwards [ae_restrict_of_ae (ae_lt_top_of_eLpNorm_ne_top
    (ENNReal.coe_ne_zero.2 (two_pos.trans hq).ne') hfin),
    ae_restrict_mem measurableSet_Ioo] with t ht htT
  exact (setLIntegral_rpow_mul_le_rieszPotential htT.2.le f g).trans_lt ht

/-- One step of the uniqueness proof: if `w = 0` on `(0, A)`, and the norm of `g` on `[A, A')` is
small, then `w = 0` on `(0, A')`. -/
private theorem ae_eq_zero_of_ae_eq_zero_of_eLpNorm_indicator_le {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] (hq : 2 < q) {w : ℝ → W} {g : ℝ → V}
    {A A' : ℝ} {ε : ℝ≥0} (hε : duhamelConst q * C * ε ≤ 1 / 2)
    (hw : MemLp w q (volume.restrict (Ioo 0 A')))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 A')))
    (hgε : eLpNorm ((Ico A A').indicator g) q (volume.restrict (Ioo 0 A')) ≤ ε)
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 A'),
      ‖w t‖ₑ ≤ C * ∫⁻ s in Ioo 0 t, ‖t - s‖ₑ ^ (-(1 - (q : ℝ)⁻¹)) * (‖g s‖ₑ * ‖w s‖ₑ))
    (hA : ∀ᵐ t ∂volume.restrict (Ioo 0 A), w t = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 A'), w t = 0 := by
  have hle := eLpNorm_le_of_le_setLIntegral_rpow_mul hq (C := C) (T := A')
    (φ := fun t ↦ ‖w t‖ₑ) (f := fun s ↦ ‖(Ico A A').indicator g s‖ₑ) (g := fun s ↦ ‖w s‖ₑ)
    hw.aestronglyMeasurable.eNorm.aestronglyMeasurable (by
      filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htA'
      refine ht.trans ?_
      gcongr 1
      refine setLIntegral_mono_ae' measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hA] with s hs hst
      rcases lt_or_ge s A with hsA | hsA
      · simp [hs ⟨hst.1, hsA⟩]
      · rw [indicator_of_mem (mem_Ico.2 ⟨hsA, hst.2.trans htA'.2⟩)])
  rw [eLpNorm_eNorm _ hw.aestronglyMeasurable,
    eLpNorm_eNorm _ (hg.indicator measurableSet_Ico)] at hle
  have hhalf : eLpNorm w q (volume.restrict (Ioo 0 A')) ≤
      2⁻¹ * eLpNorm w q (volume.restrict (Ioo 0 A')) := by
    refine hle.trans ?_
    rw [← mul_assoc]
    gcongr
    refine (mul_le_mul_right hgε _).trans ?_
    rw [← one_div, ← ENNReal.coe_ofNat, ← ENNReal.coe_one, ← ENNReal.coe_div two_ne_zero]
    exact_mod_cast hε
  refine (eLpNorm_eq_zero_iff (ENNReal.coe_ne_zero.2 (two_pos.trans hq).ne')).1 ?_
  by_contra hne
  exact hhalf.not_gt (by
    simpa [mul_comm, div_eq_mul_inv] using ENNReal.half_lt_self hne hw.eLpNorm_ne_top)

/-- **Uniqueness for weakly singular integral inequalities in `L^q`.** Let `2 < q`, and let `w` and
`g` be in `L^q(0, T)`. If `‖w t‖ ≤ C ∫ s in (0, t), (t - s) ^ (-(1 - 1 / q)) ‖g s‖ ‖w s‖` for almost
every `t ∈ (0, T)`, then `w = 0` almost everywhere on `(0, T)`. Neither `C` nor `g` need be
small. -/
theorem ae_eq_zero_of_enorm_le_setLIntegral_rpow_mul {V W : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup W] (hq : 2 < q) {w : ℝ → W} {g : ℝ → V}
    (hw : MemLp w q (volume.restrict (Ioo 0 T))) (hg : MemLp g q (volume.restrict (Ioo 0 T)))
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖w t‖ₑ ≤ C * ∫⁻ s in Ioo 0 t, ‖t - s‖ₑ ^ (-(1 - (q : ℝ)⁻¹)) * (‖g s‖ₑ * ‖w s‖ₑ)) :
    w =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  -- On intervals of length `δ` the norm of `g` is so small that the inequality is contractive.
  obtain ⟨ε, hε, hKε⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ duhamelConst q * C * ε ≤ 1 / 2 := by
    refine ⟨(2 * (duhamelConst q * C + 1))⁻¹, by positivity, ?_⟩
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos, one_mul, mul_comm]
    gcongr
    exact le_self_add
  obtain ⟨δ, hδ', hsmall⟩ := hg.exists_pos_eLpNorm_indicator_le_of_subset_Icc
    Measure.restrict_le_self (by exact_mod_cast (one_lt_two.trans hq).le) ENNReal.coe_ne_top
    (ENNReal.coe_pos.2 hε)
  -- The set on which `w = 0` grows in steps of length `δ`.
  have hstep (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo 0 (min T (n * δ))), w t = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : Ioo 0 (min T ((n + 1 : ℕ) * δ)) ⊆ Ioo 0 T :=
        Ioo_subset_Ioo_right (min_le_left _ _)
      have hμ : volume.restrict (Ioo 0 (min T ((n + 1 : ℕ) * δ))) ≤ volume.restrict (Ioo 0 T) :=
        Measure.restrict_mono hsub le_rfl
      refine ae_eq_zero_of_ae_eq_zero_of_eLpNorm_indicator_le hq hKε (hw.mono_measure hμ)
        (hg.mono_measure hμ).aestronglyMeasurable ((eLpNorm_mono_measure _ hμ).trans
          (hsmall measurableSet_Ico Ico_subset_Icc_self ?_))
        (ae_restrict_of_ae_restrict_of_subset hsub h) ih
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, sub_le_iff_le_add', ← min_add_add_right]
      exact min_le_min_right _ (le_add_of_nonneg_right hδ'.le)
  obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
  have hT : min T (n * δ) = T := min_eq_left ((div_le_iff₀ hδ').1 hn)
  exact hT ▸ hstep n

end Scalar

/-! ### Duhamel integrals -/

section Duhamel

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : ℝ → Y →L[ℝ] X}
  {B : X →L[ℝ] X →L[ℝ] Y} {D : X →L[ℝ] Z} {q C : ℝ≥0} {T t : ℝ} {f : ℝ → Y} {u v U : ℝ → X}

/-- The bilinear Duhamel integral at a time in `(0, T)` depends only on the classes of its arguments
for almost everywhere equality on `(0, T)`. -/
theorem integral_clm_apply_bilin_congr_ae {u' v' : ℝ → X}
    (hu : u =ᵐ[volume.restrict (Ioo 0 T)] u') (hv : v =ᵐ[volume.restrict (Ioo 0 T)] v')
    (ht : t ∈ Ioo 0 T) :
    ∫ s in 0..t, S (t - s) (B (u s) (v s)) = ∫ s in 0..t, S (t - s) (B (u' s) (v' s)) := by
  rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu,
    ae_restrict_of_ae_restrict_of_subset hsub hv] with s hus hvs
  rw [hus, hvs]

/-- The bilinear Duhamel integral inherits linear relations between its integrands: if
`B (u s) (v s) = a • B (u₁ s) (v₁ s) + b • B (u₂ s) (v₂ s)` for almost every `s ∈ (0, T)`, and the
integrals of the two terms on the right converge, then the same relation holds between the
integrals at almost every `t ∈ (0, T)`. -/
private theorem ae_integral_clm_apply_bilin_eq_smul_add_smul {u₁ v₁ u₂ v₂ : ℝ → X} (a b : ℝ)
    (h : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      B (u s) (v s) = a • B (u₁ s) (v₁ s) + b • B (u₂ s) (v₂ s))
    (h₁ : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      IntervalIntegrable (fun s ↦ S (t - s) (B (u₁ s) (v₁ s))) volume 0 t)
    (h₂ : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      IntervalIntegrable (fun s ↦ S (t - s) (B (u₂ s) (v₂ s))) volume 0 t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∫ s in 0..t, S (t - s) (B (u s) (v s)) =
      a • (∫ s in 0..t, S (t - s) (B (u₁ s) (v₁ s))) +
        b • ∫ s in 0..t, S (t - s) (B (u₂ s) (v₂ s)) := by
  filter_upwards [h₁, h₂, ae_restrict_mem measurableSet_Ioo] with t ht₁ ht₂ ht
  have ha : IntervalIntegrable (fun s ↦ a • S (t - s) (B (u₁ s) (v₁ s))) volume 0 t := ht₁.smul a
  have hb : IntervalIntegrable (fun s ↦ b • S (t - s) (B (u₂ s) (v₂ s))) volume 0 t := ht₂.smul b
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add ha hb, intervalIntegral.integral_of_le ht.1.le,
    intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) h]
    with s hs
  rw [hs, map_add, map_smul, map_smul]

/-- A singular bound for a function on `(0, t)`, integrated. -/
private theorem setLIntegral_enorm_le_of_norm_le {V₁ V₂ W : Type*} [NormedAddCommGroup V₁]
    [NormedAddCommGroup V₂] [NormedAddCommGroup W] {a : ℝ} {F : ℝ → W} {f : ℝ → V₁} {g : ℝ → V₂}
    (h : ∀ s ∈ Ioo 0 t, ‖F s‖ ≤ C * (t - s) ^ a * (‖f s‖ * ‖g s‖)) :
    ∫⁻ s in Ioo 0 t, ‖F s‖ₑ ≤ C * ∫⁻ s in Ioo 0 t, ‖t - s‖ₑ ^ a * (‖f s‖ₑ * ‖g s‖ₑ) := by
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
  have hts : 0 < t - s := sub_pos.2 hs.2
  rw [Real.eNorm_of_nonneg hts.le, ENNReal.ofReal_rpow_of_pos hts, ← ofReal_norm, ← ofReal_norm,
    ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (h s hs)

section Bilinear

variable {V₁ V₂ W : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂] [NormedAddCommGroup W] [NormedSpace ℝ W] {P₁ : X →L[ℝ] V₁} {P₂ : X →L[ℝ] V₂}

/-- **Convergence of a bilinear Duhamel integral in `L^q`.** Let `2 < q`, let `S` take values in
the operators from `Y` to any normed space, and let `P₁`, `P₂` be continuous linear maps with
`‖S t (B x y)‖ ≤ C t ^ (-(1 - 1 / q)) ‖P₁ x‖ ‖P₂ y‖` for `t ∈ (0, T)`. For `u, v ∈ L^q(0, T)` the
integral `∫ s in 0..t, S (t - s) (B (u s) (v s))` converges for almost every `t ∈ (0, T)`. -/
theorem ae_intervalIntegrable_clm_apply_bilin {S : ℝ → Y →L[ℝ] W} (hq : 2 < q)
    (hS : ∀ y, ContinuousOn (S · y) (Ioi 0))
    (h : ∀ t ∈ Ioo 0 T, ∀ x y,
      ‖S t (B x y)‖ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖P₁ x‖ * ‖P₂ y‖))
    (hu : MemLp u q (volume.restrict (Ioo 0 T))) (hv : MemLp v q (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      IntervalIntegrable (fun s ↦ S (t - s) (B (u s) (v s))) volume 0 t := by
  have hu' : MemLp (fun t ↦ P₁ (u t)) q (volume.restrict (Ioo 0 T)) := P₁.comp_memLp' hu
  have hv' : MemLp (fun t ↦ P₂ (v t)) q (volume.restrict (Ioo 0 T)) := P₂.comp_memLp' hv
  have hfin := ae_setLIntegral_rpow_mul_lt_top (T := T) (f := fun s ↦ ‖P₁ (u s)‖ₑ)
    (g := fun s ↦ ‖P₂ (v s)‖ₑ) hq
    (by rw [eLpNorm_eNorm _ hu'.aestronglyMeasurable]; exact hu'.eLpNorm_ne_top)
    (by rw [eLpNorm_eNorm _ hv'.aestronglyMeasurable]; exact hv'.eLpNorm_ne_top)
  filter_upwards [hfin, ae_restrict_mem measurableSet_Ioo] with t ht htT
  have hμ : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right htT.2.le) le_rfl
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le htT.1.le]
  refine ⟨aestronglyMeasurable_clm_apply_sub hS
    (B.aestronglyMeasurable_comp₂ (hu.aestronglyMeasurable.mono_measure hμ)
      (hv.aestronglyMeasurable.mono_measure hμ)), ?_⟩
  exact (setLIntegral_enorm_le_of_norm_le fun s hs ↦
    h _ ⟨sub_pos.2 hs.2, by linarith [hs.1, htT.2]⟩ _ _).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ht)

/-- **The bilinear estimate in `L^q`.** Let `2 < q` and let `P`, `P₁`, `P₂` be continuous linear
maps with `‖P (S t (B x y))‖ ≤ C t ^ (-(1 - 1 / q)) ‖P₁ x‖ ‖P₂ y‖` for `t > 0`. Then
`t ↦ P (∫ s in 0..t, S (t - s) (B (u s) (v s)))` has norm at most
`K C ‖P₁ u‖_q ‖P₂ v‖_q` in `L^q(0, T)`, where `K = TauCeti.duhamelConst q`. -/
theorem eLpNorm_clm_integral_clm_apply_bilin_le (hq : 2 < q)
    (hS : ∀ y, ContinuousOn (S · y) (Ioi 0)) (P : X →L[ℝ] W)
    (h : ∀ t, 0 < t → ∀ x y,
      ‖P (S t (B x y))‖ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖P₁ x‖ * ‖P₂ y‖))
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 T)))
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo 0 T))) :
    eLpNorm (fun t ↦ P (∫ s in 0..t, S (t - s) (B (u s) (v s)))) q (volume.restrict (Ioo 0 T)) ≤
      duhamelConst q * C * (eLpNorm (fun t ↦ P₁ (u t)) q (volume.restrict (Ioo 0 T)) *
        eLpNorm (fun t ↦ P₂ (v t)) q (volume.restrict (Ioo 0 T))) := by
  have hm := P.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_integral_clm_apply_sub hS (B.aestronglyMeasurable_comp₂ hu hv))
  rw [← eLpNorm_eNorm _ hm, ← eLpNorm_eNorm _ (P₁.continuous.comp_aestronglyMeasurable hu),
    ← eLpNorm_eNorm _ (P₂.continuous.comp_aestronglyMeasurable hv)]
  refine eLpNorm_le_of_le_setLIntegral_rpow_mul hq hm.eNorm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine le_trans ?_ (setLIntegral_enorm_le_of_norm_le fun s hs ↦ h _ (sub_pos.2 hs.2) (u s) (v s))
  rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  by_cases hint : IntegrableOn (fun s ↦ S (t - s) (B (u s) (v s))) (Ioo 0 t)
  swap
  · simp [integral_undef hint]
  by_cases hX : CompleteSpace X
  swap
  · simp [integral_of_not_completeSpace hX]
  -- The integral commutes with `P` regarded as a map into the completion of `W`.
  let ι : W →L[ℝ] UniformSpace.Completion W := UniformSpace.Completion.toComplL
  have hι (w : W) : ‖ι w‖ₑ = ‖w‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg _ (UniformSpace.Completion.norm_coe w)
  rw [← hι, ← ContinuousLinearMap.comp_apply, ← (ι ∘L P).integral_comp_comm hint]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun s ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, hι]

/-- The bilinear estimate for classes in `L^q(0, T)`. -/
private theorem norm_compLpL_le_of_ae_eq_integral [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)
    (hS : ∀ y, ContinuousOn (S · y) (Ioi 0)) {P : X →L[ℝ] W}
    (h : ∀ t, 0 < t → ∀ x y,
      ‖P (S t (B x y))‖ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖P₁ x‖ * ‖P₂ y‖))
    {w z F : Lp X q (volume.restrict (Ioo 0 T))}
    (hF : F =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ∫ s in 0..t, S (t - s) (B (w s) (z s))) :
    ‖P.compLpL q (volume.restrict (Ioo 0 T)) F‖ ≤
      duhamelConst q * C * ‖P₁.compLpL q (volume.restrict (Ioo 0 T)) w‖ *
        ‖P₂.compLpL q (volume.restrict (Ioo 0 T)) z‖ := by
  have hle := eLpNorm_clm_integral_clm_apply_bilin_le hq hS P h
    (Lp.aestronglyMeasurable w) (Lp.aestronglyMeasurable z)
  have h₁ : eLpNorm (fun t ↦ P₁ (w t)) q (volume.restrict (Ioo 0 T)) ≠ ∞ :=
    (P₁.comp_memLp' (Lp.memLp w)).eLpNorm_ne_top
  have h₂ : eLpNorm (fun t ↦ P₂ (z t)) q (volume.restrict (Ioo 0 T)) ≠ ∞ :=
    (P₂.comp_memLp' (Lp.memLp z)).eLpNorm_ne_top
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (P₁.coeFn_compLpL w),
    eLpNorm_congr_ae (P₂.coeFn_compLpL z),
    eLpNorm_congr_ae ((P.coeFn_compLpL F).trans (hF.fun_comp P)), mul_assoc]
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, Function.comp_def] using
    ENNReal.toReal_mono (by finiteness) hle

end Bilinear

/-- **Uniqueness for quadratic Duhamel equations in `L^q`.** Let `2 < q` and let
`‖S t (B x y)‖ ≤ C t ^ (-(1 - 1 / q)) ‖x‖ ‖y‖` for `t > 0`. Two functions `u, v ∈ L^q(0, T)` that
satisfy `u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))` for almost every `t ∈ (0, T)` agree
almost everywhere. No smallness is assumed. -/
theorem ae_eq_of_ae_eq_add_integral_clm_apply_bilin (hq : 2 < q)
    (hS : ∀ y, ContinuousOn (S · y) (Ioi 0))
    (hSB : ∀ t, 0 < t → ∀ x y, ‖S t (B x y)‖ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖x‖ * ‖y‖))
    (hu : MemLp u q (volume.restrict (Ioo 0 T))) (hv : MemLp v q (volume.restrict (Ioo 0 T)))
    (hu_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)))
    (hv_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      v t = U t + ∫ s in 0..t, S (t - s) (B (v s) (v s))) :
    u =ᵐ[volume.restrict (Ioo 0 T)] v := by
  have hw : MemLp (fun t ↦ u t - v t) q (volume.restrict (Ioo 0 T)) := hu.sub hv
  have hg : MemLp (fun t ↦ ‖u t‖ + ‖v t‖) q (volume.restrict (Ioo 0 T)) := hu.norm.add hv.norm
  refine (ae_eq_zero_of_enorm_le_setLIntegral_rpow_mul (C := C) hq hw hg ?_).mono fun t ht ↦
    sub_eq_zero.1 ht
  have hint {x y : ℝ → X} (hx : MemLp x q (volume.restrict (Ioo 0 T)))
      (hy : MemLp y q (volume.restrict (Ioo 0 T))) := ae_intervalIntegrable_clm_apply_bilin
    (P₁ := .id ℝ X) (P₂ := .id ℝ X) hq hS (fun t ht ↦ hSB t ht.1) hx hy
  filter_upwards [hu_eq, hv_eq, hint hu hu, hint hv hv, ae_restrict_mem measurableSet_Ioo]
    with t hut hvt huu hvv ht
  -- `B u u - B v v = B u (u - v) + B (u - v) v`.
  have hdiff (s : ℝ) : S (t - s) (B (u s) (u s)) - S (t - s) (B (v s) (v s)) =
      S (t - s) (B (u s) (u s - v s)) + S (t - s) (B (u s - v s) (v s)) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hut, hvt, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub huu hvv,
    intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (setLIntegral_enorm_le_of_norm_le fun s hs ↦ ?_)
  have hts := sub_pos.2 hs.2
  rw [hdiff, Real.norm_of_nonneg (add_nonneg (norm_nonneg (u s)) (norm_nonneg (v s)))]
  calc _ ≤ C * (t - s) ^ (-(1 - (q : ℝ)⁻¹)) * (‖u s‖ * ‖u s - v s‖) +
        C * (t - s) ^ (-(1 - (q : ℝ)⁻¹)) * (‖u s - v s‖ * ‖v s‖) :=
      (norm_add_le _ _).trans (add_le_add (hSB _ hts _ _) (hSB _ hts _ _))
    _ = _ := by ring

/-- **Lipschitz dependence for quadratic Duhamel equations in `L^q`.** Let `2 < q`, let
`‖S t (B x y)‖ ≤ C t ^ (-(1 - 1 / q)) ‖D x‖ ‖y‖` for `t > 0`, and let `P` be a continuous linear
map for which `‖P (S t (B x y))‖` is bounded both by `C t ^ (-(1 - 1 / q)) ‖D x‖ ‖P y‖` and by
`C t ^ (-(1 - 1 / q)) ‖P x‖ ‖D y‖`. Let `u, v ∈ L^q(0, T)` satisfy
`u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))` and the same equation with free term `V`, for
almost every `t ∈ (0, T)`. If `κ = K C (‖D u‖_q + ‖D v‖_q) < 1`, where
`K = TauCeti.duhamelConst q`, then `‖P (u - v)‖_q ≤ (1 - κ)⁻¹ ‖P (U - V)‖_q`.

For `P = D` both bounds on `P` follow from a bound on `D (S t (B x y))` by `‖D x‖ ‖D y‖`, and for
`P = id` they are the bounds on `S t (B x y)` by `‖D x‖ ‖y‖` and by `‖x‖ ‖D y‖`. -/
theorem eLpNorm_clm_sub_le_of_ae_eq_add_integral_clm_apply_bilin {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {V : ℝ → X} (hq : 2 < q)
    (hS : ∀ y, ContinuousOn (S · y) (Ioi 0))
    (hl : ∀ t, 0 < t → ∀ x y, ‖S t (B x y)‖ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖D x‖ * ‖y‖))
    (P : X →L[ℝ] W)
    (hPl : ∀ t, 0 < t → ∀ x y,
      ‖P (S t (B x y))‖ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖D x‖ * ‖P y‖))
    (hPr : ∀ t, 0 < t → ∀ x y,
      ‖P (S t (B x y))‖ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖P x‖ * ‖D y‖))
    (hu : MemLp u q (volume.restrict (Ioo 0 T))) (hv : MemLp v q (volume.restrict (Ioo 0 T)))
    (hu_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)))
    (hv_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      v t = V t + ∫ s in 0..t, S (t - s) (B (v s) (v s)))
    (hsmall : duhamelConst q * C * (eLpNorm (fun t ↦ D (u t)) q (volume.restrict (Ioo 0 T)) +
      eLpNorm (fun t ↦ D (v t)) q (volume.restrict (Ioo 0 T))) < 1) :
    eLpNorm (fun t ↦ P (u t - v t)) q (volume.restrict (Ioo 0 T)) ≤
      (1 - duhamelConst q * C * (eLpNorm (fun t ↦ D (u t)) q (volume.restrict (Ioo 0 T)) +
        eLpNorm (fun t ↦ D (v t)) q (volume.restrict (Ioo 0 T))))⁻¹ *
        eLpNorm (fun t ↦ P (U t - V t)) q (volume.restrict (Ioo 0 T)) := by
  have hw : MemLp (fun t ↦ u t - v t) q (volume.restrict (Ioo 0 T)) := hu.sub hv
  have h₁ := eLpNorm_clm_integral_clm_apply_bilin_le hq hS P hPl hu.aestronglyMeasurable
    hw.aestronglyMeasurable
  have h₂ := eLpNorm_clm_integral_clm_apply_bilin_le hq hS P hPr hw.aestronglyMeasurable
    hv.aestronglyMeasurable
  set μ := volume.restrict (Ioo 0 T)
  set κ := duhamelConst q * C * (eLpNorm (fun t ↦ D (u t)) q μ + eLpNorm (fun t ↦ D (v t)) q μ)
  have hint {x y : ℝ → X} (hx : MemLp x q μ) (hy : MemLp y q μ) :=
    ae_intervalIntegrable_clm_apply_bilin (P₂ := .id ℝ X) hq hS (fun t ht ↦ hl t ht.1) hx hy
  -- `u - v = (U - V) + ∫ S (B u (u - v)) + ∫ S (B (u - v) v)`, since `B` is bilinear.
  have hdiff : (fun t ↦ P (u t - v t)) =ᵐ[μ] fun t ↦ P (U t - V t) +
      (P (∫ s in 0..t, S (t - s) (B (u s) (u s - v s))) +
        P (∫ s in 0..t, S (t - s) (B (u s - v s) (v s)))) := by
    filter_upwards [hu_eq, hv_eq, hint hu hu, hint hv hv, hint hu hw, hint hw hv]
      with t hut hvt huu hvv huw hwv
    have hsplit : (∫ s in 0..t, S (t - s) (B (u s) (u s))) -
        ∫ s in 0..t, S (t - s) (B (v s) (v s)) =
          (∫ s in 0..t, S (t - s) (B (u s) (u s - v s))) +
            ∫ s in 0..t, S (t - s) (B (u s - v s) (v s)) := by
      rw [← intervalIntegral.integral_sub huu hvv, ← intervalIntegral.integral_add huw hwv]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [map_sub, sub_apply]
      abel
    rw [← map_add, ← map_add, ← hsplit, hut, hvt]
    congr 1
    abel
  have hle : eLpNorm (fun t ↦ P (u t - v t)) q μ ≤ eLpNorm (fun t ↦ P (U t - V t)) q μ +
      κ * eLpNorm (fun t ↦ P (u t - v t)) q μ := by
    have hq₁ : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (one_lt_two.trans hq).le
    refine (eLpNorm_congr_ae hdiff).trans_le ((eLpNorm_add_le' q).trans ?_)
    rw [ENNReal.LpAddConst_of_one_le hq₁, one_mul]
    gcongr
    refine (eLpNorm_add_le' q).trans ?_
    rw [ENNReal.LpAddConst_of_one_le hq₁, one_mul]
    calc _ ≤ duhamelConst q * C * (eLpNorm (fun t ↦ D (u t)) q μ *
          eLpNorm (fun t ↦ P (u t - v t)) q μ) + duhamelConst q * C *
            (eLpNorm (fun t ↦ P (u t - v t)) q μ * eLpNorm (fun t ↦ D (v t)) q μ) :=
          add_le_add h₁ h₂
      _ = _ := by ring
  -- The inequality `a ≤ b + κ a` with `a < ∞` and `κ < 1` gives `a ≤ (1 - κ)⁻¹ b`.
  have ha : eLpNorm (fun t ↦ P (u t - v t)) q μ ≠ ∞ := (P.comp_memLp' hw).eLpNorm_ne_top
  have hκ : 1 - κ ≠ 0 := (tsub_pos_of_lt hsmall).ne'
  have hκ' : 1 - κ ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  refine (ENNReal.inv_mul_cancel_left hκ hκ').symm.trans_le ?_
  gcongr
  rw [ENNReal.sub_mul fun _ _ ↦ ha, one_mul]
  exact tsub_le_iff_right.2 hle

/-! ### Existence -/

section Existence

variable (hq : 2 < q) (hS : ∀ y, ContinuousOn (S · y) (Ioi 0))
  (hl : ∀ t, 0 < t → ∀ x y, ‖S t (B x y)‖ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖D x‖ * ‖y‖))
  (hr : ∀ t, 0 < t → ∀ x y, ‖S t (B x y)‖ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖x‖ * ‖D y‖))
  (hD : ∀ t, 0 < t → ∀ x y,
    ‖D (S t (B x y))‖ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖D x‖ * ‖D y‖))

include hq hS hl

/-- The bilinear Duhamel integral of functions in `L^q(0, T)` is in `L^q(0, T)`. -/
theorem memLp_integral_clm_apply_bilin (hu : MemLp u q (volume.restrict (Ioo 0 T)))
    (hv : MemLp v q (volume.restrict (Ioo 0 T))) :
    MemLp (fun t ↦ ∫ s in 0..t, S (t - s) (B (u s) (v s))) q (volume.restrict (Ioo 0 T)) :=
  (memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.2 (two_pos.trans hq).ne')).2 <|
    (eLpNorm_clm_integral_clm_apply_bilin_le (P₂ := .id ℝ X) hq hS (.id ℝ X) hl
    hu.aestronglyMeasurable hv.aestronglyMeasurable).trans_lt <|
      ENNReal.mul_lt_top (by finiteness) <| ENNReal.mul_lt_top
        (D.comp_memLp' hu).eLpNorm_lt_top hv.eLpNorm_lt_top

include hr hD

/-- The Duhamel term as a continuous bilinear map on `L^q(0, T)`. -/
private theorem exists_duhamel_bilin_Lp (T : ℝ) [Fact (1 ≤ (q : ℝ≥0∞))] :
    ∃ Q : Lp X q (volume.restrict (Ioo 0 T)) →L[ℝ] Lp X q (volume.restrict (Ioo 0 T)) →L[ℝ]
        Lp X q (volume.restrict (Ioo 0 T)),
      (∀ w z, ‖D.compLpL q (volume.restrict (Ioo 0 T)) (Q w z)‖ ≤
        duhamelConst q * C * ‖D.compLpL q (volume.restrict (Ioo 0 T)) w‖ *
          ‖D.compLpL q (volume.restrict (Ioo 0 T)) z‖) ∧
      (∀ w z, ‖Q w z‖ ≤
        duhamelConst q * C * ‖D.compLpL q (volume.restrict (Ioo 0 T)) w‖ * ‖z‖) ∧
      (∀ w z, ‖Q w z‖ ≤
        duhamelConst q * C * ‖w‖ * ‖D.compLpL q (volume.restrict (Ioo 0 T)) z‖) ∧
      ∀ w z, Q w z =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ ∫ s in 0..t, S (t - s) (B (w s) (z s)) := by
  set μ := volume.restrict (Ioo 0 T)
  have hmem (w z : Lp X q μ) := memLp_integral_clm_apply_bilin hq hS hl (Lp.memLp w) (Lp.memLp z)
  have hint (w z : Lp X q μ) := ae_intervalIntegrable_clm_apply_bilin (P₂ := .id ℝ X) hq hS
    (fun t ht ↦ hl t ht.1) (Lp.memLp w) (Lp.memLp z)
  -- Linearity in each argument holds for the integrands, hence for the integrals.
  have hlin {w z w₁ z₁ w₂ z₂ : Lp X q μ} (a b : ℝ)
      (h : ∀ᵐ s ∂μ, B (w s) (z s) = a • B (w₁ s) (z₁ s) + b • B (w₂ s) (z₂ s)) :
      (hmem w z).toLp _ = a • (hmem w₁ z₁).toLp _ + b • (hmem w₂ z₂).toLp _ := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _
      ((ae_integral_clm_apply_bilin_eq_smul_add_smul a b h (hint w₁ z₁) (hint w₂ z₂)).mono
        fun _ ht ↦ ht)
  let Q : Lp X q μ →ₗ[ℝ] Lp X q μ →ₗ[ℝ] Lp X q μ :=
    LinearMap.mk₂ ℝ (fun w z ↦ (hmem w z).toLp _)
      (fun w₁ w₂ z ↦ by
        rw [hlin (w := w₁ + w₂) (z := z) (w₁ := w₁) (z₁ := z) (w₂ := w₂) (z₂ := z) 1 1, one_smul,
          one_smul]
        filter_upwards [Lp.coeFn_add w₁ w₂] with s hs
        rw [hs, Pi.add_apply, map_add, add_apply, one_smul, one_smul])
      (fun c w z ↦ by
        rw [hlin (w := c • w) (z := z) (w₁ := w) (z₁ := z) (w₂ := w) (z₂ := z) c 0, zero_smul,
          add_zero]
        filter_upwards [Lp.coeFn_smul c w] with s hs
        rw [hs, Pi.smul_apply, map_smul, smul_apply, zero_smul, add_zero])
      (fun w z₁ z₂ ↦ by
        rw [hlin (w := w) (z := z₁ + z₂) (w₁ := w) (z₁ := z₁) (w₂ := w) (z₂ := z₂) 1 1, one_smul,
          one_smul]
        filter_upwards [Lp.coeFn_add z₁ z₂] with s hs
        rw [hs, Pi.add_apply, map_add, one_smul, one_smul])
      (fun c w z ↦ by
        rw [hlin (w := w) (z := c • z) (w₁ := w) (z₁ := z) (w₂ := w) (z₂ := z) c 0, zero_smul,
          add_zero]
        filter_upwards [Lp.coeFn_smul c z] with s hs
        rw [hs, Pi.smul_apply, map_smul, zero_smul, add_zero])
  have hQ (w z : Lp X q μ) : Q w z =ᵐ[μ] fun t ↦ ∫ s in 0..t, S (t - s) (B (w s) (z s)) :=
    (hmem w z).coeFn_toLp
  have hBl (w z : Lp X q μ) : ‖Q w z‖ ≤ duhamelConst q * C * ‖D.compLpL q μ w‖ * ‖z‖ := by
    simpa only [ContinuousLinearMap.id_compLpL, ContinuousLinearMap.id_apply] using
      norm_compLpL_le_of_ae_eq_integral (P := .id ℝ X) (P₂ := .id ℝ X) hq hS hl (hQ w z)
  have hBr (w z : Lp X q μ) : ‖Q w z‖ ≤ duhamelConst q * C * ‖w‖ * ‖D.compLpL q μ z‖ := by
    simpa only [ContinuousLinearMap.id_compLpL, ContinuousLinearMap.id_apply] using
      norm_compLpL_le_of_ae_eq_integral (P := .id ℝ X) (P₁ := .id ℝ X) hq hS hr (hQ w z)
  refine ⟨Q.mkContinuous₂ (duhamelConst q * C * ‖D.compLpL q μ‖) fun w z ↦ ?_,
    fun w z ↦ norm_compLpL_le_of_ae_eq_integral hq hS hD (hQ w z), hBl, hBr, hQ⟩
  refine (hBl w z).trans ?_
  rw [mul_assoc (duhamelConst q * C : ℝ) ‖D.compLpL q μ‖]
  gcongr
  exact (D.compLpL q μ).le_opNorm w

variable [CompleteSpace X]

/-- **Existence for quadratic Duhamel equations in `L^q`.** Let `2 < q`, and let `S t (B x y)`
satisfy, for `t > 0`, the bounds `C t ^ (-(1 - 1 / q)) ‖D x‖ ‖y‖` and
`C t ^ (-(1 - 1 / q)) ‖x‖ ‖D y‖` in `X`, and `C t ^ (-(1 - 1 / q)) ‖D x‖ ‖D y‖` after applying the
continuous linear map `D`. Let `U ∈ L^q(0, T)` with `4 K C ‖D U‖_q < 1`, where
`K = TauCeti.duhamelConst q`. Then `u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))` has a
solution in `L^q(0, T)`, for almost every `t`, with `‖D u‖_q ≤ 2 ‖D U‖_q` and
`‖u‖_q ≤ 2 ‖U‖_q`. The norm of `U` need not be small. -/
theorem exists_memLp_eq_add_integral_clm_apply_bilin
    (hU : MemLp U q (volume.restrict (Ioo 0 T)))
    (hsmall : 4 * duhamelConst q * C *
      eLpNorm (fun t ↦ D (U t)) q (volume.restrict (Ioo 0 T)) < 1) :
    ∃ u : ℝ → X, MemLp u q (volume.restrict (Ioo 0 T)) ∧
      eLpNorm (fun t ↦ D (u t)) q (volume.restrict (Ioo 0 T)) ≤
        2 * eLpNorm (fun t ↦ D (U t)) q (volume.restrict (Ioo 0 T)) ∧
      eLpNorm u q (volume.restrict (Ioo 0 T)) ≤ 2 * eLpNorm U q (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)) := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast (one_lt_two.trans hq).le⟩
  set μ := volume.restrict (Ioo 0 T)
  obtain ⟨Q, hQD, hQl, hQr, hQ⟩ := exists_duhamel_bilin_Lp hq hS hl hr hD T
  -- Smallness is measured in the seminorm `w ↦ ‖D w‖_q`.
  let p : Seminorm ℝ (Lp X q μ) := (normSeminorm ℝ (Lp Z q μ)).comp (D.compLpL q μ).toLinearMap
  have hp (w : Lp X q μ) : p w = (eLpNorm (fun t ↦ D (w t)) q μ).toReal :=
    (Lp.norm_def _).trans (congrArg _ (eLpNorm_congr_ae (D.coeFn_compLpL w)))
  have hDfin {w : ℝ → X} (hw : MemLp w q μ) : eLpNorm (fun t ↦ D (w t)) q μ ≠ ∞ :=
    (D.comp_memLp' hw).eLpNorm_ne_top
  have hpU : p (hU.toLp U) = (eLpNorm (fun t ↦ D (U t)) q μ).toReal :=
    (hp _).trans (congrArg _ (eLpNorm_congr_ae (hU.coeFn_toLp.fun_comp D)))
  obtain ⟨w, hw, hwp, hwn, -⟩ := Q.exists_add_apply_apply_eq_of_seminorm (p := p)
    (η := duhamelConst q * C) (a := hU.toLp U) (D.compLpL q μ).continuous.norm (by positivity)
    hQD hQl hQr (by
      rw [hpU, ← mul_assoc]
      simpa using (ENNReal.toReal_lt_toReal (by have := hDfin hU; finiteness)
        ENNReal.one_ne_top).2 hsmall)
  refine ⟨w, Lp.memLp w, ?_, ?_, ?_⟩
  · rw [hp, hpU] at hwp
    rw [← ENNReal.toReal_le_toReal (hDfin (Lp.memLp w)) (by have := hDfin hU; finiteness)]
    simpa using hwp
  · rw [← ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top w) (by have := hU.eLpNorm_ne_top; finiteness)]
    simpa [Lp.norm_toLp, Lp.norm_def w] using hwn
  · filter_upwards [hQ w w, hU.coeFn_toLp, Lp.coeFn_add (hU.toLp U) (Q w w)] with t h₁ h₂ h₃
    rw [hw, Pi.add_apply, h₁, h₂] at h₃
    exact h₃

/-- **The a priori bound for small free terms.** Under the hypotheses of
`TauCeti.exists_memLp_eq_add_integral_clm_apply_bilin`, every solution `u ∈ L^q(0, T)` of
`u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))` with `4 K C ‖D U‖_q < 1`, where
`K = TauCeti.duhamelConst q`, satisfies `‖D u‖_q ≤ 2 ‖D U‖_q`: it is the solution constructed
there, by uniqueness. -/
theorem eLpNorm_clm_le_two_mul_of_ae_eq_add_integral_clm_apply_bilin
    (hU : MemLp U q (volume.restrict (Ioo 0 T)))
    (hsmall : 4 * duhamelConst q * C *
      eLpNorm (fun t ↦ D (U t)) q (volume.restrict (Ioo 0 T)) < 1)
    (hu : MemLp u q (volume.restrict (Ioo 0 T)))
    (hu_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))) :
    eLpNorm (fun t ↦ D (u t)) q (volume.restrict (Ioo 0 T)) ≤
      2 * eLpNorm (fun t ↦ D (U t)) q (volume.restrict (Ioo 0 T)) := by
  obtain ⟨w, hw, hwD, -, hw_eq⟩ :=
    exists_memLp_eq_add_integral_clm_apply_bilin hq hS hl hr hD hU hsmall
  -- The bound `‖D x‖ ≤ ‖D‖ ‖x‖` turns the hypothesis `hl` into the bound needed for uniqueness.
  have hSB (t : ℝ) (ht : 0 < t) (x y : X) :
      ‖S t (B x y)‖ ≤ ((C * ‖D‖₊ : ℝ≥0) : ℝ) * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖x‖ * ‖y‖) := by
    have hx := D.le_opNorm x
    calc ‖S t (B x y)‖ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * ‖y‖ * ‖D x‖ :=
          (hl t ht x y).trans_eq (by ring)
      _ ≤ C * t ^ (-(1 - (q : ℝ)⁻¹)) * ‖y‖ * (‖D‖ * ‖x‖) := by gcongr
      _ = _ := by rw [NNReal.coe_mul, coe_nnNorm]; ring
  have huw := ae_eq_of_ae_eq_add_integral_clm_apply_bilin hq hS hSB hu hw hu_eq hw_eq
  exact (eLpNorm_congr_ae (huw.mono fun t (ht : u t = w t) ↦ congrArg D ht)).trans_le hwD

/-- **Lipschitz dependence on the free term for quadratic Duhamel equations in `L^q`.** Under the
hypotheses of `TauCeti.exists_memLp_eq_add_integral_clm_apply_bilin`, let `U, V ∈ L^q(0, T)` with
`4 K C ‖D U‖_q ≤ ρ` and `4 K C ‖D V‖_q ≤ ρ` for some `ρ < 1`, where `K = TauCeti.duhamelConst q`.
Then any solutions `u, v ∈ L^q(0, T)` of `u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))` and
of the same equation with free term `V` satisfy `‖D (u - v)‖_q ≤ (1 - ρ)⁻¹ ‖D (U - V)‖_q` and
`‖u - v‖_q ≤ (1 - ρ)⁻¹ ‖U - V‖_q`. -/
theorem eLpNorm_sub_le_of_ae_eq_add_integral_clm_apply_bilin {V : ℝ → X} {ρ : ℝ≥0∞} (hρ : ρ < 1)
    (hU : MemLp U q (volume.restrict (Ioo 0 T))) (hV : MemLp V q (volume.restrict (Ioo 0 T)))
    (hUs : 4 * duhamelConst q * C * eLpNorm (fun t ↦ D (U t)) q (volume.restrict (Ioo 0 T)) ≤ ρ)
    (hVs : 4 * duhamelConst q * C * eLpNorm (fun t ↦ D (V t)) q (volume.restrict (Ioo 0 T)) ≤ ρ)
    (hu : MemLp u q (volume.restrict (Ioo 0 T))) (hv : MemLp v q (volume.restrict (Ioo 0 T)))
    (hu_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)))
    (hv_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      v t = V t + ∫ s in 0..t, S (t - s) (B (v s) (v s))) :
    eLpNorm (fun t ↦ D (u t - v t)) q (volume.restrict (Ioo 0 T)) ≤
        (1 - ρ)⁻¹ * eLpNorm (fun t ↦ D (U t - V t)) q (volume.restrict (Ioo 0 T)) ∧
      eLpNorm (fun t ↦ u t - v t) q (volume.restrict (Ioo 0 T)) ≤
        (1 - ρ)⁻¹ * eLpNorm (fun t ↦ U t - V t) q (volume.restrict (Ioo 0 T)) := by
  set μ := volume.restrict (Ioo 0 T)
  have hDu := eLpNorm_clm_le_two_mul_of_ae_eq_add_integral_clm_apply_bilin hq hS hl hr hD hU
    (hUs.trans_lt hρ) hu hu_eq
  have hDv := eLpNorm_clm_le_two_mul_of_ae_eq_add_integral_clm_apply_bilin hq hS hl hr hD hV
    (hVs.trans_lt hρ) hv hv_eq
  -- `K C ‖D u‖_q ≤ 2 K C ‖D U‖_q ≤ ρ / 2`, and likewise for `v`.
  have hhalf {w W : ℝ → X} (hw : eLpNorm (fun t ↦ D (w t)) q μ ≤ 2 * eLpNorm (fun t ↦ D (W t)) q μ)
      (hW : 4 * duhamelConst q * C * eLpNorm (fun t ↦ D (W t)) q μ ≤ ρ) :
      duhamelConst q * C * eLpNorm (fun t ↦ D (w t)) q μ ≤ ρ / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    calc _ ≤ duhamelConst q * C * (2 * eLpNorm (fun t ↦ D (W t)) q μ) * 2 := by gcongr
      _ = 4 * duhamelConst q * C * eLpNorm (fun t ↦ D (W t)) q μ := by ring
      _ ≤ ρ := hW
  have hκ : duhamelConst q * C * (eLpNorm (fun t ↦ D (u t)) q μ +
      eLpNorm (fun t ↦ D (v t)) q μ) ≤ ρ := by
    rw [mul_add, ← ENNReal.add_halves ρ]
    exact add_le_add (hhalf hDu hUs) (hhalf hDv hVs)
  have hκ' := hκ.trans_lt hρ
  refine ⟨(eLpNorm_clm_sub_le_of_ae_eq_add_integral_clm_apply_bilin hq hS hl D hD hD hu hv hu_eq
    hv_eq hκ').trans (by gcongr), ?_⟩
  have h := eLpNorm_clm_sub_le_of_ae_eq_add_integral_clm_apply_bilin hq hS hl (.id ℝ X)
    (by simpa only [ContinuousLinearMap.id_apply] using hl)
    (by simpa only [ContinuousLinearMap.id_apply] using hr) hu hv hu_eq hv_eq hκ'
  simp only [ContinuousLinearMap.id_apply] at h
  exact h.trans (by gcongr)

/-- **Local existence for quadratic Duhamel equations in `L^q`.** Under the hypotheses of
`TauCeti.exists_memLp_eq_add_integral_clm_apply_bilin` on `S`, `B` and `D`, for every
`U ∈ L^q(0, T)`, `T > 0`, the equation `u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s))` has a
solution in `L^q(0, T')` for some `T' ∈ (0, T]`. -/
theorem exists_pos_memLp_eq_add_integral_clm_apply_bilin (hT : 0 < T)
    (hU : MemLp U q (volume.restrict (Ioo 0 T))) :
    ∃ T' ∈ Ioc 0 T, ∃ u : ℝ → X, MemLp u q (volume.restrict (Ioo 0 T')) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
        u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)) := by
  have hDU : MemLp (fun t ↦ D (U t)) q (volume.restrict (Ioo 0 T)) := D.comp_memLp' hU
  obtain ⟨ε, hε, hKε⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ 4 * duhamelConst q * C * ε < 1 := by
    refine ⟨(4 * duhamelConst q * C + 1)⁻¹, by positivity, ?_⟩
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact lt_add_one _
  obtain ⟨δ, hδ, hsmall⟩ := hDU.exists_pos_eLpNorm_indicator_le_of_subset_Icc
    Measure.restrict_le_self (by exact_mod_cast (one_lt_two.trans hq).le) ENNReal.coe_ne_top
    (ENNReal.coe_pos.2 hε)
  have hT' : min T δ ∈ Ioc 0 T := ⟨lt_min hT hδ, min_le_left _ _⟩
  have hsub : Ioo 0 (min T δ) ⊆ Ioo 0 T := Ioo_subset_Ioo_right hT'.2
  have hle := hsmall measurableSet_Ioo Ioo_subset_Icc_self
    ((sub_zero (min T δ)).trans_le (min_le_right _ _))
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub] at hle
  obtain ⟨u, hu, -, -, hu'⟩ := exists_memLp_eq_add_integral_clm_apply_bilin hq hS hl hr hD
    (hU.mono_measure (Measure.restrict_mono hsub le_rfl))
    ((mul_le_mul_right hle _).trans_lt (by exact_mod_cast hKε))
  exact ⟨_, hT', u, hu, hu'⟩

end Existence

end Duhamel

end TauCeti
