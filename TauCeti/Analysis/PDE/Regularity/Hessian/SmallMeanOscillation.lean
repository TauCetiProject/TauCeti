/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.PDE.Ellipticity.Contraction
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.PDE.Regularity.Hessian.OscillationDecay.Comparison
import TauCeti.Analysis.PDE.Regularity.SharpFunctionMethod
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Haar.Average
import TauCeti.MeasureTheory.Integral.Average

/-!
# The `W^{2,p}` estimate for coefficients of small mean oscillation

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, neither symmetric nor continuous in
general, and let `u ∈ W^{2,s}(ℝ^{n+1})`, `1 < s`, be a strong solution of the non-divergence-form
equation

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere.

Suppose that `a` is bounded by `Λ` and has small mean oscillation at every scale: on every ball `B`
there is a constant matrix `A`, uniformly elliptic with constants `0 < λ ≤ Λ`, whose mean deviation
`⨍_B ‖a - A‖` from `a` is at most `δ`. Both norms are operator norms of the attached bilinear forms
`TauCeti.PDE.matrixBilinearForm`, as in the divergence-form estimate
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le`. This file
proves the a priori estimate

`‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`, `1 < p < ∞`,

for every such `u` whose weak Hessian `D²u` lies in `Lᵖ`, with `C` and the threshold `δ` depending
only on `n`, `p`, `s`, `λ` and `Λ`
(`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`). For
`u ∈ W^{2,p}(ℝ^{n+1})` take `s = p`. Only the mean oscillation of `a` is controlled, not its
modulus of continuity, so coefficients with jumps are allowed as long as the jumps are small in
mean. Coefficients of vanishing mean oscillation have small mean oscillation on small balls only;
the passage from small balls to all scales, by localization, is not treated here. The membership
`D²u ∈ Lᵖ` is the a priori integrability that the Fefferman–Stein inequality requires.

## The argument

The proof is Krylov's sharp function method with mean oscillation in `L^γ` for an exponent
`1 < γ < p` with `γ ≤ s` (`TauCeti.PDE.exists_eLpNorm_le_of_forall_setAverage_norm_sub_rpow_le`),
applied to the operator-valued field `D²u`. Taking `γ` close to `1` is what reaches `p ≤ 2`.

* **One ball.** Let `x ∈ B_ρ = ball c ρ` and `r = κ ρ` with `κ ≥ 1`, and freeze the coefficients on
  `B_r` at the matrix `A` given by the hypothesis, so that `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = F` on `B_r` with
  `|F| ≤ |f| + (n + 1) ‖a - A‖ ‖D²u‖`. Split `u = w + h` on `B_r`, where `w ∈ W^{2,γ}(B_r)` solves
  the Dirichlet problem `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼw = F` with `‖D²w‖_{L^γ(B_r)} ≤ C ‖F‖_{L^γ(B_r)}`, `C`
  uniform in the ball and in `A`
  (`TauCeti.exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball`), and `h`
  solves the homogeneous constant-coefficient equation, so that the mean oscillation of `D²h` in
  `L^γ` decays like `κ^(-γ)` (in the `TauCeti.PDE` namespace,
  `setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`).
  With Hölder's inequality for the coefficient term this bounds the `L^γ` mean oscillation of `D²u`
  on `B_ρ` by `κ^(-γ) ⨍_{B_r} ‖D²u‖^γ + κ^(n + 1) (⨍_{B_r} |f|^γ +
  δ^(1/q') (⨍_{B_r} ‖D²u‖^(γq))^(1/q))`, up to constants, for Hölder conjugate exponents `q, q'`.
* **Sharp function and absorption.** These bounds on all balls give the estimate: the
  Fefferman–Stein inequality and the maximal inequality bound `∫ ‖D²u‖^p` by
  `(c₁ κ^(-p) + c₃ δ^(p/(γq'))) ∫ ‖D²u‖^p + c₂ ∫ |f|^p`. Choosing first `κ` large and then `δ`
  small, the first term is absorbed, since `∫ ‖D²u‖^p` is finite.

The argument is the same as for the divergence-form estimate in
`TauCeti.Analysis.PDE.Regularity.SmallMeanOscillation`, with the Hessian in place of the gradient
and a Dirichlet problem on balls in place of the energy comparison, which only works in `L²`.

The splitting on one ball for constant coefficients is
`TauCeti.PDE.exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add`, in
`TauCeti.Analysis.PDE.Regularity.Hessian.OscillationDecay.Comparison`; this file freezes the
coefficients and controls the frozen right-hand side.

## Main declarations

* `TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`: the
  `W^{2,p}` estimate for coefficients of small mean oscillation, `1 < p < ∞`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6 (the `W^{2,p}` estimate for
  non-divergence-form equations with coefficients of vanishing mean oscillation).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics **96**, AMS, 2008 (the sharp function method).
* H. Dong, D. Kim, *On the `Lₚ`-solvability of higher order parabolic and elliptic systems with
  BMO coefficients*, Arch. Ration. Mech. Anal. **199** (2011), 889–941 (mean oscillation estimates
  of the frozen problem in `L^γ`, `γ > 1`, by splitting on balls).
* C. Fefferman, E. M. Stein, *`H^p` spaces of several variables*, Acta Math. **129** (1972),
  137–193.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-! ### Mean oscillation in `L^γ` -/

section Rpow

/-- **The pointwise freezing bound in `L^γ`.** If `∑ᵢⱼ aᵢⱼ Hᵢⱼ = f` for a matrix `a` and `γ ≥ 1`,
then freezing `a` at `A` gives
`|∑ᵢⱼ Aᵢⱼ Hᵢⱼ| ^ γ ≤ 2^(γ - 1) (|f| ^ γ + (n + 1)^γ ‖a - A‖^γ ‖H‖^γ)`. -/
private theorem norm_contraction_rpow_le_of_contraction_eq
    {a A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {H : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {f γ : ℝ}
    (hγ : 1 ≤ γ) (hx : Matrix.contraction a H = f) :
    ‖Matrix.contraction A H‖ ^ γ ≤ 2 ^ (γ - 1) * (‖f‖ ^ γ + (n + 1) ^ γ *
      (‖matrixBilinearForm a - matrixBilinearForm A‖ ^ γ * ‖H‖ ^ γ)) := by
  have hθ : 0 ≤ ‖matrixBilinearForm a - matrixBilinearForm A‖ :=
    norm_nonneg (matrixBilinearForm a - matrixBilinearForm A)
  set θ := ‖matrixBilinearForm a - matrixBilinearForm A‖
  have hfr : |Matrix.contraction A H - f| ≤ (n + 1) * θ * ‖H‖ := by
    rw [← hx]
    exact_mod_cast
      Matrix.abs_contraction_sub_contraction_le_mul_norm_matrixBilinearForm_sub_mul_norm A a H
  have hle : ‖Matrix.contraction A H‖ ≤ ‖f‖ + (n + 1) * θ * ‖H‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (Matrix.contraction A H) f]
  calc ‖Matrix.contraction A H‖ ^ γ ≤ (‖f‖ + (n + 1) * θ * ‖H‖) ^ γ :=
        Real.rpow_le_rpow (norm_nonneg _) hle (zero_le_one.trans hγ)
    _ ≤ 2 ^ (γ - 1) * (‖f‖ ^ γ + ((n + 1) * θ * ‖H‖) ^ γ) :=
        Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (by positivity) hγ
    _ = 2 ^ (γ - 1) * (‖f‖ ^ γ + (n + 1) ^ γ * (θ ^ γ * ‖H‖ ^ γ)) := by
        rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by positivity) hθ,
          mul_assoc]

/-- **The frozen right-hand side in `L^γ`.** Let `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on a ball
`B_r`, with `D²u ∈ L^{γq}(B_r)` and `f ∈ L^γ(B_r)` for `γ ≥ 1` and Hölder conjugate exponents
`q, q'`, and let `‖a - A‖ ≤ K` on `B_r` with mean `⨍_{B_r} ‖a - A‖ ≤ δ`. Then the frozen
right-hand side `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu` satisfies

`⨍_{B_r} |∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu| ^ γ ≤ 2^(γ - 1) (⨍_{B_r} |f| ^ γ`
`  + (n + 1)^γ (K^(γq' - 1) δ)^(1/q') (⨍_{B_r} ‖D²u‖^(γq))^(1/q))`. -/
private theorem setAverage_abs_contraction_rpow_le {K : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (ball c r)))
    (haK : ∀ x ∈ ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K)
    {H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (heq : ∀ᵐ x ∂(volume.restrict (ball c r)), ∑ i, ∑ j, a x i j *
      ⟪H x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = f x)
    {γ q q' : ℝ} (hγ : 1 ≤ γ) (hq : q.HolderConjugate q')
    (hH : MemLp H (ENNReal.ofReal (γ * q)) (volume.restrict (ball c r)))
    (hf : MemLp f (ENNReal.ofReal γ) (volume.restrict (ball c r))) (hK : 0 ≤ K) {δ : ℝ}
    (hδ : ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) :
    ⨍ x in ball c r, ‖Matrix.contraction A (H x)‖ ^ γ ≤
      2 ^ (γ - 1) * ((⨍ x in ball c r, ‖f x‖ ^ γ) + (n + 1) ^ γ *
        ((K ^ (γ * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in ball c r, ‖H x‖ ^ (γ * q)) ^ q⁻¹)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
  have hθm : AEStronglyMeasurable θ (volume.restrict (ball c r)) :=
    aestronglyMeasurable_norm_matrixBilinearForm_sub ha A
  have hθ' : ∀ x, 0 ≤ θ x := fun x =>
    norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)
  have hθ : ∀ᵐ x ∂volume.restrict (ball c r), 0 ≤ θ x ∧ θ x ≤ K :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx => ⟨hθ' x, haK x hx⟩
  have hHγ : MemLp H (ENNReal.ofReal γ) (volume.restrict (ball c r)) :=
    hH.mono_exponent (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hγ0.le hq.lt.le))
  have hθH : IntegrableOn (fun x => θ x ^ γ * ‖H x‖ ^ γ) (ball c r) := by
    refine ((memLp_ofReal_iff_integrable_norm_rpow hγ0 hHγ.aestronglyMeasurable).1 hHγ).const_mul
      (K ^ γ) |>.mono' ((hθm.aemeasurable.pow_const γ).mul
        (hHγ.aestronglyMeasurable.norm.aemeasurable.pow_const γ)).aestronglyMeasurable ?_
    filter_upwards [hθ] with x hx
    rw [Real.norm_of_nonneg (by have := hx.1; positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1 hx.2 hγ0.le) (by positivity)
  -- Convexity of `t ↦ t^γ` on the freezing bound, then Hölder's inequality for the coefficient
  -- term.
  refine (setAverage_le_mul_add_of_ae_le (k := 2 ^ (γ - 1))
    (f := fun x => ‖Matrix.contraction A (H x)‖ ^ γ)
    ((memLp_ofReal_iff_integrable_norm_rpow hγ0 hf.aestronglyMeasurable).1 hf)
    (hθH.const_mul ((n + 1) ^ γ)) (ae_of_all _ fun x => by positivity) ?_).trans ?_
  · filter_upwards [heq] with x hx
    rw [← Matrix.contraction_apply] at hx
    -- Freezing the coefficients at `A` changes the right-hand side by at most `(n + 1) θ ‖D²u‖`.
    exact norm_contraction_rpow_le_of_contraction_eq hγ hx
  · rw [setAverage_eq (f := fun x => (n + 1) ^ γ * (θ x ^ γ * ‖H x‖ ^ γ)), smul_eq_mul,
      integral_const_mul, mul_left_comm, ← smul_eq_mul (a := (volume.real (ball c r))⁻¹),
      ← setAverage_eq]
    have hHo : ⨍ x in ball c r, θ x ^ γ * ‖H x‖ ^ γ ≤
        (K ^ (γ * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in ball c r, ‖H x‖ ^ (γ * q)) ^ q⁻¹ := by
      refine (setAverage_rpow_mul_norm_rpow_le_of_ae_le hγ hq hθm hθ hH).trans ?_
      gcongr
      · exact Real.rpow_nonneg (average_nonneg fun x => by positivity) _
      · exact mul_nonneg (Real.rpow_nonneg hK _) (average_nonneg fun x => hθ' x)
      · exact inv_nonneg.2 hq.symm.pos.le
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hHo (by positivity))) (by positivity)

/-- **The mean oscillation estimate in `L^γ` on one ball.** Let `1 < γ`, let `u ∈ W^{2,s}(ℝ^{n+1})`
with `D²u ∈ Lᵖ` solve `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere, let `κ ≥ 1`, and freeze the
coefficients on `B_{κρ}` at an elliptic constant matrix `A` whose mean deviation from `a` there is
at most `δ`. Let `C` be a constant of the comparison estimate for `A` on `B_{κρ}`
(`exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add`), whose datum is the
frozen right-hand side `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`. Then the mean oscillation in `L^γ` of `H = D²u` on `B_ρ`
is bounded by the averages over `B_{κρ}` of `‖H‖ ^ γ`, of `|f| ^ γ` and of `‖H‖ ^ (γ q)`, the first
with the small factor `κ^(-γ)` and the last with the factor `δ^(1/q')`. -/
private theorem setAverage_norm_iteratedGradient_sub_rpow_le
    {lam Lam C γ : ℝ} (hC0 : 0 ≤ C) (hγ : 1 < γ)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ s 2}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ∀ᵐ x, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    {p : ℝ≥0∞}
    (hHp : MemLp (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p volume)
    (hfp : MemLp f p volume)
    {q q' : ℝ} (hq : q.HolderConjugate q') (hqp : ENNReal.ofReal (γ * q) ≤ p)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : EuclideanSpace ℝ (Fin (n + 1))}
    {ρ κ δ : ℝ} (hρ : 0 < ρ) (hκ : 1 ≤ κ)
    (hA : UniformlyEllipticOn (ball c (κ * ρ)) (fun _ => A) lam Lam)
    (hδ : ⨍ y in ball c (κ * ρ), ‖matrixBilinearForm (a y) - matrixBilinearForm A‖ ≤ δ)
    (hcomp : ⨍ y in ball c ρ,
        ‖Wkp.iteratedGradient 1 u y - ⨍ z in ball c ρ, Wkp.iteratedGradient 1 u z‖ ^ γ ≤
      C * (ρ / (κ * ρ)) ^ γ * (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u y‖ ^ γ) +
        C * (κ * ρ / ρ) ^ (n + 1) *
          ⨍ y in ball c (κ * ρ), ‖Matrix.contraction A (Wkp.iteratedGradient 1 u y)‖ ^ γ) :
    ⨍ y in ball c ρ,
        ‖Wkp.iteratedGradient 1 u y - ⨍ z in ball c ρ, Wkp.iteratedGradient 1 u z‖ ^ γ ≤
      C / κ ^ γ * (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u y‖ ^ γ) +
        C * 2 ^ (γ - 1) * κ ^ (n + 1) * (⨍ y in ball c (κ * ρ), ‖f y‖ ^ γ) +
          C * 2 ^ (γ - 1) * (n + 1) ^ γ * κ ^ (n + 1) *
            (((2 * Lam) ^ (γ * q' - 1) * δ) ^ q'⁻¹ *
              (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u y‖ ^ (γ * q)) ^ q⁻¹) := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hr : 0 < κ * ρ := mul_pos hκ0 hρ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγp : ENNReal.ofReal γ ≤ p :=
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hγ0.le hq.lt.le)).trans hqp
  have : IsFiniteMeasure (volume.restrict (ball c (κ * ρ))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- The frozen right-hand side, with `‖a - A‖ ≤ 2Λ` on `B_{κρ}`.
  have hLam : 0 ≤ Lam := (norm_nonneg (matrixBilinearForm (a c))).trans (hbd c)
  have hF := setAverage_abs_contraction_rpow_le ha.restrict (K := 2 * Lam)
    (fun x _ => hA.norm_matrixBilinearForm_sub_le_two_mul (mem_ball_self hr) (hbd x))
    (ae_restrict_of_ae hu) hγ.le hq ((hHp.restrict _).mono_exponent hqp)
    ((hfp.restrict _).mono_exponent hγp) (by positivity) hδ
  -- `ρ / (κ ρ) = κ⁻¹` and `κ ρ / ρ = κ`.
  rw [show ρ / (κ * ρ) = κ⁻¹ by field_simp, show κ * ρ / ρ = κ by field_simp,
    Real.inv_rpow hκ0.le, ← div_eq_mul_inv] at hcomp
  refine hcomp.trans ?_
  rw [add_assoc]
  gcongr
  calc C * κ ^ (n + 1) *
        ⨍ y in ball c (κ * ρ), ‖Matrix.contraction A (Wkp.iteratedGradient 1 u y)‖ ^ γ
      ≤ C * κ ^ (n + 1) * (2 ^ (γ - 1) *
          ((⨍ y in ball c (κ * ρ), ‖f y‖ ^ γ) + (n + 1) ^ γ *
            (((2 * Lam) ^ (γ * q' - 1) * δ) ^ q'⁻¹ *
              (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u y‖ ^ (γ * q)) ^ q⁻¹))) := by
        gcongr
    _ = _ := by ring

end Rpow

/-- **The `W^{2,p}` estimate for coefficients of small mean oscillation.** Let `1 < p < ∞`,
`1 < s` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only on `n`, `p`, `s`,
`λ` and `Λ`, with the following property. Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`
bounded by `Λ`, such that on every ball `B` some constant matrix `A`, uniformly elliptic with
constants `λ, Λ`, has mean deviation `⨍_B ‖a - A‖ ≤ δ` from `a`; both norms are operator norms of
the attached bilinear forms. Let `u ∈ W^{2,s}(ℝ^{n+1})` solve `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost
everywhere, with `f ∈ Lᵖ`, and let the weak Hessian `D²u` lie in `Lᵖ`. Then

`‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`.

Neither continuity nor symmetry of `a` is assumed. For `u ∈ W^{2,p}(ℝ^{n+1})` take `s = p`. -/
theorem exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le {p s : ℝ≥0∞}
    [Fact (1 ≤ s)] (hp : 1 < p) (hp_top : p ≠ ∞) (hs : 1 < s) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ s 2)
          (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          (∀ᵐ x, ∑ i, ∑ j, a x i j *
            ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
              f x) →
          MemLp (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p volume →
          MemLp f p volume →
          eLpNorm (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p volume ≤
            C * eLpNorm f p volume := by
  -- Without `0 < λ` no matrix is uniformly elliptic, and the hypothesis on `a` cannot hold.
  rcases le_or_gt lam 0 with hlam | hlam
  · refine ⟨0, 1, one_pos, fun {a} _ _ hosc => ?_⟩
    obtain ⟨A, hA, -⟩ := hosc 0 1 one_pos
    exact absurd hA.pos (not_lt.2 hlam)
  -- An exponent `1 < γ` with `γ < p` and `γ ≤ s`, for the mean oscillation in `L^γ`.
  obtain ⟨γ, -, h1γ, hγps⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min hp hs)
  have hγ : 1 < γ := ENNReal.one_lt_ofReal.1 h1γ
  have hγp : ENNReal.ofReal γ < p := hγps.trans_le (min_le_left _ _)
  have hγs : ENNReal.ofReal γ ≤ s := hγps.le.trans (min_le_right _ _)
  -- The comparison estimate on one ball for constant coefficients.
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add (n := n) (Lam := Lam)
      hlam hγ
  -- Krylov's sharp function method with mean oscillation in `L^γ`.
  obtain ⟨C, δ, hδ, h⟩ := exists_eLpNorm_le_of_forall_setAverage_norm_sub_rpow_le (n := n)
    (E := EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (F := ℝ)
    hγ.le hγp hp_top C₀ (C₀ * 2 ^ (γ - 1)) (C₀ * 2 ^ (γ - 1) * (n + 1) ^ γ) (2 * Lam)
  refine ⟨C, δ, hδ, fun {a} ha hbd hosc u f hu hgp hfp =>
    h hgp hfp fun q q' hq hqp c ρ κ hρ hκ => ?_⟩
  -- Freeze the coefficients on `B_{κρ}` and apply the mean oscillation estimate on one ball.
  obtain ⟨A, hA, hδA⟩ := hosc c (κ * ρ) (mul_pos (zero_lt_one.trans_le hκ) hρ)
  exact (setAverage_norm_iteratedGradient_sub_rpow_le hC₀0 hγ ha hbd hu hgp hfp hq hqp hρ hκ hA
    hδA (hC₀ u hγs hA (ae_of_all _ fun x => (Matrix.contraction_apply _ _).symm) hρ
      (le_mul_of_one_le_left hρ.le hκ))).trans_eq (by ring)

end PDE

end TauCeti
