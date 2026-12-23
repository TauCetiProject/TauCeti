/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.Analysis.PDE.Ellipticity.Contraction
import TauCeti.Analysis.PDE.Ellipticity.Perturbation
import TauCeti.Analysis.PDE.Regularity.Hessian.OneBall
import TauCeti.Analysis.PDE.Regularity.SharpFunctionMethod
import TauCeti.MeasureTheory.Function.Lp.Restriction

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
  `setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`). This
  is the estimate on one ball for constant coefficients
  (`TauCeti.PDE.exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add`, in
  `TauCeti.Analysis.PDE.Regularity.Hessian.OneBall`). With Hölder's inequality for the
  coefficient term (`TauCeti.PDE.setAverage_norm_contraction_rpow_le`) this bounds the `L^γ`
  mean oscillation of `D²u` on `B_ρ` by `κ^(-γ) ⨍_{B_r} ‖D²u‖^γ + κ^(n + 1) (⨍_{B_r} |f|^γ +
  δ^(1/q') (⨍_{B_r} ‖D²u‖^(γq))^(1/q))`, up to constants, for Hölder conjugate exponents `q, q'`.
* **Sharp function and absorption.** These bounds on all balls give the estimate: the
  Fefferman–Stein inequality and the maximal inequality bound `∫ ‖D²u‖^p` by
  `(c₁ κ^(-p) + c₃ δ^(p/(γq'))) ∫ ‖D²u‖^p + c₂ ∫ |f|^p`. Choosing first `κ` large and then `δ`
  small, the first term is absorbed, since `∫ ‖D²u‖^p` is finite.

The argument is the same as for the divergence-form estimate in
`TauCeti.Analysis.PDE.Regularity.SmallMeanOscillation`, with the Hessian in place of the gradient
and a Dirichlet problem on balls in place of the energy comparison, which only works in `L²`.

## Main declarations

* `TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`: the
  `W^{2,p}` estimate for coefficients of small mean oscillation, `1 < p < ∞`.
* `TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le_of_le_mul`:
  the same estimate normalized by the ellipticity constant, `‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ} / λ`, with
  `C` and `δ` depending on `λ` and `Λ` only through a bound for `Λ / λ`, and the mean deviation
  measured relative to `λ`. Dividing `a` and `f` by `λ` changes no solution, so it is the estimate
  at the ellipticity constants `1` and `Λ / λ`.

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
  -- The mean oscillation estimate on one ball for constant coefficients.
  obtain ⟨C₁, hC₁, hone⟩ :=
    exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add (n := n) (Lam := Lam)
      hlam hγ
  -- Krylov's sharp function method with mean oscillation in `L^γ`.
  obtain ⟨C, δ, hδ, h⟩ := exists_eLpNorm_le_of_forall_setAverage_norm_sub_rpow_le (n := n)
    (E := EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (F := ℝ)
    hγ.le hγp hp_top C₁ (C₁ * 2 ^ (γ - 1)) (C₁ * 2 ^ (γ - 1) * (n + 1) ^ γ) (2 * Lam)
  refine ⟨C, δ, hδ, fun {a} ha hbd hosc u f hu hgp hfp =>
    h hgp hfp fun q q' hq hqp c ρ κ hρ hκ => ?_⟩
  have hκρ : 0 < κ * ρ := mul_pos (zero_lt_one.trans_le hκ) hρ
  have hγp' : ENNReal.ofReal γ ≤ p :=
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (zero_lt_one.trans hγ).le hq.lt.le)).trans
      hqp
  -- Freeze the coefficients on `B_{κρ}` at `A`, with `‖a - A‖ ≤ 2Λ` there.
  obtain ⟨A, hA, hδA⟩ := hosc c (κ * ρ) hκρ
  have hLam : 0 ≤ Lam := (norm_nonneg (matrixBilinearForm (a c))).trans (hbd c)
  have : IsFiniteMeasure (volume.restrict (ball c (κ * ρ))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hF := setAverage_norm_contraction_rpow_le measurableSet_ball measure_ball_lt_top.ne
    ha.restrict (K := 2 * Lam)
    (fun x _ => hA.norm_matrixBilinearForm_sub_le_two_mul (mem_ball_self hκρ) (hbd x))
    (ae_restrict_of_ae hu) hγ.le hq ((hgp.restrict _).mono_exponent hqp)
    ((hfp.restrict _).mono_exponent hγp') (by positivity) hδA
  have hone' := hone u 0 hγs hρ hκ (subset_univ _) hA
  simp only [sub_zero] at hone'
  refine hone'.trans ?_
  calc _ ≤ C₁ / κ ^ γ * (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u y‖ ^ γ) +
        C₁ * κ ^ (n + 1) * (2 ^ (γ - 1) * ((⨍ x in ball c (κ * ρ), ‖f x‖ ^ γ) + (n + 1) ^ γ *
          (((2 * Lam) ^ (γ * q' - 1) * δ) ^ q'⁻¹ *
            (⨍ x in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u x‖ ^ (γ * q)) ^ q⁻¹))) := by
        gcongr
    _ = _ := by ring

/-- **The `W^{2,p}` estimate for coefficients of small mean oscillation, normalized by the
ellipticity constant.** Let `1 < p < ∞`, `1 < s` and fix `ratio`. There are constants `C` and
`δ > 0`, depending only on `n`, `p`, `s` and `ratio`, with the following property. Let `a` be a
measurable coefficient matrix on `ℝ^{n+1}` bounded by `Λ`, with `Λ ≤ ratio · λ`, such that on
every ball `B` some constant matrix `A`, uniformly elliptic with constants `λ, Λ`, has mean
deviation `⨍_B ‖a - A‖ ≤ δ λ` from `a`. Let `u ∈ W^{2,s}(ℝ^{n+1})` solve `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f`
almost everywhere, with the weak Hessian `D²u` in `Lᵖ` (so `f ∈ Lᵖ`, as `a` is bounded). Then

`‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ} / λ`.

Compare `TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`,
whose constant and threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le_of_le_mul
    {p s : ℝ≥0∞} [Fact (1 ≤ s)] (hp : 1 < p) (hp_top : p ≠ ∞) (hs : 1 < s) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ * lam) →
        ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ s 2)
          (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          (∀ᵐ x, ∑ i, ∑ j, a x i j *
            ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
              f x) →
          MemLp (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p volume →
          eLpNorm (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le (n := n) hp hp_top hs
      1 ratio
  refine ⟨C, δ, hδ, fun {a lam Lam} ham hbd hratio hosc u f hu hgp => ?_⟩
  obtain ⟨A, hA, -⟩ := hosc 0 1 one_pos
  have hlam := hA.pos
  -- `f ∈ Lᵖ`, since `|∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu| ≤ (n + 1) Λ ‖D²u‖`.
  have hfp : MemLp f p volume :=
    (hgp.of_le_mul (ham.matrix_contraction hgp.aestronglyMeasurable) (.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (Matrix.abs_contraction_le_mul_norm_matrixBilinearForm_mul_norm _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd x) (Nat.cast_nonneg _))
          (norm_nonneg _)))).ae_eq
      (by filter_upwards [hu] with x hx; rw [Matrix.contraction_apply, hx])
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a` and `λ⁻¹ f`.
  have key := h (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (fun c r hr => (hosc c r hr).imp' (lam⁻¹ • ·) fun _ =>
      uniformlyEllipticOn_inv_smul_and_setAverage_le_of_le_mul hratio)
    u (lam⁻¹ • f) (hu.mono fun x hx => by
      simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx])
    hgp (hfp.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key

end PDE

end TauCeti
