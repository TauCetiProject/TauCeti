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
import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Ball
import TauCeti.Analysis.PDE.Regularity.Hessian.OscillationDecay
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Haar.Average
import TauCeti.MeasureTheory.Integral.Average

/-!
# Mean oscillation of the Hessian in `L^γ` on one ball

This file collects the local estimates in `L^γ`, `γ > 1`, behind the `W^{2,p}` estimates for
non-divergence-form equations `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` whose coefficients have small mean oscillation,
in the whole space and up to a flat boundary. Neither needs the sharp function method.

* **Freezing the coefficients.** Let `∑ᵢⱼ aᵢⱼ Hᵢⱼ = f` on a measurable set `s` of finite measure,
  for instance `H = D²u` for a strong solution `u`, and freeze `a` at a constant matrix `A` with
  `‖a - A‖ ≤ K` on `s`. Hölder's inequality bounds the mean of `|∑ᵢⱼ Aᵢⱼ Hᵢⱼ|^γ` over `s` by those
  of `|f|^γ` and of `‖H‖^(γq)`, the latter with the factor `δ^(1/q')`, where `δ` bounds the mean
  deviation `⨍_s ‖a - A‖` and `q, q'` are Hölder conjugate exponents
  (`TauCeti.PDE.setAverage_norm_contraction_rpow_le`).
* **One ball for constant coefficients.** Let `A` be uniformly elliptic with constants `λ, Λ`,
  `κ ≥ 1`, and `u ∈ W^{2,s}(Ω)`, `γ ≤ s`, on an open set `Ω` containing `B_{κρ} = B(c, κ ρ)`.
  With no equation assumed, there is `C = C(n, γ, λ, Λ)` such that

  `⨍_{B_ρ} ‖D²u - (D²u)_{B_ρ}‖^γ ≤ C κ^(-γ) ⨍_{B_{κρ}} ‖D²u‖^γ`
  `  + C κ^(n + 1) ⨍_{B_{κρ}} |∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu|^γ`

  (`TauCeti.PDE.exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add`).

## The argument

On `B_r`, `r = κ ρ`, split `u = w + h`, where `w ∈ W^{2,γ}(B_r)` solves the Dirichlet problem
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼw = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu` with `‖D²w‖_{L^γ(B_r)} ≤ C ‖∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu‖_{L^γ(B_r)}`, `C`
uniform in the ball and in `A`
(`TauCeti.exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball`), and `h`
solves the homogeneous constant-coefficient equation, so that the mean oscillation of `D²h` in
`L^γ` decays like `κ^(-γ)` (in the `TauCeti.PDE` namespace,
`setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`).

## References

* H. Dong, D. Kim, *On the `Lₚ`-solvability of higher order parabolic and elliptic systems with
  BMO coefficients*, Arch. Ration. Mech. Anal. **199** (2011), 889–941 (mean oscillation estimates
  of the frozen problem in `L^γ`, `γ > 1`, by splitting on balls).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics **96**, AMS, 2008.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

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

/-- **The frozen right-hand side in `L^γ`.** Let `∑ᵢⱼ aᵢⱼ Hᵢⱼ = f` almost everywhere on a
measurable set `s` of finite measure, for instance `H = D²u` for a strong solution `u`, with
`H ∈ L^{γq}(s)` and `f ∈ L^γ(s)` for `γ ≥ 1` and Hölder conjugate exponents `q, q'`, and let
`‖a - A‖ ≤ K` on `s` with mean `⨍_s ‖a - A‖ ≤ δ`. Then the frozen right-hand side
`∑ᵢⱼ Aᵢⱼ Hᵢⱼ` satisfies

`⨍_s |∑ᵢⱼ Aᵢⱼ Hᵢⱼ| ^ γ ≤ 2^(γ - 1) (⨍_s |f| ^ γ`
`  + (n + 1)^γ (K^(γq' - 1) δ)^(1/q') (⨍_s ‖H‖^(γq))^(1/q))`.

The coefficients enter only through their mean deviation `δ` from `A`. -/
theorem setAverage_norm_contraction_rpow_le {K : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) (ha : AEStronglyMeasurable a (volume.restrict s))
    (haK : ∀ x ∈ s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K)
    {H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (heq : ∀ᵐ x ∂(volume.restrict s), ∑ i, ∑ j, a x i j *
      ⟪H x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = f x)
    {γ q q' : ℝ} (hγ : 1 ≤ γ) (hq : q.HolderConjugate q')
    (hH : MemLp H (ENNReal.ofReal (γ * q)) (volume.restrict s))
    (hf : MemLp f (ENNReal.ofReal γ) (volume.restrict s)) (hK : 0 ≤ K) {δ : ℝ}
    (hδ : ⨍ x in s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) :
    ⨍ x in s, ‖Matrix.contraction A (H x)‖ ^ γ ≤
      2 ^ (γ - 1) * ((⨍ x in s, ‖f x‖ ^ γ) + (n + 1) ^ γ *
        ((K ^ (γ * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in s, ‖H x‖ ^ (γ * q)) ^ q⁻¹)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.2 hs'
  set θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
  have hθm : AEStronglyMeasurable θ (volume.restrict s) :=
    aestronglyMeasurable_norm_matrixBilinearForm_sub ha A
  have hθ' : ∀ x, 0 ≤ θ x := fun x =>
    norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)
  have hθ : ∀ᵐ x ∂volume.restrict (s), 0 ≤ θ x ∧ θ x ≤ K :=
    (ae_restrict_mem hs).mono fun x hx => ⟨hθ' x, haK x hx⟩
  have hHγ : MemLp H (ENNReal.ofReal γ) (volume.restrict s) :=
    hH.mono_exponent (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hγ0.le hq.lt.le))
  have hθH : IntegrableOn (fun x => θ x ^ γ * ‖H x‖ ^ γ) (s) := by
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
      integral_const_mul, mul_left_comm, ← smul_eq_mul (a := (volume.real (s))⁻¹),
      ← setAverage_eq]
    have hHo : ⨍ x in s, θ x ^ γ * ‖H x‖ ^ γ ≤
        (K ^ (γ * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in s, ‖H x‖ ^ (γ * q)) ^ q⁻¹ := by
      refine (setAverage_rpow_mul_norm_rpow_le_of_ae_le hγ hq hθm hθ hH).trans ?_
      gcongr
      · exact Real.rpow_nonneg (average_nonneg fun x => by positivity) _
      · exact mul_nonneg (Real.rpow_nonneg hK _) (average_nonneg fun x => hθ' x)
      · exact inv_nonneg.2 hq.symm.pos.le
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hHo (by positivity))) (by positivity)

/-- **Splitting on one ball.** Let `u ∈ W^{2,s}(Ω)`, `1 < γ ≤ s`, let `C ≥ 0` be a constant of the
`W^{2,γ}` estimate for constant coefficients on balls, and let `A` be elliptic. On a ball
`B_r ⊆ Ω` the Hessian of `u` splits as `D²u = D²h + D²w` with `h, w ∈ W^{2,γ}(B_r)`, where `h`
solves the homogeneous equation `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼh = 0` and `w` solves the Dirichlet problem with
datum `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`, so that `⨍_{B_r} ‖D²w‖^γ ≤ C^γ ⨍_{B_r} |∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu|^γ`. -/
private theorem exists_iteratedGradient_ae_eq_add {lam Lam C γ : ℝ} (hC0 : 0 ≤ C) (hγ : 1 < γ)
    [Fact (1 ≤ ENNReal.ofReal γ)]
    (hC : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ‖matrixBilinearForm A‖ ≤ Lam →
      ∀ (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ), 0 < R →
      ∀ Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))),
        (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball x₀ R →
      ∀ f : Lp ℝ (ENNReal.ofReal γ)
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Omega),
        ∃ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega
            (ENNReal.ofReal γ) 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega (ENNReal.ofReal γ) ∧
          (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Omega,
            ∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ = f x) ∧
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hγs : ENNReal.ofReal γ ≤ s)
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega s 2)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hAΛ : ‖matrixBilinearForm A‖ ≤ Lam) (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ}
    (hr : 0 < r) (hcr : ball c r ⊆ Omega) :
    ∃ h w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⟨ball c r, isOpen_ball⟩
        (ENNReal.ofReal γ) 2,
      (∀ᵐ x ∂volume.restrict (ball c r), Wkp.iteratedGradient 1 u x =
        Wkp.iteratedGradient 1 h x + Wkp.iteratedGradient 1 w x) ∧
      (∀ᵐ x ∂volume.restrict (ball c r), ∑ i, ∑ j, A i j *
        ⟪Wkp.iteratedGradient 1 h x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
          0) ∧
      ⨍ x in ball c r, ‖Wkp.iteratedGradient 1 w x‖ ^ γ ≤
        C ^ γ * ⨍ x in ball c r, ‖Matrix.contraction A (Wkp.iteratedGradient 1 u x)‖ ^ γ := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  set H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ⇑(Wkp.iteratedGradient 1 u)
  -- The restriction `v` of `u` to `B_r`, in `W^{2,γ}(B_r)`.
  set B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball c r, isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) B (ENNReal.ofReal γ) 2 :=
    Wkp.ofExponentLEL hγs 2 (Wkp.restrictL (U := B) hcr 2 u)
  have hvH : ⇑(Wkp.iteratedGradient 1 v) =ᵐ[volume.restrict (ball c r)] H :=
    (Wkp.iteratedGradient_ofExponentLEL_ae hγs 1 _).trans
      (Wkp.iteratedGradient_restrictL_ae (U := B) hcr 1 u)
  -- The Dirichlet problem with the frozen datum `F = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu` on `B_r`, and `h = v - w`.
  set F : Lp ℝ (ENNReal.ofReal γ) (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (Matrix.contraction A).compLp (Wkp.iteratedGradient 1 v)
  obtain ⟨w, -, hwF, hwC⟩ := hC A hlow hAΛ c r hr B rfl F
  have hFH : ∀ᵐ x ∂volume.restrict (ball c r), F x = Matrix.contraction A (H x) := by
    filter_upwards [ContinuousLinearMap.coeFn_compLp (Matrix.contraction A)
      (Wkp.iteratedGradient 1 v), hvH] with x hx hvx
    rw [hx, hvx]
  have hsplit : ∀ᵐ x ∂volume.restrict (ball c r),
      Wkp.iteratedGradient 1 (v - w) x = H x - Wkp.iteratedGradient 1 w x := by
    filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 v) (Wkp.iteratedGradient 1 w), hvH]
      with x hx hvx
    rw [Wkp.iteratedGradient_sub, hx, Pi.sub_apply, hvx]
  refine ⟨v - w, w, hsplit.mono fun x hx => by rw [hx, sub_add_cancel], ?_, ?_⟩
  · filter_upwards [hsplit, hwF, hFH] with x hx hwx hFx
    rw [← Matrix.contraction_apply] at hwx ⊢
    rw [hx, map_sub, hwx, hFx, sub_self]
  -- The `W^{2,γ}` estimate for `w`, in averages.
  have hγ' : (ENNReal.ofReal γ).toReal = γ := ENNReal.toReal_ofReal hγ0.le
  have hFint := Lp.integral_norm_rpow_eq_norm_rpow (by simpa using hγ0) ENNReal.ofReal_ne_top F
  have hwint : ∫ x in ball c r, ‖Wkp.iteratedGradient 1 w x‖ ^ γ =
      ‖Wkp.iteratedGradient 1 w‖ ^ γ := by
    have := Lp.integral_norm_rpow_eq_norm_rpow (by simpa using hγ0) ENNReal.ofReal_ne_top
      (Wkp.iteratedGradient 1 w)
    rwa [hγ'] at this
  rw [hγ'] at hFint
  have hF : ⨍ y in ball c r, ‖Matrix.contraction A (H y)‖ ^ γ =
      (volume.real (ball c r))⁻¹ * ‖F‖ ^ γ := by
    rw [← hFint, setAverage_eq, smul_eq_mul]
    congr 1
    exact integral_congr_ae (hFH.mono fun x hx => by simp only [hx])
  rw [hF, setAverage_eq, smul_eq_mul, hwint]
  calc (volume.real (ball c r))⁻¹ * ‖Wkp.iteratedGradient 1 w‖ ^ γ
      ≤ (volume.real (ball c r))⁻¹ * (C * ‖F‖) ^ γ := by gcongr
    _ = C ^ γ * ((volume.real (ball c r))⁻¹ * ‖F‖ ^ γ) := by
        rw [Real.mul_rpow hC0 (norm_nonneg _)]
        ring

/-- **Comparison of mean oscillations in `L^γ`.** If `H = Hh + Hw` almost everywhere on `B_r`,
with all three in `L^γ(B_r)` and `γ ≥ 1`, then for `0 < ρ ≤ r` the mean oscillation of `H` in
`L^γ` on `B_ρ` is at most `2^γ 2^(γ - 1)` times the sum of that of `Hh` and of
`(r / ρ)^(n + 1) ⨍_{B_r} ‖Hw‖^γ`, and
`⨍_{B_r} ‖Hh‖^γ ≤ 2^(γ - 1) (⨍_{B_r} ‖H‖^γ + ⨍_{B_r} ‖Hw‖^γ)`. -/
private theorem setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add {γ : ℝ} (hγ : 1 ≤ γ)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {H Hh Hw : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hH : MemLp H (ENNReal.ofReal γ) (volume.restrict (ball c r)))
    (hHh : MemLp Hh (ENNReal.ofReal γ) (volume.restrict (ball c r)))
    (hHw : MemLp Hw (ENNReal.ofReal γ) (volume.restrict (ball c r)))
    (hsplit : ∀ᵐ x ∂volume.restrict (ball c r), H x = Hh x + Hw x) :
    ⨍ y in ball c ρ, ‖H y - ⨍ z in ball c ρ, H z‖ ^ γ ≤
        2 ^ γ * (2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - ⨍ z in ball c ρ, Hh z‖ ^ γ) +
          (r / ρ) ^ (n + 1) * ⨍ y in ball c r, ‖Hw y‖ ^ γ)) ∧
      ⨍ y in ball c r, ‖Hh y‖ ^ γ ≤
        2 ^ (γ - 1) * ((⨍ y in ball c r, ‖H y‖ ^ γ) + ⨍ y in ball c r, ‖Hw y‖ ^ γ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hrp : ∀ {g : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))},
      MemLp g (ENNReal.ofReal γ) (volume.restrict (ball c r)) →
        IntegrableOn (fun x => ‖g x‖ ^ γ) (ball c r) := fun hg =>
    (memLp_ofReal_iff_integrable_norm_rpow hγ0 hg.aestronglyMeasurable).1 hg
  have hρsub : ball c ρ ⊆ ball c r := ball_subset_ball hρr
  set m := ⨍ y in ball c ρ, Hh y
  -- Compare with the constant `m`, then split `H - m = (Hh - m) + Hw`.
  have hA1 := setAverage_norm_sub_setAverage_rpow_le (μ := volume) (s := ball c ρ)
    (IntegrableOn.mono_set (hH.integrable (by simpa using hγ)) hρsub) hγ (c := m)
    ((hrp (hH.sub (memLp_const m))).mono_set hρsub)
  have hB1 : ⨍ y in ball c ρ, ‖H y - m‖ ^ γ ≤
      2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - m‖ ^ γ) + ⨍ y in ball c ρ, ‖Hw y‖ ^ γ) :=
    setAverage_le_mul_add_of_ae_le ((hrp (hHh.sub (memLp_const m))).mono_set hρsub)
      ((hrp hHw).mono_set hρsub) (ae_of_all _ fun x => by positivity) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hρsub hsplit] with x hx
        have htri : ‖H x - m‖ ≤ ‖Hh x - m‖ + ‖Hw x‖ := by
          rw [hx]
          calc ‖Hh x + Hw x - m‖ = ‖(Hh x - m) + Hw x‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
          (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ))
  have hC1 := setAverage_ball_le (μ := volume) hρ hρsub (hrp hHw)
    (ae_of_all _ fun x => by positivity)
  rw [finrank_euclideanSpace_fin] at hC1
  refine ⟨hA1.trans (by gcongr; exact hB1.trans (by gcongr)),
    setAverage_le_mul_add_of_ae_le (hrp hH) (hrp hHw) (ae_of_all _ fun x => by positivity) ?_⟩
  filter_upwards [hsplit] with x hx
  have htri : ‖Hh x‖ ≤ ‖H x‖ + ‖Hw x‖ := by
    rw [hx]
    calc ‖Hh x‖ = ‖(Hh x + Hw x) - Hw x‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
    (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ)

/-- The arithmetic of the one-ball estimate: the decay of the homogeneous part and the `W^{2,γ}`
estimate combine into one constant, using `κ^(-γ) ≤ 1 ≤ κ^(n + 1)`. -/
private theorem le_div_rpow_mul_add_mul_pow_mul {O C₀ γ κ L P Uh U W G : ℝ} (hγ : 0 < γ)
    (hκ : 1 ≤ κ) (hO : 0 ≤ O) (hC₀ : 0 ≤ C₀) (hU : 0 ≤ U) (hW : 0 ≤ W) (hG : 0 ≤ G)
    (hL : L ≤ 2 ^ γ * (2 ^ (γ - 1) * (P + κ ^ (n + 1) * W)))
    (hP : P ≤ O ^ γ / κ ^ γ * Uh) (hUh : Uh ≤ 2 ^ (γ - 1) * (U + W)) (hWG : W ≤ C₀ ^ γ * G) :
    L ≤ 2 ^ γ * 2 ^ (γ - 1) * (O ^ γ * 2 ^ (γ - 1) + 1) * (C₀ ^ γ + 1) / κ ^ γ * U +
      2 ^ γ * 2 ^ (γ - 1) * (O ^ γ * 2 ^ (γ - 1) + 1) * (C₀ ^ γ + 1) * κ ^ (n + 1) * G := by
  set t : ℝ := 2 ^ (γ - 1)
  have ht : 0 ≤ t := by positivity
  have hOγ : 0 ≤ O ^ γ := Real.rpow_nonneg hO γ
  have hCγ : 0 ≤ C₀ ^ γ := Real.rpow_nonneg hC₀ γ
  have hκγ : 1 ≤ κ ^ γ := Real.one_le_rpow hκ hγ.le
  have hκn : 1 ≤ κ ^ (n + 1) := one_le_pow₀ hκ
  -- `κ^(-γ) ≤ 1 ≤ κ^(n + 1)` moves the decaying part of `D²w` into the forcing term.
  have hmove : O ^ γ / κ ^ γ * (t * (U + W)) + κ ^ (n + 1) * W ≤
      O ^ γ * t * (U / κ ^ γ) + (O ^ γ * t + 1) * κ ^ (n + 1) * W := by
    have h1 : O ^ γ / κ ^ γ ≤ O ^ γ * κ ^ (n + 1) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hκn hκγ zero_le_one (by positivity)) hOγ]
    have h2 : O ^ γ / κ ^ γ * (t * W) ≤ O ^ γ * κ ^ (n + 1) * (t * W) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : O ^ γ / κ ^ γ * (t * U) = O ^ γ * t * (U / κ ^ γ) := by ring
    nlinarith
  calc L ≤ 2 ^ γ * (t * (O ^ γ / κ ^ γ * (t * (U + W)) + κ ^ (n + 1) * W)) :=
        hL.trans (by gcongr; exact hP.trans (by gcongr))
    _ ≤ 2 ^ γ * (t * (O ^ γ * t * (U / κ ^ γ) +
          (O ^ γ * t + 1) * κ ^ (n + 1) * (C₀ ^ γ * G))) := by
        gcongr 2 ^ γ * (t * ?_)
        exact hmove.trans (by gcongr)
    _ = 2 ^ γ * t * (O ^ γ * t) * (U / κ ^ γ) +
          2 ^ γ * t * ((O ^ γ * t + 1) * C₀ ^ γ) * (κ ^ (n + 1) * G) := by ring
    _ ≤ 2 ^ γ * t * ((O ^ γ * t + 1) * (C₀ ^ γ + 1)) * (U / κ ^ γ) +
          2 ^ γ * t * ((O ^ γ * t + 1) * (C₀ ^ γ + 1)) * (κ ^ (n + 1) * G) := by
        have h : O ^ γ * t ≤ (O ^ γ * t + 1) * (C₀ ^ γ + 1) := by
          nlinarith [mul_nonneg (mul_nonneg hOγ ht) hCγ]
        gcongr 2 ^ γ * t * ?_ * _ + 2 ^ γ * t * ?_ * _
        nlinarith
    _ = _ := by ring

/-- **The mean oscillation estimate in `L^γ` on one ball, for constant coefficients.** Let
`1 < γ` and `0 < λ`. There is `C > 0`, depending only on `n`, `γ`, `λ` and `Λ`, with the
following property. Let `A` be a constant matrix, uniformly elliptic with constants `λ, Λ`, let
`κ ≥ 1` and `0 < ρ`, and let `u ∈ W^{2,s}(Ω)`, `γ ≤ s`, on an open set `Ω` containing the ball
`B_{κρ} = B(c, κ ρ)`. Then

`⨍_{B_ρ} ‖D²u - (D²u)_{B_ρ}‖^γ ≤ C κ^(-γ) ⨍_{B_{κρ}} ‖D²u‖^γ`
`  + C κ^(n + 1) ⨍_{B_{κρ}} |∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu|^γ`,

where `(D²u)_{B_ρ}` is the average of `D²u` over `B_ρ`. No equation is assumed: the last term
measures how far `u` is from solving the homogeneous equation `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = 0`, for which the
mean oscillation of `D²u` decays like `κ^(-γ)` (in the `TauCeti.PDE` namespace,
`setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`).
Freezing variable coefficients at `A` turns it into the mean oscillation estimate behind the
`W^{2,p}` estimates for coefficients of small mean oscillation. -/
theorem exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add {lam Lam γ : ℝ}
    (hlam : 0 < lam) (hγ : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ≥0∞} [Fact (1 ≤ s)]
      {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : EuclideanSpace ℝ (Fin (n + 1))} {ρ κ : ℝ}
      (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega s 2),
      ENNReal.ofReal γ ≤ s → 0 < ρ → 1 ≤ κ → ball c (κ * ρ) ⊆ Omega →
      UniformlyEllipticOn (ball c (κ * ρ)) (fun _ => A) lam Lam →
      ⨍ y in ball c ρ,
          ‖Wkp.iteratedGradient 1 u y - ⨍ z in ball c ρ, Wkp.iteratedGradient 1 u z‖ ^ γ ≤
        C / κ ^ γ * (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u y‖ ^ γ) +
          C * κ ^ (n + 1) *
            ⨍ y in ball c (κ * ρ), ‖Matrix.contraction A (Wkp.iteratedGradient 1 u y)‖ ^ γ := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have h1γ : 1 < ENNReal.ofReal γ := ENNReal.one_lt_ofReal.2 hγ
  have : Fact (1 ≤ ENNReal.ofReal γ) := ⟨h1γ.le⟩
  -- The `W^{2,γ}` estimate for constant coefficients on balls.
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball (n := n) h1γ
      ENNReal.ofReal_ne_top hlam Lam
  set O : ℝ := 2 ^ (3 * (n + 1) + 4) * (((n + 1 : ℕ) : ℝ) + 1) * √(Lam / lam) ^ (n + 1 + 1)
  have hO : 0 ≤ O := by positivity
  refine ⟨2 ^ γ * 2 ^ (γ - 1) * (O ^ γ * 2 ^ (γ - 1) + 1) * (C₀ ^ γ + 1), by positivity, ?_⟩
  intro s _ Omega A c ρ κ u hγs hρ hκ hcΩ hA
  set r := κ * ρ with hr_def
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hr : 0 < r := mul_pos hκ0 hρ
  have hAΛ : ‖matrixBilinearForm A‖ ≤ Lam := hA.opNorm_matrixBilinearForm_le (mem_ball_self hr)
  have : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- Split `D²u = D²h + D²w` on `B_r`; `D²h` has decaying mean oscillation in `L^γ`.
  obtain ⟨h, w, hsplit, heqh, hw⟩ := exists_iteratedGradient_ae_eq_add hC₀0 hγ hC₀ hγs u
    (hA.lower_bound (mem_ball_self hr)) hAΛ c hr hcΩ
  have hint : Integrable (fun x => ‖Wkp.iteratedGradient 1 h x - 0‖ ^ γ)
      (volume.restrict (ball c r)) := by
    simpa [ENNReal.toReal_ofReal hγ0.le] using
      (Lp.memLp (Wkp.iteratedGradient 1 h)).integrable_norm_rpow (by simpa using hγ0)
        ENNReal.ofReal_ne_top
  have hdec := setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero
    (ι := Fin (n + 1)) (Lam := Lam) hA.pos (hA.lower_bound (mem_ball_self hr))
    (fun ξ => (toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq A ξ).trans (by gcongr))
    h subset_rfl heqh hγ.le hint hρ.le (le_mul_of_one_le_left hρ.le hκ)
  simp only [Fintype.card_fin, sub_zero] at hdec
  rw [Real.mul_rpow hO (by positivity), show ρ / r = κ⁻¹ by rw [hr_def]; field_simp,
    Real.inv_rpow hκ0.le, ← div_eq_mul_inv] at hdec
  -- The mean oscillation of `D²u` against those of `D²h` and `D²w`.
  have hHs : MemLp (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal γ)
      (volume.restrict (ball c r)) :=
    (((Lp.memLp (Wkp.iteratedGradient 1 u)).restrict (ball c r)).mono_measure
      (by rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 hcΩ])).mono_exponent
        hγs
  obtain ⟨hT1, hT2⟩ := setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add hγ.le hρ
    (le_mul_of_one_le_left hρ.le hκ) hHs (Lp.memLp _) (Lp.memLp _) hsplit
  rw [show r / ρ = κ by rw [hr_def]; field_simp] at hT1
  exact le_div_rpow_mul_add_mul_pow_mul hγ0 hκ hO hC₀0 (average_nonneg fun y => by positivity)
    (average_nonneg fun y => by positivity) (average_nonneg fun y => by positivity) hT1 hdec hT2 hw


end PDE

end TauCeti
