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
import TauCeti.MeasureTheory.Measure.Haar.Average
import TauCeti.MeasureTheory.Integral.Average

/-!
# Comparison with the frozen problem on one ball, for constant coefficients

Let `A` be a constant matrix, uniformly elliptic with constants `0 < λ ≤ Λ` and not necessarily
symmetric, let `1 < γ`, and let `u ∈ W^{2,s}(ℝ^{n+1})`, `γ ≤ s`, solve

`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on a ball `B_r = B(c, r)`.

This file proves the mean oscillation estimate in `L^γ` on one ball: for `0 < ρ ≤ r`

`⨍_{B_ρ} ‖D²u - (D²u)_{B_ρ}‖^γ ≤ C (ρ / r)^γ ⨍_{B_r} ‖D²u‖^γ + C (r / ρ)^(n + 1) ⨍_{B_r} |f|^γ`,

with `C` depending only on `n`, `γ`, `λ` and `Λ`
(`TauCeti.PDE.exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add`).

## The argument

Split `u = w + h` on `B_r`, where `w ∈ W^{2,γ}(B_r)` solves the Dirichlet problem
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼw = f` with `‖D²w‖_{L^γ(B_r)} ≤ C ‖f‖_{L^γ(B_r)}`, `C` uniform in the ball and in `A`
(`TauCeti.exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball`), and `h`
solves the homogeneous equation, so that the mean oscillation of `D²h` in `L^γ` decays like
`(ρ / r)^γ` (in the `TauCeti.PDE` namespace,
`setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`).

The estimate is the one-ball step of Krylov's sharp function method, used for coefficients of small
mean oscillation in `TauCeti.Analysis.PDE.Regularity.Hessian.SmallMeanOscillation`, where `f` is the
frozen right-hand side. Applied to the odd reflection of a solution on a half-space, it gives the
corresponding estimate at a flat boundary.

## Main declarations

* `TauCeti.PDE.exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add`: the mean
  oscillation estimate in `L^γ` for constant coefficients with a datum, on one ball.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics **96**, AMS, 2008 (the sharp function method).
* H. Dong, D. Kim, *On the `Lₚ`-solvability of higher order parabolic and elliptic systems with
  BMO coefficients*, Arch. Ration. Mech. Anal. **199** (2011), 889–941 (mean oscillation estimates
  of the frozen problem in `L^γ`, `γ > 1`, by splitting on balls).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

section Rpow

/-- The constant of the decay estimate for the Hessian of constant-coefficient solutions,
`setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`, in
dimension `n + 1`. -/
private noncomputable def oscConstRpow (n : ℕ) (lam Lam : ℝ) : ℝ :=
  2 ^ (3 * (n + 1) + 4) * (((n + 1 : ℕ) : ℝ) + 1) * √(Lam / lam) ^ (n + 1 + 1)

/-- The constant of the decaying term in the one-ball estimate in `L^γ`. -/
private noncomputable def decayConstRpow (n : ℕ) (lam Lam γ : ℝ) : ℝ :=
  2 ^ γ * 2 ^ (γ - 1) * oscConstRpow n lam Lam ^ γ * 2 ^ (γ - 1)

/-- The constant of the datum term in the one-ball estimate in `L^γ` for constant coefficients;
`C` is the constant of the `W^{2,γ}` estimate on balls. -/
private noncomputable def datumConstRpow (n : ℕ) (lam Lam γ C : ℝ) : ℝ :=
  2 ^ γ * 2 ^ (γ - 1) * (oscConstRpow n lam Lam ^ γ * 2 ^ (γ - 1) + 1) * C ^ γ

private theorem datumConstRpow_nonneg {lam Lam γ C : ℝ} (hC : 0 ≤ C) :
    0 ≤ datumConstRpow n lam Lam γ C := by
  have hO : 0 ≤ oscConstRpow n lam Lam := by simp only [oscConstRpow]; positivity
  simp only [datumConstRpow]
  positivity

/-- **Splitting on one ball.** Let `u ∈ W^{2,s}(ℝ^{n+1})`, `1 < γ ≤ s`, let `C ≥ 0` be a constant
of the `W^{2,γ}` estimate for constant coefficients on balls, and let `A` be elliptic. On a ball
`B_r` the Hessian of `u` splits as `D²u = D²h + D²w` with `h, w ∈ W^{2,γ}(B_r)`, where `h` solves
the homogeneous equation `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼh = 0` and `w` solves the Dirichlet problem with datum
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`, so that `⨍_{B_r} ‖D²w‖^γ ≤ C^γ ⨍_{B_r} |∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu|^γ`. -/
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
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ s 2)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hAΛ : ‖matrixBilinearForm A‖ ≤ Lam) (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ}
    (hr : 0 < r) :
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
    Wkp.ofExponentLEL hγs 2 (Wkp.restrictL (le_top : B ≤ ⊤) 2 u)
  have hvH : ⇑(Wkp.iteratedGradient 1 v) =ᵐ[volume.restrict (ball c r)] H :=
    (Wkp.iteratedGradient_ofExponentLEL_ae hγs 1 _).trans
      (Wkp.iteratedGradient_restrictL_ae (le_top : B ≤ ⊤) 1 u)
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
estimate combine into the constants `decayConstRpow` and `datumConstRpow`, using
`κ^(-γ) ≤ 1 ≤ κ^(n + 1)`. -/
private theorem le_decayConstRpow_add_datumConstRpow {lam Lam C γ κ L P Uh U W G : ℝ}
    (hγ : 0 < γ) (hκ : 1 ≤ κ) (hW : 0 ≤ W)
    (hL : L ≤ 2 ^ γ * (2 ^ (γ - 1) * (P + κ ^ (n + 1) * W)))
    (hP : P ≤ oscConstRpow n lam Lam ^ γ / κ ^ γ * Uh) (hUh : Uh ≤ 2 ^ (γ - 1) * (U + W))
    (hWG : W ≤ C ^ γ * G) :
    L ≤ decayConstRpow n lam Lam γ / κ ^ γ * U +
      datumConstRpow n lam Lam γ C * κ ^ (n + 1) * G := by
  set O := oscConstRpow n lam Lam
  set t : ℝ := 2 ^ (γ - 1)
  have hOγ : 0 ≤ O ^ γ := Real.rpow_nonneg (by simp only [O, oscConstRpow]; positivity) γ
  have hκγ : 1 ≤ κ ^ γ := Real.one_le_rpow hκ hγ.le
  have hκn : 1 ≤ κ ^ (n + 1) := one_le_pow₀ hκ
  -- `κ^(-γ) ≤ 1 ≤ κ^(n + 1)` moves the decaying part of `D²w` into the datum term.
  have hmove : O ^ γ / κ ^ γ * (t * (U + W)) + κ ^ (n + 1) * W ≤
      O ^ γ / κ ^ γ * (t * U) + (O ^ γ * t + 1) * κ ^ (n + 1) * W := by
    have h1 : O ^ γ / κ ^ γ ≤ O ^ γ * κ ^ (n + 1) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hκn hκγ zero_le_one (by positivity)) hOγ]
    have h2 : O ^ γ / κ ^ γ * (t * W) ≤ O ^ γ * κ ^ (n + 1) * (t * W) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  calc L ≤ 2 ^ γ * (t * (O ^ γ / κ ^ γ * (t * (U + W)) + κ ^ (n + 1) * W)) :=
        hL.trans (by gcongr; exact hP.trans (by gcongr))
    _ ≤ 2 ^ γ * (t * (O ^ γ / κ ^ γ * (t * U) + (O ^ γ * t + 1) * κ ^ (n + 1) * W)) := by
        gcongr
    _ ≤ 2 ^ γ * (t * (O ^ γ / κ ^ γ * (t * U) + (O ^ γ * t + 1) * κ ^ (n + 1) * (C ^ γ * G))) := by
        gcongr
    _ = _ := by
        simp only [decayConstRpow, datumConstRpow, O, t]
        ring

/-- **The comparison estimate in `L^γ` on one ball, for constant coefficients.** Let `1 < γ`, let
`C ≥ 0` be a constant of the `W^{2,γ}` estimate for constant coefficients on balls
(`TauCeti.exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball`), let
`u ∈ W^{2,s}(ℝ^{n+1})`, `γ ≤ s`, let `κ ≥ 1`, and let `A` be elliptic on `B_{κρ}`. On `B_{κρ}` split
`D²u = D²h + D²w` as in `exists_iteratedGradient_ae_eq_add`. The Hessian of `h` has decaying mean
oscillation in `L^γ`, and that of `w` is bounded by `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`, so the mean oscillation in
`L^γ` of `D²u` on `B_ρ` is bounded by the averages over `B_{κρ}` of `‖D²u‖ ^ γ`, with the small
factor `κ^(-γ)`, and of `|∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu| ^ γ`. -/
private theorem setAverage_norm_iteratedGradient_sub_rpow_le_add
    {lam Lam C γ : ℝ} (hC0 : 0 ≤ C) (hγ : 1 < γ) [Fact (1 ≤ ENNReal.ofReal γ)]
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
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ s 2)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : EuclideanSpace ℝ (Fin (n + 1))}
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 1 ≤ κ)
    (hA : UniformlyEllipticOn (ball c (κ * ρ)) (fun _ => A) lam Lam) :
    ⨍ y in ball c ρ,
        ‖Wkp.iteratedGradient 1 u y - ⨍ z in ball c ρ, Wkp.iteratedGradient 1 u z‖ ^ γ ≤
      decayConstRpow n lam Lam γ / κ ^ γ *
          (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u y‖ ^ γ) +
        datumConstRpow n lam Lam γ C * κ ^ (n + 1) *
          ⨍ y in ball c (κ * ρ), ‖Matrix.contraction A (Wkp.iteratedGradient 1 u y)‖ ^ γ := by
  set r := κ * ρ with hr_def
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hr : 0 < r := mul_pos hκ0 hρ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hAΛ : ‖matrixBilinearForm A‖ ≤ Lam := hA.opNorm_matrixBilinearForm_le (mem_ball_self hr)
  have : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- Split `D²u = D²h + D²w` on `B_r`; `D²h` has decaying mean oscillation in `L^γ`.
  obtain ⟨h, w, hsplit, heqh, hw⟩ := exists_iteratedGradient_ae_eq_add hC0 hγ hC hγs u
    (hA.lower_bound (mem_ball_self hr)) hAΛ c hr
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
  -- Fold the constant of the decay estimate into `oscConstRpow`.
  have hO : 2 ^ (3 * (n + 1) + 4) * (((n + 1 : ℕ) : ℝ) + 1) * √(Lam / lam) ^ (n + 1 + 1) =
      oscConstRpow n lam Lam := by
    simp only [oscConstRpow]
  rw [hO, Real.mul_rpow (by simp only [oscConstRpow]; positivity) (by positivity),
    show ρ / r = κ⁻¹ by rw [hr_def]; field_simp, Real.inv_rpow hκ0.le, ← div_eq_mul_inv] at hdec
  have hHs : MemLp (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) s volume := by
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ≤ volume.restrict
        ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    exact (Lp.memLp (Wkp.iteratedGradient 1 u)).mono_measure hvol
  obtain ⟨hT1, hT2⟩ := setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add hγ.le hρ
    (le_mul_of_one_le_left hρ.le hκ) ((hHs.restrict _).mono_exponent hγs) (Lp.memLp _)
    (Lp.memLp _) hsplit
  rw [show r / ρ = κ by rw [hr_def]; field_simp] at hT1
  exact le_decayConstRpow_add_datumConstRpow hγ0 hκ (average_nonneg fun y => by positivity)
    hT1 hdec hT2 hw

end Rpow

/-- **Mean oscillation of the Hessian in `L^γ` for constant coefficients, with a datum.** Let
`1 < γ` and `0 < λ`. There is `C ≥ 0`, depending only on `n`, `γ`, `λ` and `Λ`, with the following
property. Let `u ∈ W^{2,s}(ℝ^{n+1})` with `γ ≤ s`, let `A` be a constant matrix, uniformly elliptic
with constants `λ, Λ`, and let `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on a ball `B_r = B(c, r)`.
Then for `0 < ρ ≤ r`

`⨍_{B_ρ} ‖D²u - (D²u)_{B_ρ}‖^γ ≤ C (ρ / r)^γ ⨍_{B_r} ‖D²u‖^γ + C (r / ρ)^(n + 1) ⨍_{B_r} |f|^γ`.

This compares `u` on `B_r` with the solution of the homogeneous equation that has the same
boundary values: the latter has decaying mean oscillation
(`setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`), and the
difference is controlled by the `W^{2,γ}` estimate on balls
(`TauCeti.exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball`). -/
theorem exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_add {lam Lam γ : ℝ}
    (hlam : 0 < lam) (hγ : 1 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ≥0∞} [Fact (1 ≤ s)]
      (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ s 2)
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : EuclideanSpace ℝ (Fin (n + 1))} {ρ r : ℝ}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
      ENNReal.ofReal γ ≤ s → UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam →
      (∀ᵐ x ∂volume.restrict (ball c r), ∑ i, ∑ j, A i j *
        ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
          f x) →
      0 < ρ → ρ ≤ r →
      ⨍ y in ball c ρ,
          ‖Wkp.iteratedGradient 1 u y - ⨍ z in ball c ρ, Wkp.iteratedGradient 1 u z‖ ^ γ ≤
        C * (ρ / r) ^ γ * (⨍ y in ball c r, ‖Wkp.iteratedGradient 1 u y‖ ^ γ) +
          C * (r / ρ) ^ (n + 1) * ⨍ y in ball c r, ‖f y‖ ^ γ := by
  have : Fact (1 ≤ ENNReal.ofReal γ) := ⟨ENNReal.one_le_ofReal.2 hγ.le⟩
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball (n := n)
      (ENNReal.one_lt_ofReal.2 hγ) ENNReal.ofReal_ne_top hlam Lam
  have hdec : 0 ≤ decayConstRpow n lam Lam γ := by
    have hO : 0 ≤ oscConstRpow n lam Lam := by simp only [oscConstRpow]; positivity
    simp only [decayConstRpow]
    positivity
  have hdat := datumConstRpow_nonneg (n := n) (lam := lam) (Lam := Lam) (γ := γ) hC₀0
  refine ⟨decayConstRpow n lam Lam γ + datumConstRpow n lam Lam γ C₀, by positivity,
    fun {s} _ u A c ρ r f hγs hA heq hρ hρr => ?_⟩
  have hκ : 1 ≤ r / ρ := (one_le_div hρ).2 hρr
  have hκρ : r / ρ * ρ = r := div_mul_cancel₀ r hρ.ne'
  have h := setAverage_norm_iteratedGradient_sub_rpow_le_add hC₀0 hγ hC₀ hγs u hρ hκ
    (by rwa [hκρ])
  rw [hκρ] at h
  -- The frozen datum is `f`, and `κ^(-γ) = (ρ / r)^γ` for `κ = r / ρ`.
  have hf : ⨍ y in ball c r, ‖Matrix.contraction A (Wkp.iteratedGradient 1 u y)‖ ^ γ =
      ⨍ y in ball c r, ‖f y‖ ^ γ :=
    average_congr (heq.mono fun x hx => by simp only [Matrix.contraction_apply, hx])
  have hρr' : decayConstRpow n lam Lam γ / (r / ρ) ^ γ =
      decayConstRpow n lam Lam γ * (ρ / r) ^ γ := by
    rw [div_eq_mul_inv, ← Real.inv_rpow (div_nonneg (hρ.le.trans hρr) hρ.le), inv_div]
  rw [hf, hρr'] at h
  refine h.trans ?_
  have hU : 0 ≤ ⨍ y in ball c r, ‖Wkp.iteratedGradient 1 u y‖ ^ γ :=
    average_nonneg fun _ => by positivity
  have hF : 0 ≤ ⨍ y in ball c r, ‖f y‖ ^ γ := average_nonneg fun _ => by positivity
  have hr : 0 ≤ r := hρ.le.trans hρr
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hdat) (Real.rpow_nonneg (div_nonneg hρ.le hr) γ)) hU)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hdec) (pow_nonneg (div_nonneg hr hρ.le) _)) hF)

end PDE

end TauCeti
