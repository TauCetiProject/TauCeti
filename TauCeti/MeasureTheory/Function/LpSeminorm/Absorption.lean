/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Absorption between concentric balls for `Lᵖ` norms

Let `2 < p`, `0 < θ < 1`, and let `q` be the exponent with `1/q = θ/2 + (1 - θ)/p`, so that
`‖g‖_{L^q} ≤ ‖g‖_{L²}^θ ‖g‖_{Lᵖ}^(1-θ)`, and let `δ = θ (1/2 - 1/p)`. If `g ∈ Lᵖ(B_R)` on
`ℝ^{n+1}` satisfies, for all `R/2 ≤ s < t ≤ R`, the step estimate

`‖g‖_{Lᵖ(B_s)} ≤ Cs ((1 + t/(t - s)) Γ + t/(t - s) |B_t|^(-δ) ‖g‖_{L^q(B_t)})`

with a finite `Γ`, then `‖g‖_{Lᵖ(B_{R/2})} ≤ C (Γ + |B_R|^(1/p - 1/2) ‖g‖_{L²(B_R)})`, with `C`
depending only on `n`, `θ` and `Cs`
(`TauCeti.exists_eLpNorm_ball_half_le_of_forall_eLpNorm_ball_le`).

Interpolating the `L^q` norm between the `L²` and `Lᵖ` norms turns the step estimate into
`f(s) ≤ Cs ((1 + t/(t - s)) Γ + t/(t - s) ε X^θ f(t)^(1-θ))` for `f(σ) = ‖g‖_{Lᵖ(B_σ)}`, which the
absorption lemma `TauCeti.exists_le_mul_add_rpow_mul_of_le` (Giaquinta, Lemma V.3.1) bounds at
`σ = R/2`. This is how a localized `W^{1,p}` estimate, whose cutoff costs `t/(t - s)` and whose
lower-order term carries the gain from `q` to `p`, becomes an estimate on the half ball.

## References

* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic Systems*,
  Princeton University Press, 1983, Chapter V, Lemma 3.1 (the absorption lemma).
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace TauCeti

variable {n : ℕ}

/-- The step between concentric balls in real numbers, after interpolating the `L^q` norm of the
gradient between its `L²` and `Lᵖ` norms and comparing `|B_t|` with `|B_{R/2}|`. -/
private theorem step_toReal {p q : ℝ≥0∞} {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hqinv : q⁻¹ = ENNReal.ofReal θ * 2⁻¹ + ENNReal.ofReal (1 - θ) * p⁻¹) (hδ0 : 0 ≤ δ)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {Γ : ℝ≥0∞}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R s t : ℝ} {Cs : ℝ≥0}
    (hft : eLpNorm g p (volume.restrict (ball x₀ t)) ≠ ⊤) (hGfin : Γ ≠ ⊤)
    (hXfin : eLpNorm g 2 (volume.restrict (ball x₀ R)) ≠ ⊤) (hR : 0 < R)
    (htR' : volume.restrict (ball x₀ t) ≤ volume.restrict (ball x₀ R))
    (hs : R / 2 ≤ s) (hst : s < t) (htR : t ≤ R)
    (h : eLpNorm g p (volume.restrict (ball x₀ s)) ≤
      Cs * ((1 + ENNReal.ofReal (t / (t - s))) * Γ +
        ENNReal.ofReal (t / (t - s)) * volume (ball x₀ t) ^ (-δ) *
          eLpNorm g q (volume.restrict (ball x₀ t)))) :
    (eLpNorm g p (volume.restrict (ball x₀ s))).toReal ≤
      Cs * ((1 + t / (t - s)) * Γ.toReal +
        t / (t - s) * (volume (ball x₀ (R / 2))).toReal ^ (-δ) *
          ((eLpNorm g 2 (volume.restrict (ball x₀ R))).toReal ^ θ *
            (eLpNorm g p (volume.restrict (ball x₀ t))).toReal ^ (1 - θ))) := by
  have hτ : 0 ≤ t / (t - s) := div_nonneg (by linarith) (sub_pos.2 hst).le
  have hR2 : volume (ball x₀ (R / 2)) ≠ 0 := (measure_ball_pos volume x₀ (by positivity)).ne'
  -- Interpolation: `‖g‖_q ≤ ‖g‖₂^θ ‖g‖_p^(1-θ)` on `B_t`, and `‖g‖_{L²(B_t)} ≤ ‖g‖_{L²(B_R)}`.
  have hint : eLpNorm g q (volume.restrict (ball x₀ t)) ≤
      eLpNorm g 2 (volume.restrict (ball x₀ R)) ^ θ *
        eLpNorm g p (volume.restrict (ball x₀ t)) ^ (1 - θ) := by
    have h1 := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := g)
      (μ := volume.restrict (ball x₀ t)) (p₀ := 2) (p₁ := p) (θ := 1 - θ)
      ⟨by linarith, by linarith⟩ (by rw [hqinv, sub_sub_cancel])
    rw [sub_sub_cancel] at h1
    exact h1.trans (by gcongr)
  -- `|B_t|^(-δ) ≤ |B_{R/2}|^(-δ)`.
  have hεle : volume (ball x₀ t) ^ (-δ) ≤ volume (ball x₀ (R / 2)) ^ (-δ) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (measure_mono (ball_subset_ball
      (by linarith))) hδ0)
  have h' : eLpNorm g p (volume.restrict (ball x₀ s)) ≤
      Cs * ((1 + ENNReal.ofReal (t / (t - s))) * Γ +
        ENNReal.ofReal (t / (t - s)) * volume (ball x₀ (R / 2)) ^ (-δ) *
          (eLpNorm g 2 (volume.restrict (ball x₀ R)) ^ θ *
            eLpNorm g p (volume.restrict (ball x₀ t)) ^ (1 - θ))) :=
    h.trans (by gcongr)
  have hε : volume (ball x₀ (R / 2)) ^ (-δ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero hR2 measure_ball_lt_top.ne
  have h1 : (1 + ENNReal.ofReal (t / (t - s))) * Γ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩) hGfin
  have h2 : ENNReal.ofReal (t / (t - s)) * volume (ball x₀ (R / 2)) ^ (-δ) *
      (eLpNorm g 2 (volume.restrict (ball x₀ R)) ^ θ *
        eLpNorm g p (volume.restrict (ball x₀ t)) ^ (1 - θ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hε) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hθ0.le hXfin)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hft))
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨h1, h2⟩)) h').trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add h1 h2,
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hτ, ENNReal.toReal_one, ENNReal.coe_toReal]

/-- Returning from real numbers to `ℝ≥0∞`: a bound `A.toReal ≤ C (Γ.toReal + m.toReal^e X.toReal)`
for finite `A`, `Γ`, `X` and finite positive `m` gives `A ≤ C (Γ + m^e X)`. -/
private theorem le_mul_add_rpow_mul_of_toReal_le {A Γ X m : ℝ≥0∞} {C e : ℝ} (hC : 0 ≤ C)
    (hA : A ≠ ⊤) (hΓ : Γ ≠ ⊤) (hX : X ≠ ⊤) (hm0 : m ≠ 0) (hm : m ≠ ⊤)
    (h : A.toReal ≤ C * (Γ.toReal + m.toReal ^ e * X.toReal)) :
    A ≤ C.toNNReal * (Γ + m ^ e * X) := by
  have hR : (C.toNNReal : ℝ≥0∞) * (Γ + m ^ e * X) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hΓ, ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_ne_zero hm0 hm) hX⟩)
  refine (ENNReal.toReal_le_toReal hA hR).1 (h.trans_eq ?_)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add hΓ (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero hm0 hm) hX), ENNReal.toReal_rpow, ENNReal.coe_toReal,
    Real.coe_toNNReal C hC]

/-- The constant of the absorption between concentric balls: with `δ = θ (1/2 - 1/p)`,
`C₁ (Γ + (|B_{R/2}|^(-δ))^(1/θ) X) ≤ C₁ 2^(n+1) (Γ + |B_R|^(1/p - 1/2) X)`. -/
private theorem mul_add_rpow_inv_mul_le {p : ℝ≥0∞} {θ C₁ Γ X : ℝ} (hθ0 : 0 < θ)
    (hC₁ : 0 ≤ C₁) (hΓ : 0 ≤ Γ) (hX : 0 ≤ X)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R) :
    C₁ * (Γ + ((volume (ball x₀ (R / 2))).toReal ^ (-(θ * (2⁻¹ - p.toReal⁻¹)))) ^ θ⁻¹ * X) ≤
      C₁ * 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) *
        (Γ + (volume (ball x₀ R)).toReal ^ (p.toReal⁻¹ - 2⁻¹) * X) := by
  set d := finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  set μR := (volume (ball x₀ R)).toReal
  have hR2pos : 0 < (volume (ball x₀ (R / 2))).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ (by positivity)).ne' measure_ball_lt_top.ne
  -- `|B_{R/2}|^(-δ/θ) ≤ 2^d |B_R|^(1/p - 1/2)`.
  have hεθ : ((volume (ball x₀ (R / 2))).toReal ^ (-(θ * (2⁻¹ - p.toReal⁻¹)))) ^ θ⁻¹ ≤
      2 ^ d * μR ^ (p.toReal⁻¹ - 2⁻¹) := by
    have he : -(θ * (2⁻¹ - p.toReal⁻¹)) * θ⁻¹ = p.toReal⁻¹ - 2⁻¹ := by
      field_simp; ring
    rw [← Real.rpow_mul hR2pos.le, he]
    have : 0 ≤ p.toReal⁻¹ := by positivity
    simpa only [measureReal_def] using
      Measure.addHaar_real_ball_half_rpow_le volume x₀ hR (by linarith)
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
  calc _ ≤ C₁ * (Γ + 2 ^ d * μR ^ (p.toReal⁻¹ - 2⁻¹) * X) := by gcongr
    _ ≤ C₁ * (2 ^ d * Γ + 2 ^ d * (μR ^ (p.toReal⁻¹ - 2⁻¹) * X)) := by
        rw [← mul_assoc (2 ^ d : ℝ)]
        gcongr
        exact le_mul_of_one_le_left hΓ h2d
    _ = _ := by ring

/-- **Absorption between concentric balls.** Let `2 < p`, `0 < θ < 1` and let `q` be the exponent
with `1/q = θ/2 + (1 - θ)/p`, so that `‖g‖_{L^q} ≤ ‖g‖_{L²}^θ ‖g‖_{Lᵖ}^(1-θ)`, and let
`δ = θ (1/2 - 1/p)`. If `g ∈ Lᵖ(B_R)` satisfies, for all `R/2 ≤ s < t ≤ R`, the step estimate

`‖g‖_{Lᵖ(B_s)} ≤ Cs ((1 + t/(t - s)) Γ + t/(t - s) |B_t|^(-δ) ‖g‖_{L^q(B_t)})`

with a finite `Γ`, then `‖g‖_{Lᵖ(B_{R/2})} ≤ C (Γ + |B_R|^(1/p - 1/2) ‖g‖_{L²(B_R)})`, with `C`
depending only on `n`, `θ` and `Cs`. This is how a localized `W^{1,p}` estimate, whose cutoff costs
`t/(t - s)` and whose lower-order term carries the gain from `q` to `p`, becomes an estimate on the
half ball. -/
theorem exists_eLpNorm_ball_half_le_of_forall_eLpNorm_ball_le {p q : ℝ≥0∞} (hp : 2 < p) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hqinv : q⁻¹ = ENNReal.ofReal θ * 2⁻¹ + ENNReal.ofReal (1 - θ) * p⁻¹) (Cs : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Γ : ℝ≥0∞} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R →
      MemLp g p (volume.restrict (ball x₀ R)) → Γ ≠ ⊤ →
      (∀ {s t : ℝ}, R / 2 ≤ s → s < t → t ≤ R →
        eLpNorm g p (volume.restrict (ball x₀ s)) ≤
          Cs * ((1 + ENNReal.ofReal (t / (t - s))) * Γ +
            ENNReal.ofReal (t / (t - s)) * volume (ball x₀ t) ^ (-(θ * (2⁻¹ - p.toReal⁻¹))) *
              eLpNorm g q (volume.restrict (ball x₀ t)))) →
      eLpNorm g p (volume.restrict (ball x₀ (R / 2))) ≤
        C * (Γ + volume (ball x₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
          eLpNorm g 2 (volume.restrict (ball x₀ R))) := by
  set d := finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  have hp2 : p.toReal⁻¹ ≤ 2⁻¹ := by
    rw [← ENNReal.toReal_inv]
    simpa using ENNReal.toReal_mono (by simp) (ENNReal.inv_le_inv.2 hp.le)
  have hδ0 : 0 ≤ θ * (2⁻¹ - p.toReal⁻¹) := mul_nonneg hθ0.le (sub_nonneg.2 hp2)
  obtain ⟨C₁, hC₁, habs⟩ := exists_le_mul_add_rpow_mul_of_le hθ0 hθ1.le Cs.coe_nonneg
  refine ⟨(C₁ * 2 ^ d).toNNReal, fun {g Γ x₀ R} hR hg hΓ hstep => ?_⟩
  set δ := θ * (2⁻¹ - p.toReal⁻¹)
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hres (σ : ℝ) (hσ : σ ≤ R) : volume.restrict (ball x₀ σ) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono (ball_subset_ball hσ) le_rfl
  have hfin (σ : ℝ) (hσ : σ ≤ R) :
      eLpNorm g p (volume.restrict (ball x₀ σ)) ≠ ⊤ :=
    ((hg.mono_measure (hres σ hσ)).eLpNorm_lt_top).ne
  set f : ℝ → ℝ := fun σ => (eLpNorm g p (volume.restrict (ball x₀ σ))).toReal
  set ε : ℝ := (volume (ball x₀ (R / 2))).toReal ^ (-δ)
  have hR2pos : 0 < (volume (ball x₀ (R / 2))).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ (by positivity)).ne' measure_ball_lt_top.ne
  have hbdd : BddAbove (f '' Icc (R / 2) R) := by
    refine ⟨f R, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact ENNReal.toReal_mono (hfin R le_rfl) (eLpNorm_mono_measure _ (hres σ hσ.2))
  have hstep' : ∀ s t, R / 2 ≤ s → s < t → t ≤ R →
      f s ≤ Cs * ((1 + t / (t - s)) * Γ.toReal +
        t / (t - s) * ε * ((eLpNorm g 2 (volume.restrict (ball x₀ R))).toReal ^ θ *
          f t ^ (1 - θ))) := by
    intro s t hs hst htR
    exact step_toReal hθ0 hθ1 hqinv hδ0 (hfin t htR) hΓ
      ((hg.mono_exponent hp.le).eLpNorm_ne_top) hR (hres t htR) hs hst htR (hstep hs hst htR)
  have hmain := habs hR ENNReal.toReal_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hR2pos.le _)
    (fun _ => ENNReal.toReal_nonneg) hbdd hstep'
  exact le_mul_add_rpow_mul_of_toReal_le (by positivity) (hfin _ (by linarith)) hΓ
    (hg.mono_exponent hp.le).eLpNorm_ne_top (measure_ball_pos volume x₀ hR).ne'
    measure_ball_lt_top.ne (hmain.trans (mul_add_rpow_inv_mul_le hθ0 hC₁
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hR))

end TauCeti
