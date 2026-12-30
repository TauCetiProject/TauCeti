/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing
public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.Analysis.Sobolev.Strip.ExpWeight
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Near a broken trajectory, the jets of `w_k - w_{R_k}` tend to zero in `Lᵖ` of the strip

Let `u` and `v` be maps of the cylinder forming a trajectory broken once at a loop `x`: `u`
converges to `x` as `s → +∞` and to a loop `x₋` as `s → -∞`, and `v` converges to `x` as `s → -∞`
and to a loop `x₊` as `s → +∞`, all exponentially in `C¹`. Their pre-glued map with gluing
parameter `R` is `w_R = TauCeti.Floer.preglue x u v R`, equal to `u(s + R, t)` for `s ≤ -1` and to
`v(s - R, t)` for `s ≥ 1`. The gluing theorem for Floer cylinders describes every solution of the
Floer equation within an `R`-independent distance of `w_R` in `W^{1,p}`, `p > 2`, as a glued
solution (`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq`). To apply it to a
sequence of solutions converging to the broken trajectory, one needs an a priori estimate placing
the solutions within that distance of `w_R` for suitable `R`. This file proves the analytic core
of that estimate: under assumed pointwise exponential bounds along the neck and the ends, the jets
of the differences from the pre-glued maps tend to zero in `Lᵖ` of the strip. The neck and end
bounds for Floer cylinders whose necks and ends have small energy, and the membership of the
differences in `TauCeti.CylinderSobolev.W1p`, are in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.APriori`.

Let `w_k : ℝ × ℝ → V` be maps and `R_k → ∞` gluing parameters such that

* **the levels converge**: the translates `w_k(s - R_k, t)` converge to `u` and `w_k(s + R_k, t)`
  converge to `v` in `C¹`, locally uniformly;
* **the neck is exponentially thin**: on the neck `|s| ≤ R_k - ρ` the map `w_k` is within
  `C e^{-κ (R_k - |s|)}` of the stationary cylinder over `x` in `C¹`;
* **the ends are exponentially thin**: for `s ≤ -R_k - ρ` the map `w_k` is within
  `C e^{κ (s + R_k)}` of the stationary cylinder over `x₋` in `C¹`, and for `s ≥ R_k + ρ` within
  `C e^{-κ (s - R_k)}` of that over `x₊`,

with constants `C`, `κ`, `ρ` independent of `k`; the constant `C` and the rate `κ` need not be those
of the convergence of `u` and `v` to their ends. Then the jet `(ξ, ∂s ξ, ∂t ξ)` of
`ξ_k = w_k - w_{R_k}` lies in `Lᵖ` of the strip `ℝ × [0, 1]` for all large `k`, and its `Lᵖ` norm
tends to zero, for every exponent `p`
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue`). The maps `w_k` are not
assumed periodic in `t`, so this is a statement on the strip; when `ξ_k` is of period one in `t`
and lies in the cylinder Sobolev space, for `1 ≤ p < ∞` the `Lᵖ` norm of its jet is its `W^{1,p}`
norm. For `1 ≤ p < ∞`, when `ξ_k` is `C²` and of period one in `t`, the class of its jet lies in
`W^{1,p}` by `TauCeti.CylinderSobolev.toLp_jet_mem_W1p`.

The neck and end bounds have the form of the exponential decay of Floer cylinders of small energy
near a nondegenerate orbit on a window `[a, b]`, `C e^{-κ min (s - a, b - s)}` with constants
independent of the cylinder and of the window
(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`).
On the window `[-R_k + T, R_k - T]` it is the neck bound above with `C e^{κ T}` in place of `C`,
and on the windows `[a, -R_k - T]` and `[R_k + T, b]` it gives the end bounds as `a → -∞` and
`b → ∞`.

The proof bounds the jet of `ξ_k` pointwise. On the windows `|s ± R_k| < T` around the two levels
`w_{R_k}` is a translate of `u` or of `v`, and the `C¹` convergence of the levels makes `ξ_k`
small there. Off these windows both `w_k` and `w_{R_k}` are exponentially close to a stationary
cylinder, so `‖jet ξ_k‖` is at most a multiple of `e^{-κ |s + R_k|} + e^{-κ |s - R_k|}`, which is
at most `e^{-κ T / 2}` times `e^{-κ |s + R_k| / 2} + e^{-κ |s - R_k| / 2}`. The `Lᵖ` norm of the
latter does not depend on `R_k`, by translation invariance of the strip measure. Choosing first `T`
and then `k` large makes the `Lᵖ` norm of the jet as small as required.

**Maps broken along an end chart.** The same argument applies to a surface with a cylindrical
end, such as a pair of pants or a PSS plane, read in an end chart, at whose end a cylinder `v`
breaks off along the loop `x`. In the chart the pre-glued map is
`ζ ↦ preglue x U v R (ζ - (R, 0))` for the reading `U` of the map on the surface, and under the
corresponding bounds along the neck and beyond it, the jets of the differences beyond a height
`T₀ ≥ 0` tend to zero in `Lᵖ` of the strip
(`TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub_preglue`).
On an end that does not break, the jets of the differences from `U` itself tend to zero
(`TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub`).

## Main results

* `TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue`: the jets of
  `w_k - w_{R_k}` eventually lie in `Lᵖ(ℝ × [0, 1])`, and their norms tend to zero.
* `TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub_preglue` and
  `TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub`: the same on an end of a surface, read in an
  end chart, where a cylinder breaks off or where nothing does.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.StripSobolev
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Pointwise bounds on the jet of the difference -/

/-- For `s < -1` the pre-glued map is the translate of `u`, so the jet of `w - w_R` is bounded by
the `C¹` distances of `w` and of that translate from a value `y` and a derivative `L`. -/
theorem norm_jet_sub_preglue_le_of_lt_neg_one {x : ℝ → V} {u v w : ℝ × ℝ → V} {R : ℝ}
    {z : ℝ × ℝ} (hu : DifferentiableAt ℝ u (z + (R, 0))) (hw : DifferentiableAt ℝ w z)
    (hz : z.1 < -1) (y : V) (L : ℝ × ℝ →L[ℝ] V) :
    ‖jet (w - preglue x u v R) z‖ ≤ ‖w z - y‖ + ‖fderiv ℝ w z - L‖ +
      (‖u (z + (R, 0)) - y‖ + ‖fderiv ℝ u (z + (R, 0)) - L‖) := by
  have hd : DifferentiableAt ℝ (preglue x u v R) z :=
    (preglue_eventuallyEq_of_lt_neg_one hz).differentiableAt_iff.2
      (hu.comp z (differentiableAt_id.add_const _))
  simpa [preglue_of_le_neg_one hz.le, fderiv_preglue_of_lt_neg_one hz] using
    norm_jet_sub_le_add hw hd y L

/-- For `s > 1` the pre-glued map is the translate of `v`, so the jet of `w - w_R` is bounded by
the `C¹` distances of `w` and of that translate from a value `y` and a derivative `L`. -/
theorem norm_jet_sub_preglue_le_of_one_lt {x : ℝ → V} {u v w : ℝ × ℝ → V} {R : ℝ}
    {z : ℝ × ℝ} (hv : DifferentiableAt ℝ v (z - (R, 0))) (hw : DifferentiableAt ℝ w z)
    (hz : 1 < z.1) (y : V) (L : ℝ × ℝ →L[ℝ] V) :
    ‖jet (w - preglue x u v R) z‖ ≤ ‖w z - y‖ + ‖fderiv ℝ w z - L‖ +
      (‖v (z - (R, 0)) - y‖ + ‖fderiv ℝ v (z - (R, 0)) - L‖) := by
  have hd : DifferentiableAt ℝ (preglue x u v R) z :=
    (preglue_eventuallyEq_of_one_lt hz).differentiableAt_iff.2
      (hv.comp z (differentiableAt_id.sub_const _))
  simpa [preglue_of_one_le hz.le, fderiv_preglue_of_one_lt hz] using
    norm_jet_sub_le_add hw hd y L

/-- **The jet of `w - w_R` on the neck.** At a point `z = (s, t)`, the jet of `w - w_R` is
bounded by the `C¹` distance of `w` from the stationary cylinder over `x` plus `1 + B` times the
`C¹` distances of `u` at `(s + R, t)` and of `v` at `(s - R, t)` from it, where `B` bounds the
derivative of the pre-gluing cutoff. -/
theorem norm_jet_sub_preglue_le_of_neck {x : ℝ → V} {u v w : ℝ × ℝ → V} {R B : ℝ}
    {z : ℝ × ℝ} (hx : DifferentiableAt ℝ x z.2) (hu : DifferentiableAt ℝ u (z + (R, 0)))
    (hv : DifferentiableAt ℝ v (z - (R, 0))) (hw : DifferentiableAt ℝ w z)
    (hB : ∀ s, |deriv pregluingCutoff s| ≤ B) :
    ‖jet (w - preglue x u v R) z‖ ≤
      ‖w z - x z.2‖ + ‖fderiv ℝ w z - (snd ℝ ℝ ℝ).smulRight (deriv x z.2)‖ +
        (1 + B) * (‖u (z + (R, 0)) - x z.2‖ +
            ‖fderiv ℝ u (z + (R, 0)) - (snd ℝ ℝ ℝ).smulRight (deriv x z.2)‖ +
          (‖v (z - (R, 0)) - x z.2‖ +
            ‖fderiv ℝ v (z - (R, 0)) - (snd ℝ ℝ ℝ).smulRight (deriv x z.2)‖)) := by
  have h := norm_jet_sub_le_add hw (differentiableAt_preglue hx hu hv) (x z.2)
    ((snd ℝ ℝ ℝ).smulRight (deriv x z.2))
  have h₀ : ‖preglue x u v R z - x z.2‖ ≤ ‖u (z + (R, 0)) - x z.2‖ + ‖v (z - (R, 0)) - x z.2‖ :=
    norm_preglue_sub_le
  have h₁ := norm_fderiv_preglue_sub_le hx.hasDerivAt hu hv (x := x)
  have hB₁ := hB z.1
  have hB₂ := hB (-z.1)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB₁
  have := mul_le_mul_of_nonneg_right hB₁ (norm_nonneg (u (z + (R, 0)) - x z.2))
  have := mul_le_mul_of_nonneg_right hB₂ (norm_nonneg (v (z - (R, 0)) - x z.2))
  nlinarith [norm_nonneg (fderiv ℝ u (z + (R, 0)) - (snd ℝ ℝ ℝ).smulRight (deriv x z.2)),
    norm_nonneg (fderiv ℝ v (z - (R, 0)) - (snd ℝ ℝ ℝ).smulRight (deriv x z.2)),
    norm_nonneg (u (z + (R, 0)) - x z.2), norm_nonneg (v (z - (R, 0)) - x z.2)]

/-- The arithmetic combining the window bound and the exponential bounds: a bound by
`(2 + B) C e (a + b)` is a bound by `(k + (2 + B) C e) (a + b)` for `k ≥ 0`. -/
private theorem mul_add_le_mul_add {k B C e a b : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 + B) * (C * (e * a) + C * (e * b)) ≤ (k + (2 + B) * C * e) * (a + b) := by
  have h : (k + (2 + B) * C * e) * (a + b) = k * (a + b) + (2 + B) * (C * (e * a) + C * (e * b)) :=
    by ring
  rw [h]
  linarith [mul_nonneg hk (add_nonneg ha hb)]

/-- **The jet of `w - w_R` away from the levels.** Suppose that `u` is within `C e^{-κ s}` of
the stationary cylinder over `x` for `s ≥ T` and within `C e^{κ s}` of that over `x₋` for
`s ≤ -T` in `C¹`, symmetrically for `v`, and that `w` obeys the exponential neck and end bounds
beyond distance `T` from `±R`. Then at a point of the strip at distance at least `T` from `±R`,
the jet of `w - w_R` is at most `(2 + B) C (e^{-κ |s + R|} + e^{-κ |s - R|})`. -/
private theorem norm_jet_sub_preglue_le_of_le_abs {x xm xp : ℝ → V} {u v w : ℝ × ℝ → V}
    {R T C κ B : ℝ} (hx : Differentiable ℝ x) (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) (hB : ∀ s, |deriv pregluingCutoff s| ≤ B)
    (hC : 0 ≤ C) (hT : 0 < T) (hRT : T + 1 ≤ R)
    (hux : ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (hum : ∀ s ≤ -T, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤ C * exp (κ * s))
    (hvx : ∀ s ≤ -T, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvp : ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ s, |s| ≤ R - T → ∀ t ∈ Icc (0 : ℝ) 1, ‖w (s, t) - x t‖ +
      ‖fderiv ℝ w (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * (R - |s|))))
    (hwm : ∀ s ≤ -R - T, ∀ t ∈ Icc (0 : ℝ) 1, ‖w (s, t) - xm t‖ +
      ‖fderiv ℝ w (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤ C * exp (κ * (s + R)))
    (hwp : ∀ s, R + T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w (s, t) - xp t‖ +
      ‖fderiv ℝ w (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * (s - R))))
    {s t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : T ≤ |s + R|) (hb : T ≤ |s - R|) :
    ‖jet (w - preglue x u v R) (s, t)‖ ≤
      (2 + B) * (C * exp (-(κ * |s + R|)) + C * exp (-(κ * |s - R|))) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hpR : ((s, t) : ℝ × ℝ) + (R, 0) = (s + R, t) := by simp
  have hmR : ((s, t) : ℝ × ℝ) - (R, 0) = (s - R, t) := by simp
  have hea : 0 ≤ C * exp (-(κ * |s + R|)) := by positivity
  have heb : 0 ≤ C * exp (-(κ * |s - R|)) := by positivity
  rcases le_or_gt (s + R) (-T) with hl | hl
  · -- On the end at `-∞`, both `w` and the translate of `u` are close to `x₋`.
    have h := norm_jet_sub_preglue_le_of_lt_neg_one (x := x) (v := v) (R := R) (z := (s, t))
      (hu _) (hw _) (show s < -1 by linarith) (xm t) ((snd ℝ ℝ ℝ).smulRight (deriv xm t))
    rw [hpR] at h
    have he : exp (κ * (s + R)) = exp (-(κ * |s + R|)) := by
      rw [abs_of_nonpos (by linarith : s + R ≤ 0), mul_neg, neg_neg]
    have h₁ := hwm s (by linarith) t ht
    have h₂ := hum (s + R) hl t ht
    rw [he] at h₁ h₂
    nlinarith [mul_nonneg hB0 hea]
  rcases le_or_gt T (s - R) with hr | hr
  · -- On the end at `+∞`, both `w` and the translate of `v` are close to `x₊`.
    have h := norm_jet_sub_preglue_le_of_one_lt (x := x) (u := u) (R := R) (z := (s, t))
      (hv _) (hw _) (show 1 < s by linarith) (xp t) ((snd ℝ ℝ ℝ).smulRight (deriv xp t))
    rw [hmR] at h
    have he : exp (-(κ * (s - R))) = exp (-(κ * |s - R|)) := by
      rw [abs_of_nonneg (by linarith : 0 ≤ s - R)]
    have h₁ := hwp s (by linarith) t ht
    have h₂ := hvp (s - R) hr t ht
    rw [he] at h₁ h₂
    nlinarith [mul_nonneg hB0 heb]
  -- On the neck, `w`, `u` and `v` are all close to the stationary cylinder over `x`.
  have hsa : T ≤ s + R := (le_abs'.1 ha).resolve_left (by linarith)
  have hsb : s - R ≤ -T := (le_abs'.1 hb).resolve_right (by linarith)
  have h := norm_jet_sub_preglue_le_of_neck (w := w) (R := R) (z := (s, t)) (hx t) (hu _) (hv _)
    (hw (s, t)) hB
  rw [hpR, hmR] at h
  have h₁ := hwx s (abs_le.2 ⟨by linarith, by linarith⟩) t ht
  have h₂ := hux (s + R) hsa t ht
  have h₃ := hvx (s - R) hsb t ht
  rw [abs_of_nonneg (by linarith : 0 ≤ s + R)] at hea ⊢
  rw [abs_of_nonpos (by linarith : s - R ≤ 0)] at heb ⊢
  have hneck := mul_exp_neg_mul_sub_abs_le hC κ R s
  rw [← neg_sub s R] at hneck
  have he : exp (κ * (s - R)) = exp (-(κ * -(s - R))) := by rw [mul_neg, neg_neg]
  rw [he] at h₃
  nlinarith [mul_nonneg hB0 hea, mul_nonneg hB0 heb, norm_nonneg (u (s + R, t) - x t),
    norm_nonneg (v (s - R, t) - x t)]

/-- **The jet of `w - w_R` near a broken trajectory, pointwise.** Under the hypotheses of
`norm_jet_sub_preglue_le_of_le_abs`, if moreover `w` is within `ε` of the translates of `u` and
`v` in `C¹` on the windows `|s ± R| ≤ T`, then at every point of the strip the jet of `w - w_R`
is at most `ε e^{κ T / 2} + (2 + B) C e^{-κ T / 2}` times
`e^{-κ |s + R| / 2} + e^{-κ |s - R| / 2}`. -/
private theorem norm_jet_sub_preglue_le {x xm xp : ℝ → V} {u v w : ℝ × ℝ → V}
    {R T ε C κ B : ℝ} (hx : Differentiable ℝ x) (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) (hB : ∀ s, |deriv pregluingCutoff s| ≤ B)
    (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hT : 0 < T) (hRT : T + 1 ≤ R)
    (hux : ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (hum : ∀ s ≤ -T, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤ C * exp (κ * s))
    (hvx : ∀ s ≤ -T, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvp : ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ s, |s| ≤ R - T → ∀ t ∈ Icc (0 : ℝ) 1, ‖w (s, t) - x t‖ +
      ‖fderiv ℝ w (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * (R - |s|))))
    (hwm : ∀ s ≤ -R - T, ∀ t ∈ Icc (0 : ℝ) 1, ‖w (s, t) - xm t‖ +
      ‖fderiv ℝ w (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤ C * exp (κ * (s + R)))
    (hwp : ∀ s, R + T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w (s, t) - xp t‖ +
      ‖fderiv ℝ w (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * (s - R))))
    (hwu : ∀ z ∈ Icc (-T) T ×ˢ Icc (0 : ℝ) 1,
      ‖w (z - (R, 0)) - u z‖ + ‖fderiv ℝ w (z - (R, 0)) - fderiv ℝ u z‖ ≤ ε)
    (hwv : ∀ z ∈ Icc (-T) T ×ˢ Icc (0 : ℝ) 1,
      ‖w (z + (R, 0)) - v z‖ + ‖fderiv ℝ w (z + (R, 0)) - fderiv ℝ v z‖ ≤ ε)
    {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    ‖jet (w - preglue x u v R) z‖ ≤
      (ε * exp (κ / 2 * T) + (2 + B) * C * exp (-(κ / 2 * T))) *
        (exp (-(κ / 2 * |z.1 + R|)) + exp (-(κ / 2 * |z.1 - R|))) := by
  obtain ⟨s, t⟩ := z
  simp only at hz ⊢
  have hea : 0 ≤ exp (-(κ / 2 * |s + R|)) := (exp_pos _).le
  have heb : 0 ≤ exp (-(κ / 2 * |s - R|)) := (exp_pos _).le
  have hK₁ : 0 ≤ ε * exp (κ / 2 * T) := mul_nonneg hε (exp_pos _).le
  have hB2 : 0 ≤ 2 + B := by linarith [(abs_nonneg _).trans (hB 0)]
  by_cases ha : |s + R| < T
  · -- On the window of `u`, `w_R` is the translate of `u`, and `w` is `ε`-close to it.
    have h := norm_jet_sub_preglue_le_of_lt_neg_one (x := x) (v := v) (R := R) (z := (s, t))
      (hu _) (hw _) (show s < -1 by linarith [(abs_lt.1 ha).2]) (u (s + R, t))
      (fderiv ℝ u (s + R, t))
    have hε' := hwu (s + R, t) ⟨abs_le.1 ha.le, hz⟩
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_sub_cancel_right, add_zero, sub_zero,
      sub_self, norm_zero] at h hε'
    exact le_mul_add_of_le_of_abs_le hκ hε (mul_nonneg hB2 hC) (by linarith) (.inl ha.le)
  by_cases hb : |s - R| < T
  · -- On the window of `v`, `w_R` is the translate of `v`, and `w` is `ε`-close to it.
    have h := norm_jet_sub_preglue_le_of_one_lt (x := x) (u := u) (R := R) (z := (s, t))
      (hv _) (hw _) (show 1 < s by linarith [(abs_lt.1 hb).1]) (v (s - R, t))
      (fderiv ℝ v (s - R, t))
    have hε' := hwv (s - R, t) ⟨abs_le.1 hb.le, hz⟩
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, sub_add_cancel, add_zero, sub_zero,
      sub_self, norm_zero] at h hε'
    exact le_mul_add_of_le_of_abs_le hκ hε (mul_nonneg hB2 hC) (by linarith) (.inr hb.le)
  -- Away from the windows, the exponential bounds gain the factor `e^{-κ T / 2}`.
  rw [not_lt] at ha hb
  refine (norm_jet_sub_preglue_le_of_le_abs hx hu hv hw hB hC hT hRT hux hum hvx hvp hwx hwm hwp
    hz ha hb).trans (le_trans ?_ (mul_add_le_mul_add hK₁ hea heb))
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le hκ ha) hC)
      (mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le hκ hb) hC)) hB2

/-! ### The `Lᵖ` norm of the jet of the difference -/

/-- **The jets of maps converging to a broken trajectory minus the pre-glued maps tend to zero
in `Lᵖ` of the strip.**
Let `u` converge to the loop `x` as `s → +∞` and to `x₋` as `s → -∞`, and `v` to `x` as `s → -∞`
and to `x₊` as `s → +∞`, at the rate `e^{-κ |s|}` in `C¹`, measured against the stationary
cylinders `(s, t) ↦ x(t)` with derivative `(σ, τ) ↦ τ x'(t)`. Let `w_k : ℝ × ℝ → V` be maps
and `R_k → ∞` such that the translates `w_k(s - R_k, t)` converge to `u` and `w_k(s + R_k, t)`
converge to `v` in `C¹` locally uniformly, and such that, with constants independent of `k` and a
rate `κ'` that may differ from `κ`, the map `w_k` is within `C' e^{-κ' (R_k - |s|)}` of the
stationary cylinder over `x` on the neck `|s| ≤ R_k - ρ`, within `C' e^{κ' (s + R_k)}` of that over
`x₋` for `s ≤ -R_k - ρ` and within `C' e^{-κ' (s - R_k)}` of that over `x₊` for `s ≥ R_k + ρ`, in
`C¹`. Then the jets `(ξ, ∂s ξ, ∂t ξ)` of `ξ_k = w_k - w_{R_k}`, for the pre-glued maps
`w_{R_k} = preglue x u v R_k`, eventually lie in `Lᵖ(ℝ × [0, 1])` and their `Lᵖ` norms tend to zero.
All bounds are only required for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue {ι : Type*} {l : Filter ι}
    {x xm xp : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C C' κ κ' ρ : ℝ}
    (p : ℝ≥0∞) (hp : p ≠ 0) (hκ : 0 < κ) (hκ' : 0 < κ') (hR : Tendsto R l atTop)
    (hx : ContDiff ℝ 1 x) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hw : ∀ k, ContDiff ℝ 1 (w k))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤ C * exp (κ * s))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C' * exp (-(κ' * (R k - |s|))))
    (hwm : ∀ᶠ k in l, ∀ s ≤ -R k - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xm t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤ C' * exp (κ' * (s + R k)))
    (hwp : ∀ᶠ k in l, ∀ s, R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xp t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
        C' * exp (-(κ' * (s - R k)))) :
    (∀ᶠ k in l, MemLp (jet (w k - preglue x u v (R k))) p stripMeasure) ∧
      Tendsto (fun k ↦ eLpNorm (jet (w k - preglue x u v (R k))) p stripMeasure) l (𝓝 0) := by
  -- The smaller rate `m` and the larger constant `A ≥ 0` serve all the bounds at once.
  obtain ⟨m, hm, hmκ, hmκ'⟩ : ∃ m > 0, m ≤ κ ∧ m ≤ κ' :=
    ⟨min κ κ', lt_min hκ hκ', min_le_left _ _, min_le_right _ _⟩
  obtain ⟨A, hA, hCA, hCA'⟩ : ∃ A, 0 ≤ A ∧ C ≤ A ∧ C' ≤ A :=
    ⟨max (max C C') 0, le_max_right _ _, le_max_of_le_left (le_max_left _ _),
      le_max_of_le_left (le_max_right _ _)⟩
  refine eventually_memLp_and_tendsto_eLpNorm_of_le (R := R) (half_pos hm) p hp
    (.of_forall fun k ↦
      (continuous_jet ((hw k).sub (contDiff_preglue hx hu hv))).aestronglyMeasurable)
    fun δ hδ ↦ ?_
  obtain ⟨B, hB⟩ := exists_abs_deriv_pregluingCutoff_le
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hux
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 hum
  obtain ⟨s₃, hs₃⟩ := eventually_atBot.1 hvx
  obtain ⟨s₄, hs₄⟩ := eventually_atTop.1 hvp
  -- Choose the window size `T` so large that the exponential tails contribute at most `δ / 2`,
  -- and then `k` so large that on the windows `w_k` is `ε`-close to the levels.
  obtain ⟨T, hT, hTδ, ε, hε, hεT⟩ := exists_le_and_mul_exp_neg_le (half_pos hm) (half_pos hδ)
    ((2 + B) * A) (max (max ρ 1) (max (max s₁ s₄) (max (-s₂) (-s₃))))
  simp only [sup_le_iff] at hT
  have hK := (isCompact_Icc (a := -T) (b := T)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  filter_upwards [hwu.eventually_forall_norm_sub_add_norm_sub_le hdwu hK hε,
    hwv.eventually_forall_norm_sub_add_norm_sub_le hdwv hK hε,
    hR.eventually (eventually_ge_atTop (T + 1)), hwx, hwm, hwp] with k hku hkv hRk hkx hkm hkp z hz
  refine (norm_jet_sub_preglue_le (C := A) (hx.differentiable one_ne_zero)
    (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero)
    ((hw k).differentiable one_ne_zero) hB hm.le hA hε.le (by linarith) hRk
    (fun s hs t ht ↦ (hs₁ s (by linarith) t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hCA hA hmκ (by linarith)))
    (fun s hs t ht ↦ (hs₂ s (by linarith) t ht).trans
      (mul_exp_mul_le_mul_exp_mul hCA hA hmκ (by linarith)))
    (fun s hs t ht ↦ (hs₃ s (by linarith) t ht).trans
      (mul_exp_mul_le_mul_exp_mul hCA hA hmκ (by linarith)))
    (fun s hs t ht ↦ (hs₄ s (by linarith) t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hCA hA hmκ (by linarith)))
    (fun s hs t ht ↦ (hkx s (by linarith) t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hCA' hA hmκ' (by linarith)))
    (fun s hs t ht ↦ (hkm s (by linarith) t ht).trans
      (mul_exp_mul_le_mul_exp_mul hCA' hA hmκ' (by linarith)))
    (fun s hs t ht ↦ (hkp s (by linarith) t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hCA' hA hmκ' (by linarith))) hku hkv hz.2).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### Maps broken along an end chart -/

section EndChart

/-- The bound of `norm_jet_sub_preglue_sub_le` on the neck `T ≤ s ≤ 2R - T`, from the neck bound
`C e^{-κ (R - |s - R|)}` and the end bounds `C e^{-κ s}` and `C e^{κ (s - 2R)}` of the levels. -/
private theorem le_mul_add_of_neck {J a P Q ε C κ B R T s : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hT : 0 ≤ T) (hsT : T ≤ s) (hsN : s ≤ 2 * R - T)
    (h : J ≤ a + (1 + B) * (P + Q)) (ha : a ≤ C * exp (-(κ * (R - |s - R|))))
    (hP : P ≤ C * exp (-(κ * s))) (hQ : Q ≤ C * exp (κ * (s - 2 * R))) :
    J ≤ (ε * exp (κ / 2 * T) + (2 + B) * C * exp (-(κ / 2 * T))) *
      (exp (-(κ / 2 * |s|)) + exp (-(κ / 2 * |s - 2 * R|))) := by
  -- The neck weight `e^{-κ (R - |s - R|)}` is the larger of `e^{-κ s}` and `e^{-κ (2R - s)}`.
  have hn := mul_exp_neg_mul_sub_abs_le hC κ R (s - R)
  rw [sub_add_cancel, show R - (s - R) = 2 * R - s by ring] at hn
  rw [show κ * (s - 2 * R) = -(κ * (2 * R - s)) by ring] at hQ
  have hd₁ := exp_neg_mul_le_of_le hκ (a := s) hsT
  have hd₂ := exp_neg_mul_le_of_le hκ (a := 2 * R - s) (T := T) (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ s), abs_of_nonpos (by linarith : s - 2 * R ≤ 0), neg_sub]
  have hPQ := mul_le_mul_of_nonneg_left (add_le_add hP hQ) (by linarith : (0 : ℝ) ≤ 1 + B)
  calc J ≤ (2 + B) * (C * exp (-(κ * s)) + C * exp (-(κ * (2 * R - s)))) := by linarith
    _ ≤ (2 + B) * (C * (exp (-(κ / 2 * T)) * exp (-(κ / 2 * s))) +
          C * (exp (-(κ / 2 * T)) * exp (-(κ / 2 * (2 * R - s))))) := by gcongr
    _ ≤ _ := by
      nlinarith [mul_nonneg (mul_nonneg hε (exp_pos (κ / 2 * T)).le) (exp_pos (-(κ / 2 * s))).le,
        mul_nonneg (mul_nonneg hε (exp_pos (κ / 2 * T)).le)
          (exp_pos (-(κ / 2 * (2 * R - s)))).le]

/-- The bound of `norm_jet_sub_preglue_sub_le` beyond the height `2R + T`, from the bounds
`C e^{-κ (s - 2R)}` of `W` and of the translate of `v`. With `R = 0` it also bounds the jets on the
ends that do not break (`tendsto_eLpNorm_indicator_jet_sub`). -/
private theorem le_mul_add_of_far {J a b ε C κ B R T s : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hT : 0 ≤ T) (hs : 2 * R + T ≤ s) (h : J ≤ a + b)
    (ha : a ≤ C * exp (-(κ * (s - 2 * R)))) (hb : b ≤ C * exp (-(κ * (s - 2 * R)))) :
    J ≤ (ε * exp (κ / 2 * T) + (2 + B) * C * exp (-(κ / 2 * T))) *
      (exp (-(κ / 2 * |s|)) + exp (-(κ / 2 * |s - 2 * R|))) := by
  have hd := mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le hκ (a := s - 2 * R) (T := T)
    (by linarith)) hC
  rw [abs_of_nonneg (by linarith : 0 ≤ s - 2 * R)]
  have hE₁ : 0 ≤ exp (-(κ / 2 * |s|)) := (exp_pos _).le
  have hE₂ : 0 ≤ exp (-(κ / 2 * (s - 2 * R))) := (exp_pos _).le
  have he : 0 ≤ exp (-(κ / 2 * T)) := (exp_pos _).le
  have hK₁ : 0 ≤ ε * exp (κ / 2 * T) := mul_nonneg hε (exp_pos _).le
  calc J ≤ 2 * (C * (exp (-(κ / 2 * T)) * exp (-(κ / 2 * (s - 2 * R))))) := by linarith
    _ ≤ _ := by
      nlinarith [mul_nonneg hK₁ (add_nonneg hE₁ hE₂), mul_nonneg (mul_nonneg hB hC)
        (mul_nonneg he hE₂), mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + B) hC)
        (mul_nonneg he hE₁)]

/-- Read at `ζ - (R, 0)`, the jet of `W` minus the translated pre-glued map is the jet of the
translate of `W` minus the pre-glued map. -/
private theorem jet_sub_preglue_sub_eq (x : ℝ → V) (U v W : ℝ × ℝ → V) (R : ℝ) (ζ : ℝ × ℝ) :
    jet (W - fun y ↦ preglue x U v R (y - (R, 0))) ζ =
      jet (((fun y ↦ W (y + (R, 0))) - preglue x U v R : ℝ × ℝ → V)) (ζ - (R, 0)) := by
  have he : (W - fun y ↦ preglue x U v R (y - (R, 0))) =
      fun y ↦ (((fun y ↦ W (y + (R, 0))) - preglue x U v R : ℝ × ℝ → V)) (y + -(R, 0)) := by
    funext y
    simp only [Pi.sub_apply, neg_add_cancel_right, sub_eq_add_neg]
  rw [he, jet_comp_add_right]
  exact congrArg _ (sub_eq_add_neg ζ (R, 0)).symm

/-- **The jet of `w - w_R` on the glued end, pointwise.** Read in an end chart of a surface, a
map pre-glued at that end is `ζ ↦ preglue x U v R (ζ - (R, 0))`, for the reading `U` of the map on
the surface: it is `U` up to the height `R - 1` and `v(s - 2R, t)` beyond `R + 1`. Let `W`
be within `ε` of `U` in `C¹` on the window `[T₀, T]` above the height `0 ≤ T₀ < T`, and within `ε`
of `v(s - 2R, t)` on the window `|s - 2R| ≤ T`. Let `U` and `v` converge to the orbits at the
rates `C e^{-κ |s|}` beyond distance `T` from their ends, and let `W` be within
`C e^{-κ (R - |s - R|)}` of the orbit `x` on the neck `T ≤ s ≤ 2R - T` and within
`C e^{-κ (s - 2R)}` of the orbit `x₊` beyond `2R + T`, all in `C¹`. Then at every point `(s, t)`
beyond the height `T₀`, the jet of `W` minus the pre-glued map is at most
`(ε e^{κ T / 2} + (2 + B) C e^{-κ T / 2}) (e^{-κ |s| / 2} + e^{-κ |s - 2R| / 2})`, where `B`
bounds the derivative of the pre-gluing cutoff. -/
private theorem norm_jet_sub_preglue_sub_le {x xp : ℝ → V} {U v W : ℝ × ℝ → V}
    {R T T₀ ε C κ B : ℝ} (hx : Differentiable ℝ x)
    (hU : ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → DifferentiableAt ℝ U ζ) (hv : Differentiable ℝ v)
    (hW : ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → DifferentiableAt ℝ W ζ)
    (hB : ∀ s, |deriv pregluingCutoff s| ≤ B) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hT₀ : 0 ≤ T₀) (hT : 0 ≤ T) (hRT : T + 1 ≤ R)
    (hUW : ∀ ζ ∈ Icc T₀ T ×ˢ Icc (0 : ℝ) 1,
      ‖W ζ - U ζ‖ + ‖fderiv ℝ W ζ - fderiv ℝ U ζ‖ ≤ ε)
    (hvW : ∀ z ∈ Icc (-T) T ×ˢ Icc (0 : ℝ) 1,
      ‖W (z + (2 * R, 0)) - v z‖ + ‖fderiv ℝ W (z + (2 * R, 0)) - fderiv ℝ v z‖ ≤ ε)
    (hux : ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖U (s, t) - x t‖ +
      ‖fderiv ℝ U (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ s ≤ -T, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvp : ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hWx : ∀ s, |s - R| ≤ R - T → ∀ t ∈ Icc (0 : ℝ) 1, ‖W (s, t) - x t‖ +
      ‖fderiv ℝ W (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * (R - |s - R|))))
    (hWp : ∀ s, 2 * R + T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖W (s, t) - xp t‖ +
      ‖fderiv ℝ W (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
        C * exp (-(κ * (s - 2 * R))))
    {ζ : ℝ × ℝ} (hζ : T₀ < ζ.1) (ht : ζ.2 ∈ Icc (0 : ℝ) 1) :
    ‖jet (W - fun y ↦ preglue x U v R (y - (R, 0))) ζ‖ ≤
      (ε * exp (κ / 2 * T) + (2 + B) * C * exp (-(κ / 2 * T))) *
        (exp (-(κ / 2 * |ζ.1|)) + exp (-(κ / 2 * |ζ.1 - 2 * R|))) := by
  obtain ⟨s, t⟩ := ζ
  simp only at hζ ht ⊢
  -- Read at `z = ζ - (R, 0)`, this is the jet of `w - w_R` for the translate `w` of `W`.
  set z : ℝ × ℝ := (s, t) - (R, 0) with hz
  set w : ℝ × ℝ → V := fun y ↦ W (y + (R, 0)) with hw
  have hzR : z + (R, 0) = (s, t) := sub_add_cancel _ _
  have hzR' : z - (R, 0) = (s - 2 * R, t) := by
    rw [hz, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, sub_zero, sub_sub, ← two_mul]
  have hz1 : z.1 = s - R := by rw [hz, Prod.fst_sub]
  have hwd : DifferentiableAt ℝ w z :=
    (hzR ▸ hW (s, t) hζ).comp z (differentiableAt_id.add_const _)
  have hUd : DifferentiableAt ℝ U (z + (R, 0)) := hzR ▸ hU (s, t) hζ
  have hwz : w z = W (s, t) := by simp only [hw, hzR]
  have hfw : fderiv ℝ w z = fderiv ℝ W (s, t) := by rw [hw, fderiv_comp_add_right, hzR]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [jet_sub_preglue_sub_eq]
  rcases lt_or_ge s T with hsT | hsT
  · -- On the window of `U`, the pre-glued map is `U`, and `W` is `ε`-close to it.
    have h := norm_jet_sub_preglue_le_of_lt_neg_one (x := x) (v := v) hUd hwd
      (by rw [hz1]; linarith) (U (s, t)) (fderiv ℝ U (s, t))
    rw [hwz, hfw, hzR, sub_self, sub_self, norm_zero, norm_zero, add_zero, add_zero] at h
    exact le_mul_add_of_le_of_abs_le hκ hε (by positivity)
      (h.trans (hUW (s, t) ⟨⟨hζ.le, hsT.le⟩, ht⟩))
      (.inl ((abs_of_nonneg (hT₀.trans hζ.le)).trans_le hsT.le))
  rcases le_or_gt s (2 * R - T) with hsN | hsN
  · -- On the neck, `W`, `U` and `v` are all close to the stationary cylinder over `x`.
    have h := norm_jet_sub_preglue_le_of_neck (z := z) (w := w) (R := R) hx.differentiableAt
      hUd hv.differentiableAt hwd hB
    rw [show z.2 = t by rw [hz, Prod.snd_sub, sub_zero], hwz, hfw, hzR, hzR'] at h
    exact le_mul_add_of_neck hκ hC hε hB0 hT hsT hsN h
      (hWx s (abs_le.2 ⟨by linarith, by linarith⟩) t ht) (hux s hsT t ht)
      (hvx (s - 2 * R) (by linarith) t ht)
  rcases lt_or_ge s (2 * R + T) with hsv | hsv
  · -- On the window of `v`, the pre-glued map is the translate of `v`, and `W` is close to it.
    have h := norm_jet_sub_preglue_le_of_one_lt (x := x) (u := U) (z := z) (R := R)
      hv.differentiableAt hwd (by rw [hz1]; linarith) (v (s - 2 * R, t))
      (fderiv ℝ v (s - 2 * R, t))
    rw [hwz, hfw, hzR', sub_self, sub_self, norm_zero, norm_zero, add_zero, add_zero] at h
    have hε' := hvW (s - 2 * R, t) ⟨⟨by linarith, by linarith⟩, ht⟩
    rw [Prod.mk_add_mk, sub_add_cancel, add_zero] at hε'
    exact le_mul_add_of_le_of_abs_le hκ hε (by positivity) (h.trans hε')
      (.inr (abs_le.2 ⟨by linarith, by linarith⟩))
  · -- Far out, both `W` and the translate of `v` are close to the orbit `x₊`.
    have h := norm_jet_sub_preglue_le_of_one_lt (x := x) (u := U) (z := z) (R := R)
      hv.differentiableAt hwd (by rw [hz1]; linarith) (xp t)
      ((snd ℝ ℝ ℝ).smulRight (deriv xp t))
    rw [hwz, hfw, hzR'] at h
    exact le_mul_add_of_far hκ hC hε hB0 hT hsv h (hWp s hsv t ht)
      (hvp (s - 2 * R) (by linarith) t ht)

/-- **On the glued end, the jets of `w_k - w_{R_k}` tend to zero in `Lᵖ` of the strip.** Read in
an end chart of a surface, such as an end of a pair of pants or of a PSS plane, let `U` be the
reading of a map broken at that end along the loop `x`, and `v` a cylinder converging to `x` as
`s → -∞` and to a loop `x₊` as `s → ∞`. Let `W_k` converge to `U` in `C¹` on every window
`[T₀, T] × [0, 1]`, `0 ≤ T₀`, and its translates `W_k(s + 2R_k, t)` to `v` in `C¹` locally
uniformly, for gluing parameters `R_k → ∞`. Suppose that, in `C¹` and with constants independent of
`k`, `U` is within `C e^{-κ s}` of the stationary cylinder over `x` as `s → ∞`, `v` is within
`C e^{κ s}` of it as `s → -∞` and within `C e^{-κ s}` of that over `x₊` as `s → ∞`, and `W_k` is
within `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - T₁` and within `C e^{-κ (s - 2R_k)}` of that over `x₊` for `s ≥ 2R_k + T₁`.
Then beyond the height `T₀` the jets of `W_k` minus the pre-glued maps
`ζ ↦ preglue x U v R_k (ζ - (R_k, 0))` tend to zero in `Lᵖ` of the strip. -/
theorem tendsto_eLpNorm_indicator_jet_sub_preglue {ι : Type*} {l : Filter ι}
    {x xp : ℝ → V} {U v : ℝ × ℝ → V} {W : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ T₀ : ℝ}
    (p : ℝ≥0∞) (hp : p ≠ 0) (hκ : 0 < κ) (hT₀ : 0 ≤ T₀) (hR : Tendsto R l atTop)
    (hx : Differentiable ℝ x)
    (hU : ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → DifferentiableAt ℝ U ζ) (hv : Differentiable ℝ v)
    (hW : ∀ k, ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → DifferentiableAt ℝ (W k) ζ)
    (hm : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
      (jet (W k - fun y ↦ preglue x U v (R k) (y - (R k, 0))))) stripMeasure)
    (hWU : ∀ T, ∀ ε > 0, ∀ᶠ k in l, ∀ ζ ∈ Icc T₀ T ×ˢ Icc (0 : ℝ) 1,
      ‖W k ζ - U ζ‖ + ‖fderiv ℝ (W k) ζ - fderiv ℝ U ζ‖ ≤ ε)
    (hWv : TendstoLocallyUniformly (fun k z ↦ W k (z + (2 * R k, 0))) v l)
    (hdWv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (W k) (z + (2 * R k, 0)))
      (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖U (s, t) - x t‖ +
      ‖fderiv ℝ U (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hWx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1, ‖W k (s, t) - x t‖ +
      ‖fderiv ℝ (W k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * (R k - |s - R k|))))
    (hWp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖W k (s, t) - xp t‖ +
      ‖fderiv ℝ (W k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
        C * exp (-(κ * (s - 2 * R k)))) :
    Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
      (jet (W k - fun y ↦ preglue x U v (R k) (y - (R k, 0))))) p stripMeasure) l (𝓝 0) := by
  set G : ι → ℝ × ℝ → V × V × V := fun k ↦ {ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
    (jet (W k - fun y ↦ preglue x U v (R k) (y - (R k, 0)))) with hG
  -- Translated by `R_k`, the two levels sit at `∓R_k`, where the strip lemma applies.
  have hlim := (eventually_memLp_and_tendsto_eLpNorm_of_le
    (F := fun k z ↦ G k (z + (R k, 0))) (R := R) (half_pos hκ) p hp
    (hm.mono fun k hk ↦ hk.comp_measurePreserving (measurePreserving_add_strip (R k)))
    fun δ hδ ↦ ?_).2
  · exact hlim.congr' (hm.mono fun k hk ↦
      eLpNorm_comp_measurePreserving hk (measurePreserving_add_strip (R k)))
  obtain ⟨B, hB⟩ := exists_abs_deriv_pregluingCutoff_le
  -- The bounds with `C` hold with `C' = max C 0`, which is nonnegative.
  set C' := max C 0
  have hC (e : ℝ) : C * exp e ≤ C' * exp e :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hux
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 hvx
  obtain ⟨s₃, hs₃⟩ := eventually_atTop.1 hvp
  -- Choose the window size `T` so large that the exponential tails contribute at most `δ / 2`,
  -- and then `k` so large that on the windows `W_k` is `ε`-close to the levels.
  obtain ⟨T, hT, hTδ, ε, hε, hεT⟩ := exists_le_and_mul_exp_neg_le (half_pos hκ) (half_pos hδ)
    ((2 + B) * C') (max (max T₁ 0) (max (max s₁ s₃) (-s₂)))
  simp only [sup_le_iff] at hT
  have hK := (isCompact_Icc (a := -T) (b := T)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  filter_upwards [hWU T ε hε, hWv.eventually_forall_norm_sub_add_norm_sub_le hdWv hK hε,
    hR.eventually (eventually_ge_atTop (T + 1)), hWx, hWp] with k hkU hkv hRk hkx hkp z hz
  have hw0 : 0 ≤ exp (-(κ / 2 * |z.1 + R k|)) + exp (-(κ / 2 * |z.1 - R k|)) := by positivity
  simp only [hG]
  by_cases hzT : T₀ < (z + (R k, 0)).1
  · rw [indicator_of_mem (show z + (R k, 0) ∈ {ζ : ℝ × ℝ | T₀ < ζ.1} from hzT)]
    have h := norm_jet_sub_preglue_sub_le (C := C') (T := T) hx hU hv (hW k) hB hκ.le
      (le_max_right _ _) hε.le hT₀ hT.1.2 hRk hkU hkv
      (fun s hs t ht ↦ (hs₁ s (by linarith) t ht).trans (hC _))
      (fun s hs t ht ↦ (hs₂ s (by linarith) t ht).trans (hC _))
      (fun s hs t ht ↦ (hs₃ s (by linarith) t ht).trans (hC _))
      (fun s hs t ht ↦ (hkx s (by linarith) t ht).trans (hC _))
      (fun s hs t ht ↦ (hkp s (by linarith) t ht).trans (hC _)) hzT
      (by simpa using hz.2)
    have h1 : (z + (R k, 0)).1 = z.1 + R k := by simp
    rw [h1, show z.1 + R k - 2 * R k = z.1 - R k by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hw0)
  · rw [indicator_of_notMem (show z + (R k, 0) ∉ {ζ : ℝ × ℝ | T₀ < ζ.1} from hzT), norm_zero]
    positivity

/-- **On an end that does not break, the jets of `w_k - u` tend to zero in `Lᵖ` of the strip.**
Read in an end chart of a surface, let `W_k` converge to `U` in `C¹` on every window
`[T₀, T]`, and let `W_k` and `U` be within `C e^{-κ s}` of the orbit `y` beyond a height `T₁`,
with constants independent of `k`. Then beyond the height `T₀` the jets of `W_k - U` tend to zero in
`Lᵖ` of the strip. -/
theorem tendsto_eLpNorm_indicator_jet_sub {ι : Type*} {l : Filter ι} {y : ℝ → V}
    {U : ℝ × ℝ → V} {W : ι → ℝ × ℝ → V} {C κ T₁ T₀ : ℝ} (p : ℝ≥0∞) (hp : p ≠ 0) (hκ : 0 < κ)
    (hT₀ : 0 ≤ T₀) (hU : ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → DifferentiableAt ℝ U ζ)
    (hW : ∀ k, ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → DifferentiableAt ℝ (W k) ζ)
    (hm : ∀ᶠ k in l, AEStronglyMeasurable
      ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator (jet (W k - U))) stripMeasure)
    (hWU : ∀ T, ∀ ε > 0, ∀ᶠ k in l, ∀ ζ ∈ Icc T₀ T ×ˢ Icc (0 : ℝ) 1,
      ‖W k ζ - U ζ‖ + ‖fderiv ℝ (W k) ζ - fderiv ℝ U ζ‖ ≤ ε)
    (hUy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖U (s, t) - y t‖ +
      ‖fderiv ℝ U (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤ C * exp (-(κ * s)))
    (hWy : ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖W k (s, t) - y t‖ +
      ‖fderiv ℝ (W k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤ C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator (jet (W k - U))) p stripMeasure)
      l (𝓝 0) := by
  refine (eventually_memLp_and_tendsto_eLpNorm_of_le (R := fun _ ↦ 0) (half_pos hκ) p hp hm
    fun δ hδ ↦ ?_).2
  set C' := max C 0
  have hC (e : ℝ) : C * exp e ≤ C' * exp e :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hUy
  obtain ⟨T, hT, hTδ, ε, hε, hεT⟩ := exists_le_and_mul_exp_neg_le (half_pos hκ) (half_pos hδ)
    (2 * C') (max (max T₁ s₁) T₀)
  simp only [sup_le_iff] at hT
  filter_upwards [hWU T ε hε, hWy] with k hkU hky z hz
  simp only [add_zero, sub_zero]
  by_cases hzT : T₀ < z.1
  · rw [indicator_of_mem (show z ∈ {ζ : ℝ × ℝ | T₀ < ζ.1} from hzT)]
    have habs : |z.1| = z.1 := abs_of_nonneg (hT₀.trans hzT.le)
    -- Both bumps sit at `z.1`: the bounds of the glued end apply with `R = 0`.
    suffices h : ‖jet (W k - U) z‖ ≤ (ε * exp (κ / 2 * T) + 2 * C' * exp (-(κ / 2 * T))) *
        (exp (-(κ / 2 * |z.1|)) + exp (-(κ / 2 * |z.1|))) from
      h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rcases lt_or_ge z.1 T with hz₁ | hz₁
    · -- On the window, `W_k` is `ε`-close to `U`.
      exact le_mul_add_of_le_of_abs_le hκ.le hε.le (by positivity)
        ((norm_jet_sub_le (hW k z hzT) (hU z hzT)).trans (hkU z ⟨⟨hzT.le, hz₁.le⟩, hz.2⟩))
        (.inl (habs.trans_le hz₁.le))
    · -- Beyond the window, `W_k` and `U` are both close to the orbit `y`.
      obtain ⟨s, t⟩ := z
      simp only at hz₁ hzT ⊢
      have h := le_mul_add_of_far (R := 0) (B := 0) (ε := ε) (s := s) hκ.le (le_max_right C 0)
        hε.le le_rfl (hT₀.trans hT.2) (by linarith)
        (norm_jet_sub_le_add (hW k (s, t) hzT) (hU (s, t) hzT) (y t)
          ((snd ℝ ℝ ℝ).smulRight (deriv y t)))
        (by rw [mul_zero, sub_zero]; exact (hky s (by linarith) t hz.2).trans (hC _))
        (by rw [mul_zero, sub_zero]; exact (hs₁ s (by linarith) t hz.2).trans (hC _))
      rwa [add_zero, mul_zero, sub_zero] at h
  · rw [indicator_of_notMem (show z ∉ {ζ : ℝ × ℝ | T₀ < ζ.1} from hzT), norm_zero]
    positivity

end EndChart

end TauCeti.Floer
