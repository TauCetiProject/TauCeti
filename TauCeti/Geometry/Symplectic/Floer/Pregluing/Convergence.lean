/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing
public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Maps converging to a broken trajectory approach the pre-glued maps in `W^{1,p}` norm

Let `u` and `v` be maps of the cylinder forming a trajectory broken once at a loop `x`: `u`
converges to `x` as `s → +∞` and to a loop `x₋` as `s → -∞`, and `v` converges to `x` as `s → -∞`
and to a loop `x₊` as `s → +∞`, all exponentially in `C¹`. Their pre-glued map with gluing
parameter `R` is `w_R = TauCeti.Floer.preglue x u v R`, equal to `u(s + R, t)` for `s ≤ -1` and to
`v(s - R, t)` for `s ≥ 1`. The gluing theorem for Floer cylinders describes every solution of the
Floer equation within an `R`-independent distance of `w_R` in `W^{1,p}` as a glued solution
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq`). To apply it to a
sequence of solutions converging to the broken trajectory, one needs an a priori estimate placing
the solutions within that distance of `w_R` for suitable `R`. This file proves that estimate from
pointwise exponential bounds along the neck and the ends.

Let `w_k` be maps of the cylinder and `R_k → ∞` gluing parameters such that

* **the levels converge**: the translates `w_k(s - R_k, t)` converge to `u` and `w_k(s + R_k, t)`
  converge to `v` in `C¹`, locally uniformly;
* **the neck is exponentially thin**: on the neck `|s| ≤ R_k - ρ` the map `w_k` is within
  `C e^{-κ (R_k - |s|)}` of the stationary cylinder over `x` in `C¹`;
* **the ends are exponentially thin**: for `s ≤ -R_k - ρ` the map `w_k` is within
  `C e^{κ (s + R_k)}` of the stationary cylinder over `x₋` in `C¹`, and for `s ≥ R_k + ρ` within
  `C e^{-κ (s - R_k)}` of that over `x₊`,

with constants `C`, `κ`, `ρ` independent of `k`. Then the jet `(ξ, ∂s ξ, ∂t ξ)` of
`ξ_k = w_k - w_{R_k}` lies in `Lᵖ` of the strip `ℝ × [0, 1]` for all large `k`, and its `Lᵖ` norm
tends to zero, for every exponent `p`
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue`). For `1 ≤ p < ∞` this is
the `W^{1,p}` norm of `ξ_k` on the cylinder; for `p = 2`, when `ξ_k` is `C²` and of period one in
`t`, the class of its jet lies in `W^{1,2}` by `TauCeti.CylinderSobolev.toLp_jet_mem_H1`.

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

## Main results

* `TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue`: the jets of
  `w_k - w_{R_k}` eventually lie in `Lᵖ(ℝ × [0, 1])`, and their norms tend to zero.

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

/-! ### Exponential weights on the strip -/

/-- The weight `e^{-a |s|}` lies in every `Lᵖ` of the strip `ℝ × [0, 1]` for `a > 0`. -/
private theorem memLp_exp_neg_mul_abs_fst {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞) :
    MemLp (fun z : ℝ × ℝ ↦ exp (-(a * |z.1|))) p stripMeasure := by
  rw [stripMeasure_eq_prod]
  exact (memLp_exp_neg_mul_abs ha p).comp_fst _

/-- **`Lᵖ` bounds by two exponential bumps.** Let `F_k` be functions on the strip such that for
every `δ > 0`, eventually `‖F_k‖ ≤ δ (e^{-a |s + R_k|} + e^{-a |s - R_k|})` on the strip. Then
`F_k` eventually lies in `Lᵖ`, and its `Lᵖ` norm tends to zero: by translation invariance of the
strip measure, the two bumps have an `Lᵖ` norm independent of `R_k`. -/
private theorem eventually_memLp_and_tendsto_eLpNorm_of_le {E ι : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {F : ι → ℝ × ℝ → E} {R : ι → ℝ} {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞)
    (hF : ∀ k, AEStronglyMeasurable (F k) stripMeasure)
    (h : ∀ δ > 0, ∀ᶠ k in l, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
      ‖F k z‖ ≤ δ * (exp (-(a * |z.1 + R k|)) + exp (-(a * |z.1 - R k|)))) :
    (∀ᶠ k in l, MemLp (F k) p stripMeasure) ∧
      Tendsto (fun k ↦ eLpNorm (F k) p stripMeasure) l (𝓝 0) := by
  have hh := memLp_exp_neg_mul_abs_fst ha p
  -- The translate of the weight by `c` along the strip has the same `Lᵖ` norm as the weight.
  have htr (c : ℝ) : MemLp (fun z : ℝ × ℝ ↦ exp (-(a * |z.1 + c|))) p stripMeasure ∧
      eLpNorm (fun z : ℝ × ℝ ↦ exp (-(a * |z.1 + c|))) p stripMeasure =
        eLpNorm (fun z : ℝ × ℝ ↦ exp (-(a * |z.1|))) p stripMeasure :=
    ⟨hh.comp_measurePreserving (measurePreserving_add_strip c),
      eLpNorm_comp_measurePreserving hh.aestronglyMeasurable (measurePreserving_add_strip c)⟩
  set G : ℝ → ℝ × ℝ → ℝ := fun c z ↦ exp (-(a * |z.1 + c|)) + exp (-(a * |z.1 - c|))
  have hG (c : ℝ) : G c = (fun z : ℝ × ℝ ↦ exp (-(a * |z.1 + c|))) +
      fun z : ℝ × ℝ ↦ exp (-(a * |z.1 + -c|)) := by
    funext z
    simp [G, sub_eq_add_neg]
  have hGm (c : ℝ) : MemLp (G c) p stripMeasure := by
    rw [hG]
    exact (htr c).1.add (htr (-c)).1
  set N := eLpNorm (fun z : ℝ × ℝ ↦ exp (-(a * |z.1|))) p stripMeasure
  have hGn (c : ℝ) : eLpNorm (G c) p stripMeasure ≤ ENNReal.LpAddConst p * (N + N) := by
    rw [hG]
    refine (eLpNorm_add_le' p).trans_eq ?_
    rw [(htr c).2, (htr (-c)).2]
  have hstrip : ∀ᵐ z ∂stripMeasure, z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)
  have hGpos (c : ℝ) (z : ℝ × ℝ) : 0 ≤ G c z := by positivity
  refine ⟨(h 1 one_pos).mono fun k hk ↦ (hGm (R k)).of_le (hF k) (hstrip.mono fun z hz ↦ ?_),
    ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
  · rw [Real.norm_of_nonneg (hGpos _ _)]
    simpa using hk z hz
  have hA : ENNReal.LpAddConst p * (N + N) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top p).ne
      (ENNReal.add_ne_top.2 ⟨hh.eLpNorm_ne_top, hh.eLpNorm_ne_top⟩)
  obtain ⟨c, hc, hcε⟩ := ENNReal.exists_pos_mul_lt hA hε.ne'
  have hc1 : min c 1 ≠ ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  have hδ : 0 < (min c 1).toReal := ENNReal.toReal_pos (lt_min hc one_pos).ne' hc1
  filter_upwards [h _ hδ] with k hk
  calc eLpNorm (F k) p stripMeasure ≤ eLpNorm ((min c 1).toReal • G (R k)) p stripMeasure :=
        eLpNorm_mono_ae_real (hF k) (hstrip.mono fun z hz ↦ hk z hz)
    _ = ENNReal.ofReal (min c 1).toReal * eLpNorm (G (R k)) p stripMeasure := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hδ.le]
    _ ≤ c * (ENNReal.LpAddConst p * (N + N)) := by
        rw [ENNReal.ofReal_toReal hc1]
        exact mul_le_mul' (min_le_left _ _) (hGn _)
    _ ≤ ε := hcε.le

/-! ### Pointwise bounds on the jet of the difference -/

/-- The jet of `f - g` at a point where both are differentiable is bounded by the `C¹` distance of
`f` and `g` at that point. -/
private theorem norm_jet_sub_le {f g : ℝ × ℝ → V} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    ‖jet (f - g) z‖ ≤ ‖f z - g z‖ + ‖fderiv ℝ f z - fderiv ℝ g z‖ := by
  have hL (y : ℝ × ℝ) (hy : ‖y‖ ≤ 1) :
      ‖(fderiv ℝ f z - fderiv ℝ g z) y‖ ≤ ‖fderiv ℝ f z - fderiv ℝ g z‖ :=
    (le_opNorm _ y).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  rw [jet_apply, fderiv_sub hf hg, Prod.norm_def, Prod.norm_def, Pi.sub_apply]
  refine max_le (le_add_of_nonneg_right (norm_nonneg _)) (max_le ?_ ?_)
  · exact (hL _ (by simp)).trans (le_add_of_nonneg_left (norm_nonneg _))
  · exact (hL _ (by simp)).trans (le_add_of_nonneg_left (norm_nonneg _))

/-- The jet of `f - g` is bounded by the sum of the `C¹` distances of `f` and of `g` from a value
`y` and a derivative `L`, such as those of a stationary cylinder. -/
private theorem norm_jet_sub_le_add {f g : ℝ × ℝ → V} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (y : V) (L : ℝ × ℝ →L[ℝ] V) :
    ‖jet (f - g) z‖ ≤
      ‖f z - y‖ + ‖fderiv ℝ f z - L‖ + (‖g z - y‖ + ‖fderiv ℝ g z - L‖) := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (f z) y (g z)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ f z) L (fderiv ℝ g z)
  rw [norm_sub_rev y] at h₁
  rw [norm_sub_rev L] at h₂
  linarith [norm_jet_sub_le hf hg]

/-- For `s < -1` the pre-glued map is the translate of `u`, so the jet of `w - w_R` is bounded by
the `C¹` distances of `w` and of that translate from a value `y` and a derivative `L`. -/
private theorem norm_jet_sub_preglue_le_of_lt_neg_one {x : ℝ → V} {u v w : ℝ × ℝ → V} {R : ℝ}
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
private theorem norm_jet_sub_preglue_le_of_one_lt {x : ℝ → V} {u v w : ℝ × ℝ → V} {R : ℝ}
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
private theorem norm_jet_sub_preglue_le_of_neck {x : ℝ → V} {u v w : ℝ × ℝ → V} {R B : ℝ}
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

/-- Beyond distance `T`, the weight `e^{-κ a}` is at most `e^{-κ T / 2}` times `e^{-κ a / 2}`. -/
private theorem exp_neg_mul_le_of_le {κ T a : ℝ} (hκ : 0 ≤ κ) (ha : T ≤ a) :
    exp (-(κ * a)) ≤ exp (-(κ / 2 * T)) * exp (-(κ / 2 * a)) := by
  rw [← exp_add, exp_le_exp]
  nlinarith

/-- Within distance `T`, the weight `e^{-κ a / 2}` is at least `e^{-κ T / 2}`. -/
private theorem one_le_exp_mul_exp_neg_of_lt {κ T a : ℝ} (hκ : 0 ≤ κ) (ha : a < T) :
    1 ≤ exp (κ / 2 * T) * exp (-(κ / 2 * a)) := by
  rw [← exp_add]
  exact one_le_exp (by nlinarith)

/-- On the neck, `e^{-κ (R - |s|)}` is the larger of `e^{-κ (s + R)}` and `e^{-κ (R - s)}`. -/
private theorem mul_exp_neg_mul_sub_abs_le {C : ℝ} (hC : 0 ≤ C) (κ R s : ℝ) :
    C * exp (-(κ * (R - |s|))) ≤ C * exp (-(κ * (s + R))) + C * exp (-(κ * (R - s))) := by
  rcases abs_cases s with ⟨hs, -⟩ | ⟨hs, -⟩
  · rw [hs]
    linarith [mul_nonneg hC (exp_pos (-(κ * (s + R)))).le]
  · rw [hs, sub_neg_eq_add, add_comm R]
    linarith [mul_nonneg hC (exp_pos (-(κ * (R - s)))).le]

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
  have hK₂ : 0 ≤ (2 + B) * C * exp (-(κ / 2 * T)) :=
    mul_nonneg (mul_nonneg hB2 hC) (exp_pos _).le
  by_cases ha : |s + R| < T
  · -- On the window of `u`, `w_R` is the translate of `u`, and `w` is `ε`-close to it.
    have h := norm_jet_sub_preglue_le_of_lt_neg_one (x := x) (v := v) (R := R) (z := (s, t))
      (hu _) (hw _) (show s < -1 by linarith [(abs_lt.1 ha).2]) (u (s + R, t))
      (fderiv ℝ u (s + R, t))
    have hε' := hwu (s + R, t) ⟨abs_le.1 ha.le, hz⟩
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_sub_cancel_right, add_zero, sub_zero,
      sub_self, norm_zero] at h hε'
    have h1 := mul_le_mul_of_nonneg_left (one_le_exp_mul_exp_neg_of_lt hκ ha) hε
    nlinarith [mul_nonneg hK₂ (add_nonneg hea heb), mul_nonneg hK₁ heb]
  by_cases hb : |s - R| < T
  · -- On the window of `v`, `w_R` is the translate of `v`, and `w` is `ε`-close to it.
    have h := norm_jet_sub_preglue_le_of_one_lt (x := x) (u := u) (R := R) (z := (s, t))
      (hv _) (hw _) (show 1 < s by linarith [(abs_lt.1 hb).1]) (v (s - R, t))
      (fderiv ℝ v (s - R, t))
    have hε' := hwv (s - R, t) ⟨abs_le.1 hb.le, hz⟩
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, sub_add_cancel, add_zero, sub_zero,
      sub_self, norm_zero] at h hε'
    have h1 := mul_le_mul_of_nonneg_left (one_le_exp_mul_exp_neg_of_lt hκ hb) hε
    nlinarith [mul_nonneg hK₂ (add_nonneg hea heb), mul_nonneg hK₁ hea]
  -- Away from the windows, the exponential bounds gain the factor `e^{-κ T / 2}`.
  rw [not_lt] at ha hb
  refine (norm_jet_sub_preglue_le_of_le_abs hx hu hv hw hB hC hT hRT hux hum hvx hvp hwx hwm hwp
    hz ha hb).trans (le_trans ?_ (mul_add_le_mul_add hK₁ hea heb))
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le hκ ha) hC)
      (mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le hκ hb) hC)) hB2

/-! ### The `W^{1,p}` distance to the pre-glued maps -/

/-- `C¹` convergence on a compact window, from `C¹` locally uniform convergence: eventually the
maps `F_k` are within `ε` of `f` in `C¹` on `K`. -/
private theorem eventually_forall_norm_sub_add_norm_sub_le {ι : Type*} {l : Filter ι}
    {F : ι → ℝ × ℝ → V} {F' : ι → ℝ × ℝ → ℝ × ℝ →L[ℝ] V} {f : ℝ × ℝ → V}
    {f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] V} (hF : TendstoLocallyUniformly F f l)
    (hF' : TendstoLocallyUniformly F' f' l) {K : Set (ℝ × ℝ)} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in l, ∀ z ∈ K, ‖F k z - f z‖ + ‖F' k z - f' z‖ ≤ ε := by
  have h₁ := Metric.tendstoUniformlyOn_iff.1
    (tendstoLocallyUniformly_iff_forall_isCompact.1 hF K hK) (ε / 2) (half_pos hε)
  have h₂ := Metric.tendstoUniformlyOn_iff.1
    (tendstoLocallyUniformly_iff_forall_isCompact.1 hF' K hK) (ε / 2) (half_pos hε)
  filter_upwards [h₁, h₂] with k hk₁ hk₂ z hz
  have := hk₁ z hz
  have := hk₂ z hz
  rw [dist_comm, dist_eq_norm] at *
  linarith

/-- **Maps converging to a broken trajectory approach the pre-glued maps in `W^{1,p}` norm.**
Let `u` converge to the loop `x` as `s → +∞` and to `x₋` as `s → -∞`, and `v` to `x` as `s → -∞`
and to `x₊` as `s → +∞`, at the rate `e^{-κ |s|}` in `C¹`, measured against the stationary
cylinders `(s, t) ↦ x(t)` with derivative `(σ, τ) ↦ τ x'(t)`. Let `w_k` be maps of the cylinder
and `R_k → ∞` such that the translates `w_k(s - R_k, t)` converge to `u` and `w_k(s + R_k, t)`
converge to `v` in `C¹` locally uniformly, and such that, with constants independent of `k`, the
map `w_k` is within `C e^{-κ (R_k - |s|)}` of the stationary cylinder over `x` on the neck
`|s| ≤ R_k - ρ`, within `C e^{κ (s + R_k)}` of that over `x₋` for `s ≤ -R_k - ρ` and within
`C e^{-κ (s - R_k)}` of that over `x₊` for `s ≥ R_k + ρ`, in `C¹`. Then the jets
`(ξ, ∂s ξ, ∂t ξ)` of `ξ_k = w_k - w_{R_k}`, for the pre-glued maps `w_{R_k} = preglue x u v R_k`,
eventually lie in `Lᵖ(ℝ × [0, 1])` and their `Lᵖ` norms tend to zero. All bounds are only required
for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue {ι : Type*} {l : Filter ι}
    {x xm xp : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ ρ : ℝ}
    (p : ℝ≥0∞) (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hw : ∀ k, ContDiff ℝ 1 (w k))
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
        C * exp (-(κ * (R k - |s|))))
    (hwm : ∀ᶠ k in l, ∀ s ≤ -R k - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xm t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤ C * exp (κ * (s + R k)))
    (hwp : ∀ᶠ k in l, ∀ s, R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xp t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
        C * exp (-(κ * (s - R k)))) :
    (∀ᶠ k in l, MemLp (jet (w k - preglue x u v (R k))) p stripMeasure) ∧
      Tendsto (fun k ↦ eLpNorm (jet (w k - preglue x u v (R k))) p stripMeasure) l (𝓝 0) := by
  refine eventually_memLp_and_tendsto_eLpNorm_of_le (R := R) (half_pos hκ) p
    (fun k ↦ (continuous_jet ((hw k).sub (contDiff_preglue hx hu hv))).aestronglyMeasurable)
    fun δ hδ ↦ ?_
  obtain ⟨B, hB⟩ := exists_abs_deriv_pregluingCutoff_le
  -- The bounds with `C` hold with `C' = max C 0`, which is nonnegative.
  set C' := max C 0
  have hC (e : ℝ) : C * exp e ≤ C' * exp e :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hux
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 hum
  obtain ⟨s₃, hs₃⟩ := eventually_atBot.1 hvx
  obtain ⟨s₄, hs₄⟩ := eventually_atTop.1 hvp
  -- Choose the window size `T` so large that the exponential tails contribute at most `δ / 2`.
  have htail : Tendsto (fun T ↦ (2 + B) * C' * exp (-(κ / 2 * T))) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (half_pos hκ)))).const_mul ((2 + B) * C'))
  obtain ⟨T, hTδ, hT⟩ := ((htail.eventually (ge_mem_nhds (half_pos hδ))).and
    (eventually_ge_atTop (max (max ρ 1) (max (max s₁ s₄) (max (-s₂) (-s₃)))))).exists
  simp only [sup_le_iff] at hT
  -- Then choose `k` so large that on the windows `w_k` is `ε`-close to the levels.
  set ε := δ / 2 / exp (κ / 2 * T)
  have hε : 0 < ε := by positivity
  have hεT : ε * exp (κ / 2 * T) = δ / 2 := div_mul_cancel₀ _ (exp_pos _).ne'
  have hK := (isCompact_Icc (a := -T) (b := T)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  filter_upwards [eventually_forall_norm_sub_add_norm_sub_le hwu hdwu hK hε,
    eventually_forall_norm_sub_add_norm_sub_le hwv hdwv hK hε,
    hR.eventually (eventually_ge_atTop (T + 1)), hwx, hwm, hwp] with k hku hkv hRk hkx hkm hkp z hz
  refine (norm_jet_sub_preglue_le (C := C') (hx.differentiable one_ne_zero)
    (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero)
    ((hw k).differentiable one_ne_zero) hB hκ.le (le_max_right _ _) hε.le (by linarith) hRk
    (fun s hs t ht ↦ (hs₁ s (by linarith) t ht).trans (hC _))
    (fun s hs t ht ↦ (hs₂ s (by linarith) t ht).trans (hC _))
    (fun s hs t ht ↦ (hs₃ s (by linarith) t ht).trans (hC _))
    (fun s hs t ht ↦ (hs₄ s (by linarith) t ht).trans (hC _))
    (fun s hs t ht ↦ (hkx s (by linarith) t ht).trans (hC _))
    (fun s hs t ht ↦ (hkm s (by linarith) t ht).trans (hC _))
    (fun s hs t ht ↦ (hkp s (by linarith) t ht).trans (hC _)) hku hkv hz.2).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end TauCeti.Floer
