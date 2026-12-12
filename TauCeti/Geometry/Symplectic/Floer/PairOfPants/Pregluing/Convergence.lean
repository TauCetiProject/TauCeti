/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence
import TauCeti.Analysis.Sobolev.Strip.ExpWeight
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Near a broken pair of pants, the orthonormal jets of `w_k - w_{R_k}` tend to zero

Let `u` be a map on the pair of pants `S = ℂ ∖ {0, 1}` whose end `q`, read in its positive end
chart `φ'_q`, converges to a loop `x`, and let `v` be a map of the cylinder converging to `x` as
`s → -∞` and to a loop `x₊` as `s → ∞`, all exponentially in `C¹`. Their pre-glued pair of pants
with gluing parameter `R` is `w_R = TauCeti.Floer.preglueEnd q x u v R`: it is `u` away from the
end `q` and up to the height `R - 1` on it, and `v(s - 2R, t)` beyond the height `R + 1`, read in
`φ'_q`. The gluing theorem for pairs of pants describes the solutions of the Floer equation within
an `R`-independent distance of `w_R` in `W^{1,p}_0(S)`, the Sobolev space of the cylindrical metric
`ρ (ds² + dt²)` normed by the `Lᵖ(S, ρ ds dt)` norm of the orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)`, as glued solutions. To apply it to a sequence of pairs of pants
converging to the broken configuration, one needs an a priori estimate placing them within that
distance of `w_R` for suitable `R`. This file proves the analytic core of that estimate, the
counterpart for pairs of pants of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue` for Floer cylinders.

Let `w_k` be maps `C¹` on `S` and `R_k → ∞` gluing parameters such that `w_k → u` in `C¹` locally
uniformly on `S`, the translates `w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹` locally
uniformly, and, with constants independent of `k`, `w_k` is exponentially close to the stationary
cylinders over `x` on the neck, over `x₊` far out on the glued end, and over the end loops of `u`
on the other two ends. Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}` eventually lie
in `Lᵖ(S, ρ ds dt)`, and their `Lᵖ` norms tend to zero
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`).

The proof splits `S` into the compact truncation `S₁` and the parts of the three ends beyond the
height `1`.

* **The core.** On `S₁` the pre-glued pair of pants is `u` once `R_k > 2`, the convergence
  `w_k → u` is uniform in `C¹`, the weight `ρ` is bounded below and the area is finite, so the
  `Lᵖ` norms over `S₁` tend to zero.
* **The ends.** Beyond the height `1` of an end, the `Lᵖ(S)` norm of an orthonormal jet is bounded
  by the `Lᵖ` norm on the strip of the jet read in the end chart
  (`TauCeti.Floer.eLpNorm_indicator_orthonormalJet_le`). On the two ends other than `q` the
  pre-glued pair of pants is `u`, and both `w_k` and `u` are exponentially close to the end loop
  of `u`. On the glued end the pre-glued pair of pants read in `φ'_q` is the pre-glued cylinder
  `TauCeti.Floer.preglue x (u ∘ φ'_q) v R_k` translated by `R_k`, and the pointwise bounds of the
  cylinder case (`TauCeti.Floer.norm_jet_sub_preglue_le_of_neck` and its companions) bound the jet
  of the difference at `(s, t)` by `δ (e^{-κ |s| / 2} + e^{-κ |s - 2R_k| / 2})` for large `k`. The
  `Lᵖ` norm of these bumps on the strip does not depend on `R_k`
  (`TauCeti.StripSobolev.eventually_memLp_and_tendsto_eLpNorm_of_le`).

The exponential bounds are assumed here; for Floer solutions they are the decay estimates of
half-cylinders of small energy near a nondegenerate orbit. The target is a normed space `V`.

## Main results

* `TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`: the
  orthonormal jets of `w_k - w_{R_k}` eventually lie in `Lᵖ(S, ρ ds dt)`, and their norms tend to
  zero.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
-/
public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture TauCeti.StripSobolev
open TauCeti.ConformalSobolev (orthonormalJet orthonormalJet_apply areaMeasure)
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The jets on the strip -/

section Strip

/-- The jet of a map that is `C¹` on the half-plane `s > T₀` is, beyond the height `T₀`, almost
everywhere strongly measurable on the strip. -/
private theorem aestronglyMeasurable_indicator_jet {f : ℝ × ℝ → V} {T₀ : ℝ}
    (hf : ContDiffOn ℝ 1 f {ζ : ℝ × ℝ | T₀ < ζ.1}) :
    AEStronglyMeasurable ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator (jet f)) stripMeasure := by
  have ho : IsOpen {ζ : ℝ × ℝ | T₀ < ζ.1} := isOpen_lt continuous_const continuous_fst
  exact (aestronglyMeasurable_indicator_iff ho.measurableSet).2
    ((continuousOn_jet ho hf).aestronglyMeasurable ho.measurableSet)

/-- The bound of `norm_jet_sub_preglue_sub_le` on the windows: a jet within `ε` at a point
`(s, t)` with `|s| ≤ T` or `|s - 2R| ≤ T` satisfies it. -/
private theorem le_mul_add_of_le_of_abs_le {J ε C κ B R T s : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (h : J ≤ ε) (hs : |s| ≤ T ∨ |s - 2 * R| ≤ T) :
    J ≤ (ε * exp (κ / 2 * T) + (2 + B) * C * exp (-(κ / 2 * T))) *
      (exp (-(κ / 2 * |s|)) + exp (-(κ / 2 * |s - 2 * R|))) := by
  have hE₁ : 0 ≤ exp (-(κ / 2 * |s|)) := (exp_pos _).le
  have hE₂ : 0 ≤ exp (-(κ / 2 * |s - 2 * R|)) := (exp_pos _).le
  have hK₁ : 0 ≤ ε * exp (κ / 2 * T) := mul_nonneg hε (exp_pos _).le
  have hK₂ : 0 ≤ (2 + B) * C * exp (-(κ / 2 * T)) := by positivity
  rcases hs with hs | hs
  · have h1 := mul_le_mul_of_nonneg_left (one_le_exp_mul_exp_neg_of_le hκ hs) hε
    nlinarith [mul_nonneg hK₂ (add_nonneg hE₁ hE₂), mul_nonneg hK₁ hE₂]
  · have h1 := mul_le_mul_of_nonneg_left (one_le_exp_mul_exp_neg_of_le hκ hs) hε
    nlinarith [mul_nonneg hK₂ (add_nonneg hE₁ hE₂), mul_nonneg hK₁ hE₁]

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
`C e^{-κ (s - 2R)}` of `W` and of the translate of `v`. -/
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

/-- **The jet of `w - w_R` on the glued end, pointwise.** Read in the positive end chart of the
glued end, the pre-glued pair of pants is `ζ ↦ preglue x U v R (ζ - (R, 0))`, for the reading `U`
of the pair of pants: it is `U` up to the height `R - 1` and `v(s - 2R, t)` beyond `R + 1`. Let `W`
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
    exact le_mul_add_of_le_of_abs_le hκ hC hε hB0 (h.trans (hUW (s, t) ⟨⟨hζ.le, hsT.le⟩, ht⟩))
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
    exact le_mul_add_of_le_of_abs_le hκ hC hε hB0 (h.trans hε')
      (.inr (abs_le.2 ⟨by linarith, by linarith⟩))
  · -- Far out, both `W` and the translate of `v` are close to the orbit `x₊`.
    have h := norm_jet_sub_preglue_le_of_one_lt (x := x) (u := U) (z := z) (R := R)
      hv.differentiableAt hwd (by rw [hz1]; linarith) (xp t)
      ((snd ℝ ℝ ℝ).smulRight (deriv xp t))
    rw [hwz, hfw, hzR'] at h
    exact le_mul_add_of_far hκ hC hε hB0 hT hsv h (hWp s hsv t ht)
      (hvp (s - 2 * R) (by linarith) t ht)

/-- **On the glued end, the jets of `w_k - w_{R_k}` tend to zero in `Lᵖ` of the strip.** Read in
the positive end chart of the glued end, let `W_k` converge to the reading `U` of the pair of
pants in `C¹` on every window `[T₀, T]`, and its translates `W_k(s + 2R_k, t)` to `v` in `C¹`
locally uniformly, and let `W_k`, `U` and `v` obey the exponential bounds of
`norm_jet_sub_preglue_sub_le` along the neck and the ends, with constants independent of `k`.
Then beyond the height `T₀` the jets of `W_k` minus the pre-glued maps
`ζ ↦ preglue x U v R_k (ζ - (R_k, 0))` tend to zero in `Lᵖ` of the strip. -/
private theorem tendsto_eLpNorm_indicator_jet_sub_preglue {ι : Type*} {l : Filter ι}
    {x xp : ℝ → V} {U v : ℝ × ℝ → V} {W : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ ρ T₀ : ℝ}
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
    (hWx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖W k (s, t) - x t‖ +
      ‖fderiv ℝ (W k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * (R k - |s - R k|))))
    (hWp : ∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖W k (s, t) - xp t‖ +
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
  -- Choose the window size `T` so large that the exponential tails contribute at most `δ / 2`.
  have htail : Tendsto (fun T ↦ (2 + B) * C' * exp (-(κ / 2 * T))) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (half_pos hκ)))).const_mul ((2 + B) * C'))
  obtain ⟨T, hTδ, hT⟩ := ((htail.eventually (ge_mem_nhds (half_pos hδ))).and
    (eventually_ge_atTop (max (max ρ 0) (max (max s₁ s₃) (-s₂))))).exists
  simp only [sup_le_iff] at hT
  -- Then choose `k` so large that on the windows `W_k` is `ε`-close to the levels.
  set ε := δ / 2 / exp (κ / 2 * T)
  have hε : 0 < ε := by positivity
  have hεT : ε * exp (κ / 2 * T) = δ / 2 := div_mul_cancel₀ _ (exp_pos _).ne'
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
Read in the positive end chart of an end, let `W_k` converge to `U` in `C¹` on every window
`[T₀, T]`, and let `W_k` and `U` be within `C e^{-κ s}` of the orbit `y` beyond a height `ρ`, with
constants independent of `k`. Then beyond the height `T₀` the jets of `W_k - U` tend to zero in
`Lᵖ` of the strip. -/
private theorem tendsto_eLpNorm_indicator_jet_sub {ι : Type*} {l : Filter ι} {y : ℝ → V}
    {U : ℝ × ℝ → V} {W : ι → ℝ × ℝ → V} {C κ ρ T₀ : ℝ} (p : ℝ≥0∞) (hp : p ≠ 0) (hκ : 0 < κ)
    (hT₀ : 0 ≤ T₀) (hU : ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → DifferentiableAt ℝ U ζ)
    (hW : ∀ k, ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → DifferentiableAt ℝ (W k) ζ)
    (hm : ∀ᶠ k in l, AEStronglyMeasurable
      ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator (jet (W k - U))) stripMeasure)
    (hWU : ∀ T, ∀ ε > 0, ∀ᶠ k in l, ∀ ζ ∈ Icc T₀ T ×ˢ Icc (0 : ℝ) 1,
      ‖W k ζ - U ζ‖ + ‖fderiv ℝ (W k) ζ - fderiv ℝ U ζ‖ ≤ ε)
    (hUy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖U (s, t) - y t‖ +
      ‖fderiv ℝ U (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤ C * exp (-(κ * s)))
    (hWy : ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖W k (s, t) - y t‖ +
      ‖fderiv ℝ (W k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤ C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator (jet (W k - U))) p stripMeasure)
      l (𝓝 0) := by
  refine (eventually_memLp_and_tendsto_eLpNorm_of_le (R := fun _ ↦ 0) (half_pos hκ) p hp hm
    fun δ hδ ↦ ?_).2
  set C' := max C 0
  have hC (e : ℝ) : C * exp e ≤ C' * exp e :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hUy
  have htail : Tendsto (fun T ↦ 2 * C' * exp (-(κ / 2 * T))) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (half_pos hκ)))).const_mul (2 * C'))
  obtain ⟨T, hTδ, hT⟩ := ((htail.eventually (ge_mem_nhds (half_pos hδ))).and
    (eventually_ge_atTop (max (max ρ s₁) T₀))).exists
  simp only [sup_le_iff] at hT
  set ε := δ / 2 / exp (κ / 2 * T)
  have hε : 0 < ε := by positivity
  have hεT : ε * exp (κ / 2 * T) = δ / 2 := div_mul_cancel₀ _ (exp_pos _).ne'
  filter_upwards [hWU T ε hε, hWy] with k hkU hky z hz
  simp only [add_zero, sub_zero]
  have hw0 : 0 ≤ exp (-(κ / 2 * |z.1|)) := (exp_pos _).le
  by_cases hzT : T₀ < z.1
  · rw [indicator_of_mem (show z ∈ {ζ : ℝ × ℝ | T₀ < ζ.1} from hzT)]
    have habs : |z.1| = z.1 := abs_of_nonneg (hT₀.trans hzT.le)
    suffices ‖jet (W k - U) z‖ ≤ δ / 2 * exp (-(κ / 2 * |z.1|)) by nlinarith
    rcases lt_or_ge z.1 T with hz₁ | hz₁
    · -- On the window, `W_k` is `ε`-close to `U`.
      have h := norm_jet_sub_le (hW k z hzT) (hU z hzT)
      have hε' := hkU z ⟨⟨hzT.le, hz₁.le⟩, hz.2⟩
      have h1 := mul_le_mul_of_nonneg_left (one_le_exp_mul_exp_neg_of_le hκ.le (T := T) (a := |z.1|)
        (habs.trans_le hz₁.le)) hε.le
      nlinarith
    · -- Beyond the window, `W_k` and `U` are both close to the orbit `y`.
      obtain ⟨s, t⟩ := z
      simp only at hz₁ habs hzT ⊢
      have h := norm_jet_sub_le_add (hW k (s, t) hzT) (hU (s, t) hzT) (y t)
        ((snd ℝ ℝ ℝ).smulRight (deriv y t))
      have h₁ := (hky s (by linarith) t hz.2).trans (hC _)
      have h₂ := (hs₁ s (by linarith) t hz.2).trans (hC _)
      have hd := mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le hκ.le (T := T) (a := |s|)
        (habs.symm ▸ hz₁)) (le_max_right C 0)
      rw [habs] at hd ⊢
      have hδ' := mul_le_mul_of_nonneg_right hTδ (exp_pos (-(κ / 2 * s))).le
      nlinarith
  · rw [indicator_of_notMem (show z ∉ {ζ : ℝ × ℝ | T₀ < ζ.1} from hzT), norm_zero]
    positivity

end Strip

/-! ### Convergence in the charts and on the core -/

section Core

/-- If `w_k → u` in `C¹` locally uniformly on `S`, then read in the positive end chart of an end,
`w_k ∘ φ'_r → u ∘ φ'_r` in `C¹` uniformly on every window `[T₀, T] × [0, 1]`, `T₀ > 0`. -/
private theorem eventually_forall_norm_comp_positiveEndChart_sub_le (r : Puncture) {ι : Type*}
    {l : Filter ι} {w : ι → ℝ × ℝ → V} {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ ζ ∈ Icc T₀ T ×ˢ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) ζ - (u ∘ positiveEndChart r) ζ‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) ζ - fderiv ℝ (u ∘ positiveEndChart r) ζ‖ ≤ ε := by
  set K := Icc T₀ T ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hφK : IsCompact (positiveEndChart r '' K) :=
    hK.image (contDiff_positiveEndChart r 0).continuous
  have hφS : positiveEndChart r '' K ⊆ thricePuncturedSphereReal := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact positiveEndChart_mem_thricePuncturedSphereReal (hT₀.trans_le hζ.1.1)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((contDiff_positiveEndChart r 1).continuous_fderiv one_ne_zero).continuousOn
  set M' := max M 0
  have hη : 0 < ε / 2 / (M' + 1) := by positivity
  filter_upwards [hwu.eventually_forall_dist_lt hφK hφS (half_pos hε),
    hdwu.eventually_forall_dist_lt hφK hφS hη] with k h₁ h₂ ζ hζ
  have hφζ := hφS (mem_image_of_mem _ hζ)
  have hdφ : DifferentiableAt ℝ (positiveEndChart r) ζ :=
    (contDiff_positiveEndChart r 1).differentiable one_ne_zero ζ
  have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) :
      DifferentiableAt ℝ f (positiveEndChart r ζ) :=
    (hf.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hφζ)).differentiableAt one_ne_zero
  have hA := h₁ _ (mem_image_of_mem _ hζ)
  have hB := h₂ _ (mem_image_of_mem _ hζ)
  rw [dist_eq_norm] at hA hB
  have hMζ : ‖fderiv ℝ (positiveEndChart r) ζ‖ ≤ M' := (hM ζ hζ).trans (le_max_left _ _)
  rw [Function.comp_apply, Function.comp_apply, fderiv_comp ζ (hd (hw k)) hdφ,
    fderiv_comp ζ (hd hu) hdφ, ← ContinuousLinearMap.sub_comp]
  have hc := (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hMζ (norm_nonneg
    (fderiv ℝ (w k) (positiveEndChart r ζ) - fderiv ℝ u (positiveEndChart r ζ))))
  have hM0 : 0 ≤ M' := le_max_right _ _
  have h3 : ε / 2 / (M' + 1) * M' ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hB.le hM0]

/-- **On the compact core, the orthonormal jets of `w_k - w_{R_k}` tend to zero.** If `w_k → u`
in `C¹` locally uniformly on `S` and `R_k → ∞`, then on the truncation `S_{T₀}` the pre-glued
pair of pants is eventually `u`, and the `Lᵖ(S, ρ ds dt)` norms of the orthonormal jets of
`w_k - w_{R_k}` over `S_{T₀}` tend to zero. -/
private theorem tendsto_eLpNorm_indicator_truncation_orthonormalJet {ι : Type*} {l : Filter ι}
    {q : Puncture} {x : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (T₀ : ℝ)
    (p : ℝ≥0∞) (hR : Tendsto R l atTop) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hm : ∀ᶠ k in l, AEStronglyMeasurable
      (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k)))
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal) :
    Tendsto (fun k ↦ eLpNorm ((Complex.equivRealProdCLM.symm ⁻¹' truncation T₀).indicator
      (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k)))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  set K := Complex.equivRealProdCLM.symm ⁻¹' truncation T₀
  set μ := areaMeasure thricePuncturedSphereReal cylindricalWeight
  have hK : IsCompact K := isCompact_preimage_truncation T₀
  have hKS : K ⊆ thricePuncturedSphereReal :=
    preimage_truncation_subset_thricePuncturedSphereReal T₀
  obtain ⟨a, b, ha, hab⟩ := isWeight_cylindricalWeight.exists_pos_forall_le_and_le hK hKS
  have hμK : μ K ≠ ∞ := (isWeight_cylindricalWeight.areaMeasure_lt_top hK hKS).ne
  have hA : μ K ^ (1 / p.toReal) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hμK
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨c, hc, hcε⟩ := ENNReal.exists_pos_mul_lt hA hε.ne'
  have hc1 : min c 1 ≠ ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  set δ := (min c 1).toReal
  have hδ : 0 < δ := ENNReal.toReal_pos (lt_min hc one_pos).ne' hc1
  set η := δ / (1 + (√a)⁻¹)
  have hη : 0 < η := by positivity
  have hηδ : η * (1 + (√a)⁻¹) = δ := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hwu.eventually_forall_dist_lt hK hKS hη,
    hdwu.eventually_forall_dist_lt hK hKS hη,
    hR.eventually (eventually_gt_atTop (T₀ + 1)), hm] with k h₁ h₂ hRk hmk
  refine (eLpNorm_mono_ae (hmk.indicator hK.isClosed.measurableSet) (.of_forall fun z ↦ ?_)).trans
    ((eLpNorm_indicator_const_le δ p hK.isClosed.measurableSet.nullMeasurableSet).trans ?_)
  · by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, indicator_of_mem hz, Real.norm_of_nonneg hδ.le]
      have hzS := hKS hz
      -- Near `z` the pre-glued pair of pants is `u`, so the jet is that of `w_k - u`.
      have hzq : (positiveEndCoord q z).1 < R k - 1 := by
        have := (mem_truncation.1 hz).2.2 q
        rw [fst_positiveEndCoord]
        linarith
      have he : w k - preglueEnd q x u v (R k) =ᶠ[𝓝 z] w k - u :=
        (preglueEnd_eventuallyEq_of_lt (x := x) (u := u) (v := v) (ne_endCenter hzS q)
          hzq).mono fun y hy ↦ by simp only [Pi.sub_apply, hy]
      have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) :
          DifferentiableAt ℝ f z :=
        (hf.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hzS)).differentiableAt
          one_ne_zero
      have hj : orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k)) z =
          orthonormalJet cylindricalWeight (w k - u) z := by
        rw [orthonormalJet_apply, orthonormalJet_apply, he.eq_of_nhds, he.fderiv_eq]
      have hv₁ := dist_eq_norm (w k z) (u z) ▸ h₁ z hz
      have hv₂ := dist_eq_norm (fderiv ℝ (w k) z) (fderiv ℝ u z) ▸ h₂ z hz
      have hρ : (√(cylindricalWeight z))⁻¹ ≤ (√a)⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt (hab z hz).1)
      rw [hj]
      refine (ConformalSobolev.norm_orthonormalJet_le _ _ z).trans ?_
      rw [Pi.sub_apply, fderiv_sub (hd (hw k)) (hd hu)]
      nlinarith [mul_le_mul hρ hv₂.le (norm_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg a))]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, norm_zero, norm_zero]
  · rw [Real.eNorm_of_nonneg hδ.le, ENNReal.ofReal_toReal hc1]
    exact (mul_le_mul_left (min_le_left _ _) _).trans hcε.le

end Core

/-! ### The orthonormal jets near a broken pair of pants -/

/-- **On every end, the jets of `w_k - w_{R_k}` beyond the height `1` tend to zero in `Lᵖ` of
the strip**, under the hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`: on the glued
end by `tendsto_eLpNorm_indicator_jet_sub_preglue`, and on the other ends, where the pre-glued pair
of pants is `u`, by `tendsto_eLpNorm_indicator_jet_sub`. -/
private theorem tendsto_eLpNorm_indicator_jet_comp_positiveEndChart (r : Puncture) {ι : Type*}
    {l : Filter ι} {q : Puncture} {x xp : ℝ → V} {y : Puncture → ℝ → V} {u v : ℝ × ℝ → V}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ ρ : ℝ} (p : ℝ≥0∞) (hp : p ≠ 0)
    (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
          C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ r ≠ q, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | 1 < ζ.1}.indicator
      (jet ((w k - preglueEnd q x u v (R k)) ∘ positiveEndChart r))) p stripMeasure) l (𝓝 0) := by
  have hR1 : ∀ᶠ k in l, 1 ≤ R k := hR.eventually (eventually_ge_atTop 1)
  have hdφ {g : ℝ × ℝ → V} (hg : ContDiffOn ℝ 1 g thricePuncturedSphereReal) (ζ : ℝ × ℝ)
      (hζ : 1 < ζ.1) : DifferentiableAt ℝ (g ∘ positiveEndChart r) ζ :=
    ((contDiffAt_positiveEndChart_of_contDiffOn hg (one_pos.trans hζ)).differentiableAt
      one_ne_zero).comp ζ ((contDiff_positiveEndChart r 1).differentiable one_ne_zero ζ)
  -- Read in the end chart, the differences are `C¹` beyond the height `1`.
  have hfφ : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | 1 < ζ.1}.indicator
      (jet ((w k - preglueEnd q x u v (R k)) ∘ positiveEndChart r))) stripMeasure :=
    hR1.mono fun k hk ↦ aestronglyMeasurable_indicator_jet
      (((hw k).sub (contDiffOn_preglueEnd hx hxp hu hv hvp hk)).comp
        (contDiff_positiveEndChart r 1).contDiffOn
        fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal (one_pos.trans hζ))
  have hWU (T : ℝ) (ε : ℝ) (hε : 0 < ε) :=
    eventually_forall_norm_comp_positiveEndChart_sub_le r hu hw hwu hdwu one_pos T hε
  by_cases hrq : r = q
  · subst hrq
    -- On the glued end the differences are `w_k` minus the translated pre-glued cylinders.
    have he : ∀ᶠ k in l, (w k - preglueEnd r x u v (R k)) ∘ positiveEndChart r =
        (w k ∘ positiveEndChart r) -
          fun z ↦ preglue x (u ∘ positiveEndChart r) v (R k) (z - (R k, 0)) :=
      hR1.mono fun k hk ↦ by rw [← preglueEnd_comp_positiveEndChart hxp hvp hk]; rfl
    refine (tendsto_eLpNorm_indicator_jet_sub_preglue p hp hκ zero_le_one hR
      (hx.differentiable one_ne_zero) (fun ζ hζ ↦ hdφ hu ζ hζ)
      (hv.differentiable one_ne_zero) (fun k ζ hζ ↦ hdφ (hw k) ζ hζ)
      (hfφ.congr (he.mono fun k hk ↦ by rw [hk])) hWU hwv hdwv hux hvx hvxp hwx
      hwxp).congr' (he.mono fun k hk ↦ by simp only [hk])
  · -- On the other ends the pre-glued pair of pants is `u`.
    have he : ∀ᶠ k in l, {ζ : ℝ × ℝ | 1 < ζ.1}.indicator
          (jet ((w k - preglueEnd q x u v (R k)) ∘ positiveEndChart r)) =
        {ζ : ℝ × ℝ | 1 < ζ.1}.indicator
          (jet ((w k ∘ positiveEndChart r) - u ∘ positiveEndChart r)) := by
      filter_upwards [hR.eventually (eventually_gt_atTop 1)] with k hk
      refine indicator_congr fun ζ hζ ↦ ?_
      have h : (w k - preglueEnd q x u v (R k)) ∘ positiveEndChart r =ᶠ[𝓝 ζ]
          (w k ∘ positiveEndChart r) - u ∘ positiveEndChart r :=
        (EventuallyEq.refl (𝓝 ζ) (w k ∘ positiveEndChart r)).sub
          (preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne (x := x) (u := u) (v := v) hrq
            (one_pos.trans hζ) hk)
      rw [jet_apply, jet_apply, h.eq_of_nhds, h.fderiv_eq]
    refine (tendsto_eLpNorm_indicator_jet_sub p hp hκ zero_le_one
      (fun ζ hζ ↦ hdφ hu ζ hζ) (fun k ζ hζ ↦ hdφ (hw k) ζ hζ)
      (hfφ.congr (he.mono fun k hk ↦ by rw [hk])) hWU (huy r hrq)
      (hwy r hrq)).congr' (he.mono fun k hk ↦ by simp only [hk])

/-- **The core and the ends cover the pair of pants**: for a function `F` on `S`, the `Lᵖ(S)` norm
of `F` is at most the sum of its `Lᵖ(S)` norms on the truncation `S_T` and beyond the height `T`
on each of the three ends, for `1 ≤ p`. -/
private theorem eLpNorm_le_indicator_truncation_add_sum {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × ℝ → E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : ℝ)
    (hF : AEStronglyMeasurable F (areaMeasure thricePuncturedSphereReal cylindricalWeight)) :
    eLpNorm F p (areaMeasure thricePuncturedSphereReal cylindricalWeight) ≤
      eLpNorm ((Complex.equivRealProdCLM.symm ⁻¹' truncation T).indicator F) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) +
        ∑ r, eLpNorm ({z | T < (positiveEndCoord r z).1}.indicator F) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) := by
  set K := Complex.equivRealProdCLM.symm ⁻¹' truncation T
  set D : Puncture → Set (ℝ × ℝ) := fun r ↦ {z | T < (positiveEndCoord r z).1}
  have hKm : MeasurableSet K := (isCompact_preimage_truncation T).isClosed.measurableSet
  have hDm (r : Puncture) : MeasurableSet (D r) :=
    measurableSet_lt measurable_const (measurable_positiveEndCoord r).fst
  -- Every point of `S` lies in `S_T` or beyond the height `T` on some end.
  have hcover : ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
      ‖F z‖ ≤ ‖K.indicator F z‖ + ∑ r, ‖(D r).indicator F z‖ := by
    filter_upwards [ConformalSobolev.ae_areaMeasure_mem
      isOpen_thricePuncturedSphereReal.measurableSet] with z hz
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ norm_nonneg _)
    · obtain ⟨r, hr⟩ : ∃ r, T < (positiveEndCoord r z).1 := by
        by_contra! h
        exact hzK (mem_truncation.2 ⟨(mem_thricePuncturedSphereReal_iff.1 hz).1,
          (mem_thricePuncturedSphereReal_iff.1 hz).2, fun r ↦ by
            rw [← fst_positiveEndCoord]; exact h r⟩)
      have hle := Finset.single_le_sum (f := fun r ↦ ‖(D r).indicator F z‖)
        (fun r _ ↦ norm_nonneg _) (Finset.mem_univ r)
      rw [indicator_of_mem (show z ∈ D r from hr)] at hle
      exact hle.trans (le_add_of_nonneg_left (norm_nonneg _))
  refine (eLpNorm_mono_ae_real hF hcover).trans ?_
  have hsplit : (fun z ↦ ‖K.indicator F z‖ + ∑ r, ‖(D r).indicator F z‖) =
      (fun z ↦ ‖K.indicator F z‖) + ∑ r, fun z ↦ ‖(D r).indicator F z‖ := by
    funext z
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [hsplit]
  exact (eLpNorm_add_le Fact.out).trans (add_le_add (eLpNorm_norm _ (hF.indicator hKm)).le
    ((eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun r _ ↦
      (eLpNorm_norm _ (hF.indicator (hDm r))).le)))

/-- **Near a broken pair of pants, the orthonormal jets of `w_k - w_{R_k}` tend to zero in
`Lᵖ(S, ρ ds dt)`.** Let `u` be a map `C¹` on the pair of pants `S = ℂ ∖ {0, 1}`, converging
exponentially in `C¹` along the end `q`, read in its positive end chart `φ'_q`, to the loop `x`,
and along every other end `r` to a loop `y r`. Let `v` be a `C¹` cylinder of period one in `t`,
converging exponentially to `x` as `s → -∞` and to a loop `x₊` as `s → ∞`. Let `w_k` be maps
`C¹` on `S` and `R_k → ∞` gluing parameters such that

* **the levels converge**: `w_k → u` in `C¹` locally uniformly on `S`, and read in `φ'_q`, the
  translates `w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* **the neck is exponentially thin**: read in `φ'_q`, `w_k` is within
  `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` for `|s - R_k| ≤ R_k - ρ`;
* **the ends are exponentially thin**: read in `φ'_q`, `w_k` is within `C e^{-κ (s - 2R_k)}` of
  the stationary cylinder over `x₊` for `s ≥ 2R_k + ρ`, and read in `φ'_r` for every other end
  `r`, within `C e^{-κ s}` of that over `y r` for `s ≥ ρ`,

all in `C¹` and with constants independent of `k`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}`, for the pre-glued pairs of pants `w_{R_k} = preglueEnd q x u v R_k`, eventually
lie in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, and their `Lᵖ` norms tend to zero. All
bounds are only required for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd {ι : Type*}
    {l : Filter ι} {q : Puncture} {x xp : ℝ → V} {y : Puncture → ℝ → V} {u v : ℝ × ℝ → V}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ ρ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
          C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ r ≠ q, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  set μ := areaMeasure thricePuncturedSphereReal cylindricalWeight
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set F : ι → ℝ × ℝ → V × V × V :=
    fun k ↦ orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))
  -- Once `R_k ≥ 1`, the differences are `C¹` on `S`, so their orthonormal jets are measurable.
  have hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueEnd q x u v (R k))
      thricePuncturedSphereReal := (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦
    (hw k).sub (contDiffOn_preglueEnd hx hxp hu hv hvp hk)
  have hFm : ∀ᶠ k in l, AEStronglyMeasurable (F k) μ := hfc.mono fun k hk ↦
    ((ConformalSobolev.continuousOn_orthonormalJet isWeight_cylindricalWeight
      hk).aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
      ConformalSobolev.areaMeasure_absolutelyContinuous
  -- On each end the `Lᵖ(S)` norms tend to zero, by the transfer along the end chart.
  have hend (r : Puncture) : Tendsto (fun k ↦
      eLpNorm ({z | 1 < (positiveEndCoord r z).1}.indicator (F k)) p μ) l (𝓝 0) := by
    have hc := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_indicator_jet_comp_positiveEndChart r
      p hp₀ hκ hR hx hxp hu hv hvp hw hwu hdwu hwv hdwv hux huy hvx hvxp hwx hwxp hwy)
      (Or.inr (ENNReal.ofReal_ne_top (r := 5 * π * (5 * π + 2))))
    rw [mul_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hfc, hFm] with k hk hkm
    exact eLpNorm_indicator_orthonormalJet_le r hp zero_le_one hkm fun ζ hζ ↦
      (contDiffAt_positiveEndChart_of_contDiffOn hk (one_pos.trans hζ)).differentiableAt
        one_ne_zero
  -- On the core they tend to zero by uniform convergence; the core and the ends cover `S`.
  have hsum : Tendsto (fun k ↦ eLpNorm
      ((Complex.equivRealProdCLM.symm ⁻¹' truncation 1).indicator (F k)) p μ +
        ∑ r, eLpNorm ({z | 1 < (positiveEndCoord r z).1}.indicator (F k)) p μ) l (𝓝 0) := by
    simpa using (tendsto_eLpNorm_indicator_truncation_orthonormalJet 1 p hR hu hw hFm hwu
      hdwu).add (tendsto_finsetSum Finset.univ fun r _ ↦ hend r)
  have htend : Tendsto (fun k ↦ eLpNorm (F k) p μ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ bot_le)
      (hFm.mono fun k hkm ↦ eLpNorm_le_indicator_truncation_add_sum 1 hkm)
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hk.trans ENNReal.one_lt_top)

end TauCeti.Floer
