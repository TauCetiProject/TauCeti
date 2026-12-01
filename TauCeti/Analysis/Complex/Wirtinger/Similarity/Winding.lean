/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Analysis.Analytic.ZeroCount
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Complex.Pompeiu.Holder.Basic
import TauCeti.Analysis.Contour.Argument.PowerSum
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Contour.Winding.Number.Periodic

/-!
# Winding numbers of nearly holomorphic sections around their zeros

Let `f` be a `C¹` function on a disc `|z - c| < R` which nearly solves a scalar Cauchy–Riemann
equation `bar∂f = a f`:

`‖bar∂f - a f‖ ≤ ε`,  `‖a‖ ≤ B`,

and which is bounded below by `m > 0` on a circle `|z - c| = ρ`, `ρ < R`. Such an `f` need not be
holomorphic, and a general `C¹` function can wind negatively around a zero (`z ↦ conj z`). For the
exact equation `bar∂f = a f` every zero of `f` has positive local index, by the similarity
principle (`ContinuousMap.zeroCharge_pos_of_norm_le`); with a defect `ε > 0` this fails, since
`f` may have small spurious zeros of negative index. This file shows that the total winding along
the circle still cannot be negative once the defect is small compared with `m`:

* if `4 R exp (8 R B) ε < m`, the winding number of `f` along the circle is a natural number
  (`TauCeti.exists_nat_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le`);
* if `8 R exp (8 R B) ε < m` and `f` vanishes somewhere inside the circle, it is a positive
  natural number
  (`TauCeti.exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le`).

The motivating case is a section `α` of a Hermitian line with a unitary connection `d + A` on a
disc: `bar∂_A α = bar∂α + A^{0,1} α`, so a bound `‖bar∂_A α‖ ≤ ε` is the hypothesis above with
`a = -A^{0,1}`. The connection enters only through `B`, so the statement applies at a scale where
the connection is of size one, while the defect `ε` times the radius is small. In Taubes's analysis
of the large-parameter Seiberg–Witten equations near a pseudoholomorphic curve, where `bar∂_A α` is
bounded at the scale of the zeros of `α`, this is the positivity of the winding number of `α` along
a normal disc around circles enclosing its zeros, which makes the charge of such a circle
positive.

The proof has three steps, each a statement of its own.

* **A bounded integrating factor.** The Cauchy transform `g = T(ψ a)` of `a` cut off to the disc
  solves `bar∂g = a` on a smaller disc and is bounded by `4 R B`
  (`TauCeti.exists_contDiff_conjWirtingerDeriv_apply_one_eq_and_norm_le`). Then `F = exp (-g) f`
  has `‖bar∂F‖ ≤ exp (4 R B) ε`, and along the circle `F` and `f` wind equally often
  (`TauCeti.Contour.windingNumber_exp_mul`).
* **Holomorphic approximation.** A function with `‖bar∂F‖ ≤ ε` on a disc of radius `R` is within
  `4 R ε` of a holomorphic function `k` on every smaller closed disc
  (`TauCeti.exists_analyticOnNhd_norm_sub_le_of_norm_conjWirtingerDeriv_apply_one_le`). With a
  cutoff `ψ`, `ψ F` is the Cauchy transform of `bar∂(ψ F) = ψ bar∂F + (bar∂ψ) F`; the transform
  of the first term is small, and that of the second is holomorphic where `ψ = 1`.
* **Counting.** On the circle `‖F - k‖ < ‖F‖`, so `F` and `k` wind equally often
  (`AbsolutelyContinuousOnInterval.windingNumber_eq_of_dist_lt_dist`), and the winding number of
  the holomorphic `k` is its number of zeros in the disc
  (`TauCeti.windingNumber_comp_circleMap_eq_card_zeroMultiset`). For the positive count `k` is
  replaced by `k - k(z₀)`, which vanishes at the zero `z₀` of `f`.

## References

* I. N. Vekua, *Generalized Analytic Functions*, Pergamon, 1962, Chapter III (the similarity
  principle and the Cauchy transform as a right inverse of `bar∂`).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Complex Metric Set Function Filter Topology MeasureTheory
open scoped Real ContDiff

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-! ### The winding number of a holomorphic function along a circle -/

/-- A function analytic on a closed disc is `C¹` along its boundary circle. -/
private lemma contDiff_comp_circleMap {k : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hk : AnalyticOnNhd ℂ k (closedBall c ρ)) : ContDiff ℝ 1 (k ∘ circleMap c ρ) :=
  contDiff_iff_contDiffAt.2 fun θ ↦
    ((hk _ (circleMap_mem_closedBall c hρ θ)).contDiffAt.restrict_scalars ℝ).comp θ
      (contDiff_circleMap c ρ).contDiffAt

/-- A curve along a circle closes up over `[-π, π]`. -/
private lemma comp_circleMap_neg_pi {X : Type*} (f : ℂ → X) (c : ℂ) (ρ : ℝ) :
    (f ∘ circleMap c ρ) (-π) = (f ∘ circleMap c ρ) π := by
  have h := periodic_circleMap c ρ (-π)
  rw [show -π + 2 * π = π by ring] at h
  rw [comp_apply, comp_apply, h]

/-- **The winding number of a holomorphic function along a circle counts its zeros.** If `k` is
analytic on the closed disc `|z - c| ≤ ρ` and does not vanish on its boundary circle, then the
image of the circle, traversed once from the angle `-π`, winds around the origin as often as `k`
has zeros in the open disc, counted with multiplicity. -/
theorem windingNumber_comp_circleMap_eq_card_zeroMultiset {k : ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hk : AnalyticOnNhd ℂ k (closedBall c ρ))
    (hsphere : ∀ z ∈ sphere c ρ, k z ≠ 0) :
    Contour.windingNumber (k ∘ circleMap c ρ) (-π) π 0 =
      Multiset.card (AnalyticOnNhd.zeroMultiset k (ball c ρ)) := by
  have hmem (θ : ℝ) : circleMap c ρ θ ∈ closedBall c ρ := circleMap_mem_closedBall c hρ θ
  have hne (θ : ℝ) : (k ∘ circleMap c ρ) θ ≠ 0 := hsphere _ (circleMap_mem_sphere c hρ θ)
  have hγ : ContDiff ℝ 1 (k ∘ circleMap c ρ) := contDiff_comp_circleMap hρ hk
  have hper : Periodic (k ∘ circleMap c ρ) (2 * π) := fun θ ↦ by
    simp only [comp_apply, periodic_circleMap c ρ θ]
  -- Shift the parameter interval to `[0, 2π]`, where the integral is a circle integral.
  have hshift := Contour.windingNumber_add_mul_eq_of_periodic hγ hper hne 1 (-π) 0
  simp only [Int.cast_one, one_mul, zero_add] at hshift
  rw [show -π + 2 * π = π by ring] at hshift
  have hcirc : AbsolutelyContinuousOnInterval (circleMap c ρ) 0 (2 * π) :=
    (IsPiecewiseC1On.of_contDiffOn
      (contDiff_circleMap c ρ).contDiffOn).absolutelyContinuousOnInterval
  rw [hshift, hcirc.windingNumber_comp_eq_integral_logDeriv (fun t _ ↦ hk _ (hmem t))
    (fun t _ ↦ hne t)]
  have h := Contour.sum_map_zeroMultiset_eq_circleIntegral hρ hk hsphere
    (φ := fun _ ↦ (1 : ℂ)) analyticOnNhd_const
  simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, one_mul] at h
  rw [h, circleIntegral]

/-! ### A bounded integrating factor -/

/-- A cutoff `0 ≤ ψ ≤ 1` supported in `ball c R` times a function bounded by `M ≥ 0` on
`ball c R` is bounded by `M` everywhere. -/
private lemma norm_smul_le_of_mem_ball {ψ : ℂ → ℝ} {D : ℂ → W} {c : ℂ} {R M : ℝ} (hM : 0 ≤ M)
    (hψ₀ : ∀ z, 0 ≤ ψ z) (hψ₁ : ∀ z, ψ z ≤ 1) (hψR : tsupport ψ ⊆ ball c R)
    (hD : ∀ z ∈ ball c R, ‖D z‖ ≤ M) (z : ℂ) : ‖ψ z • D z‖ ≤ M := by
  by_cases hz : z ∈ ball c R
  · rw [norm_smul, Real.norm_of_nonneg (hψ₀ z)]
    simpa using mul_le_mul (hψ₁ z) (hD z hz) (norm_nonneg _) zero_le_one
  · simpa [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hψR h)] using hM

/-- **A bounded solution of `bar∂g = a`.** If `a` is `C¹` on the disc `|z - c| < R` and bounded
there by `B`, then on every smaller closed disc `|z - c| ≤ r` the equation `bar∂g = a` has a
solution `g`, `C¹` on the whole plane, with `‖g‖ ≤ 4 R B` there. It is the Cauchy transform of `a`
cut off to the disc. -/
theorem exists_contDiff_conjWirtingerDeriv_apply_one_eq_and_norm_le [CompleteSpace W]
    {a : ℂ → W} {c : ℂ} {r R B : ℝ} (hrR : r < R) (ha : ContDiffOn ℝ 1 a (ball c R))
    (hB : ∀ z ∈ ball c R, ‖a z‖ ≤ B) :
    ∃ g : ℂ → W, ContDiff ℝ 1 g ∧
      ∀ z ∈ closedBall c r, conjWirtingerDeriv g z 1 = a z ∧ ‖g z‖ ≤ 4 * R * B := by
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨0, contDiff_const, fun z hz ↦ absurd hz (by simp [closedBall_eq_empty.2 hr])⟩
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB c (mem_ball_self (hr.trans_lt hrR)))
  -- A cutoff equal to one beyond `r` and supported inside `ball c R`.
  let ψ : ContDiffBump c := ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith, by linarith⟩
  have hψR : tsupport ψ ⊆ ball c R := by
    rw [ψ.tsupport_eq]
    exact closedBall_subset_ball (by simp only [ψ]; linarith)
  set u : ℂ → W := fun z ↦ ψ z • a z with hu_def
  have hu : ContDiff ℝ 1 u :=
    ha.contDiff_smul_of_tsupport_subset isOpen_ball ψ.contDiff.contDiffOn hψR
  have hus : support u ⊆ closedBall c ψ.rOut := fun z hz ↦
    ball_subset_closedBall (ψ.support_eq ▸ support_smul_subset_left _ _ hz)
  have huc : HasCompactSupport u :=
    HasCompactSupport.intro (isCompact_closedBall c ψ.rOut) fun z hz ↦
      notMem_support.1 fun h ↦ hz (hus h)
  have huB (z : ℂ) : ‖u z‖ ≤ B := norm_smul_le_of_mem_ball hB₀ ψ.nonneg' (fun _ ↦ ψ.le_one) hψR hB z
  refine ⟨cauchyTransform u, huc.contDiff_cauchyTransform hu, fun z hz ↦ ⟨?_, ?_⟩⟩
  · rw [huc.conjWirtingerDeriv_cauchyTransform hu]
    simp only [hu_def]
    rw [ψ.one_of_mem_closedBall (closedBall_subset_closedBall (by simp only [ψ]; linarith) hz),
      one_smul]
  · rw [cauchyTransform_apply]
    calc _ ≤ 2 * (ψ.rOut + r) * B :=
          norm_pi_inv_smul_integral_sub_inv_smul_le ψ.rOut_pos.le hr hus huB hz
      _ ≤ 4 * R * B := by
          have : ψ.rOut + r ≤ 2 * R := by simp only [ψ]; linarith
          nlinarith

/-! ### Holomorphic approximation of nearly holomorphic functions -/

/-- Off the support of a real cutoff `ψ`, the conjugate Wirtinger derivative of `ψ` vanishes. -/
private lemma conjWirtingerDeriv_ofReal_comp_of_notMem_tsupport {ψ : ℂ → ℝ} {z : ℂ}
    (hz : z ∉ tsupport ψ) : conjWirtingerDeriv (fun y ↦ (ψ y : ℂ)) z = 0 :=
  conjWirtingerDeriv_of_notMem_tsupport fun h ↦
    hz (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) ofReal_zero ψ h)

/-- **The Leibniz rule for a cutoff.** If `F` is `C¹` on an open set `U` containing the support of
a real `C¹` cutoff `ψ`, then `bar∂(ψ F) = ψ bar∂F + (bar∂ψ) F` on the whole plane. -/
private lemma conjWirtingerDeriv_smul_apply_one_of_tsupport_subset {ψ : ℂ → ℝ} {F : ℂ → W}
    {U : Set ℂ} (hU : IsOpen U) (hψ : ContDiff ℝ 1 ψ) (hψU : tsupport ψ ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (z : ℂ) :
    conjWirtingerDeriv (fun y ↦ ψ y • F y) z 1 =
      ψ z • conjWirtingerDeriv F z 1 + conjWirtingerDeriv (fun y ↦ (ψ y : ℂ)) z 1 • F z := by
  by_cases hz : z ∈ U
  · have hsm : (fun y ↦ ψ y • F y) = fun y ↦ (ψ y : ℂ) • F y := funext fun y ↦ (coe_smul _ _).symm
    have hψd : DifferentiableAt ℝ (fun y ↦ (ψ y : ℂ)) z :=
      (ofRealCLM.contDiff.comp hψ).differentiable one_ne_zero z
    rw [hsm, conjWirtingerDeriv_smul_apply hψd
      ((hF.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)), coe_smul]
  · have hψz : z ∉ tsupport ψ := fun h ↦ hz (hψU h)
    rw [conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hψz (tsupport_smul_subset_left _ _ h),
      conjWirtingerDeriv_ofReal_comp_of_notMem_tsupport hψz, image_eq_zero_of_notMem_tsupport hψz]
    simp

/-- Both terms of `bar∂(ψ F)` in `conjWirtingerDeriv_smul_apply_one_of_tsupport_subset` are
continuous on the whole plane. -/
private lemma continuous_smul_conjWirtingerDeriv_and_continuous_conjWirtingerDeriv_smul
    {ψ : ℂ → ℝ} {F : ℂ → W} {U : Set ℂ} (hU : IsOpen U) (hψ : ContDiff ℝ 1 ψ)
    (hψU : tsupport ψ ⊆ U) (hF : ContDiffOn ℝ 1 F U) :
    Continuous (fun z ↦ ψ z • conjWirtingerDeriv F z 1) ∧
      Continuous (fun z ↦ conjWirtingerDeriv (fun y ↦ (ψ y : ℂ)) z 1 • F z) := by
  have hcont : ContinuousOn (fun z ↦ conjWirtingerDeriv F z 1) U := fun z hz ↦
    ((hF.contDiffAt (hU.mem_nhds hz)).conjWirtingerDeriv_apply (m := 0) le_rfl
      1).continuousAt.continuousWithinAt
  have hφ : tsupport (fun z ↦ conjWirtingerDeriv (fun y ↦ (ψ y : ℂ)) z 1) ⊆ U := by
    refine (closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport _)).trans hψU
    by_contra hz'
    exact hz (by simp [conjWirtingerDeriv_ofReal_comp_of_notMem_tsupport hz'])
  exact ⟨((contDiffOn_zero.2 hcont).contDiff_smul_of_tsupport_subset hU
      (hψ.of_le (by norm_num)).contDiffOn hψU).continuous,
    ((contDiffOn_zero.2 hF.continuousOn).contDiff_smul_of_tsupport_subset (𝕜 := ℂ) hU
      (contDiffOn_zero.2 ((ofRealCLM.contDiff.comp hψ).continuous_conjWirtingerDeriv_apply
        1).continuousOn) hφ).continuous⟩

/-- **Nearly holomorphic functions are close to holomorphic ones.** If `F` is `C¹` on the disc
`|z - c| < R` with `‖bar∂F‖ ≤ ε` there, then on every smaller closed disc `|z - c| ≤ ρ` it is
within `4 R ε` of a function `k` analytic on that closed disc. -/
theorem exists_analyticOnNhd_norm_sub_le_of_norm_conjWirtingerDeriv_apply_one_le [CompleteSpace W]
    {F : ℂ → W} {c : ℂ} {ρ R ε : ℝ} (hρR : ρ < R) (hF : ContDiffOn ℝ 1 F (ball c R))
    (hε : ∀ z ∈ ball c R, ‖conjWirtingerDeriv F z 1‖ ≤ ε) :
    ∃ k : ℂ → W, AnalyticOnNhd ℂ k (closedBall c ρ) ∧
      ∀ z ∈ closedBall c ρ, ‖F z - k z‖ ≤ 4 * R * ε := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · exact ⟨0, fun z hz ↦ absurd hz (by simp [closedBall_eq_empty.2 hρ]),
      fun z hz ↦ absurd hz (by simp [closedBall_eq_empty.2 hρ])⟩
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε c (mem_ball_self (hρ.trans_lt hρR)))
  -- A cutoff `ψ` equal to one beyond `ρ` and supported inside `ball c R`, and the two terms
  -- `D₁ = ψ bar∂F`, small, and `D₂ = (bar∂ψ) F`, vanishing where `ψ = 1`, of `bar∂(ψ F)`.
  let ψ : ContDiffBump c := ⟨(2 * ρ + R) / 3, (ρ + 2 * R) / 3, by linarith, by linarith⟩
  have hψR : tsupport ψ ⊆ ball c R := by
    rw [ψ.tsupport_eq]
    exact closedBall_subset_ball (by simp only [ψ]; linarith)
  set D₁ : ℂ → W := fun z ↦ ψ z • conjWirtingerDeriv F z 1
  set D₂ : ℂ → W := fun z ↦ conjWirtingerDeriv (fun y ↦ (ψ y : ℂ)) z 1 • F z with hD₂_def
  obtain ⟨hD₁c, hD₂c⟩ := continuous_smul_conjWirtingerDeriv_and_continuous_conjWirtingerDeriv_smul
    isOpen_ball ψ.contDiff hψR hF
  have hcpt {D : ℂ → W} (hD : ∀ z ∉ tsupport ψ, D z = 0) : HasCompactSupport D :=
    HasCompactSupport.intro ψ.hasCompactSupport hD
  have hψ₀ {z : ℂ} (hz : z ∉ tsupport ψ) : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
  have hD₁s : HasCompactSupport D₁ := hcpt fun z hz ↦ by simp [D₁, hψ₀ hz]
  have hD₂s : HasCompactSupport D₂ := hcpt fun z hz ↦ by
    simp [hD₂_def, conjWirtingerDeriv_ofReal_comp_of_notMem_tsupport hz]
  have hu : ContDiff ℝ 1 fun z ↦ ψ z • F z :=
    hF.contDiff_smul_of_tsupport_subset isOpen_ball ψ.contDiff.contDiffOn hψR
  have huc : HasCompactSupport fun z ↦ ψ z • F z := hcpt fun z hz ↦ by simp [hψ₀ hz]
  -- `D₂` vanishes on the disc where `ψ = 1`, so its Cauchy transform is holomorphic there.
  have hsupp : ball c ψ.rIn ⊆ (tsupport D₂)ᶜ := fun z hz ↦
    notMem_tsupport_iff_eventuallyEq.2 (by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      have hone : (fun y ↦ (ψ y : ℂ)) =ᶠ[𝓝 y] fun _ ↦ 1 := by
        filter_upwards [isOpen_ball.mem_nhds hy] with x hx
        rw [ψ.one_of_mem_closedBall (ball_subset_closedBall hx), ofReal_one]
      simp [hD₂_def, hone.conjWirtingerDeriv_eq])
  refine ⟨cauchyTransform D₂, (DifferentiableOn.analyticOnNhd
    ((differentiableOn_cauchyTransform_compl_tsupport
      (hD₂c.integrable_of_hasCompactSupport hD₂s)).mono hsupp) isOpen_ball).mono
      (closedBall_subset_ball (by simp only [ψ]; linarith)), fun z hz ↦ ?_⟩
  -- On the disc `ψ F = F` is the Cauchy transform of `D₁ + D₂`.
  have hT := huc.cauchyTransform_conjWirtingerDeriv hu z
  rw [show (fun z ↦ conjWirtingerDeriv (fun z ↦ ψ z • F z) z 1) = D₁ + D₂ from
      funext (conjWirtingerDeriv_smul_apply_one_of_tsupport_subset isOpen_ball ψ.contDiff hψR hF),
    cauchyTransform_add hD₁c hD₁s hD₂c hD₂s, Pi.add_apply,
    ψ.one_of_mem_closedBall (closedBall_subset_closedBall (by simp only [ψ]; linarith) hz),
    one_smul] at hT
  rw [← hT, add_sub_cancel_right, cauchyTransform_apply]
  calc _ ≤ 2 * (ψ.rOut + ρ) * ε := norm_pi_inv_smul_integral_sub_inv_smul_le ψ.rOut_pos.le hρ
        (fun y hy ↦ ball_subset_closedBall (ψ.support_eq ▸ support_smul_subset_left _ _ hy))
        (norm_smul_le_of_mem_ball hε₀ ψ.nonneg' (fun _ ↦ ψ.le_one) hψR hε) hz
    _ ≤ 4 * R * ε := by
        have : ψ.rOut + ρ ≤ 2 * R := by simp only [ψ]; linarith
        nlinarith

/-! ### Winding around the zeros of a nearly holomorphic function -/

/-- The conjugate Wirtinger derivative of `exp (-g) f`. -/
private lemma conjWirtingerDeriv_exp_neg_mul_apply_one {f g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hf : DifferentiableAt ℝ f z) :
    conjWirtingerDeriv (fun w ↦ exp (-g w) * f w) z 1 =
      exp (-g z) * (conjWirtingerDeriv f z 1 - conjWirtingerDeriv g z 1 * f z) := by
  have hd : HasFDerivAt (fun w ↦ exp (-g w) * f w)
      (exp (-g z) • fderiv ℝ f z + f z • (exp (-g z) • -fderiv ℝ g z)) z :=
    hg.hasFDerivAt.neg.cexp.mul hf.hasFDerivAt
  simp only [conjWirtingerDeriv_apply, smul_eq_mul]
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, neg_apply]
  ring

/-- `K exp (4 R B) ε < exp (-4 R B) m` as soon as `K exp (8 R B) ε < m`. -/
private lemma mul_exp_mul_lt_exp_neg_mul {K R B ε m : ℝ}
    (h : K * Real.exp (8 * R * B) * ε < m) :
    K * (Real.exp (4 * R * B) * ε) < Real.exp (-(4 * R * B)) * m := by
  have he : Real.exp (4 * R * B) = Real.exp (-(4 * R * B)) * Real.exp (8 * R * B) := by
    rw [← Real.exp_add]; ring_nf
  calc K * (Real.exp (4 * R * B) * ε)
        = Real.exp (-(4 * R * B)) * (K * Real.exp (8 * R * B) * ε) := by rw [he]; ring
    _ < Real.exp (-(4 * R * B)) * m := mul_lt_mul_of_pos_left h (Real.exp_pos _)

/-- **The integrating factor.** Under the hypotheses of the main theorems, `F = exp (-g) f`, for a
solution `g` of `bar∂g = a` bounded by `4 R B`, winds along the circle as often as `f`, vanishes
where `f` does, is at least `exp (-4 R B) m` on the circle, and is within
`4 R exp (4 R B) ε` of a function `k` analytic on the closed disc. -/
private lemma exists_exp_neg_mul {f a : ℂ → ℂ} {c : ℂ} {ρ R B ε m : ℝ} (hρ : 0 ≤ ρ)
    (hρR : ρ < R) (hf : ContDiffOn ℝ 1 f (ball c R)) (ha : ContDiffOn ℝ 1 a (ball c R))
    (hB : ∀ z ∈ ball c R, ‖a z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖conjWirtingerDeriv f z 1 - a z * f z‖ ≤ ε)
    (hm : ∀ z ∈ sphere c ρ, m ≤ ‖f z‖) (hm₀ : 0 < m) :
    ∃ F k : ℂ → ℂ, ContDiffOn ℝ 1 F (ball c R) ∧ AnalyticOnNhd ℂ k (closedBall c ρ) ∧
      Contour.windingNumber (f ∘ circleMap c ρ) (-π) π 0 =
        Contour.windingNumber (F ∘ circleMap c ρ) (-π) π 0 ∧
      (∀ z, f z = 0 → F z = 0) ∧
      (∀ z ∈ sphere c ρ, Real.exp (-(4 * R * B)) * m ≤ ‖F z‖) ∧
      ∀ z ∈ closedBall c ρ, ‖F z - k z‖ ≤ 4 * R * (Real.exp (4 * R * B) * ε) := by
  have hR' : (ρ + R) / 2 < R := by linarith
  obtain ⟨g, hg, hga⟩ := exists_contDiff_conjWirtingerDeriv_apply_one_eq_and_norm_le hR' ha hB
  have hsub : closedBall c ((ρ + R) / 2) ⊆ ball c R := closedBall_subset_ball hR'
  have hsph : ∀ θ, circleMap c ρ θ ∈ sphere c ρ := circleMap_mem_sphere c hρ
  have hsphB : sphere c ρ ⊆ closedBall c ((ρ + R) / 2) :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε c (mem_ball_self (hρ.trans_lt hρR)))
  -- `‖exp (-g)‖` lies between `exp (-4 R B)` and `exp (4 R B)` on the smaller disc.
  have hexp {z : ℂ} (hz : z ∈ closedBall c ((ρ + R) / 2)) :
      Real.exp (-(4 * R * B)) ≤ ‖exp (-g z)‖ ∧ ‖exp (-g z)‖ ≤ Real.exp (4 * R * B) := by
    have hgz := (hga z hz).2
    have hre := abs_re_le_norm (g z)
    rw [norm_exp, neg_re]
    exact ⟨Real.exp_le_exp.2 (by linarith [le_abs_self (g z).re]),
      Real.exp_le_exp.2 (by linarith [neg_abs_le (g z).re])⟩
  set F : ℂ → ℂ := fun z ↦ exp (-g z) * f z with hF_def
  have hF : ContDiffOn ℝ 1 F (ball c R) := (hg.neg.cexp.contDiffOn).mul hf
  have hdF : ∀ z ∈ ball c ((ρ + R) / 2), ‖conjWirtingerDeriv F z 1‖ ≤
      Real.exp (4 * R * B) * ε := fun z hz ↦ by
    have hzR := hsub (ball_subset_closedBall hz)
    rw [hF_def, conjWirtingerDeriv_exp_neg_mul_apply_one (hg.differentiable one_ne_zero z)
      ((hf.differentiableOn one_ne_zero z hzR).differentiableAt (isOpen_ball.mem_nhds hzR)),
      (hga z (ball_subset_closedBall hz)).1, norm_mul]
    exact mul_le_mul (hexp (ball_subset_closedBall hz)).2 (hε z hzR) (norm_nonneg _)
      (Real.exp_pos _).le
  obtain ⟨k, hk, hFk⟩ := exists_analyticOnNhd_norm_sub_le_of_norm_conjWirtingerDeriv_apply_one_le
    (by linarith : ρ < (ρ + R) / 2) (hF.mono (ball_subset_ball hR'.le)) hdF
  refine ⟨F, k, hF, hk, ?_, fun z hz ↦ by simp [hF_def, hz], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · -- The factor `exp (-g)` does not change the winding number.
    have hfγ : ContDiff ℝ 1 (f ∘ circleMap c ρ) :=
      hf.comp_contDiff (contDiff_circleMap c ρ) fun θ ↦ hsphB.trans hsub (hsph θ)
    exact (Contour.windingNumber_exp_mul (hg.comp (contDiff_circleMap c ρ)).neg hfγ
      (congrArg Neg.neg (comp_circleMap_neg_pi g c ρ)) (comp_circleMap_neg_pi f c ρ)
      fun t _ ↦ norm_pos_iff.1 (hm₀.trans_le (hm _ (hsph t)))).symm
  · rw [hF_def, norm_mul]
    exact mul_le_mul (hexp (hsphB hz)).1 (hm z hz) hm₀.le (norm_nonneg _)
  · exact (hFk z hz).trans (by gcongr)

/-- Along the circle, a `C¹` function within `‖F‖` of a holomorphic `k` winds as often as `k` has
zeros inside. -/
private lemma windingNumber_comp_circleMap_eq_card_of_norm_sub_lt {F k : ℂ → ℂ} {c : ℂ}
    {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) (hF : ContDiffOn ℝ 1 F (ball c R))
    (hk : AnalyticOnNhd ℂ k (closedBall c ρ)) (hlt : ∀ z ∈ sphere c ρ, ‖F z - k z‖ < ‖F z‖) :
    Contour.windingNumber (F ∘ circleMap c ρ) (-π) π 0 =
      Multiset.card (AnalyticOnNhd.zeroMultiset k (ball c ρ)) := by
  have hsph : ∀ θ, circleMap c ρ θ ∈ sphere c ρ := circleMap_mem_sphere c hρ
  have hk₀ : ∀ z ∈ sphere c ρ, k z ≠ 0 := fun z hz h ↦ by simpa [h] using hlt z hz
  rw [← windingNumber_comp_circleMap_eq_card_zeroMultiset hρ hk hk₀]
  have hFγ : ContDiff ℝ 1 (F ∘ circleMap c ρ) :=
    hF.comp_contDiff (contDiff_circleMap c ρ) fun θ ↦
      sphere_subset_ball hρR (hsph θ)
  refine ((IsPiecewiseC1On.of_contDiffOn hFγ.contDiffOn).absolutelyContinuousOnInterval
    |>.windingNumber_eq_of_dist_lt_dist (IsPiecewiseC1On.of_contDiffOn
      (contDiff_comp_circleMap hρ hk).contDiffOn).absolutelyContinuousOnInterval
    (comp_circleMap_neg_pi F c ρ) (comp_circleMap_neg_pi k c ρ) fun t _ ↦ ?_).symm
  simpa [dist_eq_norm, norm_sub_rev] using hlt _ (hsph t)

/-- **A nearly holomorphic function winds nonnegatively.** Let `f` be `C¹` on the disc
`|z - c| < R` with `‖bar∂f - a f‖ ≤ ε` there, for a `C¹` coefficient `a` with `‖a‖ ≤ B`, and let
`‖f‖ ≥ m` on the circle `|z - c| = ρ`, `0 ≤ ρ < R`. If `4 R exp (8 R B) ε < m`, the image of the
circle under `f`, traversed once from the angle `-π`, winds around the origin a nonnegative number
of times. -/
theorem exists_nat_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le
    {f a : ℂ → ℂ} {c : ℂ} {ρ R B ε m : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hf : ContDiffOn ℝ 1 f (ball c R)) (ha : ContDiffOn ℝ 1 a (ball c R))
    (hB : ∀ z ∈ ball c R, ‖a z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖conjWirtingerDeriv f z 1 - a z * f z‖ ≤ ε)
    (hm : ∀ z ∈ sphere c ρ, m ≤ ‖f z‖) (hsmall : 4 * R * Real.exp (8 * R * B) * ε < m) :
    ∃ n : ℕ, Contour.windingNumber (f ∘ circleMap c ρ) (-π) π 0 = n := by
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε c (mem_ball_self (hρ.trans_lt hρR)))
  have hm₀ : 0 < m := lt_of_le_of_lt (mul_nonneg (mul_nonneg (by linarith)
    (Real.exp_pos _).le) hε₀) hsmall
  obtain ⟨F, k, hF, hk, hfF, -, hFm, hFk⟩ := exists_exp_neg_mul hρ hρR hf ha hB hε hm hm₀
  refine ⟨_, hfF.trans (windingNumber_comp_circleMap_eq_card_of_norm_sub_lt hρ hρR hF hk
    fun z hz ↦ ?_)⟩
  exact ((hFk z (sphere_subset_closedBall hz)).trans_lt
    (mul_exp_mul_lt_exp_neg_mul hsmall)).trans_le (hFm z hz)

/-- **A nearly holomorphic function winds positively around its zeros.** Let `f` be `C¹` on the
disc `|z - c| < R` with `‖bar∂f - a f‖ ≤ ε` there, for a `C¹` coefficient `a` with `‖a‖ ≤ B`, let
`‖f‖ ≥ m` on the circle `|z - c| = ρ`, `ρ < R`, and let `f` vanish at a point inside the circle.
If `8 R exp (8 R B) ε < m`, the image of the circle under `f`, traversed once from the angle
`-π`, winds around the origin a positive number of times. -/
theorem exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le
    {f a : ℂ → ℂ} {c z₀ : ℂ} {ρ R B ε m : ℝ} (hρR : ρ < R)
    (hf : ContDiffOn ℝ 1 f (ball c R)) (ha : ContDiffOn ℝ 1 a (ball c R))
    (hB : ∀ z ∈ ball c R, ‖a z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖conjWirtingerDeriv f z 1 - a z * f z‖ ≤ ε)
    (hm : ∀ z ∈ sphere c ρ, m ≤ ‖f z‖) (hz₀ : z₀ ∈ ball c ρ) (hfz₀ : f z₀ = 0)
    (hsmall : 8 * R * Real.exp (8 * R * B) * ε < m) :
    ∃ n : ℕ, 0 < n ∧ Contour.windingNumber (f ∘ circleMap c ρ) (-π) π 0 = n := by
  have hρ : 0 ≤ ρ := dist_nonneg.trans (mem_ball.1 hz₀).le
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε c (mem_ball_self (hρ.trans_lt hρR)))
  have hm₀ : 0 < m := lt_of_le_of_lt (mul_nonneg (mul_nonneg (by linarith)
    (Real.exp_pos _).le) hε₀) hsmall
  obtain ⟨F, k, hF, hk, hfF, hF₀, hFm, hFk⟩ := exists_exp_neg_mul hρ hρR hf ha hB hε hm hm₀
  -- Shift `k` so that it vanishes at `z₀`; this at most doubles its distance from `F`.
  set k' : ℂ → ℂ := fun z ↦ k z - k z₀ with hk'_def
  have hk' : AnalyticOnNhd ℂ k' (closedBall c ρ) := hk.sub analyticOnNhd_const
  have hk'z₀ : ‖k z₀‖ ≤ 4 * R * (Real.exp (4 * R * B) * ε) := by
    simpa [hF₀ z₀ hfz₀] using hFk z₀ (ball_subset_closedBall hz₀)
  have hlt : ∀ z ∈ sphere c ρ, ‖F z - k' z‖ < ‖F z‖ := fun z hz ↦ by
    calc ‖F z - k' z‖ = ‖(F z - k z) + k z₀‖ := by rw [hk'_def]; ring_nf
      _ ≤ ‖F z - k z‖ + ‖k z₀‖ := norm_add_le _ _
      _ ≤ 8 * R * (Real.exp (4 * R * B) * ε) := by
          linarith [hFk z (sphere_subset_closedBall hz)]
      _ < Real.exp (-(4 * R * B)) * m := mul_exp_mul_lt_exp_neg_mul hsmall
      _ ≤ ‖F z‖ := hFm z hz
  refine ⟨_, ?_, hfF.trans (windingNumber_comp_circleMap_eq_card_of_norm_sub_lt hρ hρR hF hk'
    hlt)⟩
  have hk'₀ : ∀ z ∈ sphere c ρ, k' z ≠ 0 := fun z hz h ↦ by simpa [h] using hlt z hz
  exact Multiset.card_pos_iff_exists_mem.2
    ⟨z₀, (hk'.mem_zeroMultiset_iff hk'₀).2 ⟨hz₀, by simp [hk'_def]⟩⟩

end TauCeti
