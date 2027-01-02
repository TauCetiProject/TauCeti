/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Autonomous
import TauCeti.Geometry.Symplectic.JHolomorphic.AffineFrame
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.PrescribedPoints
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Moving one point of a pseudoholomorphic disc while another one stays fixed

Let `J` be a `C¹` almost complex structure near a point `x₀` of a finite-dimensional real vector
space `E`, and let `V` be a small `J`-holomorphic disc near `x₀`, that is, a solution on the unit
disc of `∂ₛV + J(V) ∂ₜV = 0`. Let `a` and `b` be two parameters, and let `X` be a point whose
distance from `V b` is small compared with `|b - a|`. This file constructs a `J`-holomorphic disc
`u` close to `V` with `u a = V a` and `u b = X`. So two points of `E` whose difference is close to a
chord of `V` are joined by a `J`-holomorphic disc close to `V`.

The disc `u` is a member of the family of discs which agree with `V` at `a` and are close to
`V + (z - a) c`, for `c ∈ E`
(`ContDiffAt.exists_pos_forall_exists_forall_eq_of_norm_eval_le`): the map `c ↦ u_c b` is a small
perturbation of the homothety with ratio `b - a`, so it takes the value `X`. As the constants do not
depend on `V`, `a` and `b`, this applies along a sequence of discs, with points that may converge to
each other. If the discs `V n` converge uniformly, and the distance from `X n` to `V n (b n)` is
`o(|b n - a n|)`, the joining discs converge to the same limit, together with their derivatives.

## Main results

* `ContDiffAt.exists_pos_forall_exists_tendstoUniformlyOn_apply_eq`: the sequence of joining discs.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6 (small pseudoholomorphic discs and their
  intersections with the support of a limit).
-/

public section

open Asymptotics Complex Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal Polynomial

namespace TauCeti

/-- The joining disc, at a point where the structure is multiplication by `i`. -/
private theorem exists_pos_forall_exists_apply_eq_of_apply_zero_eq {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {J : F → F →L[ℝ] F}
    (hJ : ContDiffAt ℝ 1 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJsq : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ r > 0, ∃ c > 0, ∃ B : ℝ≥0, ∀ V : ℂ → F, ContDiffOn ℝ 1 V (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z‖ < r) → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r) →
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ V z 1 + J (V z) (fderiv ℝ V z I) = 0) →
      ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ ball (0 : ℂ) 1, ∀ (X : F) (δ : ℝ), 0 ≤ δ → δ ≤ c →
      ‖X - V b‖ ≤ δ * ‖b - a‖ →
      ∃ u : ℂ → F, ContDiffOn ℝ 1 u (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) ∧
        u a = V a ∧ u b = X ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖u z - V z‖ ≤ 6 * δ) ∧
        eLpNorm (fderiv ℝ u) 3 (volume.restrict (ball 0 1)) ≤ B := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨r, hr, ρ, hρ, B, H⟩ :=
    hJ.exists_pos_forall_exists_forall_eq_of_norm_eval_le hJ0 hJsq (κ := 2⁻¹) (by norm_num)
  refine ⟨r, hr, ρ / 8, by positivity, B, fun V hV hVr hDV hcr a ha b hb X δ hδ hδc hX ↦ ?_⟩
  set t : ℂ := ((ρ / 2 : ℝ) : ℂ)
  have ht : ‖t‖ = ρ / 2 := Complex.norm_of_nonneg (by positivity)
  have ht0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ by positivity)
  set P : ℂ[X] := .C t * (.X - .C a)
  have hP (z : ℂ) : P.eval z = t * (z - a) := by simp [P]
  have hPn (z : ℂ) : ‖P.eval z‖ = ρ / 2 * ‖z - a‖ := by rw [hP, norm_mul, ht]
  have hza {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖z - a‖ ≤ 2 := by
    linarith [norm_sub_le z a, mem_ball_zero_iff.1 hz, mem_ball_zero_iff.1 ha]
  obtain ⟨u, hu, hucr, hua, hsub, hu0, huB, -⟩ := H V hV hVr hDV hcr P
    (mul_ne_zero (Polynomial.C_ne_zero.2 ht0) (Polynomial.X_sub_C_ne_zero a)) fun z hz ↦ by
      refine ⟨by rw [hPn]; nlinarith [hza hz], ?_⟩
      simp only [P, Polynomial.derivative_C_mul, Polynomial.derivative_X_sub_C, mul_one,
        Polynomial.eval_C, ht]
      linarith
  -- The point `u c b` depends on `c` almost like `P(b) c`.
  have hτ : 4 * δ / ρ ≤ 2⁻¹ := by
    rw [div_le_iff₀ hρ]
    linarith
  have happ : ApproximatesLinearOn (fun c ↦ u c b) (P.eval b • ContinuousLinearMap.id ℂ F)
      (closedBall 0 (4 * δ / ρ)) (2⁻¹ * ‖P.eval b‖₊) := fun c hc c' hc' ↦ by
    simpa using hsub c c' ((mem_closedBall_zero_iff.1 hc).trans hτ)
      ((mem_closedBall_zero_iff.1 hc').trans hτ) b hb
  obtain ⟨c, hc, hcX⟩ := ApproximatesLinearOn.surjOn_closedBall_of_smul_id (by positivity) happ
    (show X ∈ closedBall (u 0 b) ((1 - (2⁻¹ : ℝ≥0)) * ‖P.eval b‖ * (4 * δ / ρ)) by
      rw [mem_closedBall_iff_norm, hu0 hb, hPn]
      refine hX.trans (le_of_eq ?_)
      push_cast
      field_simp
      ring)
  rw [mem_closedBall_zero_iff] at hc
  refine ⟨u c, hu c, hucr c, hua c a (by simp [hP]), hcX, fun z hz ↦ ?_, huB c⟩
  have h : ‖u c z - V z - P.eval z • c‖ ≤ 2⁻¹ * ‖P.eval z‖ * ‖c‖ := by
    simpa [hu0 hz] using hsub c 0 (hc.trans hτ) (by simp) z hz
  have h1 := norm_le_norm_add_norm_sub' (u c z - V z) (P.eval z • c)
  rw [norm_smul] at h1
  have h2 : ‖P.eval z‖ * ‖c‖ ≤ ρ * (4 * δ / ρ) := by
    gcongr
    rw [hPn]
    nlinarith [hza hz]
  rw [mul_div_cancel₀ _ hρ.ne'] at h2
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → E →L[ℝ] E} {x₀ : E}

omit [FiniteDimensional ℝ E] in
/-- A small disc near `x₀`, read in linear coordinates centred at `x₀`. -/
private theorem contDiffOn_comp_sub_and_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : E →L[ℝ] F) {V : ℂ → E} {r : ℝ} (hV : ContDiffOn ℝ 1 V (ball 0 1))
    (hVr : ∀ z ∈ ball (0 : ℂ) 1, ‖V z - x₀‖ < r / (‖Ψ‖ + 1))
    (hDV : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r / (‖Ψ‖ + 1)) :
    ContDiffOn ℝ 1 (fun w ↦ Ψ (V w - x₀)) (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
      ‖Ψ (V z - x₀)‖ < r ∧ ‖fderiv ℝ (fun w ↦ Ψ (V w - x₀)) z‖ ≤ r ∧
        fderiv ℝ (fun w ↦ Ψ (V w - x₀)) z = Ψ ∘L fderiv ℝ V z := by
  refine ⟨Ψ.contDiff.comp_contDiffOn (hV.sub contDiffOn_const), fun z hz ↦ ?_⟩
  have hd : fderiv ℝ (fun w ↦ Ψ (V w - x₀)) z = Ψ ∘L fderiv ℝ V z :=
    (Ψ.hasFDerivAt.comp z (((hV.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt.sub_const x₀)).fderiv
  have h1 := (lt_div_iff₀ (by positivity)).1 (hVr z hz)
  have h2 := (le_div_iff₀ (by positivity)).1 (hDV z hz)
  refine ⟨?_, hd ▸ ?_, hd⟩
  · linarith [Ψ.le_opNorm (V z - x₀), norm_nonneg (V z - x₀)]
  · linarith [Ψ.opNorm_comp_le (fderiv ℝ V z), norm_nonneg (fderiv ℝ V z)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A sequence which is small compared with another one is, for large `n`, the same as a sequence
satisfying such a bound for all `n`, with factors `δ n → 0` in a given interval `[0, c]`. -/
private theorem exists_eventuallyEq_norm_le_mul {f : ℕ → E} {g : ℕ → ℂ} (h : f =o[atTop] g) {c : ℝ}
    (hc : 0 < c) : ∃ (f' : ℕ → E) (δ : ℕ → ℝ), f' =ᶠ[atTop] f ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ n, 0 ≤ δ n ∧ δ n ≤ c ∧ ‖f' n‖ ≤ δ n * ‖g n‖ := by
  classical
  set q : ℕ → ℝ := fun n ↦ ‖f n‖ / ‖g n‖
  have hq : Tendsto q atTop (𝓝 0) := h.norm_norm.tendsto_div_nhds_zero
  let good (n : ℕ) : Prop := ‖f n‖ ≤ q n * ‖g n‖ ∧ q n ≤ c
  have hgood : ∀ᶠ n in atTop, good n := by
    filter_upwards [hq.eventually_le_const hc, h.def one_pos] with n hn h1
    refine ⟨?_, hn⟩
    rcases eq_or_ne ‖g n‖ 0 with h0 | h0
    · rw [h0, mul_zero] at h1 ⊢
      exact h1
    · exact (div_mul_cancel₀ _ h0).ge
  refine ⟨fun n ↦ if good n then f n else 0, fun n ↦ if good n then q n else 0,
    hgood.mono fun n hn ↦ by simp [hn], hq.congr' (hgood.mono fun n hn ↦ by simp [hn]), fun n ↦ ?_⟩
  by_cases hn : good n
  · simpa [hn] using And.intro (by positivity : 0 ≤ q n) (And.intro hn.2 hn.1)
  · simp [hn, hc.le]

/-- **Moving one point of a pseudoholomorphic disc while another one stays fixed.** The constants
depend only on `J` near `x₀`. -/
private theorem exists_pos_forall_exists_apply_eq (hJ : ContDiffAt ℝ 1 J x₀)
    (hJsq : ∀ᶠ x in 𝓝 x₀, ∀ v, J x (J x v) = -v) :
    ∃ r > 0, ∃ c > 0, ∃ C > 0, ∃ B : ℝ≥0, ∀ V : ℂ → E, ContDiffOn ℝ 1 V (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z - x₀‖ < r) → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r) →
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ V z 1 + J (V z) (fderiv ℝ V z I) = 0) →
      ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ ball (0 : ℂ) 1, ∀ (X : E) (δ : ℝ), 0 ≤ δ → δ ≤ c →
      ‖X - V b‖ ≤ δ * ‖b - a‖ →
      ∃ u : ℂ → E, ContDiffOn ℝ 1 u (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) ∧
        u a = V a ∧ u b = X ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖u z - V z‖ ≤ C * δ) ∧
        eLpNorm (fderiv ℝ u) 3 (volume.restrict (ball 0 1)) ≤ B := by
  obtain ⟨n, Φ, J', hΦJ, hJ', hJ'0, htr⟩ :=
    hJ.exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg hJsq.self_of_nhds
  have hJJ' : ∀ᶠ x in 𝓝 0, ∀ v, J' x (J' x v) = -v := by
    have hA : Tendsto (fun x ↦ x₀ + Φ x) (𝓝 0) (𝓝 x₀) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hA.eventually hJsq] with x hx v
    exact Φ.injective (by rw [hΦJ, hΦJ, hx, map_neg])
  obtain ⟨r, hr, c, hc, B, H⟩ := exists_pos_forall_exists_apply_eq_of_apply_zero_eq hJ' hJ'0 hJJ'
  set Ψ := Φ.symm.toContinuousLinearMap
  set A := Φ.toContinuousLinearMap
  set A' := ContinuousLinearMap.compL ℝ ℂ _ E A
  have hΨ (x : E) : Φ (Ψ x) = x := Φ.apply_symm_apply x
  refine ⟨r / (‖Ψ‖ + 1), by positivity, c / (‖Ψ‖ + 1), by positivity,
    (‖A‖ + 1) * (6 * (‖Ψ‖ + 1)), by positivity, ‖A'‖₊ * B, fun V hV hVr hDV hcr a ha b hb X δ hδ hδc
      hX ↦ ?_⟩
  obtain ⟨hV', hspec⟩ := contDiffOn_comp_sub_and_norm_le Ψ hV hVr hDV
  have hXV : Ψ (X - x₀) - Ψ (V b - x₀) = Ψ (X - V b) := by rw [← map_sub, sub_sub_sub_cancel_right]
  have hδc' : ‖Ψ‖ * δ ≤ c := by linarith [(le_div_iff₀ (by positivity)).1 hδc]
  obtain ⟨u, hu, hucr, hua, hub, huV, huB⟩ := H (fun w ↦ Ψ (V w - x₀)) hV'
    (fun z hz ↦ (hspec z hz).1) (fun z hz ↦ (hspec z hz).2.1)
    (fun z hz ↦ by
      rw [(hspec z hz).2.2]
      refine Φ.injective ?_
      have h := hcr z hz
      simpa [hΦJ, Ψ] using h) a ha b hb (Ψ (X - x₀)) (‖Ψ‖ * δ) (by positivity) hδc' (by
      rw [hXV, mul_assoc]
      exact (Ψ.le_opNorm _).trans (by gcongr))
  refine ⟨fun w ↦ x₀ + A (u w), contDiffOn_const.add (A.contDiff.comp_contDiffOn hu),
    fun z hz ↦ (htr u z).2 (hucr z hz), ?_, ?_, fun z hz ↦ ?_, ?_⟩
  · exact (congrArg (fun x ↦ x₀ + Φ x) hua).trans (by rw [hΨ, add_sub_cancel])
  · exact (congrArg (fun x ↦ x₀ + Φ x) hub).trans (by rw [hΨ, add_sub_cancel])
  · have h1 : x₀ + A (u z) - V z = A (u z - Ψ (V z - x₀)) := by
      rw [map_sub, show A (Ψ (V z - x₀)) = V z - x₀ from hΨ _]
      abel
    rw [h1, mul_assoc]
    refine (A.le_opNorm _).trans ?_
    gcongr
    · linarith
    · refine (huV z hz).trans ?_
      rw [mul_assoc]
      gcongr
      linarith
  · have h1 : fderiv ℝ (fun w ↦ x₀ + A (u w)) = fun z ↦ A ∘L fderiv ℝ u z :=
      funext fun z ↦ (htr u z).1
    rw [h1, ENNReal.coe_mul]
    exact A'.eLpNorm_comp_le.trans (by rw [eNorm_eq_nnNorm]; gcongr)

/-- **Discs through two nearby points, along a sequence.** Let `J` be a `C¹` field of endomorphisms
with `J² = -1` near a point `x₀` of a finite-dimensional real normed space `E`. There is a constant
`r > 0` with the following property. Let `V n` be `J`-holomorphic discs which stay within `r` of
`x₀` and have derivatives bounded by `r`, converging uniformly to `V'`. Let `a n` and `b n` be
parameters in the unit disc, and let `X n` be points of `E` whose distance from `V n (b n)` is
`o(|b n - a n|)`. Then there are `J`-holomorphic discs `u n`, converging uniformly to `V'` with
locally uniform convergence of the derivatives, such that `u n (a n) = V n (a n)` and
`u n (b n) = X n` for all large `n`. -/
theorem _root_.ContDiffAt.exists_pos_forall_exists_tendstoUniformlyOn_apply_eq
    (hJ : ContDiffAt ℝ 1 J x₀) (hJsq : ∀ᶠ x in 𝓝 x₀, ∀ v, J x (J x v) = -v) :
    ∃ r > 0, ∀ (V : ℕ → ℂ → E) (V' : ℂ → E), (∀ n, ContDiffOn ℝ 1 (V n) (ball 0 1)) →
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖V n z - x₀‖ < r) →
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (V n) z‖ ≤ r) →
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (V n) z 1 + J (V n z) (fderiv ℝ (V n) z I) = 0) →
      TendstoUniformlyOn V V' atTop (ball 0 1) →
      ∀ (a b : ℕ → ℂ) (X : ℕ → E), (∀ n, a n ∈ ball 0 1) → (∀ n, b n ∈ ball 0 1) →
      (fun n ↦ X n - V n (b n)) =o[atTop] (fun n ↦ b n - a n) →
      ∃ u : ℕ → ℂ → E, (∀ n, ContDiffOn ℝ 1 (u n) (ball 0 1)) ∧
        (∀ n, ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (u n) z 1 + J (u n z) (fderiv ℝ (u n) z I) = 0) ∧
        (∀ᶠ n in atTop, u n (a n) = V n (a n) ∧ u n (b n) = X n) ∧
        TendstoUniformlyOn u V' atTop (ball 0 1) ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ V') atTop (ball 0 1) := by
  obtain ⟨r, hr, c, hc, C, hC, B, H⟩ := exists_pos_forall_exists_apply_eq hJ hJsq
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hJ.eventually (by simp)).and hJsq)
  refine ⟨min r (ε / 4), by positivity, fun V V' hV hVr hDV hcr hVV' a b X ha hb hX ↦ ?_⟩
  -- Replace the points `X n` by points close to `V n (b n)` for all `n`.
  set c' := min c (ε / (4 * C))
  obtain ⟨f, δ, hf, hδ, hfδ⟩ :=
    exists_eventuallyEq_norm_le_mul hX (c := c') (by positivity)
  choose u hu hucr hua hub huV huB using fun n ↦ H (V n) (hV n)
    (fun z hz ↦ (hVr n z hz).trans_le (min_le_left _ _))
    (fun z hz ↦ (hDV n z hz).trans (min_le_left _ _)) (hcr n) (a n) (ha n) (b n) (hb n)
    (V n (b n) + f n) (δ n) (hfδ n).1 ((hfδ n).2.1.trans (min_le_left _ _))
    (by simpa using (hfδ n).2.2)
  have hunif : TendstoUniformlyOn u V' atTop (ball 0 1) := by
    have h : TendstoUniformlyOn (fun n z ↦ u n z - V n z) 0 atTop (ball 0 1) := by
      refine Metric.tendstoUniformlyOn_iff.2 fun η hη ↦ ?_
      have h0 : Tendsto (fun n ↦ C * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul C
      filter_upwards [h0.eventually_lt_const hη] with n hn z hz
      rw [dist_comm, Pi.zero_apply, dist_zero_right]
      exact (huV n z hz).trans_lt hn
    simpa using (h.add hVV').congr (.of_forall fun n z _ ↦ sub_add_cancel (u n z) (V n z))
  refine ⟨u, hu, hucr, hf.mono fun n hn ↦ ⟨hua n, by rw [hub, hn, add_sub_cancel]⟩, hunif, ?_⟩
  refine (tendstoLocallyUniformlyOn_fderiv_of_fderiv_add_eq_zero_of_eLpNorm_fderiv_le
    (p := 3) (Ω := ⟨ball (0 : ℂ) 1, isOpen_ball⟩) (a := x₀) (by norm_num) (by norm_num)
    (half_pos hε) (half_lt_self hε) (fun x hx ↦ (hball x hx).1.contDiffWithinAt)
    (fun w hw ↦ ContinuousLinearMap.ext fun v ↦ by simpa using (hball w hw).2 v) hu
    (fun n z hz ↦ ?_) hucr huB hunif.tendstoLocallyUniformlyOn).2
  have h1 : C * δ n ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left ((hfδ n).2.1.trans (min_le_right _ _)) hC.le).trans_eq ?_
    field_simp
  rw [mem_closedBall_iff_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub (u n z) (V n z) x₀, huV n z hz,
    (hVr n z hz).trans_le (min_le_right _ _)]

end TauCeti
