/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OptimalControl.Hamiltonian
public import TauCeti.Analysis.OptimalControl.ValueFunction
public import TauCeti.Analysis.PDE.HamiltonJacobi.Viscosity
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The value function solves the Hamilton–Jacobi–Bellman equation

Under the standing assumptions `TauCeti.ControlProblem.Assumptions`, the value function
`(t, x) ↦ v(t, x)` of a control problem is a viscosity solution of the Hamilton–Jacobi–Bellman
equation `-∂ₜv + H(x, Dₓv) = 0` on `(0, T) × ℝⁿ`, where `H` is the Hamiltonian
`H(x, p) = sup_{u ∈ U} (-p(f(x, u)) - L(x, u))`.

Both viscosity inequalities come from the dynamic programming principle on a short interval
`[t, s]` and a first-order expansion of the test function `φ` at `(t, x)`: along every admissible
pair `(α, y)` from `(t, x)`, the quantity `∫ r in t..s, L(y r, α r) + φ(s, y s) - φ(t, x)` is
`∫ r in t..s, (∂ₜφ + Dₓφ(f(x, α r)) + L(x, α r))` up to `ε (s - t)`, for all `s - t` below a bound
independent of the pair, since every trajectory moves at speed at most `M_f`. The subsolution
inequality uses a constant control; the supersolution inequality uses this uniformity over all
controls and needs no measurable selection. Only the differentiability of `φ` at `(t, x)` is used,
and the inequalities hold at every `t < T`.

## Main results

* `TauCeti.ControlProblem.Assumptions.neg_timeFDeriv_add_hamiltonian_le_zero`: at a local
  maximum of `v - φ`, `-∂ₜφ + H(x, Dₓφ) ≤ 0`.
* `TauCeti.ControlProblem.Assumptions.zero_le_neg_timeFDeriv_add_hamiltonian`: at a local
  minimum of `v - φ`, `0 ≤ -∂ₜφ + H(x, Dₓφ)`.
* `TauCeti.ControlProblem.isHamiltonJacobiViscositySolution_valueFunction`: the value function is
  a viscosity solution of `-∂ₜv + H(x, Dₓv) = 0` on `(0, T) × ℝⁿ`.

## Provenance

Adapted to the terminal-value convention from PDEAtlas (https://github.com/lean-dojo/PDEAtlas),
commit `69b65dd`, `PDE/Hyperbolic/HamiltonJacobi/Control/{Contact,TestDynamics,Viscosity}.lean`,
Apache-2.0.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.3.3, pp. 141–142, and Exercise 5.7.
-/

public section

open MeasureTheory Set Function Filter
open scoped NNReal Topology

namespace TauCeti.ControlProblem

variable {n m : ℕ} {P : ControlProblem n m} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
  {α : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin n)} {Mf : ℝ} {Kf KL : ℝ≥0}

namespace IsAdmissiblePair

/-- A trajectory with speed at most `M_f` stays within `max 1 M_f (s - t)` of its initial point in
space-time. -/
theorem dist_le (hMf : ∀ x, ∀ u ∈ P.U, ‖P.f x u‖ ≤ Mf) (h : P.IsAdmissiblePair t x α y) {s : ℝ}
    (hs : s ∈ Icc t P.T) : dist (s, y s) (t, x) ≤ max 1 Mf * (s - t) := by
  have hst := sub_nonneg.2 hs.1
  rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg hst, dist_eq_norm]
  exact max_le (le_mul_of_one_le_left hst (le_max_left _ _))
    ((h.norm_sub_le_mul hMf hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hst))

/-- Along an admissible pair, `p(y s - x) + ∫ r in t..s, L(y r, α r)` is the integral of
`p(f(y r, α r)) + L(y r, α r)`. -/
theorem apply_sub_add_integral_L (h : P.IsAdmissiblePair t x α y)
    (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {s : ℝ} (hs : s ∈ Icc t P.T) :
    p (y s - x) + ∫ r in t..s, P.L (y r) (α r) =
      ∫ r in t..s, (p (P.f (y r) (α r)) + P.L (y r) (α r)) := by
  have ht : t ∈ Icc t P.T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hf := IntegrableOn.mono_set (p.integrable_comp h.integrableOn_f) (uIcc_subset_Icc ht hs)
  rw [h.eq_integral s hs, add_sub_cancel_left, ← p.intervalIntegral_comp_comm
    (h.intervalIntegrable_f ht hs), intervalIntegral.integral_add hf.intervalIntegrable
    (h.intervalIntegrable_L ht hs)]

/-- Along an admissible pair, for `t ≤ r ≤ s ≤ T`, the integrand `p(f(y r, α r)) + L(y r, α r)`
is within `(K_f ‖p‖ + K_L) M_f (s - t)` of `p(f(x, α r)) + L(x, α r)`. -/
private theorem abs_apply_f_add_L_sub_le_mul (hMf : ∀ x, ∀ u ∈ P.U, ‖P.f x u‖ ≤ Mf)
    (hKf : ∀ u ∈ P.U, LipschitzWith Kf (fun x ↦ P.f x u))
    (hKL : ∀ u ∈ P.U, LipschitzWith KL (fun x ↦ P.L x u)) (h : P.IsAdmissiblePair t x α y)
    (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {s r : ℝ} (hs : s ∈ Icc t P.T) (hr : r ∈ Icc t s) :
    |p (P.f (y r) (α r)) + P.L (y r) (α r) - (p (P.f x (α r)) + P.L x (α r))| ≤
      (Kf * ‖p‖ + KL) * (Mf * (s - t)) := by
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf x _ (h.mem t))
  have hy : ‖y r - x‖ ≤ Mf * (s - t) := (h.norm_sub_le_mul hMf ⟨hr.1, hr.2.trans hs.2⟩).trans
    (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hMf0)
  exact (abs_apply_f_add_L_sub_le hKf hKL p (h.mem r) (y r) x).trans
    (mul_le_mul_of_nonneg_left hy (by positivity))

/-- If `c ≤ p(f(x, α r)) + L(x, α r)` along the control, then
`(s - t) (c - (K_f ‖p‖ + K_L) M_f (s - t)) ≤ p(y s - x) + ∫ r in t..s, L(y r, α r)`. -/
theorem mul_sub_le_apply_sub_add_integral_L (hMf : ∀ x, ∀ u ∈ P.U, ‖P.f x u‖ ≤ Mf)
    (hKf : ∀ u ∈ P.U, LipschitzWith Kf (fun x ↦ P.f x u))
    (hKL : ∀ u ∈ P.U, LipschitzWith KL (fun x ↦ P.L x u)) (h : P.IsAdmissiblePair t x α y)
    (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {s c : ℝ} (hs : s ∈ Icc t P.T)
    (hc : ∀ r, c ≤ p (P.f x (α r)) + P.L x (α r)) :
    (s - t) * (c - (Kf * ‖p‖ + KL) * (Mf * (s - t))) ≤
      p (y s - x) + ∫ r in t..s, P.L (y r) (α r) := by
  have ht : t ∈ Icc t P.T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hf := IntegrableOn.mono_set (p.integrable_comp h.integrableOn_f) (uIcc_subset_Icc ht hs)
  rw [h.apply_sub_add_integral_L p hs, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const
    (hf.intervalIntegrable.add (h.intervalIntegrable_L ht hs)) fun r hr ↦ ?_
  linarith [hc r, (abs_le.1 (abs_apply_f_add_L_sub_le_mul hMf hKf hKL h p hs hr)).1]

/-- If `p(f(x, α r)) + L(x, α r) ≤ c` along the control, then
`p(y s - x) + ∫ r in t..s, L(y r, α r) ≤ (s - t) (c + (K_f ‖p‖ + K_L) M_f (s - t))`. -/
theorem apply_sub_add_integral_L_le_mul_add (hMf : ∀ x, ∀ u ∈ P.U, ‖P.f x u‖ ≤ Mf)
    (hKf : ∀ u ∈ P.U, LipschitzWith Kf (fun x ↦ P.f x u))
    (hKL : ∀ u ∈ P.U, LipschitzWith KL (fun x ↦ P.L x u)) (h : P.IsAdmissiblePair t x α y)
    (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {s c : ℝ} (hs : s ∈ Icc t P.T)
    (hc : ∀ r, p (P.f x (α r)) + P.L x (α r) ≤ c) :
    p (y s - x) + ∫ r in t..s, P.L (y r) (α r) ≤
      (s - t) * (c + (Kf * ‖p‖ + KL) * (Mf * (s - t))) := by
  have ht : t ∈ Icc t P.T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hf := IntegrableOn.mono_set (p.integrable_comp h.integrableOn_f) (uIcc_subset_Icc ht hs)
  rw [h.apply_sub_add_integral_L p hs, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on hs.1
    (hf.intervalIntegrable.add (h.intervalIntegrable_L ht hs)) intervalIntegrable_const
    fun r hr ↦ ?_
  linarith [hc r, (abs_le.1 (abs_apply_f_add_L_sub_le_mul hMf hKf hKL h p hs hr)).2]

end IsAdmissiblePair

/-- A property holding near `(t, x)` holds at `(s, y s)` for every admissible pair `(α, y)` from
`(t, x)` and every `s ∈ [t, t + δ] ∩ [t, T]`, for a `δ > 0` independent of the pair. -/
theorem exists_pos_forall_isAdmissiblePair (hMf : ∀ x, ∀ u ∈ P.U, ‖P.f x u‖ ≤ Mf)
    {Q : ℝ × EuclideanSpace ℝ (Fin n) → Prop} (hQ : ∀ᶠ w in 𝓝 (t, x), Q w) :
    ∃ δ > 0, ∀ α y, P.IsAdmissiblePair t x α y → ∀ s ∈ Icc t (t + δ), s ≤ P.T → Q (s, y s) := by
  obtain ⟨r, hr, hQ⟩ := Metric.eventually_nhds_iff.1 hQ
  have : 0 < max 1 Mf := lt_max_of_lt_left one_pos
  refine ⟨r / (2 * max 1 Mf), by positivity, fun α y h s hs hsT ↦ hQ ?_⟩
  calc dist (s, y s) (t, x) ≤ max 1 Mf * (s - t) := h.dist_le hMf ⟨hs.1, hsT⟩
    _ ≤ max 1 Mf * (r / (2 * max 1 Mf)) := by gcongr; linarith [hs.2]
    _ = r / 2 := by field_simp
    _ < r := half_lt_self hr

/-- The first-order expansion of a test function along admissible pairs. If `φ` is differentiable
at `(t, x)` with `a = ∂ₜφ(t, x)` and `p = Dₓφ(t, x)`, then for every `ε > 0` there is `δ > 0` such
that along every admissible pair `(α, y)` from `(t, x)` and for `s ∈ [t, t + δ] ∩ [t, T]`, the
quantity `∫ r in t..s, L(y r, α r) + φ(s, y s) - φ(t, x)` is at least `(s - t) (a + c - ε)` if
`c ≤ p(f(x, α r)) + L(x, α r)` for every `r`, and at most `(s - t) (a + c + ε)` if
`p(f(x, α r)) + L(x, α r) ≤ c` for every `r`. A property holding near `(t, x)` also holds at
`(s, y s)`. -/
private theorem exists_pos_forall_isAdmissiblePair_expansion
    (hMf : ∀ x, ∀ u ∈ P.U, ‖P.f x u‖ ≤ Mf) (hKf : ∀ u ∈ P.U, LipschitzWith Kf (fun x ↦ P.f x u))
    (hKL : ∀ u ∈ P.U, LipschitzWith KL (fun x ↦ P.L x u)) {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : DifferentiableAt ℝ φ (t, x)) {Q : ℝ × EuclideanSpace ℝ (Fin n) → Prop}
    (hQ : ∀ᶠ w in 𝓝 (t, x), Q w) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ α y, P.IsAdmissiblePair t x α y → ∀ s ∈ Icc t (t + δ), s ≤ P.T → Q (s, y s) ∧
      (∀ c, (∀ r, c ≤ spatialFDeriv (𝕜 := ℝ) φ x t (P.f x (α r)) + P.L x (α r)) →
        (s - t) * (timeFDeriv φ t x + c - ε) ≤
          (∫ r in t..s, P.L (y r) (α r)) + φ (s, y s) - φ (t, x)) ∧
      (∀ c, (∀ r, spatialFDeriv (𝕜 := ℝ) φ x t (P.f x (α r)) + P.L x (α r) ≤ c) →
        (∫ r in t..s, P.L (y r) (α r)) + φ (s, y s) - φ (t, x) ≤
          (s - t) * (timeFDeriv φ t x + c + ε)) := by
  set p := spatialFDeriv (𝕜 := ℝ) φ x t
  have hM : 0 < max 1 Mf := lt_max_of_lt_left one_pos
  have hD := hφ.hasFDerivAt.isLittleO.def (div_pos (half_pos hε) hM)
  obtain ⟨δ, hδ, hδQ⟩ := exists_pos_forall_isAdmissiblePair hMf (hQ.and hD)
  refine ⟨min δ (ε / (2 * ((Kf * ‖p‖ + KL) * |Mf| + 1))), by positivity, fun α y h s hs hsT ↦ ?_⟩
  have hs' : s ∈ Icc t P.T := ⟨hs.1, hsT⟩
  have hst := sub_nonneg.2 hs.1
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf x _ (h.mem t))
  obtain ⟨hQs, hDs⟩ := hδQ α y h s ⟨hs.1, hs.2.trans (by gcongr; exact min_le_left _ _)⟩ hsT
  have hTaylor : |φ (s, y s) - φ (t, x) - ((s - t) * timeFDeriv φ t x + p (y s - x))| ≤
      ε / 2 * (s - t) := by
    have hw : ((s, y s) - (t, x) : ℝ × EuclideanSpace ℝ (Fin n)) = (s - t, y s - x) := rfl
    have hd := fderiv_uncurry_apply (f := curry φ) hφ (s - t, y s - x)
    change fderiv ℝ φ (t, x) (s - t, y s - x) = (s - t) • deriv (fun r ↦ φ (r, x)) t +
      fderiv ℝ (fun z ↦ φ (t, z)) x (y s - x) at hd
    rw [(hasDerivAt_parameterCurve hφ).deriv, fderiv_timeSlice hφ, smul_eq_mul] at hd
    rw [hw, hd] at hDs
    rw [← Real.norm_eq_abs]
    refine hDs.trans ?_
    rw [← hw, ← dist_eq_norm]
    calc ε / 2 / max 1 Mf * dist (s, y s) (t, x) ≤ ε / 2 / max 1 Mf * (max 1 Mf * (s - t)) := by
          gcongr; exact h.dist_le hMf hs'
      _ = ε / 2 * (s - t) := by field_simp
  have hsmall : (s - t) * ((Kf * ‖p‖ + KL) * (Mf * (s - t))) ≤ (s - t) * (ε / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hst
    have h₁ : s - t ≤ ε / (2 * ((Kf * ‖p‖ + KL) * |Mf| + 1)) := by
      linarith [hs.2, min_le_right δ (ε / (2 * ((Kf * ‖p‖ + KL) * |Mf| + 1)))]
    rw [abs_of_nonneg hMf0] at h₁
    nlinarith [(le_div_iff₀ (by positivity)).1 h₁,
      (by positivity : 0 ≤ (Kf * ‖p‖ + KL) * Mf)]
  have habs := abs_le.1 hTaylor
  refine ⟨hQs, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have := h.mul_sub_le_apply_sub_add_integral_L hMf hKf hKL p hs' hc
    nlinarith
  · have := h.apply_sub_add_integral_L_le_mul_add hMf hKf hKL p hs' hc
    nlinarith

namespace Assumptions

variable (hP : P.Assumptions)
include hP

/-- The subsolution inequality: if `φ` is differentiable at `(t, x)` with `t < T` and
`v - φ` has a local maximum there, then `-∂ₜφ(t, x) + H(x, Dₓφ(t, x)) ≤ 0`. -/
theorem neg_timeFDeriv_add_hamiltonian_le_zero {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : DifferentiableAt ℝ φ (t, x)) (ht : t < P.T)
    (hmax : IsLocalMax (fun w ↦ P.valueFunction w.1 w.2 - φ w) (t, x)) :
    -timeFDeriv φ t x + P.hamiltonian x (spatialFDeriv φ x t) ≤ 0 := by
  obtain ⟨Mf, hMf⟩ := hP.bounded_f
  obtain ⟨Kf, hKf⟩ := hP.lipschitz_f
  obtain ⟨KL, hKL⟩ := hP.lipschitz_L
  rw [neg_add_nonpos_iff]
  refine csSup_le (hP.nonempty_U.image _) (forall_mem_image.2 fun u hu ↦ ?_)
  by_contra hlt
  set c := spatialFDeriv (𝕜 := ℝ) φ x t (P.f x u) + P.L x u
  have hε : 0 < -(timeFDeriv φ t x + c) / 2 := by linarith
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_forall_isAdmissiblePair_expansion hMf hKf hKL hφ hmax hε
  obtain ⟨y, h⟩ := hP.exists_isAdmissiblePair (α := fun _ ↦ u) measurable_const (fun _ ↦ hu) t x
  set s := min (t + δ) ((t + P.T) / 2)
  have hts : t < s := lt_min (by linarith) (by linarith)
  have hsT : s ≤ P.T := (min_le_right _ _).trans (by linarith)
  obtain ⟨hQ, -, hup⟩ := hδs _ y h s ⟨hts.le, min_le_left _ _⟩ hsT
  have hdpp := hP.valueFunction_le_integral_add h hts.le hsT
  have hmax' : P.valueFunction s (y s) - φ (s, y s) ≤ P.valueFunction t x - φ (t, x) := by
    simpa [h.apply_initial ht.le] using hQ
  nlinarith [hup c fun _ ↦ le_rfl, mul_pos (sub_pos.2 hts) hε, hmax']

/-- The supersolution inequality: if `φ` is differentiable at `(t, x)` with `t < T` and
`v - φ` has a local minimum there, then `0 ≤ -∂ₜφ(t, x) + H(x, Dₓφ(t, x))`. -/
theorem zero_le_neg_timeFDeriv_add_hamiltonian {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : DifferentiableAt ℝ φ (t, x)) (ht : t < P.T)
    (hmin : IsLocalMin (fun w ↦ P.valueFunction w.1 w.2 - φ w) (t, x)) :
    0 ≤ -timeFDeriv φ t x + P.hamiltonian x (spatialFDeriv φ x t) := by
  obtain ⟨Mf, hMf⟩ := hP.bounded_f
  obtain ⟨Kf, hKf⟩ := hP.lipschitz_f
  obtain ⟨KL, hKL⟩ := hP.lipschitz_L
  set H := P.hamiltonian x (spatialFDeriv φ x t)
  have hx : MapsTo (fun u ↦ (x, u)) P.U (univ ×ˢ P.U) := fun u hu ↦ ⟨mem_univ _, hu⟩
  have hH : ∀ u ∈ P.U, -spatialFDeriv (𝕜 := ℝ) φ x t (P.f x u) - P.L x u ≤ H := fun u hu ↦
    (isGreatest_hamiltonian hP.isCompact_U hP.nonempty_U
      (hP.continuousOn_f.comp (Continuous.prodMk_right x).continuousOn hx)
      (hP.continuousOn_L.comp (Continuous.prodMk_right x).continuousOn hx) _).2
      (mem_image_of_mem _ hu)
  by_contra hlt
  have hε : 0 < (timeFDeriv φ t x - H) / 2 := by linarith
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_forall_isAdmissiblePair_expansion hMf hKf hKL hφ hmin hε
  set s := min (t + δ) ((t + P.T) / 2)
  have hts : t < s := lt_min (by linarith) (by linarith)
  have hsT : s ≤ P.T := (min_le_right _ _).trans (by linarith)
  obtain ⟨α, y, h, hlt'⟩ := hP.exists_integral_add_lt hts.le hsT x
    (mul_pos (sub_pos.2 hts) hε)
  obtain ⟨hQ, hlow, -⟩ := hδs α y h s ⟨hts.le, min_le_left _ _⟩ hsT
  have hmin' : P.valueFunction t x - φ (t, x) ≤ P.valueFunction s (y s) - φ (s, y s) := by
    simpa [h.apply_initial ht.le] using hQ
  nlinarith [hlow (-H) fun r ↦ by linarith [hH _ (h.mem r)], hmin']

end Assumptions

/-- Under the standing assumptions the value function is a viscosity solution of the
Hamilton–Jacobi–Bellman equation `-∂ₜv + H(x, Dₓv) = 0` on `(0, T) × ℝⁿ`. -/
theorem isHamiltonJacobiViscositySolution_valueFunction (hP : P.Assumptions) :
    IsHamiltonJacobiViscositySolution P.hamiltonian (Ioo 0 P.T ×ˢ univ)
      (fun z ↦ P.valueFunction z.1 z.2) where
  le_zero _ hφ z hz hmax :=
    hP.neg_timeFDeriv_add_hamiltonian_le_zero (hφ.differentiable one_ne_zero z) hz.1.2
      (hmax.isLocalMax ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz))
  zero_le _ hφ z hz hmin :=
    hP.zero_le_neg_timeFDeriv_add_hamiltonian (hφ.differentiable one_ne_zero z) hz.1.2
      (hmin.isLocalMin ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz))

end TauCeti.ControlProblem
