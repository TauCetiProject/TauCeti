/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.OptimalControl.Basic
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.OptimalControl.Trajectory
import TauCeti.Analysis.OptimalControl.VariationalEquation

/-!
# Needle variations of a control

The needle variation of a control `α` at a time `s`, of width `ε` and value `u`, is the control
equal to `u` on `(s - ε, s]` and to `α` elsewhere. It changes `α` on a set of small measure but by
an arbitrary amount, which is why it detects optimality of `α` among all controls with values in
`U`, not just among those close to `α` uniformly.

Let `(α, y)` be admissible from `(t, x)` and let `y` have the left derivative `f(y s, α s)` at `s`,
which holds at almost every `s` (at every Lebesgue point of `r ↦ f(y r, α r)`). If `y_ε` is the
trajectory of the needle variation from `(t, x)`, then

`y_ε(τ) = y(τ) + ε ξ(τ) + o(ε)` uniformly for `τ ∈ [s, T]`,

where `ξ` solves the variational equation `ξ' = D(y, α) ξ` along `(α, y)` from
`ξ(s) = f(y s, u) - f(y s, α s)`. On `[s - ε, s]` the two trajectories separate by
`ε (f(y s, u) - f(y s, α s)) + o(ε)`; after `s` they follow the same control, and the first-order
expansion of the trajectories in their initial state
(`TauCeti.ControlProblem.IsAdmissiblePair.exists_pos_norm_sub_sub_le`) carries this separation
forward. This is the first-order expansion behind Pontryagin's maximum principle.

The dynamics is assumed globally Lipschitz in the state, uniformly over the control values, and
differentiable in the state on an open set containing the trajectory after `s`.

## Main definitions

* `TauCeti.ControlProblem.needle`: the needle variation of a control.

## Main results

* `TauCeti.ControlProblem.IsAdmissiblePair.exists_pos_norm_sub_sub_smul_le`: the first-order
  expansion `y_ε(τ) = y(τ) + ε ξ(τ) + o(ε)`, uniformly for `τ ∈ [s, T]`.

## References

* L. C. Evans, *An Introduction to Mathematical Optimal Control Theory*, lecture notes, Appendix,
  §§A.2–A.3, Lemmas A.1–A.3 (stated there without the Lebesgue-point condition at `s`).
* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §4.2.
-/

public section

open MeasureTheory Set Function Real
open scoped NNReal

namespace TauCeti.ControlProblem

section Needle

variable {V : Type*} {α : ℝ → V} {s ε r : ℝ} {u : V}

/-- The needle variation of the control `α` at the time `s`, of width `ε` and value `u`: the
control equal to `u` on `(s - ε, s]` and to `α` elsewhere. -/
noncomputable def needle (α : ℝ → V) (s ε : ℝ) (u : V) : ℝ → V :=
  (Ioc (s - ε) s).piecewise (fun _ ↦ u) α

/-- Unfold a needle variation into the piecewise control. -/
theorem needle_def : needle α s ε u = (Ioc (s - ε) s).piecewise (fun _ ↦ u) α := (rfl)

/-- A needle variation takes the value `u` on `(s - ε, s]`. -/
@[simp] theorem needle_apply_of_mem (hr : r ∈ Ioc (s - ε) s) : needle α s ε u r = u := by
  rw [needle_def, piecewise_eq_of_mem _ _ _ hr]

/-- A needle variation agrees with the control outside `(s - ε, s]`. -/
@[simp] theorem needle_apply_of_notMem (hr : r ∉ Ioc (s - ε) s) : needle α s ε u r = α r := by
  rw [needle_def, piecewise_eq_of_notMem _ _ _ hr]

/-- A needle variation of a measurable control is measurable. -/
theorem measurable_needle [MeasurableSpace V] (hα : Measurable α) :
    Measurable (needle α s ε u) := by
  rw [needle_def]
  exact Measurable.piecewise measurableSet_Ioc measurable_const hα

/-- A needle variation, with a value in `U`, of a control with values in `U` has values in `U`. -/
theorem needle_mem {U : Set V} (hα : ∀ r, α r ∈ U) (hu : u ∈ U) (r : ℝ) :
    needle α s ε u r ∈ U := by
  by_cases hr : r ∈ Ioc (s - ε) s
  · rw [needle_apply_of_mem hr]; exact hu
  · rw [needle_apply_of_notMem hr]; exact hα r

/-- A needle variation at `s` agrees with the control at every time after `s`. -/
theorem needle_apply_of_lt (hr : s < r) : needle α s ε u r = α r :=
  needle_apply_of_notMem fun h ↦ hr.not_ge h.2

/-- A needle variation at `s` of width `ε` agrees with the control at every time up to `s - ε`. -/
theorem needle_apply_of_le (hr : r ≤ s - ε) : needle α s ε u r = α r :=
  needle_apply_of_notMem fun h ↦ hr.not_gt h.1

end Needle

variable {n m : ℕ} {P : ControlProblem n m} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
  {α : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
  {O : Set (EuclideanSpace ℝ (Fin n))}
  {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}

namespace IsAdmissiblePair

/-- On the needle: if `f` is `K`-Lipschitz in the state and `z` is the trajectory from `x₀` at
time `s - ε` of the needle variation of width `ε ≥ 0` at `s`, then for every state `w`, the integral
`∫ r in s - ε..s, f(z r, u)` is within `K (‖x₀ - w‖ + ‖f(w, u)‖ ε) exp (K ε) ε` of `ε f(w, u)`. -/
private theorem norm_integral_sub_smul_le (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u))
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ P.U) {s ε : ℝ} (hε : 0 ≤ ε) (hsT : s ≤ P.T)
    {x₀ w : EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin n)}
    (hz : P.IsAdmissiblePair (s - ε) x₀ (needle α s ε u) z) :
    ‖(∫ r in (s - ε)..s, P.f (z r) (needle α s ε u r)) - ε • P.f w u‖ ≤
      K * ((‖x₀ - w‖ + ‖P.f w u‖ * ε) * exp (K * ε)) * ε := by
  have hs : s ∈ Icc (s - ε) P.T := ⟨by linarith, hsT⟩
  have hsub : Icc (s - ε) s ⊆ Icc (s - ε) P.T := Icc_subset_Icc_right hsT
  have hz₀ : z (s - ε) = x₀ := hz.apply_initial (by linarith)
  -- On the needle, `z` moves at speed at most `‖f(w, u)‖ + K ‖z - w‖`, so by Grönwall it stays
  -- within `(‖x₀ - w‖ + ‖f(w, u)‖ ε) exp (K ε)` of `w`.
  have hzr : ∀ r ∈ Icc (s - ε) s,
      ‖z r - w‖ ≤ (‖x₀ - w‖ + ‖P.f w u‖ * ε) * exp (K * ε) := fun r hr ↦ by
    have hgr := TauCeti.norm_le_add_mul_mul_exp_of_eq_add_integral (e := fun r ↦ z r - w)
      (g := fun r ↦ P.f (z r) (needle α s ε u r)) (norm_nonneg (P.f w u)) K.coe_nonneg
      ((hz.continuousOn.mono hsub).sub continuousOn_const)
      (fun q hq ↦ by
        change z q - w = z (s - ε) - w + _
        rw [hz₀, hz.eq_integral q (hsub hq)]
        abel)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun q hq ↦ by
        change ‖P.f (z q) (needle α s ε u q)‖ ≤ _ + K * ‖z q - w‖
        rw [needle_apply_of_mem hq]
        exact (norm_le_norm_add_norm_sub' _ (P.f w u)).trans
          (add_le_add_right ((hK u hu).norm_sub_le _ _) _)) hr
    rw [hz₀] at hgr
    refine hgr.trans ?_
    gcongr <;> linarith [hr.2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s - ε) (b := s)
    (f := fun r ↦ P.f (z r) (needle α s ε u r) - P.f w u)
    (C := K * ((‖x₀ - w‖ + ‖P.f w u‖ * ε) * exp (K * ε)))
    fun r hr ↦ by
      rw [uIoc_of_le (by linarith)] at hr
      rw [needle_apply_of_mem hr]
      exact ((hK u hu).norm_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left (hzr r (Ioc_subset_Icc_self hr)) K.coe_nonneg)
  rwa [intervalIntegral.integral_sub (hz.intervalIntegrable_f ⟨le_rfl, by linarith⟩ hs)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_sub_cancel,
    abs_of_nonneg hε] at this

/-- The trajectory of a needle variation at the needle time: if `f` is `K`-Lipschitz in the
state, and `y` has the left derivative `f(y s, α s)` at `s`, then the trajectory `z` of the needle
variation of width `ε` satisfies
`z s = y s + ε (f(y s, u) - f(y s, α s)) + o(ε)`. -/
private theorem exists_pos_norm_sub_sub_smul_le_of_eq
    (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u)) (h : P.IsAdmissiblePair t x α y) {s : ℝ}
    (hts : t < s) (hsT : s ≤ P.T)
    (hys : HasDerivWithinAt y (P.f (y s) (α s)) (Iic s) s) {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ P.U) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ z, P.IsAdmissiblePair t x (needle α s ε u) z →
      ‖z s - y s - ε • (P.f (y s) u - P.f (y s) (α s))‖ ≤ η * ε := by
  obtain ⟨δ₀, hδ₀, hd⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivWithinAt_iff_isLittleO.1 hys).def (half_pos hη))
  set a := ‖P.f (y s) (α s)‖ + η / 2 + ‖P.f (y s) u‖
  set L := K * a * exp K
  set δ₂ := η / (2 * L + 1)
  have hδ₂ : 0 < δ₂ := by positivity
  refine ⟨min (min δ₀ (s - t)) (min δ₂ 1), by simp [hδ₀, hts, hδ₂], fun ε hε z hz ↦ ?_⟩
  obtain ⟨hε0, hεδ⟩ := hε
  simp only [lt_min_iff] at hεδ
  obtain ⟨⟨hεδ₀, hεs⟩, hεδ₂, hε1⟩ := hεδ
  have hse : t ≤ s - ε := by linarith
  -- Before the needle the two trajectories agree.
  have hagree : y (s - ε) = z (s - ε) :=
    eqOn_of_isAdmissiblePair_of_ae_eq hK h hz (by linarith)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ (needle_apply_of_le hr.2).symm)
      ⟨hse, le_rfl⟩
  have hzs := (hz.restrict hse).eq_integral s ⟨by linarith, hsT⟩
  have hI := norm_integral_sub_smul_le hK hu hε0.le hsT (w := y s) (hz.restrict hse)
  -- `y` is differentiable from the left at `s`.
  have hY : ‖y (s - ε) - y s - (s - ε - s) • P.f (y s) (α s)‖ ≤ η / 2 * ‖s - ε - s‖ :=
    hd ⟨by simpa [Real.dist_eq, abs_of_pos hε0] using hεδ₀, by simp [hε0.le]⟩
  rw [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg hε0.le, neg_smul] at hY
  -- So `y (s - ε)`, where the needle starts, is within `(‖f(y s, α s)‖ + η / 2) ε` of `y s`.
  have hys' : ‖z (s - ε) - y s‖ + ‖P.f (y s) u‖ * ε ≤ a * ε := by
    have := norm_le_norm_sub_add (y (s - ε) - y s) (-(ε • P.f (y s) (α s)))
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hε0.le] at this
    rw [← hagree]
    simp only [a]
    linarith
  have hKMε : K * ((‖z (s - ε) - y s‖ + ‖P.f (y s) u‖ * ε) * exp (K * ε)) ≤ η / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεδ₂
    calc K * ((‖z (s - ε) - y s‖ + ‖P.f (y s) u‖ * ε) * exp (K * ε)) ≤ K * (a * ε * exp K) := by
          gcongr
          exact mul_le_of_le_one_right K.coe_nonneg hε1.le
      _ = L * ε := by ring
      _ ≤ η / 2 := by nlinarith
  calc ‖z s - y s - ε • (P.f (y s) u - P.f (y s) (α s))‖ =
        ‖((∫ r in (s - ε)..s, P.f (z r) (needle α s ε u r)) - ε • P.f (y s) u) +
          (y (s - ε) - y s - -(ε • P.f (y s) (α s)))‖ := by
        rw [hzs, ← hagree, smul_sub]
        congr 1
        abel
    _ ≤ K * ((‖z (s - ε) - y s‖ + ‖P.f (y s) u‖ * ε) * exp (K * ε)) * ε + η / 2 * ε :=
        (norm_add_le _ _).trans (add_le_add hI hY)
    _ ≤ η / 2 * ε + η / 2 * ε := by gcongr
    _ = η * ε := by ring

/-- **The first-order expansion of a needle variation.** Let `U` be compact, let `f(·, u)` be
`K`-Lipschitz for every `u ∈ U`, and let it have derivative `D(x, u)` at every point `x` of an open
set `O`, with `D` continuous on `O × U`. Let `(α, y)` be admissible from `(t, x)`, let
`t < s ≤ T` be a time at which `y` has the left derivative `f(y s, α s)`, with the trajectory in
`O` on `[s, T]`, and let `u ∈ U`. Let `ξ` be the solution of the variational equation along
`(α, y)` from `ξ(s) = f(y s, u) - f(y s, α s)`. Then the trajectory `z` of the needle
variation of `α` at `s` of width `ε` and value `u` satisfies `z τ = y τ + ε ξ τ + o(ε)` uniformly
for `τ ∈ [s, T]`: for every `η > 0` there is `δ > 0` such that `‖z τ - y τ - ε ξ τ‖ ≤ η ε` for all
`ε ∈ (0, δ)` and `τ ∈ [s, T]`. -/
theorem exists_pos_norm_sub_sub_smul_le (hU : IsCompact P.U)
    (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u)) (hO : IsOpen O)
    (hfD : ∀ u ∈ P.U, ∀ x ∈ O, HasFDerivAt (fun x ↦ P.f x u) (D x u) x)
    (hD : ContinuousOn (uncurry D) (O ×ˢ P.U)) (h : P.IsAdmissiblePair t x α y)
    {s : ℝ} (hyO : MapsTo y (Icc s P.T) O) (hts : t < s) (hsT : s ≤ P.T)
    (hys : HasDerivWithinAt y (P.f (y s) (α s)) (Iic s) s) {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ P.U) {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξc : ContinuousOn ξ (Icc s P.T))
    (hξ : ∀ τ ∈ Icc s P.T,
      ξ τ = P.f (y s) u - P.f (y s) (α s) + ∫ r in s..τ, D (y r) (α r) (ξ r))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ z, P.IsAdmissiblePair t x (needle α s ε u) z →
      ∀ τ ∈ Icc s P.T, ‖z τ - y τ - ε • ξ τ‖ ≤ η * ε := by
  set v := P.f (y s) u - P.f (y s) (α s)
  set C := exp (K * (P.T - s))
  have hC : 0 < C := exp_pos _
  set η₁ := η / (2 * (‖v‖ + 1))
  set η₂ := min 1 (η / (2 * C))
  -- After `s` the needle trajectory is a trajectory of `α` from a nearby state.
  obtain ⟨δ₁, hδ₁, hvar⟩ := (h.restrict hts.le).exists_pos_norm_sub_sub_le hU hK hO hfD hD
    hyO (ε := η₁) (by positivity)
  -- At `s` the needle trajectory is `y s + ε v + o(ε)`.
  obtain ⟨δ₂, hδ₂, hat⟩ := h.exists_pos_norm_sub_sub_smul_le_of_eq hK hts hsT hys hu
    (η := η₂) (by positivity)
  refine ⟨min δ₂ (δ₁ / (‖v‖ + 1)), by positivity, fun ε hε z hz τ hτ ↦ ?_⟩
  obtain ⟨hε0, hεδ⟩ := hε
  simp only [lt_min_iff] at hεδ
  have hw := hat ε ⟨hε0, hεδ.1⟩ z hz
  have hη₂ : η₂ ≤ 1 := min_le_left _ _
  have hwn : ‖z s - y s‖ ≤ (‖v‖ + 1) * ε :=
    calc ‖z s - y s‖ ≤ ‖z s - y s - ε • v‖ + ‖ε • v‖ := norm_le_norm_sub_add _ _
      _ ≤ η₂ * ε + ε * ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg hε0.le]; exact add_le_add hw le_rfl
      _ ≤ (‖v‖ + 1) * ε := by nlinarith
  have hlt : ‖z s - y s‖ < δ₁ :=
    hwn.trans_lt (by rw [lt_div_iff₀ (by positivity)] at hεδ; linarith [hεδ.2])
  have hz' : P.IsAdmissiblePair s (z s) α z := (hz.restrict hts.le).congr_control h.measurable
    h.mem (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ needle_apply_of_lt hr.1)
  have hξε : ∀ τ ∈ Icc s P.T,
      (ε • ξ) τ = ε • v + ∫ r in s..τ, D (y r) (α r) ((ε • ξ) r) := fun τ hτ ↦ by
    simp only [Pi.smul_apply, map_smul, intervalIntegral.integral_smul, hξ τ hτ, smul_add]
  have key := hvar (z s) z hlt hz' (ε • v) (ε • ξ) (hξc.const_smul ε) hξε τ hτ
  simp only [Pi.smul_apply] at key
  have hexp : exp (K * (τ - s)) ≤ C :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) K.coe_nonneg)
  have hCη₂ : C * η₂ ≤ η / 2 := by
    calc C * η₂ ≤ C * (η / (2 * C)) := by gcongr; exact min_le_right _ _
      _ = η / 2 := by field_simp
  have hη₁ : η₁ * (‖v‖ + 1) = η / 2 := by simp only [η₁]; field_simp
  calc ‖z τ - y τ - ε • ξ τ‖ ≤ exp (K * (τ - s)) * ‖z s - y s - ε • v‖ + η₁ * ‖z s - y s‖ := key
    _ ≤ C * (η₂ * ε) + η₁ * ((‖v‖ + 1) * ε) := by gcongr
    _ = C * η₂ * ε + η₁ * (‖v‖ + 1) * ε := by ring
    _ ≤ η / 2 * ε + η / 2 * ε := by rw [hη₁]; gcongr
    _ = η * ε := by ring

end IsAdmissiblePair

end TauCeti.ControlProblem
