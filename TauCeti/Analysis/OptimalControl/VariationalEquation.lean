/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.OptimalControl.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.OptimalControl.Trajectory
import TauCeti.MeasureTheory.Integral.CompactControl

/-!
# The variational equation along a controlled trajectory

Let `(α, y)` be an admissible pair from `(t, x)` and suppose that, near the trajectory, the
dynamics `f(·, u)` is differentiable in the state with derivative `D(x, u)`, jointly continuous in
`(x, u)`. The *variational equation* along `(α, y)` is the linear equation
`ξ' = D(y s, α s) ξ`, in Carathéodory's integral form
`ξ s = v + ∫ r in t..s, D(y r, α r) (ξ r)` on `[t, T]`. Its coefficient is only measurable in
time, because the control is.

This file shows that the variational equation has a solution from every initial vector `v`, and
that it is the first-order expansion of the trajectories in their initial state: if `(α, z)` is
admissible from `(t, x')`, then
`‖z s - y s - ξ s‖ ≤ e^(K (s - t)) ‖x' - x - v‖ + o(‖x' - x‖)` uniformly in `s ∈ [t, T]`. With
`v = x' - x` this says that the trajectory is differentiable in its initial state, with derivative
the solution operator of the variational equation. The variational equation propagates needle
variations of the control in Pontryagin's maximum principle.

The dynamics is assumed globally Lipschitz in the state, uniformly over the control values, so
that the trajectories from nearby initial states stay close; differentiability is only needed on
an open set `O` containing the trajectory.

## Main results

* `TauCeti.ControlProblem.IsAdmissiblePair.exists_continuousOn_forall_mem_Icc_eq_add_integral`:
  the variational equation has a solution from every initial vector.
* `TauCeti.ControlProblem.IsAdmissiblePair.exists_pos_norm_sub_sub_le`: the first-order expansion
  of the trajectories in their initial state.

## References

* L. C. Evans, *An Introduction to Mathematical Optimal Control Theory*, lecture notes, Appendix,
  §A.2.
* P. Hartman, *Ordinary Differential Equations*, 2nd ed., Chapter V, Theorem 3.1 (for vector
  fields continuous in time).
-/

public section

open MeasureTheory Set Function Real
open scoped NNReal

namespace TauCeti.ControlProblem

variable {n m : ℕ} {P : ControlProblem n m} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
  {α : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
  {O : Set (EuclideanSpace ℝ (Fin n))}
  {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}

namespace IsAdmissiblePair

/-- **The variational equation has a solution.** Let `U` be compact and let `D` be continuous on
`O × U`, for a set `O` containing the trajectory of the admissible pair `(α, y)` on `[t, T]`. Then
for every `v` there is a curve `ξ`, continuous on `[t, T]`, with
`ξ s = v + ∫ r in t..s, D (y r) (α r) (ξ r)` for every `s ∈ [t, T]`. -/
theorem exists_continuousOn_forall_mem_Icc_eq_add_integral (hU : IsCompact P.U)
    (hD : ContinuousOn (uncurry D) (O ×ˢ P.U)) (h : P.IsAdmissiblePair t x α y)
    (hyO : MapsTo y (Icc t P.T) O) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn ξ (Icc t P.T) ∧
      ∀ s ∈ Icc t P.T, ξ s = v + ∫ r in t..s, D (y r) (α r) (ξ r) := by
  rcases lt_or_ge P.T t with hTt | ht
  · exact ⟨0, by simp [Icc_eq_empty_of_lt hTt]⟩
  obtain ⟨ξ, hξ, hξe⟩ := exists_continuousOn_forall_mem_Icc_eq_picard (F := fun _ ↦ 0)
    ⟨le_rfl, ht⟩
    (integrableOn_Icc_apply_apply_of_mapsTo hU hD h.measurable h.mem h.continuousOn hyO)
    integrableOn_zero v
  exact ⟨ξ, hξ, fun s hs ↦ by simpa [ODE.picard_apply] using hξe s hs⟩

/-- The error `z - y - ξ` of the first-order expansion solves `e s = e t + ∫ r in t..s, g r`,
where `g = f(z, α) - f(y, α) - D(y, α) ξ` is the defect of the linearization along the two
trajectories. -/
private theorem sub_sub_eq_add_integral (hU : IsCompact P.U)
    (hD : ContinuousOn (uncurry D) (O ×ˢ P.U)) (h : P.IsAdmissiblePair t x α y)
    (hyO : MapsTo y (Icc t P.T) O) {x' v : EuclideanSpace ℝ (Fin n)}
    {z ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hz : P.IsAdmissiblePair t x' α z)
    (hξc : ContinuousOn ξ (Icc t P.T))
    (hξ : ∀ s ∈ Icc t P.T, ξ s = v + ∫ r in t..s, D (y r) (α r) (ξ r)) {s : ℝ}
    (hs : s ∈ Icc t P.T) :
    z s - y s - ξ s = x' - x - v +
      ∫ r in t..s, (P.f (z r) (α r) - P.f (y r) (α r) - D (y r) (α r) (ξ r)) := by
  have ht : t ∈ Icc t P.T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hDξ : IntervalIntegrable (fun r ↦ D (y r) (α r) (ξ r)) volume t s := by
    have := integrableOn_Icc_clm_apply_add (F := fun _ ↦ 0)
      (integrableOn_Icc_apply_apply_of_mapsTo hU hD h.measurable h.mem h.continuousOn hyO)
      integrableOn_zero hξc
    simp only [add_zero] at this
    exact (this.mono_set (uIcc_subset_Icc ht hs)).intervalIntegrable
  rw [hz.eq_integral s hs, h.eq_integral s hs, hξ s hs, intervalIntegral.integral_sub
    ((hz.intervalIntegrable_f ht hs).sub (h.intervalIntegrable_f ht hs)) hDξ,
    intervalIntegral.integral_sub (hz.intervalIntegrable_f ht hs) (h.intervalIntegrable_f ht hs)]
  abel

/-- Grönwall's inequality for the error `z - y - ξ` of the first-order expansion: if the defect
`f(z, α) - f(y, α) - D(y, α) ξ` is at most `c + K ‖z - y - ξ‖` on `(t, T]`, then
`‖z s - y s - ξ s‖ ≤ (‖x' - x - v‖ + c (s - t)) e^(K (s - t))` on `[t, T]`. -/
private theorem norm_sub_sub_le (hU : IsCompact P.U)
    (hD : ContinuousOn (uncurry D) (O ×ˢ P.U)) (h : P.IsAdmissiblePair t x α y)
    (hyO : MapsTo y (Icc t P.T) O) {x' v : EuclideanSpace ℝ (Fin n)}
    {z ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hz : P.IsAdmissiblePair t x' α z)
    (hξc : ContinuousOn ξ (Icc t P.T))
    (hξ : ∀ s ∈ Icc t P.T, ξ s = v + ∫ r in t..s, D (y r) (α r) (ξ r)) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ r ∈ Ioc t P.T, ‖P.f (z r) (α r) - P.f (y r) (α r) - D (y r) (α r) (ξ r)‖ ≤
      c + K * ‖z r - y r - ξ r‖) {s : ℝ} (hs : s ∈ Icc t P.T) :
    ‖z s - y s - ξ s‖ ≤ (‖x' - x - v‖ + c * (s - t)) * exp (K * (s - t)) := by
  have ht : t ∈ Icc t P.T := ⟨le_rfl, hs.1.trans hs.2⟩
  have he := fun {r : ℝ} (hr : r ∈ Icc t P.T) ↦ sub_sub_eq_add_integral hU hD h hyO hz hξc hξ hr
  have key := norm_le_add_mul_mul_exp_of_eq_add_integral (e := fun r ↦ z r - y r - ξ r) hc
    K.coe_nonneg ((hz.continuousOn.sub h.continuousOn).sub hξc)
    (fun r hr ↦ by rw [he hr, he ht, intervalIntegral.integral_same, add_zero])
    (ae_restrict_of_forall_mem measurableSet_Ioc hg) hs
  rwa [he ht, intervalIntegral.integral_same, add_zero] at key

/-- **Trajectories are differentiable in their initial state.** Let `U` be compact, let `f(·, u)`
be `K`-Lipschitz for every `u ∈ U`, and let `f(·, u)` have derivative `D(x, u)` at every point `x`
of an open set `O`, with `D` continuous on `O × U`. Let `(α, y)` be an admissible pair from
`(t, x)` whose trajectory stays in `O` on `[t, T]`. Then for every `ε > 0` there is `δ > 0` such
that, whenever `‖x' - x‖ < δ`, `(α, z)` is admissible from `(t, x')` and `ξ` is a solution of the
variational equation `ξ s = v + ∫ r in t..s, D (y r) (α r) (ξ r)` continuous on `[t, T]`,
`‖z s - y s - ξ s‖ ≤ e^(K (s - t)) ‖x' - x - v‖ + ε ‖x' - x‖` for every `s ∈ [t, T]`. -/
theorem exists_pos_norm_sub_sub_le (hU : IsCompact P.U)
    (hK : ∀ u ∈ P.U, LipschitzWith K (fun x ↦ P.f x u)) (hO : IsOpen O)
    (hfD : ∀ u ∈ P.U, ∀ x ∈ O, HasFDerivAt (fun x ↦ P.f x u) (D x u) x)
    (hD : ContinuousOn (uncurry D) (O ×ˢ P.U)) (h : P.IsAdmissiblePair t x α y)
    (hyO : MapsTo y (Icc t P.T) O) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x' z, ‖x' - x‖ < δ → P.IsAdmissiblePair t x' α z →
      ∀ v ξ, ContinuousOn ξ (Icc t P.T) →
        (∀ s ∈ Icc t P.T, ξ s = v + ∫ r in t..s, D (y r) (α r) (ξ r)) →
        ∀ s ∈ Icc t P.T,
          ‖z s - y s - ξ s‖ ≤ exp (K * (s - t)) * ‖x' - x - v‖ + ε * ‖x' - x‖ := by
  set C := exp (K * (P.T - t))
  have hC : 0 < C := exp_pos _
  set B := C * C * |P.T - t|
  set η := ε / (B + 1)
  have hη : 0 < η := by positivity
  have hηB : η * B ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- A first-order remainder estimate for `f(·, u)` uniform near the trajectory and over `U`.
  obtain ⟨δ₁, hδ₁, hrem⟩ := (isCompact_Icc.image_of_continuousOn
    h.continuousOn).exists_pos_norm_image_sub_sub_le_of_hasFDerivAt hU hO
      (image_subset_iff.2 hyO) hfD hD hη
  refine ⟨δ₁ / C, div_pos hδ₁ hC, fun x' z hx' hz v ξ hξc hξ s hs ↦ ?_⟩
  -- The two trajectories stay within `C ‖x' - x‖ < δ₁` of each other.
  have hzy : ∀ r ∈ Icc t P.T, ‖z r - y r‖ ≤ C * ‖x' - x‖ := fun r hr ↦
    (hz.norm_sub_le_exp_mul hK h hr).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.2]) K.coe_nonneg)) (norm_nonneg _))
  -- So the defect of the linearization is at most `η C ‖x' - x‖ + K ‖z - y - ξ‖`.
  have hg : ∀ r ∈ Ioc t P.T, ‖P.f (z r) (α r) - P.f (y r) (α r) - D (y r) (α r) (ξ r)‖ ≤
      η * C * ‖x' - x‖ + K * ‖z r - y r - ξ r‖ := by
    intro r hr
    have hr' : r ∈ Icc t P.T := Ioc_subset_Icc_self hr
    have hR := hrem (y r) (mem_image_of_mem y hr') (α r) (h.mem r) (z r)
      ((hzy r hr').trans_lt (by rwa [lt_div_iff₀ hC, mul_comm] at hx'))
    have hDK : ‖D (y r) (α r)‖ ≤ K :=
      (hfD _ (h.mem r) _ (hyO hr')).le_of_lipschitz (hK _ (h.mem r))
    have hηC := mul_le_mul_of_nonneg_left (hzy r hr') hη.le
    rw [← mul_assoc] at hηC
    calc _ = ‖(P.f (z r) (α r) - P.f (y r) (α r) - D (y r) (α r) (z r - y r)) +
          D (y r) (α r) (z r - y r - ξ r)‖ := by
          congr 1
          simp only [map_sub]
          abel
      _ ≤ η * ‖z r - y r‖ + K * ‖z r - y r - ξ r‖ :=
          (norm_add_le _ _).trans (add_le_add hR ((D _ _).le_of_opNorm_le hDK _))
      _ ≤ _ := by linarith
  refine (norm_sub_sub_le hU hD h hyO hz hξc hξ (by positivity) hg hs).trans ?_
  have hTt : 0 ≤ P.T - t := sub_nonneg.2 (hs.1.trans hs.2)
  have hst : s - t ≤ |P.T - t| := by rw [abs_of_nonneg hTt]; linarith [hs.2]
  have hexp : exp (K * (s - t)) ≤ C :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) K.coe_nonneg)
  have hε' : η * C * (s - t) * exp (K * (s - t)) ≤ ε :=
    calc η * C * (s - t) * exp (K * (s - t)) ≤ η * C * |P.T - t| * C := by
          gcongr
      _ = η * B := by ring
      _ ≤ ε := hηB
  nlinarith [norm_nonneg (x' - x), norm_nonneg (x' - x - v), exp_pos (K * (s - t))]

end IsAdmissiblePair

end TauCeti.ControlProblem
