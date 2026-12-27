/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Probability.Martingale.QuadraticSums

/-!
# Second moment of the elementary integral against a square-integrable martingale

Let `M` be a martingale with values in a Hilbert space `F`, `V` a simple process with values in
`E` whose intervals `(s, u]` are pairwise disjoint, with heights `v`, and `B` a continuous bilinear
map from `E × F` to an inner product space. If `M t` is square integrable, then

`E‖(V ●[B] M) t‖² ≤ ‖B‖² ∑ E[‖v‖² (‖M (u ∧ t)‖² - ‖M (s ∧ t)‖²)]`,

with equality if `‖B e x‖ = ‖e‖ ‖x‖` for all `e` and `x`, as for real integrands. The sum is the
integral of `‖V‖²` over `(⊥, t] × Ω` for the additive set function that gives the mass
`E[1_A (‖M u‖² - ‖M s‖²)]` to the predictable rectangle `(s, u] × A`. This is the estimate by which
the elementary integral extends to square-integrable predictable integrands.

## Main results

* `TauCeti.SimpleProcess.integral_norm_sq_integral_le`: the inequality.
* `TauCeti.SimpleProcess.integral_norm_sq_integral_eq`: the equality.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §18.
-/

public section

open MeasureTheory Set

namespace TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {M : ι → Ω → F}

/-- The intervals `(s, u]` of a simple process that meet `(⊥, t]`. -/
private def activeIntervals (V : SimpleProcess E 𝓕) (t : ι) : Finset (ι × ι) :=
  V.value.support.filter fun p ↦ p.1 < min p.2 t

private theorem lt_of_mem_activeIntervals {V : SimpleProcess E 𝓕} {t : ι} {p : ι × ι}
    (hp : p ∈ V.activeIntervals t) : p.1 < min p.2 t :=
  (Finset.mem_filter.1 hp).2

/-- Disjoint intervals truncated at `t` are chronologically ordered. -/
private theorem pairwise_activeIntervals {V : SimpleProcess E 𝓕}
    (hV : (V.value.support : Set (ι × ι)).PairwiseDisjoint fun p ↦ Ioc p.1 p.2) (t : ι) :
    (V.activeIntervals t : Set (ι × ι)).Pairwise
      fun p q ↦ min p.2 t ≤ q.1 ∨ min q.2 t ≤ p.1 := by
  intro p hp q hq hpq
  have hp' := lt_of_mem_activeIntervals hp
  have hq' := lt_of_mem_activeIntervals hq
  have h := Ioc_disjoint_Ioc.1
    (hV (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 hpq)
  grind

omit [CompleteSpace F] in
/-- The elementary integral at time `t` is a sum over the intervals that meet `(⊥, t]`. -/
private theorem integral_apply_eq_sum_activeIntervals (V : SimpleProcess E 𝓕) (t : ι) (ω : Ω) :
    (V ●[B] M) t ω = ∑ p ∈ V.activeIntervals t, B (V.value p ω) (M (min p.2 t) ω - M p.1 ω) := by
  rw [integral_apply]
  exact Finset.sum_apply_min_min_eq_sum_filter_lt t
    (f := fun p s u ↦ B (V.value p ω) (M u ω - M s ω)) V.le_of_mem_support_value (by simp)

/-- Reduces a relation `r` between the second moment of the elementary integral and the weighted
sum of increments of `‖M‖²` to the same relation for the sums over the active intervals, given the
hypotheses of the discrete isometry for those intervals. -/
private theorem integral_norm_sq_integral_rel (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hV : (V.value.support : Set (ι × ι)).PairwiseDisjoint fun p ↦ Ioc p.1 p.2) {t : ι}
    (ht : MemLp (M t) 2 P) (r : ℝ → ℝ → Prop)
    (h : (∀ p ∈ V.activeIntervals t, p.1 ≤ min p.2 t) →
      (V.activeIntervals t : Set (ι × ι)).Pairwise
        (fun p q ↦ min p.2 t ≤ q.1 ∨ min q.2 t ≤ p.1) →
      (∀ p ∈ V.activeIntervals t, MemLp (M (min p.2 t)) 2 P) →
      (∀ p ∈ V.activeIntervals t, AEStronglyMeasurable[𝓕 p.1] (V.value p) P) →
      ∀ {C : ℝ}, (∀ p ∈ V.activeIntervals t, ∀ᵐ ω ∂P, ‖V.value p ω‖ ≤ C) →
      r (∫ ω, ‖∑ p ∈ V.activeIntervals t, B (V.value p ω) (M (min p.2 t) ω - M p.1 ω)‖ ^ 2 ∂P)
        (∑ p ∈ V.activeIntervals t,
          ∫ ω, ‖V.value p ω‖ ^ 2 * (‖M (min p.2 t) ω‖ ^ 2 - ‖M p.1 ω‖ ^ 2) ∂P)) :
    r (∫ ω, ‖(V ●[B] M) t ω‖ ^ 2 ∂P) (∑ p ∈ V.value.support,
      ∫ ω, ‖V.value p ω‖ ^ 2 * (‖M (min p.2 t) ω‖ ^ 2 - ‖M (min p.1 t) ω‖ ^ 2) ∂P) := by
  obtain ⟨C, hC⟩ := V.exists_norm_value_le
  rw [Finset.sum_apply_min_min_eq_sum_filter_lt t
    (f := fun p s u ↦ ∫ ω, ‖V.value p ω‖ ^ 2 * (‖M u ω‖ ^ 2 - ‖M s ω‖ ^ 2) ∂P)
    V.le_of_mem_support_value (by simp), ← activeIntervals]
  simp_rw [integral_apply_eq_sum_activeIntervals]
  exact h (fun p hp ↦ (lt_of_mem_activeIntervals hp).le) (pairwise_activeIntervals hV t)
    (fun p _ ↦ hM.memLp_of_le (min_le_right _ _) one_le_two ht)
    (fun p _ ↦ (V.stronglyMeasurable_value p).aestronglyMeasurable)
    (fun p _ ↦ .of_forall (hC p))

/-- **Second moment of the elementary integral.** For a Hilbert-valued martingale `M`, a time `t`
at which `M` is square integrable and a simple process `V` with pairwise disjoint intervals
`(s, u]` and heights `v`,
`E‖(V ●[B] M) t‖² ≤ ‖B‖² ∑ E[‖v‖² (‖M (u ∧ t)‖² - ‖M (s ∧ t)‖²)]`. -/
theorem integral_norm_sq_integral_le (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hV : (V.value.support : Set (ι × ι)).PairwiseDisjoint fun p ↦ Ioc p.1 p.2) {t : ι}
    (ht : MemLp (M t) 2 P) :
    ∫ ω, ‖(V ●[B] M) t ω‖ ^ 2 ∂P ≤ ‖B‖ ^ 2 * ∑ p ∈ V.value.support,
      ∫ ω, ‖V.value p ω‖ ^ 2 * (‖M (min p.2 t) ω‖ ^ 2 - ‖M (min p.1 t) ω‖ ^ 2) ∂P :=
  V.integral_norm_sq_integral_rel hM hV ht (· ≤ ‖B‖ ^ 2 * ·)
    (hM.integral_norm_sq_sum_bilin_sub_le_of_pairwise_disjoint B)

/-- **Isometry of the elementary integral.** If the pairing satisfies `‖B e x‖ = ‖e‖ ‖x‖`, then
for a Hilbert-valued martingale `M`, a time `t` at which `M` is square integrable and a simple
process `V` with pairwise disjoint intervals `(s, u]` and heights `v`,
`E‖(V ●[B] M) t‖² = ∑ E[‖v‖² (‖M (u ∧ t)‖² - ‖M (s ∧ t)‖²)]`. -/
theorem integral_norm_sq_integral_eq (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hV : (V.value.support : Set (ι × ι)).PairwiseDisjoint fun p ↦ Ioc p.1 p.2) {t : ι}
    (ht : MemLp (M t) 2 P) :
    ∫ ω, ‖(V ●[B] M) t ω‖ ^ 2 ∂P = ∑ p ∈ V.value.support,
      ∫ ω, ‖V.value p ω‖ ^ 2 * (‖M (min p.2 t) ω‖ ^ 2 - ‖M (min p.1 t) ω‖ ^ 2) ∂P :=
  V.integral_norm_sq_integral_rel hM hV ht (· = ·)
    (hM.integral_norm_sq_sum_bilin_sub_of_norm_eq_mul_of_pairwise_disjoint hB)

end TauCeti.SimpleProcess
