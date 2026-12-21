/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Probability.Martingale.Basic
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

/-- A sum over the intervals of a simple process of terms that vanish on the intervals truncated
to a point only involves the intervals that meet `(⊥, t]`, and there `min p.1 t = p.1`. -/
private theorem sum_support_eq_sum_activeIntervals {A : Type*} [AddCommMonoid A]
    (V : SimpleProcess E 𝓕) (t : ι) {f : ι × ι → ι → ι → A} (hf : ∀ p s, f p s s = 0) :
    ∑ p ∈ V.value.support, f p (min p.1 t) (min p.2 t) =
      ∑ p ∈ V.activeIntervals t, f p p.1 (min p.2 t) := by
  rw [activeIntervals, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  split_ifs with h
  · rw [min_eq_left (h.le.trans (min_le_right _ _))]
  · rw [le_antisymm (min_le_min_right t (V.le_of_mem_support_value p hp))
      (le_min (not_lt.1 h) (min_le_right _ _)), hf]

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
  exact V.sum_support_eq_sum_activeIntervals t
    (f := fun p s u ↦ B (V.value p ω) (M u ω - M s ω)) (by simp)

/-- **Second moment of the elementary integral.** For a Hilbert-valued martingale `M`, a time `t`
at which `M` is square integrable and a simple process `V` with pairwise disjoint intervals
`(s, u]` and heights `v`,
`E‖(V ●[B] M) t‖² ≤ ‖B‖² ∑ E[‖v‖² (‖M (u ∧ t)‖² - ‖M (s ∧ t)‖²)]`. -/
theorem integral_norm_sq_integral_le (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hV : (V.value.support : Set (ι × ι)).PairwiseDisjoint fun p ↦ Ioc p.1 p.2) {t : ι}
    (ht : MemLp (M t) 2 P) :
    ∫ ω, ‖(V ●[B] M) t ω‖ ^ 2 ∂P ≤ ‖B‖ ^ 2 * ∑ p ∈ V.value.support,
      ∫ ω, ‖V.value p ω‖ ^ 2 * (‖M (min p.2 t) ω‖ ^ 2 - ‖M (min p.1 t) ω‖ ^ 2) ∂P := by
  obtain ⟨C, hC⟩ := V.exists_norm_value_le
  rw [V.sum_support_eq_sum_activeIntervals t
    (f := fun p s u ↦ ∫ ω, ‖V.value p ω‖ ^ 2 * (‖M u ω‖ ^ 2 - ‖M s ω‖ ^ 2) ∂P) (by simp)]
  simp_rw [integral_apply_eq_sum_activeIntervals]
  exact hM.integral_norm_sq_sum_bilin_sub_le B
    (fun p hp ↦ (lt_of_mem_activeIntervals hp).le) (pairwise_activeIntervals hV t)
    (fun p _ ↦ hM.memLp_of_le (min_le_right _ _) one_le_two ht)
    (fun p _ ↦ (V.stronglyMeasurable_value p).aestronglyMeasurable)
    (fun p _ ↦ .of_forall (hC p))

/-- **Isometry of the elementary integral.** If the pairing satisfies `‖B e x‖ = ‖e‖ ‖x‖`, then
for a Hilbert-valued martingale `M`, a time `t` at which `M` is square integrable and a simple
process `V` with pairwise disjoint intervals `(s, u]` and heights `v`,
`E‖(V ●[B] M) t‖² = ∑ E[‖v‖² (‖M (u ∧ t)‖² - ‖M (s ∧ t)‖²)]`. -/
theorem integral_norm_sq_integral_eq (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hV : (V.value.support : Set (ι × ι)).PairwiseDisjoint fun p ↦ Ioc p.1 p.2) {t : ι}
    (ht : MemLp (M t) 2 P) :
    ∫ ω, ‖(V ●[B] M) t ω‖ ^ 2 ∂P = ∑ p ∈ V.value.support,
      ∫ ω, ‖V.value p ω‖ ^ 2 * (‖M (min p.2 t) ω‖ ^ 2 - ‖M (min p.1 t) ω‖ ^ 2) ∂P := by
  obtain ⟨C, hC⟩ := V.exists_norm_value_le
  rw [V.sum_support_eq_sum_activeIntervals t
    (f := fun p s u ↦ ∫ ω, ‖V.value p ω‖ ^ 2 * (‖M u ω‖ ^ 2 - ‖M s ω‖ ^ 2) ∂P) (by simp)]
  simp_rw [integral_apply_eq_sum_activeIntervals]
  exact hM.integral_norm_sq_sum_bilin_sub_eq hB
    (fun p hp ↦ (lt_of_mem_activeIntervals hp).le) (pairwise_activeIntervals hV t)
    (fun p _ ↦ hM.memLp_of_le (min_le_right _ _) one_le_two ht)
    (fun p _ ↦ (V.stronglyMeasurable_value p).aestronglyMeasurable)
    (fun p _ ↦ .of_forall (hC p))

end TauCeti.SimpleProcess
