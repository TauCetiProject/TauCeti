/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.RingTheory.AlgebraicIndependent.Topological

/-!
# The radius of an element over a subfield

For a `K`-algebra `M` with a metric, the *radius* of `t ∈ M` over `K` is its distance
`r_K(t) = inf_c dist t c` to the set of elements `c` of `M` algebraic over `K`
(`TauCeti.algebraicRadius`). It vanishes exactly when `t` lies in the closure of the algebraic
elements, so for a complete algebraically closed `M` exactly when `t` lies in the completed
algebraic closure of `K` in `M`. Its positivity is the topological algebraic independence of
`{t}`.

In an algebraically closed ultrametric normed field `M`, a polynomial over `K` factors into
linear factors `X - c` with `c` algebraic over `K`. If `‖t' - t‖ < r_K(t)`, then
`‖t' - c‖ = ‖t - c‖` for all such `c`, and the ultrametric inequality gives, for every
`p ∈ K[X]`,
`‖p(t') - p(t)‖ ≤ ‖t' - t‖ / r_K(t) * ‖p(t)‖` and `‖p(t')‖ = ‖p(t)‖`.
These estimates are the input to Temkin's primitive perturbation, which identifies the completions
of `K(t)` and `K(t')`.

## Main declarations

* `TauCeti.algebraicRadius K t`: the distance from `t` to the elements algebraic over `K`.
* `TauCeti.algebraicRadius_eq_zero_iff`: the radius vanishes if and only if `t` is in the closure
  of the elements algebraic over `K`.
* `TauCeti.algebraicRadius_pos_iff_isTopAlgIndependent_singleton`: the radius is positive if and
  only if `{t}` is topologically algebraically independent over `K`.
* `TauCeti.algebraicRadius_eq_of_dist_lt`: in an ultrametric space, moving `t` by less than its
  radius does not change the radius.
* `TauCeti.norm_aeval_sub_aeval_le`: the perturbation estimate
  `‖p(t') - p(t)‖ ≤ ‖t' - t‖ / r_K(t) * ‖p(t)‖`.
* `TauCeti.norm_aeval_eq_of_norm_sub_lt`: `‖p(t')‖ = ‖p(t)‖` when `‖t' - t‖ < r_K(t)`.

## References

* M. Temkin, *Topological transcendence degree*, J. Algebra 568 (2021), §§3.1.1–3.1.3.
* M. Temkin, *Stable modification of relative curves*, J. Algebraic Geom. 19 (2010), Lemma 6.3.2.
-/

public section

open Polynomial Metric

namespace TauCeti

section Metric

variable (K : Type*) {M : Type*} [CommRing K] [Ring M] [Algebra K M] [PseudoMetricSpace M]

/-- The radius `r_K(t)` of `t` over `K`: the distance from `t` to the set of elements of `M`
algebraic over `K`. It vanishes exactly on the closure of the algebraic elements
(`TauCeti.algebraicRadius_eq_zero_iff`). -/
noncomputable def algebraicRadius (t : M) : ℝ :=
  infDist t {c : M | IsAlgebraic K c}

variable {K} {t t' c : M}

theorem algebraicRadius_def : algebraicRadius K t = infDist t {c : M | IsAlgebraic K c} :=
  (rfl)

theorem algebraicRadius_nonneg : 0 ≤ algebraicRadius K t :=
  infDist_nonneg

theorem algebraicRadius_le_dist (hc : IsAlgebraic K c) : algebraicRadius K t ≤ dist t c :=
  infDist_le_dist_of_mem hc

theorem algebraicRadius_eq_zero_of_isAlgebraic (ht : IsAlgebraic K t) : algebraicRadius K t = 0 :=
  infDist_zero_of_mem ht

theorem transcendental_of_algebraicRadius_pos (h : 0 < algebraicRadius K t) : Transcendental K t :=
  fun ht ↦ h.ne' (algebraicRadius_eq_zero_of_isAlgebraic ht)

variable [Nontrivial K]

theorem le_algebraicRadius_iff {r : ℝ} :
    r ≤ algebraicRadius K t ↔ ∀ c : M, IsAlgebraic K c → r ≤ dist t c :=
  le_infDist ⟨0, isAlgebraic_zero⟩

/-- The radius of `t` over `K` vanishes if and only if `t` is in the closure of the elements
algebraic over `K`. -/
theorem algebraicRadius_eq_zero_iff :
    algebraicRadius K t = 0 ↔ t ∈ closure {c : M | IsAlgebraic K c} :=
  (mem_closure_iff_infDist_zero ⟨0, isAlgebraic_zero⟩).symm

theorem algebraicRadius_pos_iff :
    0 < algebraicRadius K t ↔ t ∉ closure {c : M | IsAlgebraic K c} := by
  rw [algebraicRadius_nonneg.lt_iff_ne', Ne, algebraicRadius_eq_zero_iff]

variable [IsUltrametricDist M]

/-- In an ultrametric space, moving `t` by less than its radius over `K` does not change the
radius: every algebraic `c` is then at the same distance from `t'` as from `t`. -/
theorem algebraicRadius_eq_of_dist_lt (h : dist t' t < algebraicRadius K t) :
    algebraicRadius K t' = algebraicRadius K t := by
  have hdist {c : M} (hc : IsAlgebraic K c) : dist t' c = dist t c := by
    have hlt := h.trans_le (algebraicRadius_le_dist hc)
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist t' t c hlt.ne, max_eq_right hlt.le]
  refine le_antisymm (le_algebraicRadius_iff.mpr fun c hc ↦ ?_)
    (le_algebraicRadius_iff.mpr fun c hc ↦ ?_)
  · exact (algebraicRadius_le_dist hc).trans (hdist hc).le
  · exact (algebraicRadius_le_dist hc).trans (hdist hc).ge

end Metric

/-- The radius of `t` over `K` is positive if and only if `{t}` is topologically algebraically
independent over `K`. -/
theorem algebraicRadius_pos_iff_isTopAlgIndependent_singleton {K M : Type*} [Field K] [Field M]
    [Algebra K M] [PseudoMetricSpace M] {t : M} :
    0 < algebraicRadius K t ↔ IsTopAlgIndependent K {t} := by
  rw [algebraicRadius_pos_iff, isTopAlgIndependent_singleton_iff]

section Normed

variable {K M : Type*} [CommRing K] [NormedField M] [IsUltrametricDist M] [Algebra K M] {t t' : M}

/-- If every element of the multiset `s` is at distance at least `r` from `t` and
`‖t' - t‖ < r`, then the products of the `t' - c` and of the `t - c` over `c ∈ s` differ by at
most `‖t' - t‖ / r` times the norm of the second. -/
private theorem norm_prod_sub_prod_le {r : ℝ} (h : ‖t' - t‖ < r) (s : Multiset M)
    (hs : ∀ c ∈ s, r ≤ ‖t - c‖) :
    ‖(s.map (t' - ·)).prod - (s.map (t - ·)).prod‖ ≤ ‖t' - t‖ / r * ‖(s.map (t - ·)).prod‖ := by
  have hr : 0 < r := (norm_nonneg _).trans_lt h
  induction s using Multiset.induction_on with
  | empty => simpa using div_nonneg (norm_nonneg _) hr.le
  | cons a s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    have ha : ‖t' - a‖ = ‖t - a‖ := by
      have hlt : ‖t' - t‖ < ‖t - a‖ := h.trans_le hs.1
      rw [show t' - a = (t' - t) + (t - a) by abel,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]
    set P' := (s.map (t' - ·)).prod
    set P := (s.map (t - ·)).prod
    -- `(t' - a) P' - (t - a) P = (t' - a) (P' - P) + (t' - t) P`, and both terms are small.
    have hsplit : (t' - a) * P' - (t - a) * P = (t' - a) * (P' - P) + (t' - t) * P := by ring
    have h₁ : ‖(t' - a) * (P' - P)‖ ≤ ‖t' - t‖ / r * ‖(t - a) * P‖ := by
      rw [norm_mul, norm_mul, ha, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih hs.2) (norm_nonneg _)
    have h₂ : ‖(t' - t) * P‖ ≤ ‖t' - t‖ / r * ‖(t - a) * P‖ := by
      rw [norm_mul, norm_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      exact mul_le_mul_of_nonneg_left hs.1 (norm_nonneg _)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁ h₂)

variable [IsAlgClosed M]

/-- The perturbation estimate: if `‖t' - t‖ < r_K(t)`, then for every polynomial `p` over `K`,
`‖p(t') - p(t)‖ ≤ ‖t' - t‖ / r_K(t) * ‖p(t)‖`. -/
theorem norm_aeval_sub_aeval_le (h : ‖t' - t‖ < algebraicRadius K t) (p : K[X]) :
    ‖aeval t' p - aeval t p‖ ≤ ‖t' - t‖ / algebraicRadius K t * ‖aeval t p‖ := by
  set q := p.map (algebraMap K M)
  rcases eq_or_ne q 0 with hq | hq
  · simp [← eval_map_algebraMap, q, hq]
  have hroots : ∀ c ∈ q.roots, algebraicRadius K t ≤ ‖t - c‖ := fun c hc ↦ by
    rw [← dist_eq_norm]
    refine algebraicRadius_le_dist ⟨p, fun hp ↦ hq (by simp [q, hp]), ?_⟩
    rw [← eval_map_algebraMap]
    exact ((mem_roots hq).mp hc).eq_zero
  have hs := IsAlgClosed.splits q
  rw [← eval_map_algebraMap, ← eval_map_algebraMap, hs.eval_eq_prod_roots,
    hs.eval_eq_prod_roots, ← mul_sub, norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_prod_sub_prod_le h _ hroots) (norm_nonneg _)

/-- If `‖t' - t‖ < r_K(t)`, then `t ↦ t'` preserves the norm of every polynomial expression over
`K`: `‖p(t')‖ = ‖p(t)‖`. -/
theorem norm_aeval_eq_of_norm_sub_lt (h : ‖t' - t‖ < algebraicRadius K t) (p : K[X]) :
    ‖aeval t' p‖ = ‖aeval t p‖ := by
  have hr : 0 < algebraicRadius K t := (norm_nonneg _).trans_lt h
  have hle := norm_aeval_sub_aeval_le h p
  rcases eq_or_ne (aeval t p) 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero, norm_le_zero_iff, sub_zero] at hle
    rw [hle, h0]
  have hlt : ‖aeval t' p - aeval t p‖ < ‖aeval t p‖ :=
    hle.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr h0) ((div_lt_one hr).mpr h))
  rw [show aeval t' p = (aeval t' p - aeval t p) + aeval t p by abel,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]

end Normed

end TauCeti
