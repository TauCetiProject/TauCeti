/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Euclidean.PlaneProjection.Dimension
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
import TauCeti.Topology.MetricSpace.HausdorffDimension

/-!
# The dimension of plane sets with segments in many directions

Let `K` be a closed set in the plane which contains a nondegenerate segment in every direction of
a nonempty set `E` of unit vectors. Then `1 + dimH E ≤ dimH K`
(`TauCeti.one_add_dimH_le_dimH_of_segment_subset`). In particular a closed set containing a segment
in every direction has Hausdorff dimension `2` (`TauCeti.dimH_eq_two_of_segment_subset`). This is
Davies' theorem, the planar case of the Kakeya conjecture, for closed sets. The dimension cannot be
replaced by the area: `TauCeti.exists_isCompact_volume_eq_zero_segment` gives a compact set of zero
area with a unit segment in every direction.

## The proof

The proof is by point–line duality, as in Bishop and Peres. Fix an interval `[c, d]` and consider
the set `S` of pairs `(a, b)` such that the line `y = a x + b` lies in `K` over `[c, d]`. For
`x ∈ [c, d]` the vertical slice of `K` over `x` contains, up to an isometry, the image of `S` under
`(a, b) ↦ a x + b`, a projection of `S` up to scaling. By Marstrand's projection theorem this image
has, for almost every `x`, dimension at least that of the set of slopes `a`, itself a projection of
`S`. By the slicing theorem almost every vertical slice has dimension at most `dimH K - 1`. So the
slopes have dimension at most `dimH K - 1`. A countable union over the intervals with rational
endpoints gives the same bound for the slopes of all nonvertical segments in `K`
(`TauCeti.dimH_setOf_graph_mem_le`). A nonvertical unit vector is, up to sign, a differentiable
function of its slope, and only two unit vectors are vertical.

Closedness of `K` makes `S` closed, hence a countable union of compact sets, to which Marstrand's
theorem applies.

## Main results

* `TauCeti.dimH_setOf_graph_mem_le`: the slopes of the nonvertical segments contained in a closed
  plane set `K` form a set of dimension at most `dimH K - 1`.
* `TauCeti.one_add_dimH_le_dimH_of_segment_subset`: the bound `1 + dimH E ≤ dimH K`.
* `TauCeti.dimH_eq_two_of_segment_subset`: Davies' theorem.

## References

* R. O. Davies, *Some remarks on the Kakeya problem*, Proc. Cambridge Philos. Soc. 69 (1971),
  417–421.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 9.1.4.
* M. Hochman, *Lectures on fractal geometry and dynamics*, notes of 27 June 2012, Theorem 8.9.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal Real

namespace TauCeti

variable {K : Set (EuclideanSpace ℝ (Fin 2))}

/-- The case of `dimH_setOf_graph_mem_le` for a fixed interval `[c, d]`. -/
private theorem dimH_setOf_forall_mem_Icc_graph_mem_le (hK : IsClosed K) {c d : ℝ} (hcd : c < d) :
    dimH {a : ℝ | ∃ b, ∀ x ∈ Icc c d, !₂[x, a * x + b] ∈ K} ≤ dimH K - 1 := by
  -- the closed set `S` of lines contained in `K` over `[c, d]`, and its compact pieces
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {q | ∀ x ∈ Icc c d, !₂[x, q 0 * x + q 1] ∈ K}
  have hS : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_biInter fun x _ => hK.preimage (by fun_prop)
  have hcover : {a : ℝ | ∃ b, ∀ x ∈ Icc c d, !₂[x, a * x + b] ∈ K} ⊆
      ⋃ n : ℕ, planeLineProj 0 '' (S ∩ closedBall 0 n) := by
    rintro a ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖
    exact mem_iUnion.2 ⟨n, !₂[a, b], ⟨by simpa [S] using hb, by simpa using hn⟩, by simp⟩
  refine (dimH_mono hcover).trans ((dimH_iUnion _).trans_le (iSup_le fun n => ?_))
  have hQ : IsCompact (S ∩ closedBall 0 n) := (isCompact_closedBall _ _).inter_left hS
  -- some `x ∈ [c, d]` is good for both the projection theorem and the slicing theorem
  have hslice := ae_dimH_inter_preimage_le (0 : Fin 2) (μ := volume) (C := 2) (α := 1)
    (fun x r => by simp [Real.volume_closedBall, ENNReal.ofReal_mul]) K
  obtain ⟨x, hx, hproj, hxK⟩ : ∃ x ∈ Icc c d,
      dimH ((fun q : EuclideanSpace ℝ (Fin 2) => q 0 * x + q 1) '' (S ∩ closedBall 0 n)) =
        min (dimH (S ∩ closedBall 0 n)) 1 ∧
      dimH (K ∩ (fun p : EuclideanSpace ℝ (Fin 2) => p 0) ⁻¹' {x}) ≤ dimH K - 1 := by
    have hpos : volume (Icc c d) ≠ 0 := by simpa using hcd
    obtain ⟨x, hx⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually
      ((ae_dimH_image_mul_add_eq hQ).and hslice)).exists
    exact ⟨x, hx.1, hx.2.1, by simpa using hx.2.2⟩
  calc dimH (planeLineProj 0 '' (S ∩ closedBall 0 n))
      ≤ min (dimH (S ∩ closedBall 0 n)) 1 := dimH_image_planeLineProj_le _ _
    _ = dimH ((fun q : EuclideanSpace ℝ (Fin 2) => q 0 * x + q 1) '' (S ∩ closedBall 0 n)) :=
        hproj.symm
    _ ≤ dimH (planeLineProj (π / 2) ''
          (K ∩ (fun p : EuclideanSpace ℝ (Fin 2) => p 0) ⁻¹' {x})) := by
        refine dimH_mono ?_
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨!₂[x, q 0 * x + q 1], ⟨hq.1 x hx, by simp⟩, by simp⟩
    _ ≤ dimH (K ∩ (fun p : EuclideanSpace ℝ (Fin 2) => p 0) ⁻¹' {x}) :=
        (dimH_image_planeLineProj_le _ _).trans (min_le_left _ _)
    _ ≤ dimH K - 1 := hxK

/-- The slopes `a` of the nonvertical segments contained in a closed set `K` of the plane, that is,
those for which some line `y = a x + b` lies in `K` over an interval `[c, d]` with `c < d`, form a
set of Hausdorff dimension at most `dimH K - 1`. The subtraction is truncated at `0`, but if there
is such a segment then `1 ≤ dimH K`. -/
theorem dimH_setOf_graph_mem_le (hK : IsClosed K) :
    dimH {a : ℝ | ∃ b c d : ℝ, c < d ∧ ∀ x ∈ Icc c d, !₂[x, a * x + b] ∈ K} ≤ dimH K - 1 := by
  have hcover : {a : ℝ | ∃ b c d : ℝ, c < d ∧ ∀ x ∈ Icc c d, !₂[x, a * x + b] ∈ K} ⊆
      ⋃ r : {r : ℚ × ℚ // r.1 < r.2},
        {a : ℝ | ∃ b, ∀ x ∈ Icc (r.val.1 : ℝ) r.val.2, !₂[x, a * x + b] ∈ K} := by
    rintro a ⟨b, c, d, hcd, h⟩
    obtain ⟨u, hcu, hud⟩ := exists_rat_btwn hcd
    obtain ⟨v, huv, hvd⟩ := exists_rat_btwn hud
    exact mem_iUnion.2 ⟨⟨(u, v), by exact_mod_cast huv⟩, b,
      fun x hx => h x (Icc_subset_Icc hcu.le hvd.le hx)⟩
  refine (dimH_mono hcover).trans ((dimH_iUnion _).trans_le (iSup_le fun r => ?_))
  exact dimH_setOf_forall_mem_Icc_graph_mem_le hK (by exact_mod_cast r.property)

/-- If `K` contains a nondegenerate segment in the direction `e`, which is not vertical, then
`e 1 / e 0` is among the slopes of `dimH_setOf_graph_mem_le`. -/
private theorem exists_graph_mem_of_segment_subset {p e : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht : 0 < t) (he : e 0 ≠ 0) (h : segment ℝ p (p + t • e) ⊆ K) :
    ∃ b c d : ℝ, c < d ∧ ∀ x ∈ Icc c d, !₂[x, e 1 / e 0 * x + b] ∈ K := by
  have hne : p 0 ≠ p 0 + t * e 0 := by simpa using ⟨ht.ne', he⟩
  refine ⟨p 1 - e 1 / e 0 * p 0, min (p 0) (p 0 + t * e 0), max (p 0) (p 0 + t * e 0),
    min_lt_max.2 hne, fun x hx => h ?_⟩
  rw [← uIcc, ← segment_eq_uIcc, segment_eq_image'] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  rw [segment_eq_image']
  refine ⟨s, hs, ?_⟩
  ext i
  fin_cases i
  · simp
  · suffices p 1 + s * (t * e 1) = e 1 / e 0 * (p 0 + s * (t * e 0)) + (p 1 - e 1 / e 0 * p 0) by
      simpa using this
    field_simp
    ring

/-- A unit vector `e` with `e 0 ≠ 0` is one of the two unit vectors of slope `e 1 / e 0`. -/
private theorem eq_or_eq_neg_inv_sqrt_smul {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (h0 : e 0 ≠ 0) :
    e = (√(1 + (e 1 / e 0) ^ 2))⁻¹ • !₂[1, e 1 / e 0] ∨
      e = -(√(1 + (e 1 / e 0) ^ 2))⁻¹ • !₂[1, e 1 / e 0] := by
  have hsq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    simpa [he, Fin.sum_univ_two] using (EuclideanSpace.real_norm_sq_eq e).symm
  have hsqrt : √(1 + (e 1 / e 0) ^ 2) = |e 0|⁻¹ := by
    rw [show 1 + (e 1 / e 0) ^ 2 = (e 0)⁻¹ ^ 2 by field_simp; exact hsq, Real.sqrt_sq_eq_abs,
      abs_inv]
  rw [hsqrt, inv_inv]
  rcases abs_choice (e 0) with h | h
  · refine .inl ?_
    ext i
    fin_cases i <;> simp [h, mul_div_cancel₀ _ h0]
  · refine .inr ?_
    ext i
    fin_cases i <;> simp [h, mul_div_cancel₀ _ h0]

/-- The slopes of the nonvertical vectors in a set `E` of unit vectors have at least the dimension
of `E`: a unit vector is a differentiable function of its slope, up to sign, and only two unit
vectors are vertical. -/
private theorem dimH_le_dimH_image_slope {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : ∀ e ∈ E, ‖e‖ = 1) :
    dimH E ≤ dimH ((fun e : EuclideanSpace ℝ (Fin 2) => e 1 / e 0) '' {e ∈ E | e 0 ≠ 0}) := by
  set A := (fun e : EuclideanSpace ℝ (Fin 2) => e 1 / e 0) '' {e ∈ E | e 0 ≠ 0}
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun a => (√(1 + a ^ 2))⁻¹ • !₂[1, a]
  have hg : Differentiable ℝ g := by
    have hv : Differentiable ℝ fun a : ℝ => (!₂[1, a] : EuclideanSpace ℝ (Fin 2)) :=
      differentiable_euclidean.2 fun i => by fin_cases i <;> simp
    have hr : Differentiable ℝ fun a : ℝ => (√(1 + a ^ 2))⁻¹ := fun a => by
      have h : 1 + a ^ 2 ≠ 0 := by positivity
      have h' : √(1 + a ^ 2) ≠ 0 := by positivity
      fun_prop (disch := assumption)
    exact hr.smul hv
  have hcover : E ⊆ g '' A ∪ (fun a => -g a) '' A ∪ {!₂[0, 1], !₂[0, -1]} := by
    intro e he
    by_cases h0 : e 0 = 0
    · have h1 : e 1 ^ 2 = 1 := by
        simpa [hE e he, Fin.sum_univ_two, h0] using (EuclideanSpace.real_norm_sq_eq e).symm
      refine .inr ((sq_eq_one_iff.1 h1).imp (fun h => ?_) fun h => ?_) <;>
        ext i <;> fin_cases i <;> simp [h0, h]
    · have hmem : e 1 / e 0 ∈ A := ⟨e, ⟨he, h0⟩, rfl⟩
      refine .inl ((eq_or_eq_neg_inv_sqrt_smul (hE e he) h0).imp (fun h => ?_) fun h => ?_)
      · exact ⟨_, hmem, h.symm⟩
      · exact ⟨_, hmem, (neg_smul _ _).symm.trans h.symm⟩
  refine (dimH_mono hcover).trans ?_
  rw [dimH_union, dimH_union, (toFinite {!₂[(0 : ℝ), 1], !₂[0, -1]}).dimH_zero]
  exact max_le (max_le hg.differentiableOn.dimH_image_le hg.neg.differentiableOn.dimH_image_le)
    zero_le

/-- **Segments in a set of directions.** If a closed set `K` in the plane contains, for every `e`
in a nonempty set `E` of unit vectors, a nondegenerate segment in the direction `e`, then
`1 + dimH E ≤ dimH K`. -/
theorem one_add_dimH_le_dimH_of_segment_subset (hK : IsClosed K)
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : E ⊆ sphere 0 1) (hne : E.Nonempty)
    (hseg : ∀ e ∈ E, ∃ p, ∃ t : ℝ, 0 < t ∧ segment ℝ p (p + t • e) ⊆ K) :
    1 + dimH E ≤ dimH K := by
  have hnorm (e) (he : e ∈ E) : ‖e‖ = 1 := by simpa using hE he
  -- `K` contains a segment, so the truncated difference `dimH K - 1` is the true one
  have hK1 : 1 ≤ dimH K := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨p, t, ht, hp⟩ := hseg e he
    have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by simp [hnorm e he])
    exact ((convex_segment p (p + t • e)).isPreconnected.one_le_dimH
      ⟨p, left_mem_segment ℝ _ _, p + t • e, right_mem_segment ℝ _ _, by simp [ht.ne', he0]⟩).trans
        (dimH_mono hp)
  have hslope : dimH E ≤ dimH K - 1 := by
    refine (dimH_le_dimH_image_slope hnorm).trans ((dimH_mono ?_).trans
      (dimH_setOf_graph_mem_le hK))
    rintro _ ⟨e, ⟨he, h0⟩, rfl⟩
    obtain ⟨p, t, ht, hp⟩ := hseg e he
    exact exists_graph_mem_of_segment_subset ht h0 hp
  calc 1 + dimH E ≤ 1 + (dimH K - 1) := by gcongr
    _ = dimH K := add_tsub_cancel_of_le hK1

/-- **Davies' theorem.** A closed set in the plane containing a nondegenerate segment in every
direction, for instance a unit segment in every direction, has Hausdorff dimension `2`. -/
theorem dimH_eq_two_of_segment_subset (hK : IsClosed K)
    (h : ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 →
      ∃ p, ∃ t : ℝ, 0 < t ∧ segment ℝ p (p + t • e) ⊆ K) :
    dimH K = 2 := by
  refine le_antisymm ((dimH_mono (subset_univ K)).trans (by simp [Real.dimH_univ_eq_finrank])) ?_
  have hne : (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nontrivial :=
    ⟨EuclideanSpace.single 0 1, by simp, -EuclideanSpace.single 0 1, by simp, by
      simp [eq_neg_iff_add_eq_zero, ← two_smul ℝ]⟩
  have hsphere : 1 ≤ dimH (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) _ _).one_le_dimH hne
  calc (2 : ℝ≥0∞) = 1 + 1 := one_add_one_eq_two.symm
    _ ≤ 1 + dimH (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by gcongr
    _ ≤ dimH K := one_add_dimH_le_dimH_of_segment_subset hK Subset.rfl hne.nonempty
        fun e he => h e (by simpa using he)

end TauCeti
