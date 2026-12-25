/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Balls, closures and interiors of real semialgebraic sets

This file shows that the basic metric and topological constructions on the real coordinate space
`σ → ℝ`, for a finite index type `σ` unless stated otherwise, preserve semialgebraicity. Closures,
interiors and frontiers are treated more generally, on `σ → R` for an ordered ring `R` with
semialgebraic projections and its order topology, such as `ℝ` or any ordered real closed field.

* Open and closed balls are semialgebraic, both for the sup norm, which is the norm Mathlib puts
  on `σ → ℝ`, and for the Euclidean norm of `EuclideanSpace ℝ σ`. In particular every point has
  arbitrarily small open semialgebraic neighbourhoods of either kind.
* The closure, interior and frontier of a semialgebraic set are semialgebraic, over any ordered
  ring with semialgebraic projections and its order topology.
* The frontier of a semialgebraic set is nowhere dense, and a semialgebraic set with empty interior
  is nowhere dense, for every index type `σ` and every order-closed topology on `R` in which
  polynomials are continuous. Polynomial zero sets are closed and positivity sets are open, and the
  sets with nowhere dense frontier are closed under complements and finite unions. Both fail for
  arbitrary sets, as the rationals in `ℝ` show.

The ball statements only use the polynomial description of the two norms. The closure statement
uses the Tarski–Seidenberg theorem in the form of projection closure
(`TauCeti.HasSemialgebraicProjections R`): a point `x` lies in `closure s` exactly when every open
box `∏ i, (l i, u i)` around `x` meets `s`, and the two blocks of quantifiers, over the box and
over the point of `s`, are eliminated by two projections and complements. Interiors and frontiers
then follow from closures by complements and differences.

## Main results

* `TauCeti.isSemialgebraic_setOf_dist_eval_lt`, `TauCeti.isSemialgebraic_setOf_dist_eval_le`:
  the locus where the sup distance between two polynomial maps is bounded by a polynomial is
  semialgebraic.
* `TauCeti.isSemialgebraic_ball`, `TauCeti.isSemialgebraic_closedBall`: sup-norm balls.
* `TauCeti.exists_isOpen_isSemialgebraic_subset`: for any index type `σ`, every neighbourhood of a
  point contains an open semialgebraic neighbourhood (a box constraining finitely many
  coordinates).
* `TauCeti.isSemialgebraic_preimage_toLp_ball`, `TauCeti.isSemialgebraic_preimage_toLp_closedBall`:
  Euclidean balls, read in the coordinates `σ → ℝ`.
* `TauCeti.IsSemialgebraic.closure`, `TauCeti.IsSemialgebraic.interior`,
  `TauCeti.IsSemialgebraic.frontier`.
* `TauCeti.IsSemialgebraic.setOf_mem_interior_fiber`,
  `TauCeti.IsSemialgebraic.setOf_fiber_interior_nonempty`: interiors taken separately in the
  fibers of a semialgebraic family, and the parameters where these interiors are nonempty.
* `TauCeti.IsSemialgebraic.isNowhereDense_frontier`: the frontier of a semialgebraic set is nowhere
  dense.
* `TauCeti.IsSemialgebraic.isNowhereDense_iff`: a semialgebraic set is nowhere dense exactly when
  its interior is empty.

## References

* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete 36, Springer (1998), Proposition 2.2.2.
* S. Basu, R. Pollack, and M.-F. Roy,
  [Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
  second edition, Section 3.1.
-/

public section

open MvPolynomial Set

namespace TauCeti

variable {σ τ : Type*}

/-! ### Balls -/

/-- The locus where the sup distance between two polynomial maps is less than the value of a
polynomial is semialgebraic. -/
theorem isSemialgebraic_setOf_dist_eval_lt [Fintype σ] (p q : σ → MvPolynomial τ ℝ)
    (r : MvPolynomial τ ℝ) :
    IsSemialgebraic
      {z : τ → ℝ | dist (fun i => eval z (p i)) (fun i => eval z (q i)) < eval z r} := by
  convert (isSemialgebraic_eval_pos r).inter (IsSemialgebraic.iInter fun i =>
    (isSemialgebraic_eval_lt (-r) (p i - q i)).inter
      (isSemialgebraic_eval_lt (p i - q i) r)) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, map_neg, map_sub]
  refine ⟨fun h => ?_, fun ⟨hr, h⟩ => ?_⟩
  · have hr : 0 < eval z r := dist_nonneg.trans_lt h
    exact ⟨hr, fun i => abs_lt.1 (by simpa [Real.dist_eq] using (dist_pi_lt_iff hr).1 h i)⟩
  · exact (dist_pi_lt_iff hr).2 fun i => by simpa [Real.dist_eq] using abs_lt.2 (h i)

/-- The locus where the sup distance between two polynomial maps is at most the value of a
polynomial is semialgebraic. -/
theorem isSemialgebraic_setOf_dist_eval_le [Fintype σ] (p q : σ → MvPolynomial τ ℝ)
    (r : MvPolynomial τ ℝ) :
    IsSemialgebraic
      {z : τ → ℝ | dist (fun i => eval z (p i)) (fun i => eval z (q i)) ≤ eval z r} := by
  convert (isSemialgebraic_eval_nonneg r).inter (IsSemialgebraic.iInter fun i =>
    (isSemialgebraic_eval_le (-r) (p i - q i)).inter
      (isSemialgebraic_eval_le (p i - q i) r)) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, map_neg, map_sub]
  refine ⟨fun h => ?_, fun ⟨hr, h⟩ => ?_⟩
  · have hr : 0 ≤ eval z r := dist_nonneg.trans h
    exact ⟨hr, fun i => abs_le.1 (by simpa [Real.dist_eq] using (dist_pi_le_iff hr).1 h i)⟩
  · exact (dist_pi_le_iff hr).2 fun i => by simpa [Real.dist_eq] using abs_le.2 (h i)

/-- An open ball for the sup norm on `σ → ℝ` is semialgebraic. -/
theorem isSemialgebraic_ball [Fintype σ] (x : σ → ℝ) (r : ℝ) :
    IsSemialgebraic (Metric.ball x r) := by
  simpa [Metric.ball] using
    isSemialgebraic_setOf_dist_eval_lt (fun i => X i) (fun i => C (x i)) (C r)

/-- A closed ball for the sup norm on `σ → ℝ` is semialgebraic. -/
theorem isSemialgebraic_closedBall [Fintype σ] (x : σ → ℝ) (r : ℝ) :
    IsSemialgebraic (Metric.closedBall x r) := by
  simpa [Metric.closedBall] using
    isSemialgebraic_setOf_dist_eval_le (fun i => X i) (fun i => C (x i)) (C r)

/-- An open ball of the Euclidean space `EuclideanSpace ℝ σ`, read in the coordinates `σ → ℝ`, is
semialgebraic. -/
theorem isSemialgebraic_preimage_toLp_ball [Fintype σ] (x : EuclideanSpace ℝ σ) (r : ℝ) :
    IsSemialgebraic (WithLp.toLp 2 ⁻¹' Metric.ball x r : Set (σ → ℝ)) := by
  convert (isSemialgebraic_eval_pos (C r)).inter
    (isSemialgebraic_eval_lt (∑ i, (X i - C (x i)) ^ 2) (C r ^ 2)) using 1
  ext y
  simp only [mem_preimage, Metric.mem_ball, EuclideanSpace.dist_eq,
    Real.dist_eq, sq_abs, mem_inter_iff, mem_ofPred_eq, eval_C, map_sum, map_pow, map_sub, eval_X]
  refine ⟨fun h => ?_, fun ⟨hr, h⟩ => (Real.sqrt_lt' hr).2 h⟩
  have hr : 0 < r := (Real.sqrt_nonneg _).trans_lt h
  exact ⟨hr, (Real.sqrt_lt' hr).1 h⟩

/-- A closed ball of the Euclidean space `EuclideanSpace ℝ σ`, read in the coordinates `σ → ℝ`,
is semialgebraic. -/
theorem isSemialgebraic_preimage_toLp_closedBall [Fintype σ] (x : EuclideanSpace ℝ σ) (r : ℝ) :
    IsSemialgebraic (WithLp.toLp 2 ⁻¹' Metric.closedBall x r : Set (σ → ℝ)) := by
  convert (isSemialgebraic_eval_nonneg (C r)).inter
    (isSemialgebraic_eval_le (∑ i, (X i - C (x i)) ^ 2) (C r ^ 2)) using 1
  ext y
  simp only [mem_preimage, Metric.mem_closedBall, EuclideanSpace.dist_eq,
    Real.dist_eq, sq_abs, mem_inter_iff, mem_ofPred_eq, eval_C, map_sum, map_pow, map_sub, eval_X,
    Real.sqrt_le_iff]

open Filter Metric Topology in
/-- Every neighbourhood of `x` contains an open semialgebraic neighbourhood of `x`: a box
constraining finitely many coordinates. -/
theorem exists_isOpen_isSemialgebraic_subset {V : Set (σ → ℝ)} {x : σ → ℝ} (hV : V ∈ 𝓝 x) :
    ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ V ∧ IsSemialgebraic B := by
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, t, ht, hIt⟩ := hV
  choose ε hε hεt using fun i => Metric.mem_nhds_iff.1 (ht i)
  have hmem (i : σ) : {y : σ → ℝ | y i ∈ ball (x i) (ε i)} =
      {y | eval y (C (x i - ε i)) < eval y (X i)} ∩
        {y | eval y (X i) < eval y (C (x i + ε i))} := by
    ext y
    simp [Real.ball_eq_Ioo, sub_eq_add_neg]
  have hxB (i : σ) : x i ∈ ball (x i) (ε i) := mem_ball_self (hε i)
  refine ⟨⋂ i ∈ I, {y | y i ∈ ball (x i) (ε i)}, hI.isOpen_biInter fun i _ =>
    isOpen_ball.preimage (continuous_apply i), by simpa using fun i _ => hxB i,
    fun y hy => hIt fun i hi => hεt i (mem_iInter₂.1 hy i hi), ?_⟩
  exact .biInter hI fun i _ => by
    rw [hmem]
    exact (isSemialgebraic_eval_lt _ _).inter (isSemialgebraic_eval_lt _ _)

/-! ### Closures, interiors and frontiers -/

section OrderTopology

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [HasSemialgebraicProjections R] [TopologicalSpace R] [OrderTopology R]

/-- The closure of a semialgebraic subset of `σ → R` is semialgebraic, for the order topology on
`R` and the product topology on `σ → R`. Here `R` is an ordered ring with semialgebraic projections,
such as `ℝ` or any ordered real closed field. -/
theorem IsSemialgebraic.closure [Finite σ] {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic (closure s) := by
  -- A point `x` lies in the closure of `s` exactly when every open box around `x` meets `s`.
  have hmem (x : σ → R) : x ∈ _root_.closure s ↔ ∀ l u : σ → R, (∀ i, l i < x i ∧ x i < u i) →
      ∃ y ∈ s, ∀ i, l i < y i ∧ y i < u i := by
    refine ⟨fun hx l u hlu ↦ ?_, fun h ↦ mem_closure_iff_nhds.2 fun t ht ↦ ?_⟩
    · obtain ⟨y, hy, hys⟩ := mem_closure_iff.1 hx (univ.pi fun i ↦ Ioo (l i) (u i))
        (isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioo) (by simpa using hlu)
      exact ⟨y, hys, by simpa using hy⟩
    · rw [nhds_pi, Filter.mem_pi] at ht
      obtain ⟨I, -, t', ht', hIt⟩ := ht
      choose l u hxlu hlut using fun i ↦ mem_nhds_iff_exists_Ioo_subset.1 (ht' i)
      obtain ⟨y, hys, hy⟩ := h l u hxlu
      exact ⟨y, hIt fun i _ ↦ hlut i (hy i), hys⟩
  -- In the coordinates `(σ ⊕ (σ ⊕ σ)) ⊕ σ` of `((x, (l, u)), y)`: if `x` lies in the box, then
  -- so does `y`, and `y ∈ s`. Eliminate `y`, then `(l, u)`.
  have hbox (f g h : σ → (σ ⊕ (σ ⊕ σ)) ⊕ σ) :
      IsSemialgebraic {v : (σ ⊕ (σ ⊕ σ)) ⊕ σ → R | ∀ i, v (f i) < v (h i) ∧ v (h i) < v (g i)} := by
    simpa only [ofPred_forall, ofPred_and, eval_X] using IsSemialgebraic.iInter fun i ↦
      (isSemialgebraic_eval_lt (X (f i)) (X (h i))).inter
        (isSemialgebraic_eval_lt (X (h i)) (X (g i)))
  have hT := ((hbox (Sum.inl ∘ Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Sum.inr)
    (Sum.inl ∘ Sum.inl)).compl.union ((hs.preimage_comp Sum.inr).inter
      (hbox (Sum.inl ∘ Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Sum.inr)
        Sum.inr))).setOf_exists_sumElim.setOf_forall_sumElim
  convert hT using 1
  ext x
  simp only [mem_ofPred_eq, hmem, mem_union, mem_compl_iff, mem_inter_iff, mem_preimage,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inr]
  refine ⟨fun h w ↦ ?_, fun h l u hlu ↦ ?_⟩
  · by_cases hw : ∀ i, w (Sum.inl i) < x i ∧ x i < w (Sum.inr i)
    · obtain ⟨y, hys, hy⟩ := h _ _ hw
      exact ⟨y, .inr ⟨hys, hy⟩⟩
    · exact ⟨x, .inl hw⟩
  · obtain ⟨y, hy⟩ := h (Sum.elim l u)
    exact ⟨y, (hy.resolve_left (by simpa using hlu)).imp_right (by simpa using ·)⟩

/-- The interior of a semialgebraic subset of `σ → R` is semialgebraic, for the order topology on
`R` and the product topology on `σ → R`. -/
theorem IsSemialgebraic.interior [Finite σ] {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic (interior s) := by
  rw [interior_eq_compl_closure_compl]
  exact hs.compl.closure.compl

/-- The frontier of a semialgebraic subset of `σ → R` is semialgebraic, for the order topology on
`R` and the product topology on `σ → R`. -/
theorem IsSemialgebraic.frontier [Finite σ] {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic (frontier s) :=
  hs.closure.sdiff hs.interior

end OrderTopology

/-! ### Interiors in families -/

/-- Taking the interior separately in each fiber of a semialgebraic family preserves
semialgebraicity. The parameters need not have finitely many coordinates. -/
theorem IsSemialgebraic.setOf_mem_interior_fiber [Finite τ]
    {s : Set (σ ⊕ τ → ℝ)} (hs : IsSemialgebraic s) :
    IsSemialgebraic {z : σ ⊕ τ → ℝ |
      z ∘ Sum.inr ∈ _root_.interior {y : τ → ℝ | Sum.elim (z ∘ Sum.inl) y ∈ s}} := by
  cases nonempty_fintype τ
  -- Encode a parameter, a center, a radius and a test point, in that order.
  let p : σ ⊕ τ → ((σ ⊕ τ) ⊕ Unit) ⊕ τ :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr
  let B : Set (((σ ⊕ τ) ⊕ Unit) ⊕ τ → ℝ) :=
    {z | dist (fun i ↦ eval z (X (.inr i)))
      (fun i ↦ eval z (X (.inl (.inl (.inr i))))) < eval z (X (.inl (.inr ())))}
  have hB : IsSemialgebraic B := isSemialgebraic_setOf_dist_eval_lt _ _ _
  have h := ((isSemialgebraic_eval_pos (X (.inr ()))).inter
    (hB.compl.union (hs.preimage_comp p)).setOf_forall_sumElim).setOf_exists_sumElim
  convert h using 1
  ext z
  simp only [mem_ofPred_eq, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff,
    subset_def, Metric.mem_ball, mem_inter_iff, mem_compl_iff, mem_union, mem_preimage,
    B, p, eval_X, Sum.comp_elim, Sum.elim_comp_inr, ← imp_iff_not_or]
  exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨fun _ ↦ r, hr, h⟩, fun ⟨r, hr, h⟩ ↦ ⟨r (), hr, h⟩⟩

/-- The parameters whose fiber has nonempty interior form a semialgebraic set. -/
theorem IsSemialgebraic.setOf_fiber_interior_nonempty [Finite τ]
    {s : Set (σ ⊕ τ → ℝ)} (hs : IsSemialgebraic s) :
    IsSemialgebraic {x : σ → ℝ | (_root_.interior {y : τ → ℝ | Sum.elim x y ∈ s}).Nonempty} := by
  simpa only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, ← nonempty_def] using
    hs.setOf_mem_interior_fiber.setOf_exists_sumElim

/-! ### Nowhere dense semialgebraic sets -/

section OrderClosedTopology

variable {R : Type*} [CommRing R] [LinearOrder R] [TopologicalSpace R] [OrderClosedTopology R]
  [IsTopologicalSemiring R] {s : Set (σ → R)}

/-- The frontier of a semialgebraic subset of `σ → R` is nowhere dense, for any index type `σ` and
any order-closed topology on `R` in which polynomials are continuous. -/
theorem IsSemialgebraic.isNowhereDense_frontier (hs : IsSemialgebraic s) :
    IsNowhereDense (_root_.frontier s) := by
  have hclosed {t : Set (σ → R)} (ht : IsClosed t) : IsNowhereDense (_root_.frontier t) :=
    isClosed_frontier.isNowhereDense_iff.2 (interior_frontier ht)
  refine hs.induction (fun p ↦ hclosed (isClosed_eq p.continuous_eval continuous_const))
    (fun p ↦ ?_) (fun s _ hs ↦ by rwa [frontier_compl]) fun s t _ _ hs ht ↦
      (hs.union ht).mono <| (frontier_union_subset s t).trans <|
        union_subset_union inter_subset_left inter_subset_right
  rw [← frontier_compl]
  exact hclosed (isOpen_lt continuous_const p.continuous_eval).isClosed_compl

/-- A semialgebraic subset of `σ → R` is nowhere dense exactly when its interior is empty, for any
index type `σ` and any order-closed topology on `R` in which polynomials are continuous. -/
theorem IsSemialgebraic.isNowhereDense_iff (hs : IsSemialgebraic s) :
    IsNowhereDense s ↔ _root_.interior s = ∅ := by
  refine ⟨fun h ↦ subset_empty_iff.1 (h ▸ interior_mono subset_closure), fun h ↦
    hs.isNowhereDense_frontier.mono ?_⟩
  rw [_root_.frontier, h, sdiff_empty]
  exact subset_closure

end OrderClosedTopology

end TauCeti
