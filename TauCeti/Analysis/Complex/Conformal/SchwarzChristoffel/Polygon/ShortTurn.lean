/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Polygon.Basic
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Turning
import TauCeti.Analysis.Complex.Angle
import TauCeti.Analysis.Complex.PlaneSeparation.Segment
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.ClosedEdge
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.AffineSpace.Independent

/-!
# Short-turn separation of Schwarz--Christoffel sides

For nondecreasing prevertices and integrable endpoints, each bounded side of a Schwarz--Christoffel
polygon is a nonnegative multiple of the unit vector whose argument is the Schwarz--Christoffel edge
angle, and a positive multiple when its two prevertices are distinct. If `i + 1 < j` and the edge
angles from `i` through `j` are strictly increasing by less than `π`, then the intermediate chord
from vertex `i + 1` to vertex `j` lies strictly on one side of the supporting line of side `i`.
Consequently the first and last sides cannot meet when at least one complete side lies between them.

This file records that geometric part of the global boundary-simplicity argument.  It is stated in
terms of strict monotonicity of the edge angles along the chain and a short-turn bound, so that
the analytic angle calculation and the planar separation argument remain independent.  The
complementary case, where the direct boundary arc turns by at least `π`, can use the same idea on
the other arc through the closing side.

## Main results

* `TauCeti.schwarzChristoffelVertex_succ_sub_eq_norm_mul` identifies each bounded side vector.
* `TauCeti.im_exp_neg_mul_schwarzChristoffelVertex_succ_sub_eq` computes the height of a rotated
  bounded side vector.
* `TauCeti.im_exp_neg_mul_schwarzChristoffelVertex_sub_pos_of_short_turn` puts the intermediate
  chord from vertex `i + 1` to vertex `j` strictly to the left of side `i` when `i + 1 < j` and
  the edge angles are strictly ordered with total turn less than `π`.
* `TauCeti.disjoint_schwarzChristoffelPolygon_bounded_edgeSet_of_chord_sine` separates two
  bounded polygon sides from a strict signed height of the connecting chord and a weak sine of
  the same sign. It permits changes in the sign of turning exponents, so it applies to nonconvex
  polygonal data.
* `TauCeti.disjoint_schwarzChristoffelPolygon_edgeSet_of_short_turn` separates two nonadjacent
  bounded polygon sides whenever the intervening turn is less than `π`.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 6, Section 2.
* T. Driscoll and L. Trefethen, *Schwarz--Christoffel Mapping*, Ch. 2.
-/

public section

noncomputable section

open Complex Set UpperHalfPlane

namespace TauCeti

variable {n : ℕ}

/-- Adjacent bounded sides meet only at their common vertex when the prevertices are
nondecreasing, both sides have distinct endpoints, the endpoint exponent sums exceed `-1`,
and the corner exponent sum lies in `(-1, 1)` and is nonzero. -/
theorem schwarzChristoffelPolygon_bounded_edgeSet_inter_subset_vertex_of_adjacent
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : Monotone a)
    (i j : Fin n) (hadj : i.val + 1 = j.val)
    (hi : a i.castSucc < a i.succ) (hj : a j.castSucc < a j.succ)
    (hleft : -1 < ∑ l with a l = a i.castSucc, e l)
    (hcorner : ∑ l with a l = a i.succ, e l ∈ Ioo (-1 : ℝ) 1)
    (hcorner0 : ∑ l with a l = a i.succ, e l ≠ 0)
    (hright : -1 < ∑ l with a l = a j.succ, e l) :
    (schwarzChristoffelPolygon a e z₀).edgeSet ℝ i.castSucc.castSucc ∩
        (schwarzChristoffelPolygon a e z₀).edgeSet ℝ j.castSucc.castSucc ⊆
      {schwarzChristoffelVertex a e z₀ i.succ} := by
  have hmid : i.succ = j.castSucc := Fin.ext hadj
  have hfree (k : Fin n) :
      ∀ l, e l ≠ 0 → a l ∉ Ioo (a k.castSucc) (a k.succ) :=
    fun l _ ↦ notMem_Ioo_castSucc_succ a ha k l
  have hcornerSin : Real.sin (Real.pi * ∑ l with a l = a i.succ, e l) ≠ 0 :=
    sin_pi_mul_ne_zero_of_mem_Ioo_of_ne_zero hcorner hcorner0
  have haff := affineIndependent_schwarzChristoffelVertex_of_adjacent a e z₀
    i.castSucc i.succ j.succ hi
    (by rw [hmid]; exact hj)
    (hfree i) (by rw [hmid]; exact hfree j)
    hleft hcorner.1 hcornerSin hright
  have hlin := affineIndependent_iff_linearIndependent_vsub_vsub.1 haff
  simp only [vsub_eq_sub] at hlin
  intro z hz
  rw [mem_inter_iff, schwarzChristoffelPolygon_edgeSet_castSucc_castSucc,
    schwarzChristoffelPolygon_edgeSet_castSucc_castSucc] at hz
  rw [Set.mem_singleton_iff]
  apply segment_inter_subset_endpoint_of_linearIndependent_sub ℝ hlin
  exact ⟨by simpa [segment_symm] using hz.1, by simpa [hmid] using hz.2⟩

/-- The vector of a bounded Schwarz--Christoffel side is its length times the unit vector whose
argument is the edge angle at the side's left prevertex.

The prevertices are nondecreasing, and integrability is required only at the two endpoints of
the side. If the two prevertices of the side coincide, then so do its vertices, and both sides of
the equation are zero. -/
theorem schwarzChristoffelVertex_succ_sub_eq_norm_mul (a e : Fin (n + 1) → ℝ)
    (z₀ : UpperHalfPlane) (ha : Monotone a) (i : Fin n)
    (hfinite_left : -1 < ∑ k with a k = a i.castSucc, e k)
    (hfinite_right : -1 < ∑ k with a k = a i.succ, e k) :
    schwarzChristoffelVertex a e z₀ i.succ -
        schwarzChristoffelVertex a e z₀ i.castSucc =
      (‖schwarzChristoffelVertex a e z₀ i.succ -
          schwarzChristoffelVertex a e z₀ i.castSucc‖ : ℂ) *
        Complex.exp (schwarzChristoffelEdgeAngle a e (a i.castSucc) * Complex.I) := by
  have hai : a i.castSucc ≤ a i.succ := ha i.castSucc_le_succ
  have hfree : ∀ k, e k ≠ 0 → a k ∉ Ioo (a i.castSucc) (a i.succ) :=
    fun k _ ↦ notMem_Ioo_castSucc_succ a ha i k
  simpa only [schwarzChristoffelBoundary_apply_prevertex a e z₀ i.castSucc,
    schwarzChristoffelBoundary_apply_prevertex a e z₀ i.succ] using
    schwarzChristoffelBoundary_sub_eq_norm_mul a e z₀ hfree hfinite_left hfinite_right
      (x := a i.succ) (y := a i.castSucc) ⟨hai, le_rfl⟩ ⟨le_rfl, hai⟩ hai

/-- After rotating by `-θ`, the height of a bounded Schwarz--Christoffel side vector is its length
times the sine of its edge angle measured from `θ`.

The prevertices are nondecreasing, and integrability is required only at the two endpoints of
the side. -/
theorem im_exp_neg_mul_schwarzChristoffelVertex_succ_sub_eq
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : Monotone a)
    (θ : ℝ) (k : Fin n)
    (hfinite_left : -1 < ∑ l with a l = a k.castSucc, e l)
    (hfinite_right : -1 < ∑ l with a l = a k.succ, e l) :
    (Complex.exp (-θ * Complex.I) *
      (schwarzChristoffelVertex a e z₀ k.succ -
        schwarzChristoffelVertex a e z₀ k.castSucc)).im =
      ‖schwarzChristoffelVertex a e z₀ k.succ -
        schwarzChristoffelVertex a e z₀ k.castSucc‖ *
        Real.sin (schwarzChristoffelEdgeAngle a e (a k.castSucc) - θ) := by
  conv_lhs => rw [schwarzChristoffelVertex_succ_sub_eq_norm_mul a e z₀ ha k
    hfinite_left hfinite_right]
  rw [mul_left_comm, ← Complex.exp_add,
    show -(θ : ℂ) * Complex.I + schwarzChristoffelEdgeAngle a e (a k.castSucc) * Complex.I =
      ((schwarzChristoffelEdgeAngle a e (a k.castSucc) - θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Two bounded Schwarz--Christoffel sides are disjoint if the chord from the
end of the first side to the beginning of the second has a strict signed height,
and the second side's sine contribution has the same weak sign. The heights are
measured after rotating the first side to the real axis. -/
theorem disjoint_schwarzChristoffelPolygon_bounded_edgeSet_of_chord_sine
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : Monotone a)
    (i j : Fin n)
    (hi₀ : -1 < ∑ l with a l = a i.castSucc, e l)
    (hi₁ : -1 < ∑ l with a l = a i.succ, e l)
    (hj₀ : -1 < ∑ l with a l = a j.castSucc, e l)
    (hj₁ : -1 < ∑ l with a l = a j.succ, e l)
    (hsep :
      (0 < (Complex.exp
          (-schwarzChristoffelEdgeAngle a e (a i.castSucc) * Complex.I) *
        (schwarzChristoffelVertex a e z₀ j.castSucc -
          schwarzChristoffelVertex a e z₀ i.succ)).im ∧
        0 ≤ Real.sin (schwarzChristoffelEdgeAngle a e (a j.castSucc) -
          schwarzChristoffelEdgeAngle a e (a i.castSucc))) ∨
      ((Complex.exp
          (-schwarzChristoffelEdgeAngle a e (a i.castSucc) * Complex.I) *
        (schwarzChristoffelVertex a e z₀ j.castSucc -
          schwarzChristoffelVertex a e z₀ i.succ)).im < 0 ∧
        Real.sin (schwarzChristoffelEdgeAngle a e (a j.castSucc) -
          schwarzChristoffelEdgeAngle a e (a i.castSucc)) ≤ 0)) :
    Disjoint ((schwarzChristoffelPolygon a e z₀).edgeSet ℝ i.castSucc.castSucc)
      ((schwarzChristoffelPolygon a e z₀).edgeSet ℝ j.castSucc.castSucc) := by
  let V := schwarzChristoffelVertex a e z₀
  let θi := schwarzChristoffelEdgeAngle a e (a i.castSucc)
  let θj := schwarzChristoffelEdgeAngle a e (a j.castSucc)
  let c := Complex.exp (-θi * Complex.I)
  have hline : (c * (V i.succ - V i.castSucc)).im = 0 := by
    simpa only [θi, c, sub_self, Real.sin_zero, mul_zero] using
      im_exp_neg_mul_schwarzChristoffelVertex_succ_sub_eq
        a e z₀ ha θi i hi₀ hi₁
  have hstep : (c * (V j.succ - V j.castSucc)).im =
      ‖V j.succ - V j.castSucc‖ * Real.sin (θj - θi) :=
    im_exp_neg_mul_schwarzChristoffelVertex_succ_sub_eq
      a e z₀ ha θi j hj₀ hj₁
  have hfirst : (c * (V j.castSucc - V i.castSucc)).im =
      (c * (V j.castSucc - V i.succ)).im := by
    have h : V j.castSucc - V i.castSucc =
        (V j.castSucc - V i.succ) + (V i.succ - V i.castSucc) := by ring
    rw [h, mul_add, Complex.add_im, hline, add_zero]
  have hlast : (c * (V j.succ - V i.castSucc)).im =
      (c * (V j.castSucc - V i.castSucc)).im +
        (c * (V j.succ - V j.castSucc)).im := by
    have h : V j.succ - V i.castSucc =
        (V j.castSucc - V i.castSucc) + (V j.succ - V j.castSucc) := by ring
    rw [h, mul_add, Complex.add_im]
  simp only [schwarzChristoffelPolygon_edgeSet_castSucc_castSucc]
  rcases hsep with ⟨hchord, hsin⟩ | ⟨hchord, hsin⟩
  · apply disjoint_segment_of_im_mul_sub_pos c (V i.castSucc) (V i.succ)
      (V j.castSucc) (V j.succ) hline
    · rw [hfirst]
      exact hchord
    · rw [hlast, hfirst, hstep]
      exact add_pos_of_pos_of_nonneg hchord (mul_nonneg (norm_nonneg _) hsin)
  · apply disjoint_segment_of_im_mul_sub_neg c (V i.castSucc) (V i.succ)
      (V j.castSucc) (V j.succ) hline
    · rw [hfirst]
      exact hchord
    · rw [hlast, hfirst, hstep]
      exact add_neg_of_neg_of_nonpos hchord (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hsin)

private lemma norm_schwarzChristoffelVertex_succ_sub_pos (a e : Fin (n + 1) → ℝ)
    (z₀ : UpperHalfPlane) (ha : Monotone a) (i : Fin n) (hai : a i.castSucc < a i.succ)
    (hfinite_left : -1 < ∑ k with a k = a i.castSucc, e k)
    (hfinite_right : -1 < ∑ k with a k = a i.succ, e k) :
    0 < ‖schwarzChristoffelVertex a e z₀ i.succ -
      schwarzChristoffelVertex a e z₀ i.castSucc‖ := by
  rw [norm_pos_iff, sub_ne_zero]
  exact (schwarzChristoffelVertex_ne a e z₀ hai
    (fun k _ ↦ notMem_Ioo_castSucc_succ a ha i k) hfinite_left hfinite_right).symm

private lemma im_exp_neg_mul_schwarzChristoffelVertex_succ_sub_pos
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : Monotone a) (i k : Fin n)
    (hak : a k.castSucc < a k.succ)
    (hfinite_left : -1 < ∑ j with a j = a k.castSucc, e j)
    (hfinite_right : -1 < ∑ j with a j = a k.succ, e j)
    (hturn : schwarzChristoffelEdgeAngle a e (a i.castSucc) <
      schwarzChristoffelEdgeAngle a e (a k.castSucc))
    (hshort : schwarzChristoffelEdgeAngle a e (a k.castSucc) <
      schwarzChristoffelEdgeAngle a e (a i.castSucc) + Real.pi) :
    0 < (Complex.exp (-schwarzChristoffelEdgeAngle a e (a i.castSucc) * Complex.I) *
      (schwarzChristoffelVertex a e z₀ k.succ -
        schwarzChristoffelVertex a e z₀ k.castSucc)).im := by
  rw [im_exp_neg_mul_schwarzChristoffelVertex_succ_sub_eq a e z₀ ha _ k
    hfinite_left hfinite_right]
  exact mul_pos
    (norm_schwarzChristoffelVertex_succ_sub_pos a e z₀ ha k hak hfinite_left hfinite_right)
    (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hturn) (by linarith))

/-- A chord across a nonempty part of a short-turn Schwarz--Christoffel side chain lies strictly
to the left of the first side.

Here `i + 1 < j`, so the chord from vertex `i + 1` to vertex `j` contains at least one complete
side.  After rotating the direction of side `i` to the positive real axis, every side in that
chord has positive imaginary part: strict angle monotonicity along the chain gives the lower
bound and `hshort` keeps the final angle below the opposite direction. -/
theorem im_exp_neg_mul_schwarzChristoffelVertex_sub_pos_of_short_turn
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : Monotone a) (i j : Fin n)
    (hangle : StrictMonoOn (fun k ↦ schwarzChristoffelEdgeAngle a e (a k))
      (Icc i.castSucc j.castSucc))
    (hfinite : ∀ k ∈ Icc i.succ j.castSucc, -1 < ∑ l with a l = a k, e l)
    (hij : i.val + 1 < j.val)
    (hshort : schwarzChristoffelEdgeAngle a e (a j.castSucc) <
      schwarzChristoffelEdgeAngle a e (a i.castSucc) + Real.pi) :
    0 < (Complex.exp (-schwarzChristoffelEdgeAngle a e (a i.castSucc) * Complex.I) *
      (schwarzChristoffelVertex a e z₀ j.castSucc -
        schwarzChristoffelVertex a e z₀ i.succ)).im := by
  let V : ℕ → ℂ := fun k ↦ if hk : k < n + 1 then
    schwarzChristoffelVertex a e z₀ ⟨k, hk⟩ else 0
  have hV : ∀ m : Fin (n + 1), V m = schwarzChristoffelVertex a e z₀ m :=
    fun m ↦ dite_eq_left m.isLt
  let u := Complex.exp (-schwarzChristoffelEdgeAngle a e (a i.castSucc) * Complex.I)
  have htel := Finset.sum_Ico_sub V hij.le
  have hVi : V (i.val + 1) = schwarzChristoffelVertex a e z₀ i.succ := hV i.succ
  have hVj : V j.val = schwarzChristoffelVertex a e z₀ j.castSucc := hV j.castSucc
  rw [hVi, hVj] at htel
  rw [← htel, Finset.mul_sum]
  -- Regard imaginary part as its bundled real-linear map so it distributes over the finite sum.
  change 0 < Complex.imCLM (∑ k ∈ Finset.Ico (i.val + 1) j.val,
    u * (V (k + 1) - V k))
  rw [map_sum]
  simp only [Complex.imCLM_apply]
  apply Finset.sum_pos
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    have hkn : k < n := hk.2.trans j.isLt
    let k' : Fin n := ⟨k, hkn⟩
    have hik' : i < k' := by
      apply Fin.mk_lt_mk.mpr
      omega
    have hkj : k' ≤ j := Fin.mk_le_mk.mpr hk.2.le
    have hmem : ∀ m : Fin n, i ≤ m → m ≤ j → m.castSucc ∈ Icc i.castSucc j.castSucc :=
      fun m him hmj ↦ ⟨Fin.castSucc_le_castSucc_iff.mpr him, Fin.castSucc_le_castSucc_iff.mpr hmj⟩
    have hmemi := hmem i le_rfl (Fin.mk_le_mk.mpr (by omega))
    have hmemk := hmem k' hik'.le hkj
    have hmemj := hmem j (Fin.mk_le_mk.mpr (by omega)) le_rfl
    have hturn' : schwarzChristoffelEdgeAngle a e (a i.castSucc) <
        schwarzChristoffelEdgeAngle a e (a k'.castSucc) :=
      hangle hmemi hmemk (Fin.castSucc_lt_castSucc_iff.mpr hik')
    have hshort' : schwarzChristoffelEdgeAngle a e (a k'.castSucc) <
        schwarzChristoffelEdgeAngle a e (a i.castSucc) + Real.pi :=
      (hangle.monotoneOn hmemk hmemj
        (Fin.castSucc_le_castSucc_iff.mpr hkj)).trans_lt hshort
    have hkleft : k'.castSucc ∈ Icc i.succ j.castSucc := by
      constructor <;> apply Fin.mk_le_mk.mpr <;> omega
    have hkright : k'.succ ∈ Icc i.succ j.castSucc := by
      constructor <;> apply Fin.mk_le_mk.mpr <;> omega
    -- Distinct edge angles force the two prevertices of this side to be distinct.
    have hak : a k'.castSucc < a k'.succ := (ha k'.castSucc_le_succ).lt_of_ne fun h ↦
      (hangle hmemk ⟨i.castSucc_lt_succ.le.trans hkright.1, hkright.2⟩ k'.castSucc_lt_succ).ne
        (congrArg (schwarzChristoffelEdgeAngle a e) h)
    have hkpos := im_exp_neg_mul_schwarzChristoffelVertex_succ_sub_pos
      a e z₀ ha i k' hak (hfinite _ hkleft) (hfinite _ hkright) hturn' hshort'
    simpa only [u, show V k = _ from hV k'.castSucc, show V (k + 1) = _ from hV k'.succ]
      using hkpos
  · exact Finset.nonempty_Ico.mpr hij

/-- Two nonadjacent bounded sides of a Schwarz--Christoffel polygon are disjoint when their edge
angles are strictly ordered along the intervening chain and the directions from the first through
the last side turn through less than `π`.  The prevertices are nondecreasing, and the index
condition excludes adjacent sides and the closing side. -/
theorem disjoint_schwarzChristoffelPolygon_edgeSet_of_short_turn
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : Monotone a) (i j : Fin n)
    (hangle : StrictMonoOn (fun k ↦ schwarzChristoffelEdgeAngle a e (a k))
      (Icc i.castSucc j.castSucc))
    (hfinite : ∀ k ∈ Icc i.castSucc j.succ, -1 < ∑ l with a l = a k, e l)
    (hij : i.val + 1 < j.val)
    (hshort : schwarzChristoffelEdgeAngle a e (a j.castSucc) <
      schwarzChristoffelEdgeAngle a e (a i.castSucc) + Real.pi) :
    Disjoint ((schwarzChristoffelPolygon a e z₀).edgeSet ℝ i.castSucc.castSucc)
      ((schwarzChristoffelPolygon a e z₀).edgeSet ℝ j.castSucc.castSucc) := by
  have hmem : ∀ k : Fin (n + 1), i.val ≤ k.val → k.val ≤ j.val + 1 → k ∈ Icc i.castSucc j.succ :=
    fun k h h' ↦ ⟨Fin.le_def.mpr h, Fin.le_def.mpr h'⟩
  have hangle_le : schwarzChristoffelEdgeAngle a e (a i.castSucc) ≤
      schwarzChristoffelEdgeAngle a e (a j.castSucc) :=
    hangle.monotoneOn (left_mem_Icc.mpr (Fin.mk_le_mk.mpr (by omega)))
      (right_mem_Icc.mpr (Fin.mk_le_mk.mpr (by omega))) (Fin.mk_le_mk.mpr (by omega))
  have hchord := im_exp_neg_mul_schwarzChristoffelVertex_sub_pos_of_short_turn
    a e z₀ ha i j hangle (fun k hk ↦ hfinite k
      ⟨(Fin.mk_le_mk.mpr (by simp)).trans hk.1, hk.2.trans (Fin.mk_le_mk.mpr (by simp))⟩)
    hij hshort
  exact disjoint_schwarzChristoffelPolygon_bounded_edgeSet_of_chord_sine a e z₀ ha i j
    (hfinite _ (hmem _ (by simp) (by simp; omega)))
    (hfinite _ (hmem _ (by simp) (by simp; omega)))
    (hfinite _ (hmem _ (by simp; omega) (by simp)))
    (hfinite _ (hmem _ (by simp; omega) (by simp)))
    (Or.inl ⟨hchord, Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hangle_le) (by linarith)⟩)

end TauCeti
