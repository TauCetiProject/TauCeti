/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.MaslovIndex
public import TauCeti.LowDimTopology.Heegaard.RegionBoundary
import Mathlib.Data.Fintype.EquivFin

/-!
# Corners of the regions of a Heegaard diagram, and steps along the curves

At an intersection point `p` of a Heegaard diagram the `α`- and the `β`-curve through `p` cut a
neighbourhood into four quadrants. A `TauCeti.HeegaardRegionSystem.Corner` is one of these, given by
the point and by its position with respect to the oriented `α`-curve: on the side of the arc
starting at `p` or of the arc ending there, and to the left or to the right.

From a corner one can cross the `α`-curve or the `β`-curve at `p`, or step along either curve. The
`α`-step (`TauCeti.HeegaardRegionSystem.alphaStep`) follows the `α`-arc on the boundary of the
quadrant to its other end and crosses the `β`-curve there: it goes from a region to the next one on
the same side of the `α`-curve. The `β`-step (`TauCeti.HeegaardRegionSystem.betaStep`) does the same
along the `β`-curve. Its direction depends on the signs of the crossings, which are supplied as in
`TauCeti.LowDimTopology.Heegaard.RegionBoundary`.

**Squares.** The region at a corner `c` has corners at the other ends of the two arcs which bound
the quadrant `c`. When the region has four corners and these two are different, the two steps from
`c` commute, and the four corners of the region are at `c`, at the ends of the two steps, and at
the end of both (`TauCeti.HeegaardRegionSystem.IsSquareAt.betaStep_alphaStep`,
`TauCeti.HeegaardRegionSystem.IsSquareAt.regionAt_eq_iff`). So the regions around a grid of squares
can be explored by steps in two commuting directions. The two corners differ when the boundary of
the region is a single closed walk
(`TauCeti.HeegaardRegionSystem.IsCrossingSign.isSquareAt`); a region whose boundary consists of two
closed walks with two corners each has four corners but is not a square.

## Main definitions

* `TauCeti.HeegaardRegionSystem.Corner`: the quadrants at the intersection points.
* `TauCeti.HeegaardRegionSystem.regionAt`: the region containing a quadrant.
* `TauCeti.HeegaardRegionSystem.alphaStep`, `TauCeti.HeegaardRegionSystem.betaStep`: the steps along
  the two curves.
* `TauCeti.HeegaardRegionSystem.IsSquareAt`: the region at a corner is a square.

## Main results

* `TauCeti.HeegaardRegionSystem.alphaArcBoundary_alphaBoundary_eq_corner`: the boundary of the
  `α`-part of the boundary of a domain at a point, in terms of the four corners there.
* `TauCeti.HeegaardRegionSystem.IsSquareAt.betaStep_alphaStep`: the steps commute at a square.
* `TauCeti.HeegaardRegionSystem.IsCrossingSign.isSquareAt`: a region with four corners and connected
  boundary is a square.
* `TauCeti.HeegaardRegionSystem.betaBoundary_eq_zero_of_forall`: a domain without corners whose
  multiplicity does not change across the `β`-curve at each point of a generator has no
  `β`-boundary.
* `TauCeti.HeegaardRegionSystem.exists_regionAt_swap`: the quadrants of the diagram with the two
  families of curves exchanged.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the regions of a diagram).
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), [arXiv:math/0607777](https://arxiv.org/abs/math/0607777) (diagrams whose
  regions are bigons and squares).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

/-- A quadrant at an intersection point of a Heegaard diagram, by its position with respect to the
oriented `α`-curve through the point. -/
@[ext]
structure Corner (Point : Type u) : Type u where
  /-- The intersection point. -/
  point : Point
  /-- Whether the quadrant lies along the `α`-arc starting at the point, rather than along the arc
  ending there. -/
  after : Bool
  /-- Whether the quadrant lies to the left of the `α`-curve. -/
  left : Bool
deriving DecidableEq

namespace Corner

variable {Point : Type u}

/-- The corners are the four quadrants at every point, in the order of
`TauCeti.HeegaardRegionSystem.cornerRegion`. -/
def equivProd : Corner Point ≃ Point × Fin 4 where
  toFun c := (c.point, bif c.after then bif c.left then 2 else 3 else bif c.left then 0 else 1)
  invFun q := ⟨q.1, ![false, false, true, true] q.2, ![true, false, true, false] q.2⟩
  left_inv := by rintro ⟨p, _ | _, _ | _⟩ <;> rfl
  right_inv := by rintro ⟨p, k⟩; fin_cases k <;> rfl

theorem equivProd_apply (c : Corner Point) :
    equivProd c =
      (c.point, bif c.after then bif c.left then 2 else 3 else bif c.left then 0 else 1) :=
  (rfl)

theorem equivProd_symm_apply (q : Point × Fin 4) :
    equivProd.symm q = ⟨q.1, ![false, false, true, true] q.2, ![true, false, true, false] q.2⟩ :=
  (rfl)

instance [Fintype Point] : Fintype (Corner Point) :=
  Fintype.ofEquiv _ equivProd.symm

/-- The quadrant on the other side of the `α`-curve. -/
def crossAlpha (c : Corner Point) : Corner Point :=
  ⟨c.point, c.after, !c.left⟩

/-- The quadrant on the other side of the `β`-curve. -/
def crossBeta (c : Corner Point) : Corner Point :=
  ⟨c.point, !c.after, c.left⟩

/-- The opposite quadrant. -/
def opposite (c : Corner Point) : Corner Point :=
  ⟨c.point, !c.after, !c.left⟩

/-- A corner is *positive* when walking along the boundary of its region, with the region on the
left, one arrives at the corner along the `β`-curve and leaves it along the `α`-curve. These are
the quadrants to the left of the starting `α`-arc and to the right of the ending one: a convex
corner of a domain from `x` to `y` is positive at a point of `x` and not at a point of `y`. -/
def IsPositive (c : Corner Point) : Prop :=
  c.after = c.left

instance (c : Corner Point) : Decidable c.IsPositive :=
  inferInstanceAs (Decidable (c.after = c.left))

variable (c : Corner Point)

theorem isPositive_iff : c.IsPositive ↔ c.after = c.left :=
  Iff.rfl

@[simp] theorem point_crossAlpha : c.crossAlpha.point = c.point := (rfl)

@[simp] theorem after_crossAlpha : c.crossAlpha.after = c.after := (rfl)

@[simp] theorem left_crossAlpha : c.crossAlpha.left = !c.left := (rfl)

@[simp] theorem point_crossBeta : c.crossBeta.point = c.point := (rfl)

@[simp] theorem after_crossBeta : c.crossBeta.after = !c.after := (rfl)

@[simp] theorem left_crossBeta : c.crossBeta.left = c.left := (rfl)

@[simp] theorem point_opposite : c.opposite.point = c.point := (rfl)

@[simp] theorem after_opposite : c.opposite.after = !c.after := (rfl)

@[simp] theorem left_opposite : c.opposite.left = !c.left := (rfl)

@[simp] theorem crossAlpha_crossAlpha : c.crossAlpha.crossAlpha = c := by
  simp [crossAlpha]

@[simp] theorem crossBeta_crossBeta : c.crossBeta.crossBeta = c := by
  simp [crossBeta]

@[simp] theorem opposite_opposite : c.opposite.opposite = c := by
  simp [opposite]

@[simp] theorem crossAlpha_crossBeta : c.crossBeta.crossAlpha = c.opposite := (rfl)

@[simp] theorem crossBeta_crossAlpha : c.crossAlpha.crossBeta = c.opposite := (rfl)

@[simp] theorem crossAlpha_opposite : c.opposite.crossAlpha = c.crossBeta := by
  simp [opposite, crossAlpha, crossBeta]

@[simp] theorem crossBeta_opposite : c.opposite.crossBeta = c.crossAlpha := by
  simp [opposite, crossAlpha, crossBeta]

@[simp] theorem opposite_ne : c.opposite ≠ c := fun h => by
  simpa [opposite] using congrArg Corner.left h

@[simp] theorem crossAlpha_ne : c.crossAlpha ≠ c := fun h => by
  simpa [crossAlpha] using congrArg Corner.left h

@[simp] theorem crossBeta_ne : c.crossBeta ≠ c := fun h => by
  simpa [crossBeta] using congrArg Corner.after h

@[simp] theorem crossAlpha_ne_crossBeta : c.crossAlpha ≠ c.crossBeta := fun h => by
  simpa [crossAlpha, crossBeta] using congrArg Corner.left h

@[simp] theorem opposite_ne_crossAlpha : c.opposite ≠ c.crossAlpha := fun h => by
  simpa [crossAlpha, opposite] using congrArg Corner.after h

@[simp] theorem opposite_ne_crossBeta : c.opposite ≠ c.crossBeta := fun h => by
  simpa [crossBeta, opposite] using congrArg Corner.left h

@[simp] theorem isPositive_crossAlpha : c.crossAlpha.IsPositive ↔ ¬c.IsPositive := by
  rcases c with ⟨p, _ | _, _ | _⟩ <;> simp [crossAlpha, IsPositive]

@[simp] theorem isPositive_crossBeta : c.crossBeta.IsPositive ↔ ¬c.IsPositive := by
  rcases c with ⟨p, _ | _, _ | _⟩ <;> simp [crossBeta, IsPositive]

@[simp] theorem isPositive_opposite : c.opposite.IsPositive ↔ c.IsPositive := by
  rcases c with ⟨p, _ | _, _ | _⟩ <;> simp [opposite, IsPositive]

variable {c} {d : Corner Point}

/-- Corners of which one is positive and the other not are different. -/
theorem ne_of_not_isPositive_iff (h : ¬(d.IsPositive ↔ c.IsPositive)) : d ≠ c :=
  fun e => h (e ▸ Iff.rfl)

/-- The four corners at a point. -/
theorem eq_or_eq_of_point_eq (h : d.point = c.point) :
    d = c ∨ d = c.crossAlpha ∨ d = c.crossBeta ∨ d = c.opposite := by
  rcases c with ⟨p, _ | _, _ | _⟩ <;> rcases d with ⟨q, _ | _, _ | _⟩ <;>
    simp_all [crossAlpha, crossBeta, opposite]

/-- Two corners at the same point which are both positive, or both not, are equal or opposite. -/
theorem eq_or_eq_opposite_of_point_eq (h : d.point = c.point)
    (hp : d.IsPositive ↔ c.IsPositive) : d = c ∨ d = c.opposite := by
  rcases eq_or_eq_of_point_eq h with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · simp at hp
  · simp at hp
  · exact .inr rfl

/-- A sum over the four quadrants at a point. -/
theorem sum_ite_point_eq [Fintype Point] [DecidableEq Point] {M : Type*} [AddCommMonoid M]
    (f : Corner Point → M) (c : Corner Point) :
    ∑ d, (if d.point = c.point then f d else 0) =
      f c + f c.crossAlpha + (f c.crossBeta + f c.opposite) := by
  rw [← equivProd.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single c.point]
  · rcases c with ⟨p, _ | _, _ | _⟩ <;>
      simp [Fin.sum_univ_four, equivProd, crossAlpha, crossBeta, opposite] <;> abel
  · intro p _ hp
    simp [equivProd, hp]
  · simp

end Corner

open Corner

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- The region containing a quadrant. -/
def regionAt (c : Corner Point) : Region :=
  bif c.left then H.alphaLeft (bif c.after then c.point else H.alphaNext.symm c.point)
    else H.alphaRight (bif c.after then c.point else H.alphaNext.symm c.point)

@[simp]
theorem regionAt_mk_true_true (p : Point) : H.regionAt ⟨p, true, true⟩ = H.alphaLeft p := (rfl)

@[simp]
theorem regionAt_mk_true_false (p : Point) : H.regionAt ⟨p, true, false⟩ = H.alphaRight p := (rfl)

@[simp]
theorem regionAt_mk_false_true (p : Point) :
    H.regionAt ⟨p, false, true⟩ = H.alphaLeft (H.alphaNext.symm p) := (rfl)

@[simp]
theorem regionAt_mk_false_false (p : Point) :
    H.regionAt ⟨p, false, false⟩ = H.alphaRight (H.alphaNext.symm p) := (rfl)

/-- The quadrants of the exchanged diagram: crossing the `β`-curve there is crossing the `α`-curve
in the original diagram. -/
theorem exists_regionAt_swap (c : Corner Point) : ∃ d : Corner Point, d.point = c.point ∧
    H.swap.regionAt d = H.regionAt c ∧ H.swap.regionAt d.crossBeta = H.regionAt c.crossAlpha := by
  obtain ⟨p, a, l⟩ := c
  have hβ (a l : Bool) : (⟨p, a, l⟩ : Corner Point).crossBeta = ⟨p, !a, l⟩ := by ext <;> simp
  have hα (a l : Bool) : (⟨p, a, l⟩ : Corner Point).crossAlpha = ⟨p, a, !l⟩ := by ext <;> simp
  rcases isCrossingCompatible_iff.mp (H.crossingCompatible p) with
    ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · exact ⟨⟨p, l, !a⟩, rfl, by cases a <;> cases l <;> simp [h₁, h₂, h₃, h₄],
      by rw [hα, hβ]; cases a <;> cases l <;> simp [h₁, h₂, h₃, h₄]⟩
  · exact ⟨⟨p, !l, a⟩, rfl, by cases a <;> cases l <;> simp [h₁, h₂, h₃, h₄],
      by rw [hα, hβ]; cases a <;> cases l <;> simp [h₁, h₂, h₃, h₄]⟩

/-- The region at a corner, in the numbering of the corners by `Fin 4`. -/
theorem regionAt_eq_cornerRegion (c : Corner Point) :
    H.regionAt c = H.cornerRegion (equivProd c).1 (equivProd c).2 := by
  rcases c with ⟨p, _ | _, _ | _⟩ <;> simp [regionAt, equivProd, cornerRegion_eq]

/-- The number of corners of a region counts the quadrants it contains. -/
theorem cornerCount_eq_card_regionAt [Fintype Point] [DecidableEq Region] (r : Region) :
    H.cornerCount r = Finset.card {c : Corner Point | H.regionAt c = r} := by
  rw [cornerCount_eq_card]
  refine (Finset.card_equiv equivProd fun c => ?_).symm
  simp [regionAt_eq_cornerRegion]

/-- The point measure of a domain is a quarter of its total multiplicity on the four quadrants. -/
theorem pointMeasure_eq_sum_regionAt (D : Region → ℤ) (c : Corner Point) :
    H.pointMeasure D c.point = ((D (H.regionAt c) + D (H.regionAt c.crossAlpha) +
      (D (H.regionAt c.crossBeta) + D (H.regionAt c.opposite)) : ℤ) : ℚ) / 4 := by
  rw [pointMeasure_apply]
  rcases c with ⟨p, _ | _, _ | _⟩ <;>
    simp [regionAt, crossAlpha, crossBeta, opposite] <;> ring

/-- A nonnegative domain has point measure zero at a point exactly when it has multiplicity zero on
the quadrants there. -/
theorem pointMeasure_eq_zero_iff_regionAt {D : Region → ℤ} (hD : 0 ≤ D) (p : Point) :
    H.pointMeasure D p = 0 ↔ ∀ c : Corner Point, c.point = p → D (H.regionAt c) = 0 := by
  rw [H.pointMeasure_eq_zero_iff hD]
  refine ⟨fun h c hc => ?_, fun h k => ?_⟩
  · subst hc
    rw [regionAt_eq_cornerRegion]
    exact h _
  · simpa [regionAt_eq_cornerRegion] using h (equivProd.symm (p, k)) rfl

/-- At a point of point measure `1 / 4` the multiplicities of the four quadrants sum to one. -/
theorem sum_regionAt_eq_one_of_pointMeasure_eq_inv_four {D : Region → ℤ} {c : Corner Point}
    (h : H.pointMeasure D c.point = 4⁻¹) :
    D (H.regionAt c) + D (H.regionAt c.crossAlpha) +
      (D (H.regionAt c.crossBeta) + D (H.regionAt c.opposite)) = 1 := by
  rw [pointMeasure_eq_sum_regionAt, div_eq_iff (by norm_num), inv_mul_cancel₀ (by norm_num)] at h
  exact_mod_cast h

/-- A nonnegative domain covers only one quadrant at a point of point measure `1 / 4`. -/
theorem eq_of_pointMeasure_eq_inv_four {D : Region → ℤ} (hD : 0 ≤ D) {c d : Corner Point}
    (h : H.pointMeasure D c.point = 4⁻¹) (hdc : d.point = c.point) (hc : 1 ≤ D (H.regionAt c))
    (hd : 1 ≤ D (H.regionAt d)) : d = c := by
  have h₀ := H.sum_regionAt_eq_one_of_pointMeasure_eq_inv_four h
  have h₁ : 0 ≤ D (H.regionAt c.crossAlpha) := hD _
  have h₂ : 0 ≤ D (H.regionAt c.crossBeta) := hD _
  have h₃ : 0 ≤ D (H.regionAt c.opposite) := hD _
  rcases eq_or_eq_of_point_eq hdc with rfl | rfl | rfl | rfl
  · rfl
  all_goals omega

/-- **The corner of a domain at a point.** The boundary of the `α`-part of the boundary of a domain
at a point is, up to the sign of a quadrant `c` there, the alternating sum of the multiplicities of
the domain on the four quadrants. -/
theorem alphaArcBoundary_alphaBoundary_eq_corner (D : Region → ℤ) (c : Corner Point) :
    H.alphaArcBoundary (H.alphaBoundary D) c.point =
      (if c.IsPositive then -1 else 1) * (D (H.regionAt c) + D (H.regionAt c.opposite) -
        D (H.regionAt c.crossAlpha) - D (H.regionAt c.crossBeta)) := by
  rw [alphaArcBoundary_apply, alphaBoundary_apply, alphaBoundary_apply]
  rcases c with ⟨p, _ | _, _ | _⟩ <;>
    simp [regionAt, crossAlpha, crossBeta, opposite, IsPositive] <;> ring

/-- Suppose that the boundary of the `α`-part of the boundary of a nonnegative domain has a negative
coefficient at the point of `c` if `c` is positive, and a positive coefficient otherwise. Then the
domain covers `c` or the opposite quadrant. -/
theorem one_le_regionAt_or_one_le_regionAt_opposite {D : Region → ℤ} (hD : 0 ≤ D)
    (c : Corner Point)
    (h : 0 < (if c.IsPositive then -1 else 1) * H.alphaArcBoundary (H.alphaBoundary D) c.point) :
    1 ≤ D (H.regionAt c) ∨ 1 ≤ D (H.regionAt c.opposite) := by
  have h₁ : 0 ≤ D (H.regionAt c.crossAlpha) := hD _
  have h₂ : 0 ≤ D (H.regionAt c.crossBeta) := hD _
  rw [H.alphaArcBoundary_alphaBoundary_eq_corner] at h
  split_ifs at h <;> omega

variable {H} in
/-- A nonnegative domain from `x` to `y` covers a positive quadrant at every point of `x` which is
not used by `y`. -/
theorem IsDomainBetween.exists_isPositive_one_le {x y : H.Generator} {D : Region → ℤ}
    (hD : H.IsDomainBetween x y D) (hD0 : 0 ≤ D) {a : Fin n} (ha : H.point x a ≠ H.point y a) :
    ∃ c : Corner Point, c.point = H.point x a ∧ c.IsPositive ∧ 1 ≤ D (H.regionAt c) := by
  let q : Corner Point := ⟨H.point x a, true, true⟩
  have hq : q.IsPositive := q.isPositive_iff.mpr rfl
  rcases H.one_le_regionAt_or_one_le_regionAt_opposite hD0 q (by
    rw [ite_eq_left hq, hD.alphaArcBoundary_alphaBoundary_point_left ha]; norm_num) with h | h
  · exact ⟨q, rfl, hq, h⟩
  · exact ⟨q.opposite, point_opposite q, q.isPositive_opposite.mpr hq, h⟩

variable {H} in
/-- A nonnegative domain from `x` to `y` covers a quadrant which is not positive at every point of
`y` which is not used by `x`. -/
theorem IsDomainBetween.exists_not_isPositive_one_le {x y : H.Generator} {D : Region → ℤ}
    (hD : H.IsDomainBetween x y D) (hD0 : 0 ≤ D) {a : Fin n} (ha : H.point x a ≠ H.point y a) :
    ∃ c : Corner Point, c.point = H.point y a ∧ ¬c.IsPositive ∧ 1 ≤ D (H.regionAt c) := by
  let q : Corner Point := ⟨H.point y a, true, false⟩
  have hq : ¬q.IsPositive := fun h => Bool.false_ne_true ((q.isPositive_iff.mp h).symm)
  rcases H.one_le_regionAt_or_one_le_regionAt_opposite hD0 q (by
    rw [ite_eq_right hq, hD.alphaArcBoundary_alphaBoundary_point_right ha]; norm_num) with h | h
  · exact ⟨q, rfl, hq, h⟩
  · exact ⟨q.opposite, point_opposite q, by simpa using hq, h⟩

/-! ### Steps along the curves -/

/-- The step along the `α`-curve: from a quadrant, follow the `α`-arc on its boundary to the other
end and cross the `β`-curve there. -/
def alphaStep : Equiv.Perm (Corner Point) where
  toFun c := ⟨bif c.after then H.alphaNext c.point else H.alphaNext.symm c.point, c.after, c.left⟩
  invFun c :=
    ⟨bif c.after then H.alphaNext.symm c.point else H.alphaNext c.point, c.after, c.left⟩
  left_inv := by rintro ⟨p, _ | _, l⟩ <;> simp
  right_inv := by rintro ⟨p, _ | _, l⟩ <;> simp

/-- The other end of the `β`-arc on the boundary of a quadrant, for the signs `σ` of the
crossings: the arc starts at the point of the quadrant exactly when the quadrant is to the left of
the `α`-curve at a positive crossing or to its right at a negative one. -/
private def betaEnd (σ : Point → Bool) (p : Point) (l : Bool) : Point :=
  bif l == σ p then H.betaNext p else H.betaNext.symm p

/-- The step along the `β`-curve, for the signs `σ` of the crossings: from a quadrant, follow the
`β`-arc on its boundary to the other end and cross the `α`-curve there. The position of the new
quadrant with respect to the `α`-curve there is reversed when the two crossings have opposite
signs. -/
def betaStep (σ : Point → Bool) : Equiv.Perm (Corner Point) where
  toFun c := ⟨H.betaEnd σ c.point c.left,
    c.after ^^ (σ c.point ^^ σ (H.betaEnd σ c.point c.left)),
    c.left ^^ (σ c.point ^^ σ (H.betaEnd σ c.point c.left))⟩
  invFun c := ⟨H.betaEnd σ c.point (!c.left),
    c.after ^^ (σ c.point ^^ σ (H.betaEnd σ c.point (!c.left))),
    c.left ^^ (σ c.point ^^ σ (H.betaEnd σ c.point (!c.left)))⟩
  left_inv := by
    rintro ⟨p, a, l⟩
    cases h : σ p <;> cases h₁ : σ (H.betaNext p) <;> cases h₂ : σ (H.betaNext.symm p) <;>
      cases l <;> simp [betaEnd, h, h₁, h₂]
  right_inv := by
    rintro ⟨p, a, l⟩
    cases h : σ p <;> cases h₁ : σ (H.betaNext p) <;> cases h₂ : σ (H.betaNext.symm p) <;>
      cases l <;> simp [betaEnd, h, h₁, h₂]

variable (σ : Point → Bool) (c : Corner Point)

/-- The `α`-step moves to the next or the previous point on the `α`-curve. -/
theorem point_alphaStep :
    (H.alphaStep c).point = bif c.after then H.alphaNext c.point else H.alphaNext.symm c.point :=
  (rfl)

@[simp] theorem after_alphaStep : (H.alphaStep c).after = c.after := (rfl)

@[simp] theorem left_alphaStep : (H.alphaStep c).left = c.left := (rfl)

/-- The `β`-step moves to the next point on the `β`-curve when the quadrant is to the left of the
`α`-curve at a positive crossing or to its right at a negative one, and to the previous point
otherwise. -/
theorem point_betaStep : (H.betaStep σ c).point =
    bif c.left == σ c.point then H.betaNext c.point else H.betaNext.symm c.point :=
  (rfl)

/-- The `β`-step keeps the position along the `α`-curve when the two crossings have the same
sign, and reverses it otherwise. -/
theorem after_betaStep :
    (H.betaStep σ c).after = (c.after ^^ (σ c.point ^^ σ (H.betaStep σ c).point)) :=
  (rfl)

/-- The `β`-step keeps the side of the `α`-curve when the two crossings have the same sign, and
reverses it otherwise. -/
theorem left_betaStep :
    (H.betaStep σ c).left = (c.left ^^ (σ c.point ^^ σ (H.betaStep σ c).point)) :=
  (rfl)

@[simp]
theorem alpha_point_alphaStep : H.alpha (H.alphaStep c).point = H.alpha c.point := by
  rcases c with ⟨p, _ | _, l⟩ <;> simp [alphaStep]

@[simp]
theorem beta_point_betaStep : H.beta (H.betaStep σ c).point = H.beta c.point := by
  rcases c with ⟨p, a, l⟩
  by_cases h : l = σ p <;> simp [betaStep, betaEnd, h]

@[simp]
theorem isPositive_alphaStep : (H.alphaStep c).IsPositive ↔ c.IsPositive :=
  Iff.rfl

@[simp]
theorem isPositive_betaStep : (H.betaStep σ c).IsPositive ↔ c.IsPositive := by
  simp [betaStep, IsPositive]

@[simp]
theorem alphaStep_crossAlpha : H.alphaStep c.crossAlpha = (H.alphaStep c).crossAlpha :=
  (rfl)

@[simp]
theorem betaStep_crossBeta : H.betaStep σ c.crossBeta = (H.betaStep σ c).crossBeta := by
  simp [betaStep, crossBeta]

/-- The `β`-steps from a quadrant reach every point of its `β`-curve. -/
theorem exists_point_betaStep_pow_eq [Finite Point] {p : Point} (hp : H.beta p = H.beta c.point) :
    ∃ m : ℕ, ((H.betaStep σ ^ m) c).point = p := by
  -- The steps always go in the same direction along the curve.
  have hstep (m : ℕ) : ((H.betaStep σ ^ m) c).point =
        ((bif c.left == σ c.point then H.betaNext else H.betaNext⁻¹) ^ m) c.point ∧
      (((H.betaStep σ ^ m) c).left == σ ((H.betaStep σ ^ m) c).point) =
        (c.left == σ c.point) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih.1]
      refine ⟨?_, ?_⟩
      · rw [point_betaStep, ih.2]
        cases c.left == σ c.point <;> rfl
      · rw [left_betaStep, ← ih.2]
        cases ((H.betaStep σ ^ m) c).left <;> cases σ ((H.betaStep σ ^ m) c).point <;>
          cases σ (H.betaStep σ ((H.betaStep σ ^ m) c)).point <;> rfl
  have hcyc : (bif c.left == σ c.point then H.betaNext else H.betaNext⁻¹).SameCycle c.point p := by
    cases c.left == σ c.point
    · exact (H.sameCycle_betaNext_of_beta_eq hp.symm).inv
    · exact H.sameCycle_betaNext_of_beta_eq hp.symm
  obtain ⟨m, hm⟩ := hcyc.exists_nat_pow_eq
  exact ⟨m, (hstep m).1.trans hm⟩

/-- Stepping along the `α`-curve and turning back. -/
@[simp]
theorem alphaStep_crossBeta_alphaStep :
    H.alphaStep (H.alphaStep c).crossBeta = c.crossBeta := by
  rcases c with ⟨p, _ | _, l⟩ <;> simp [alphaStep, crossBeta]

/-- Stepping along the `β`-curve and turning back. -/
@[simp]
theorem betaStep_crossAlpha_betaStep :
    H.betaStep σ (H.betaStep σ c).crossAlpha = c.crossAlpha := by
  rcases c with ⟨p, a, l⟩
  cases h : σ p <;> cases h₁ : σ (H.betaNext p) <;> cases h₂ : σ (H.betaNext.symm p) <;>
    cases l <;> simp [betaStep, betaEnd, crossAlpha, h, h₁, h₂]

/-- The `α`-step from the opposite of the end of an `α`-step leads back. -/
@[simp]
theorem alphaStep_opposite_alphaStep : H.alphaStep (H.alphaStep c).opposite = c.opposite := by
  rw [← crossBeta_crossAlpha, ← alphaStep_crossAlpha, alphaStep_crossBeta_alphaStep,
    crossBeta_crossAlpha]

/-- The `β`-step from the opposite of the end of a `β`-step leads back. -/
@[simp]
theorem betaStep_opposite_betaStep : H.betaStep σ (H.betaStep σ c).opposite = c.opposite := by
  rw [← crossAlpha_crossBeta, ← betaStep_crossBeta, betaStep_crossAlpha_betaStep,
    crossAlpha_crossBeta]

/-- The `α`-step never ends in the opposite quadrant. -/
theorem alphaStep_ne_opposite : H.alphaStep c ≠ c.opposite := fun h => by
  simpa [alphaStep, opposite] using congrArg Corner.after h

/-- The `β`-step never ends in the opposite quadrant. -/
theorem betaStep_ne_opposite : H.betaStep σ c ≠ c.opposite := fun h => by
  have hp : H.betaEnd σ c.point c.left = c.point := congrArg Corner.point h
  simpa [betaStep, opposite, hp] using congrArg Corner.left h

/-- If a permutation `T` is undone by itself across `f`, so are its powers. -/
private theorem pow_apply_apply_pow_apply {α : Type*} {T : Equiv.Perm α}
    {f : α → α} (h : ∀ a, T (f (T a)) = f a) (m : ℕ) (a : α) : (T ^ m) (f ((T ^ m) a)) = f a := by
  have hs : Function.Semiconj f T T.symm := fun a => by rw [← h a, Equiv.symm_apply_apply]
  rw [Equiv.Perm.coe_pow, (hs.iterate_right m) a]
  exact Function.LeftInverse.iterate T.apply_symm_apply m (f a)

/-- Steps along the `α`-curve, turning back across the `β`-curve. -/
@[simp]
theorem alphaStep_pow_crossBeta_alphaStep_pow (i : ℕ) :
    (H.alphaStep ^ i) ((H.alphaStep ^ i) c).crossBeta = c.crossBeta :=
  pow_apply_apply_pow_apply (fun d => H.alphaStep_crossBeta_alphaStep d) i c

/-- Steps along the `β`-curve, turning back across the `α`-curve. -/
@[simp]
theorem betaStep_pow_crossAlpha_betaStep_pow (j : ℕ) :
    (H.betaStep σ ^ j) ((H.betaStep σ ^ j) c).crossAlpha = c.crossAlpha :=
  pow_apply_apply_pow_apply (fun d => H.betaStep_crossAlpha_betaStep σ d) j c

/-- Steps along the `α`-curve from the opposite of their end lead back. -/
@[simp]
theorem alphaStep_pow_opposite_alphaStep_pow (i : ℕ) :
    (H.alphaStep ^ i) ((H.alphaStep ^ i) c).opposite = c.opposite :=
  pow_apply_apply_pow_apply (fun d => H.alphaStep_opposite_alphaStep d) i c

/-- Steps along the `β`-curve from the opposite of their end lead back. -/
@[simp]
theorem betaStep_pow_opposite_betaStep_pow (j : ℕ) :
    (H.betaStep σ ^ j) ((H.betaStep σ ^ j) c).opposite = c.opposite :=
  pow_apply_apply_pow_apply (fun d => H.betaStep_opposite_betaStep σ d) j c

/-- Steps along the `α`-curve commute with crossing it. -/
@[simp]
theorem alphaStep_pow_crossAlpha (i : ℕ) :
    (H.alphaStep ^ i) c.crossAlpha = ((H.alphaStep ^ i) c).crossAlpha := by
  rw [Equiv.Perm.coe_pow]
  exact (Function.Commute.iterate_left (fun d => H.alphaStep_crossAlpha d) i) c

/-- Steps along the `β`-curve commute with crossing it. -/
@[simp]
theorem betaStep_pow_crossBeta (j : ℕ) :
    (H.betaStep σ ^ j) c.crossBeta = ((H.betaStep σ ^ j) c).crossBeta := by
  rw [Equiv.Perm.coe_pow]
  exact (Function.Commute.iterate_left (fun d => H.betaStep_crossBeta σ d) j) c

/-- Steps along the `α`-curve never end in the opposite quadrant: they keep the side of the
`α`-curve. -/
theorem alphaStep_pow_ne_opposite (i : ℕ) : (H.alphaStep ^ i) c ≠ c.opposite := by
  have h : ((H.alphaStep ^ i) c).left = c.left := by
    rw [Equiv.Perm.coe_pow]
    exact congrFun (Function.iterate_invariant (funext fun d => H.left_alphaStep d) i) c
  intro e
  simp [e] at h

/-- Steps along the `β`-curve never end in the opposite quadrant: they keep the side of the
`β`-curve. -/
theorem betaStep_pow_ne_opposite (j : ℕ) : (H.betaStep σ ^ j) c ≠ c.opposite := by
  have hstep : (fun d : Corner Point => d.after ^^ σ d.point) ∘ H.betaStep σ =
      fun d => d.after ^^ σ d.point := funext fun d => by
    simp only [Function.comp_apply, after_betaStep]
    cases d.after <;> cases σ d.point <;> cases σ (H.betaStep σ d).point <;> rfl
  have h := congrFun (Function.iterate_invariant hstep j) c
  rw [← Equiv.Perm.coe_pow] at h
  intro e
  simp [e] at h

/-- The quadrant reached before crossing the `β`-curve at the end of an `α`-step is in the same
region. -/
@[simp]
theorem regionAt_crossBeta_alphaStep : H.regionAt (H.alphaStep c).crossBeta = H.regionAt c := by
  rcases c with ⟨p, _ | _, l⟩ <;> simp [alphaStep, crossBeta, regionAt]

/-- The quadrant opposite the end of an `α`-step is in the region across the `α`-curve from the
quadrant where the step starts. -/
@[simp]
theorem regionAt_opposite_alphaStep :
    H.regionAt (H.alphaStep c).opposite = H.regionAt c.crossAlpha := by
  rw [← crossBeta_crossAlpha, ← alphaStep_crossAlpha, regionAt_crossBeta_alphaStep]

variable {H σ}

/-- The region at a corner in terms of the `β`-arcs. -/
private theorem IsCrossingSign.regionAt_eq (hσ : H.IsCrossingSign σ) (c : Corner Point) :
    H.regionAt c = bif c.after ^^ σ c.point then
        H.betaLeft (bif c.left == σ c.point then c.point else H.betaNext.symm c.point)
      else H.betaRight (bif c.left == σ c.point then c.point else H.betaNext.symm c.point) := by
  rcases c with ⟨p, a, l⟩
  have := H.isCrossingSign_iff.1 hσ p
  simp only [isPositiveCrossing_iff] at this
  cases h : σ p <;> cases a <;> cases l <;> simp_all [regionAt]

/-- The quadrant reached before crossing the `α`-curve at the end of a `β`-step is in the same
region. -/
theorem IsCrossingSign.regionAt_crossAlpha_betaStep (hσ : H.IsCrossingSign σ) (c : Corner Point) :
    H.regionAt (H.betaStep σ c).crossAlpha = H.regionAt c := by
  rw [hσ.regionAt_eq, hσ.regionAt_eq]
  rcases c with ⟨p, a, l⟩
  cases h : σ p <;> cases h₁ : σ (H.betaNext p) <;> cases h₂ : σ (H.betaNext.symm p) <;>
    cases l <;> cases a <;> simp [betaStep, betaEnd, crossAlpha, h, h₁, h₂]

/-- The quadrant opposite the end of a `β`-step is in the region across the `β`-curve from the
quadrant where the step starts. -/
theorem IsCrossingSign.regionAt_opposite_betaStep (hσ : H.IsCrossingSign σ) (c : Corner Point) :
    H.regionAt (H.betaStep σ c).opposite = H.regionAt c.crossBeta := by
  rw [← crossAlpha_crossBeta, ← betaStep_crossBeta, hσ.regionAt_crossAlpha_betaStep]

/-! ### Multiplicities along the curves -/

/-- The multiplicity of `D` drops across the `α`-curve by the same amount before and after an
`α`-step, up to the corner of `D` at the end of the step. -/
theorem sub_crossAlpha_alphaStep (D : Region → ℤ) (c : Corner Point) :
    D (H.regionAt (H.alphaStep c)) - D (H.regionAt (H.alphaStep c).crossAlpha) =
      D (H.regionAt c) - D (H.regionAt c.crossAlpha) -
        (if c.IsPositive then 1 else -1) *
          H.alphaArcBoundary (H.alphaBoundary D) (H.alphaStep c).point := by
  rw [H.alphaArcBoundary_alphaBoundary_eq_corner D (H.alphaStep c), regionAt_crossBeta_alphaStep,
    regionAt_opposite_alphaStep]
  simp only [isPositive_alphaStep]
  split_ifs <;> ring

/-- The multiplicity of `D` drops across the `β`-curve by the same amount before and after a
`β`-step, up to the corner of `D` at the end of the step. -/
theorem IsCrossingSign.sub_crossBeta_betaStep (hσ : H.IsCrossingSign σ) (D : Region → ℤ)
    (c : Corner Point) :
    D (H.regionAt (H.betaStep σ c)) - D (H.regionAt (H.betaStep σ c).crossBeta) =
      D (H.regionAt c) - D (H.regionAt c.crossBeta) -
        (if c.IsPositive then 1 else -1) *
          H.alphaArcBoundary (H.alphaBoundary D) (H.betaStep σ c).point := by
  rw [H.alphaArcBoundary_alphaBoundary_eq_corner D (H.betaStep σ c),
    hσ.regionAt_crossAlpha_betaStep, hσ.regionAt_opposite_betaStep]
  simp only [isPositive_betaStep]
  split_ifs <;> ring

/-- A domain whose multiplicity does not change across the `β`-curves at the points of a generator
has no `β`-boundary, if its boundary has no corners: the `β`-boundary is then constant along each
`β`-curve, and each `β`-curve contains a point of the generator. -/
theorem betaBoundary_eq_zero_of_forall {x : H.Generator} {D : Region → ℤ}
    (hD : H.alphaArcBoundary (H.alphaBoundary D) = 0)
    (h : ∀ i, ∃ d : Corner Point,
      d.point = H.point x i ∧ D (H.regionAt d) = D (H.regionAt d.crossBeta)) :
    H.betaBoundary D = 0 := by
  obtain ⟨σ, hσ⟩ := H.exists_isCrossingSign
  have hβ := H.boundary_boundary_eq_zero D
  rw [hD, zero_add, betaArcBoundary_eq_zero_iff] at hβ
  obtain ⟨b, hb⟩ := hβ
  -- The two quadrants across the `β`-curve at a corner lie on the two sides of one `β`-arc.
  have h₀ (i : Fin n) : b (H.beta (H.point x i)) = 0 := by
    obtain ⟨d, hd, hd'⟩ := h i
    rw [hσ.regionAt_eq, hσ.regionAt_eq, after_crossBeta, point_crossBeta, left_crossBeta,
      Bool.not_xor] at hd'
    set q := bif d.left == σ d.point then d.point else H.betaNext.symm d.point
    have hq : H.beta q = H.beta d.point := by
      simp only [q]
      cases d.left == σ d.point <;> simp [beta_betaNext_symm]
    rw [← hd, ← hq, ← hb, betaBoundary_apply, sub_eq_zero]
    generalize (d.after ^^ σ d.point) = a at hd'
    cases a <;> simp only [Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false] at hd'
    exacts [hd'.symm, hd']
  ext p
  rw [hb, Pi.zero_apply]
  simpa using h₀ (x.1.symm (H.beta p))

/-- The side of an arc along which the boundary walk leaves a corner. -/
private def nextSide (H : HeegaardRegionSystem n Point Region Basepoint) (σ : Point → Bool)
    (c : Corner Point) : ArcSide Point :=
  match c.after, c.left with
  | true, true => .alphaLeft c.point
  | false, false => .alphaRight (H.alphaNext.symm c.point)
  | false, true => bif σ c.point then .betaLeft c.point else .betaRight (H.betaNext.symm c.point)
  | true, false => bif σ c.point then .betaRight (H.betaNext.symm c.point) else .betaLeft c.point

private theorem nextSide_injective : Function.Injective (H.nextSide σ) := by
  rintro ⟨p, a, l⟩ ⟨q, b, m⟩ h
  cases a <;> cases l <;> cases b <;> cases m <;> cases hp : σ p <;> cases hq : σ q <;>
    simp_all [nextSide]

private theorem IsCrossingSign.sideRegion_nextSide (hσ : H.IsCrossingSign σ) (c : Corner Point) :
    H.sideRegion (H.nextSide σ c) = H.regionAt c := by
  rcases c with ⟨p, a, l⟩
  have := H.isCrossingSign_iff.1 hσ p
  simp only [isPositiveCrossing_iff] at this
  cases a <;> cases l <;> cases h : σ p <;> simp_all [nextSide, regionAt]

/-- From a positive corner the boundary walk follows an `α`-arc, and from the others a `β`-arc. -/
private theorem boundaryNext_nextSide (c : Corner Point) :
    H.boundaryNext σ (H.nextSide σ c) = H.nextSide σ
      (if c.IsPositive then (H.alphaStep c).crossBeta else (H.betaStep σ c).crossAlpha) := by
  rcases c with ⟨p, a, l⟩
  cases a <;> cases l <;> cases h : σ p <;> cases h₁ : σ (H.betaNext p) <;>
    cases h₂ : σ (H.betaNext.symm p) <;>
    simp [nextSide, h, h₁, h₂, IsPositive, alphaStep, betaStep, betaEnd, crossAlpha, crossBeta]

/-! ### Squares -/

/-- For compatible signs of the crossings, the quadrants at the other ends of the two arcs bounding
a quadrant `c`, and the quadrant opposite the end of the two steps from `c`, taken in either order,
lie in the region of `c`. -/
private theorem IsCrossingSign.regionAt_corners (hσ : H.IsCrossingSign σ) (c : Corner Point) :
    H.regionAt (H.alphaStep c).crossBeta = H.regionAt c ∧
      H.regionAt (H.betaStep σ c).crossAlpha = H.regionAt c ∧
        H.regionAt (H.betaStep σ (H.alphaStep c)).opposite = H.regionAt c ∧
          H.regionAt (H.alphaStep (H.betaStep σ c)).opposite = H.regionAt c := by
  refine ⟨H.regionAt_crossBeta_alphaStep c, hσ.regionAt_crossAlpha_betaStep c, ?_, ?_⟩
  · rw [hσ.regionAt_opposite_betaStep, regionAt_crossBeta_alphaStep]
  · rw [regionAt_opposite_alphaStep, hσ.regionAt_crossAlpha_betaStep]

/-- If the corners at the other ends of the two arcs bounding the quadrant `c` differ, then the
opposite of the end of the two steps from `c`, taken in either order, is not `c`. -/
private theorem opposite_betaStep_alphaStep_ne
    (h : (H.alphaStep c).crossBeta ≠ (H.betaStep σ c).crossAlpha) :
    (H.betaStep σ (H.alphaStep c)).opposite ≠ c ∧ (H.alphaStep (H.betaStep σ c)).opposite ≠ c := by
  constructor <;> intro hc <;> apply h
  · rw [← crossAlpha_crossBeta, ← betaStep_crossBeta] at hc
    simpa using (congrArg (fun d => (H.betaStep σ d).crossAlpha) hc)
  · rw [← crossBeta_crossAlpha, ← alphaStep_crossAlpha] at hc
    simpa using (congrArg (fun d => (H.alphaStep d).crossBeta) hc).symm

/-- The four corners of the region at a square are distinct. -/
private theorem notMem_corners [DecidableEq Point]
    (h : (H.alphaStep c).crossBeta ≠ (H.betaStep σ c).crossAlpha) :
    c ∉ ({(H.alphaStep c).crossBeta, (H.betaStep σ c).crossAlpha,
      (H.betaStep σ (H.alphaStep c)).opposite} : Finset (Corner Point)) ∧
    (H.alphaStep c).crossBeta ∉ ({(H.betaStep σ c).crossAlpha,
      (H.betaStep σ (H.alphaStep c)).opposite} : Finset (Corner Point)) ∧
    (H.betaStep σ c).crossAlpha ≠ (H.betaStep σ (H.alphaStep c)).opposite := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨⟨ne_of_not_isPositive_iff (by simp), ne_of_not_isPositive_iff (by simp),
    (opposite_betaStep_alphaStep_ne c h).1.symm⟩, ⟨h, ne_of_not_isPositive_iff (by simp)⟩,
    ne_of_not_isPositive_iff (by simp)⟩

variable {c}

variable [Fintype Point] [DecidableEq Region]

variable (H σ) in
/-- The region at the corner `c` is a *square*: it has four corners, and the two arcs bounding the
quadrant `c` have different corners of the region at their other ends. The second condition excludes
a region with four corners whose boundary consists of two closed walks with two corners each. -/
def IsSquareAt (c : Corner Point) : Prop :=
  H.cornerCount (H.regionAt c) = 4 ∧ (H.alphaStep c).crossBeta ≠ (H.betaStep σ c).crossAlpha

theorem isSquareAt_iff {c : Corner Point} : H.IsSquareAt σ c ↔
    H.cornerCount (H.regionAt c) = 4 ∧ (H.alphaStep c).crossBeta ≠ (H.betaStep σ c).crossAlpha :=
  Iff.rfl

/-- The quadrants of the region at a square are its four corners: the quadrant `c`, the quadrants
at the other ends of the two arcs bounding it, and the quadrant opposite the end of the two
steps. -/
theorem IsSquareAt.filter_regionAt_eq [DecidableEq Point] (hσ : H.IsCrossingSign σ)
    (h : H.IsSquareAt σ c) :
    ({d | H.regionAt d = H.regionAt c} : Finset (Corner Point)) =
      {c, (H.alphaStep c).crossBeta, (H.betaStep σ c).crossAlpha,
        (H.betaStep σ (H.alphaStep c)).opposite} := by
  obtain ⟨h₁, h₂, h₃, -⟩ := hσ.regionAt_corners c
  obtain ⟨hc, ha, hb⟩ := notMem_corners c h.2
  refine (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, h₁, h₂, h₃]) ?_).symm
  rw [← cornerCount_eq_card_regionAt, h.1, Finset.card_insert_of_notMem hc,
    Finset.card_insert_of_notMem ha, Finset.card_pair hb]

/-- The region at a square meets no other quadrant than its four corners. -/
theorem IsSquareAt.regionAt_eq_iff (hσ : H.IsCrossingSign σ) (h : H.IsSquareAt σ c)
    {d : Corner Point} : H.regionAt d = H.regionAt c ↔ d = c ∨ d = (H.alphaStep c).crossBeta ∨
      d = (H.betaStep σ c).crossAlpha ∨ d = (H.betaStep σ (H.alphaStep c)).opposite := by
  classical
  simpa using Finset.ext_iff.mp (h.filter_regionAt_eq hσ) d

/-- **The steps commute at a square.** -/
theorem IsSquareAt.betaStep_alphaStep (hσ : H.IsCrossingSign σ) (h : H.IsSquareAt σ c) :
    H.betaStep σ (H.alphaStep c) = H.alphaStep (H.betaStep σ c) := by
  obtain ⟨-, -, -, h₄⟩ := hσ.regionAt_corners c
  rcases (h.regionAt_eq_iff hσ).mp h₄ with e | e | e | e
  · exact absurd e (opposite_betaStep_alphaStep_ne c h.2).2
  · exact absurd e (ne_of_not_isPositive_iff (by simp))
  · exact absurd e (ne_of_not_isPositive_iff (by simp))
  · simpa using (congrArg opposite e).symm

/-- At a square, the end of the two steps is not opposite the corner from which they start. -/
theorem IsSquareAt.betaStep_alphaStep_ne_opposite (h : H.IsSquareAt σ c) :
    H.betaStep σ (H.alphaStep c) ≠ c.opposite := fun h' =>
  (opposite_betaStep_alphaStep_ne c h.2).1 (by rw [h', opposite_opposite])

/-- At a square, the ends of the two steps are not opposite each other. -/
theorem IsSquareAt.alphaStep_ne_opposite_betaStep (h : H.IsSquareAt σ c) :
    H.alphaStep c ≠ (H.betaStep σ c).opposite := fun h' =>
  h.2 (by rw [h', crossBeta_opposite])

/-- A sum over the quadrants of a square is a sum over its four corners. -/
theorem IsSquareAt.sum_ite_regionAt_eq (hσ : H.IsCrossingSign σ) (h : H.IsSquareAt σ c)
    {M : Type*} [AddCommMonoid M] (f : Corner Point → M) :
    ∑ d, (if H.regionAt d = H.regionAt c then f d else 0) =
      f c + f (H.alphaStep c).crossBeta + (f (H.betaStep σ c).crossAlpha +
        f (H.betaStep σ (H.alphaStep c)).opposite) := by
  classical
  obtain ⟨hc, ha, hb⟩ := notMem_corners c h.2
  rw [← Finset.sum_filter, h.filter_regionAt_eq hσ, Finset.sum_insert hc, Finset.sum_insert ha,
    Finset.sum_pair hb, add_assoc]

/-- **A region with four corners and connected boundary is a square.** -/
theorem IsCrossingSign.isSquareAt (hσ : H.IsCrossingSign σ)
    (h4 : H.cornerCount (H.regionAt c) = 4)
    (hc : ∀ s t, H.sideRegion s = H.regionAt c → H.sideRegion t = H.regionAt c →
      (H.boundaryNext σ).SameCycle s t) : H.IsSquareAt σ c := by
  classical
  refine ⟨h4, fun h => ?_⟩
  set a := (H.alphaStep c).crossBeta with ha
  -- Otherwise the boundary walk from `c` returns after two sides.
  have hca : (H.alphaStep a).crossBeta = c := by simp [ha]
  have hcb : (H.betaStep σ a).crossAlpha = c := by simp [h]
  have h₁ : H.boundaryNext σ (H.nextSide σ c) = H.nextSide σ a := by
    rw [boundaryNext_nextSide, ← h, ite_self]
  have h₂ : H.boundaryNext σ (H.nextSide σ a) = H.nextSide σ c := by
    rw [boundaryNext_nextSide, hca, hcb, ite_self]
  have hsub : ({d | H.regionAt d = H.regionAt c} : Finset (Corner Point)) ⊆ {c, a} := by
    intro d hd
    obtain ⟨k, hk⟩ := hc _ _ (hσ.sideRegion_nextSide c)
      ((hσ.sideRegion_nextSide d).trans (Finset.mem_filter.mp hd).2)
    have h₃ : (H.boundaryNext σ ^ (2 : ℤ)) (H.nextSide σ c) = H.nextSide σ c := by
      rw [zpow_two, Equiv.Perm.mul_apply, h₁, h₂]
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [zpow_mul, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h₃] at hk
      simp [nextSide_injective hk]
    · rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_mul,
        Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h₃, zpow_one, h₁] at hk
      simp [nextSide_injective hk]
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [← cornerCount_eq_card_regionAt] at this
  omega

/-- In a nice diagram in which the regions without basepoints have connected boundary, a region
without basepoints which is not a bigon is a square. -/
theorem IsNice.isSquareAt {χ : Region → ℤ} (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (hz : ∀ z, H.basepoint z ≠ H.regionAt c) (h2 : H.cornerCount (H.regionAt c) ≠ 2) :
    H.IsSquareAt σ c :=
  hσ.isCrossingSign.isSquareAt ((isNice_iff.mp hN _ hz).2.resolve_left h2)
    fun _ _ hs ht => hσ.sameCycle (hs ▸ hz) (hs.trans ht.symm)

end HeegaardRegionSystem

end TauCeti
