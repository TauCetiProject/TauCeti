/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Order.Hom.Set
public import TauCeti.Analysis.Complex.UpperHalfPlane.Extended
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine

/-!
# Oriented geodesics between points of `ℍ ∪ ∂ℍ`

Points of `ℍ ∪ ∂ℍ` are modelled as `ℍ ⊕ OnePoint ℝ`: a point of `ℍ` (`Sum.inl`) or an ideal
point (`Sum.inr`), on which `PSL(2, ℝ)` acts componentwise. Any two distinct such points lie on a
unique geodesic (Walkden §7.1). `IsGeodesicFromTo g p q` says that the geodesic line of `g` runs
from `p` to `q`: a point of `ℍ` lies on the line, an ideal point is its backward endpoint `g • 0`
(for `p`) or forward endpoint `g • ∞` (for `q`), and two points of `ℍ` occur in this order.
Such a `g` exists for `p ≠ q` (`exists_isGeodesicFromTo`) and is unique up to reparametrisation
(`IsGeodesicFromTo.exists_eq_mul_dilation`), so `geodesicFromTo p q`, a choice of it, has
well-defined half-planes and ideal arcs.

`extLeftHalfPlane g` is the open left half-plane of `g` together with the open arc of ideal points
on its left, as a subset of `ℍ ⊕ OnePoint ℝ`: the points of `ℍ ∪ ∂ℍ` strictly to the left of the
line. Reading a point of `ℍ ⊕ OnePoint ℝ` other than `∞` as a complex number (`toComplex`, from
`Extended.lean`), the side form `sideForm g` of `HalfPlane.lean` can be evaluated at vertices: it
is negative exactly at points strictly to the left of a line
(`mem_extLeftHalfPlane_iff_sideForm_toComplex_neg`), and zero at the two points a line runs between
(`IsGeodesicFromTo.sideForm_toComplex_left`, `IsGeodesicFromTo.sideForm_toComplex_right`).
Geodesic lines with the same image differ by a reparametrisation, up to orientation reversal
(`exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq`), so they have the same extended
left half-plane up to that reversal (`extLeftHalfPlane_eq_or_eq_mul_pslS_of_range_eq`).

## Main declarations

* `TauCeti.UpperHalfPlane.IsGeodesicFromTo g p q`: the geodesic line of `g` runs from `p` to `q`.
* `TauCeti.UpperHalfPlane.geodesicFromTo p q`: a geodesic line from `p` to `q`
  (`isGeodesicFromTo_geodesicFromTo`).
* `TauCeti.UpperHalfPlane.extLeftHalfPlane g`: the points of `ℍ ∪ ∂ℍ` strictly to the left of
  `geodesicLine g`.
* `TauCeti.UpperHalfPlane.extClosedLeftHalfPlane g`: the points of `ℍ ∪ ∂ℍ` weakly to the left
  of `geodesicLine g`, adding the line and its two endpoints.
* `TauCeti.UpperHalfPlane.mem_closure_leftHalfPlane_geodesicFromTo_iff`: a point of `ℍ` is weakly
  to the left of a geodesic exactly when it is not strictly to the left of the reversed geodesic.
* `TauCeti.UpperHalfPlane.IsGeodesicFromTo.re_toComplex_lt`: on a geodesic with `∞` on its left,
  points occur from left to right.
* `TauCeti.UpperHalfPlane.IsGeodesicFromTo.re_toComplex_lt_iff`: a geodesic line through two
  points with distinct real parts passes its points in order.
* `TauCeti.UpperHalfPlane.IsGeodesicFromTo.sideForm_eq_of_inr_infty_left`,
  `TauCeti.UpperHalfPlane.IsGeodesicFromTo.sideForm_eq_of_inr_infty_right`: a geodesic line
  running from or to `∞` is a vertical line.
* `TauCeti.UpperHalfPlane.exists_sideForm_eq_of_infty_mem_boundaryLeftHalfPlane`: a geodesic line
  with `∞` strictly on its left is a semicircle.
* `TauCeti.UpperHalfPlane.tendsto_geodesicLine_atTop_atImInfty`,
  `TauCeti.UpperHalfPlane.tendsto_geodesicLine_atBot_atImInfty`: a vertical geodesic line goes to
  `i∞` along its end at `∞`.
* `TauCeti.UpperHalfPlane.tendsto_geodesicLine_atBot_coe`,
  `TauCeti.UpperHalfPlane.tendsto_geodesicLine_atTop_coe`: a geodesic line converges in `ℂ` to its
  real backward or forward ideal endpoint.
* `TauCeti.UpperHalfPlane.eventually_mem_leftHalfPlane_of_infty_mem_boundaryLeftHalfPlane`:
  all points high enough lie strictly to the left of such a line.

## Source

Walkden, *Hyperbolic geometry* (MATH32051 lecture notes, Manchester 2019), §7.1 (for
`z, w ∈ ℍ ∪ ∂ℍ` there is a unique geodesic through both; `[z, w]` is the part between them) and
§4.3 (geodesics are determined by their endpoints; Lemma 4.3.1, a semicircle with endpoints
`ζ₋ < ζ₊`); Katok, *Fuchsian groups, geodesic flows on surfaces of constant negative curvature and
symbolic coding of geodesics*, Clay Math. Proc. 10 (2010), Theorem 3.1 p. 10 (geodesics are
semicircles and vertical lines).
-/

public section

noncomputable section

open UpperHalfPlane
open scoped MatrixGroups Pointwise OnePoint Topology

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation dilation_add dilation_inv)

/-! ### Geodesic lines running between two points of `ℍ ∪ ∂ℍ` -/

/-- The geodesic line of `g` runs from `p` to `q`, for points `p`, `q` of `ℍ ∪ ∂ℍ`: a point of `ℍ`
lies on the line, an ideal starting point is the backward endpoint `g • 0`, an ideal end point is
the forward endpoint `g • ∞`, and two points of `ℍ` occur in this order along the line. -/
def IsGeodesicFromTo (g : PSL(2, ℝ)) : ℍ ⊕ OnePoint ℝ → ℍ ⊕ OnePoint ℝ → Prop
  | .inl z, .inl w => ∃ s t : ℝ, s < t ∧ geodesicLine g s = z ∧ geodesicLine g t = w
  | .inl z, .inr η => z ∈ Set.range (geodesicLine g) ∧ g • (∞ : OnePoint ℝ) = η
  | .inr ξ, .inl w => g • ((0 : ℝ) : OnePoint ℝ) = ξ ∧ w ∈ Set.range (geodesicLine g)
  | .inr ξ, .inr η => g • ((0 : ℝ) : OnePoint ℝ) = ξ ∧ g • (∞ : OnePoint ℝ) = η

@[simp]
theorem isGeodesicFromTo_inl_inl {g : PSL(2, ℝ)} {z w : ℍ} :
    IsGeodesicFromTo g (.inl z) (.inl w) ↔
      ∃ s t : ℝ, s < t ∧ geodesicLine g s = z ∧ geodesicLine g t = w :=
  Iff.rfl

@[simp]
theorem isGeodesicFromTo_inl_inr {g : PSL(2, ℝ)} {z : ℍ} {η : OnePoint ℝ} :
    IsGeodesicFromTo g (.inl z) (.inr η) ↔
      z ∈ Set.range (geodesicLine g) ∧ g • (∞ : OnePoint ℝ) = η :=
  Iff.rfl

@[simp]
theorem isGeodesicFromTo_inr_inl {g : PSL(2, ℝ)} {ξ : OnePoint ℝ} {w : ℍ} :
    IsGeodesicFromTo g (.inr ξ) (.inl w) ↔
      g • ((0 : ℝ) : OnePoint ℝ) = ξ ∧ w ∈ Set.range (geodesicLine g) :=
  Iff.rfl

@[simp]
theorem isGeodesicFromTo_inr_inr {g : PSL(2, ℝ)} {ξ η : OnePoint ℝ} :
    IsGeodesicFromTo g (.inr ξ) (.inr η) ↔
      g • ((0 : ℝ) : OnePoint ℝ) = ξ ∧ g • (∞ : OnePoint ℝ) = η :=
  Iff.rfl

/-- The two points a geodesic line runs between are distinct. -/
theorem IsGeodesicFromTo.ne {g : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (h : IsGeodesicFromTo g p q) : p ≠ q := by
  rcases p with z | ξ <;> rcases q with w | η
  · obtain ⟨s, t, hst, rfl, rfl⟩ := h
    exact fun hzw ↦ hst.ne (geodesicLine_injective g (Sum.inl_injective hzw))
  · exact Sum.inl_ne_inr
  · exact Sum.inr_ne_inl
  · obtain ⟨rfl, rfl⟩ := h
    exact fun hξη ↦ OnePoint.coe_ne_infty 0 (MulAction.injective g (Sum.inr_injective hξη))

/-- A point of `ℍ` from which a geodesic line runs lies on the line. -/
theorem IsGeodesicFromTo.left_mem_range {g : PSL(2, ℝ)} {z : ℍ} {q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g (.inl z) q) : z ∈ Set.range (geodesicLine g) := by
  rcases q with w | η
  · obtain ⟨s, -, -, hs, -⟩ := hg
    exact ⟨s, hs⟩
  · exact hg.1

/-- A point of `ℍ` to which a geodesic line runs lies on the line. -/
theorem IsGeodesicFromTo.right_mem_range {g : PSL(2, ℝ)} {p : ℍ ⊕ OnePoint ℝ} {w : ℍ}
    (hg : IsGeodesicFromTo g p (.inl w)) : w ∈ Set.range (geodesicLine g) := by
  rcases p with z | ξ
  · obtain ⟨-, t, -, -, ht⟩ := hg
    exact ⟨t, ht⟩
  · exact hg.2

/-- An ideal point from which a geodesic line runs is its backward endpoint. -/
theorem IsGeodesicFromTo.smul_zero_eq {g : PSL(2, ℝ)} {ξ : OnePoint ℝ} {q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g (.inr ξ) q) : g • ((0 : ℝ) : OnePoint ℝ) = ξ := by
  rcases q with w | η <;> exact hg.1

/-- An ideal point to which a geodesic line runs is its forward endpoint. -/
theorem IsGeodesicFromTo.smul_infty_eq {g : PSL(2, ℝ)} {p : ℍ ⊕ OnePoint ℝ} {η : OnePoint ℝ}
    (hg : IsGeodesicFromTo g p (.inr η)) : g • (∞ : OnePoint ℝ) = η := by
  rcases p with z | ξ <;> exact hg.2

/-- The geodesic from `z` to `w` runs from `z` to `w`. -/
theorem isGeodesicFromTo_geodesicBetween {z w : ℍ} (hzw : z ≠ w) :
    IsGeodesicFromTo (geodesicBetween z w) (.inl z) (.inl w) :=
  ⟨0, dist z w, dist_pos.2 hzw, geodesicLine_geodesicBetween_zero z w,
    geodesicLine_geodesicBetween_dist z w⟩

/-- Translating by `h` carries a geodesic line from `p` to `q` to one from `h • p` to `h • q`. -/
theorem IsGeodesicFromTo.smul {g : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) (h : PSL(2, ℝ)) :
    IsGeodesicFromTo (h * g) (h • p) (h • q) := by
  rcases p with z | ξ <;> rcases q with w | η <;> simp only [Sum.smul_inl, Sum.smul_inr]
  · obtain ⟨s, t, hst, rfl, rfl⟩ := hg
    exact ⟨s, t, hst, (smul_geodesicLine h g s).symm, (smul_geodesicLine h g t).symm⟩
  · obtain ⟨⟨t, rfl⟩, rfl⟩ := hg
    exact ⟨⟨t, (smul_geodesicLine h g t).symm⟩, mul_smul h g _⟩
  · obtain ⟨rfl, ⟨t, rfl⟩⟩ := hg
    exact ⟨mul_smul h g _, ⟨t, (smul_geodesicLine h g t).symm⟩⟩
  · obtain ⟨rfl, rfl⟩ := hg
    exact ⟨mul_smul h g _, mul_smul h g _⟩

/-- Reparametrising by a dilation does not change the points a geodesic line runs between. -/
theorem IsGeodesicFromTo.mul_dilation {g : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) (s : ℝ) :
    IsGeodesicFromTo (g * ↑(dilation s)) p q := by
  rcases p with z | ξ <;> rcases q with w | η
  · obtain ⟨s', t', hst, rfl, rfl⟩ := hg
    refine ⟨s' - s, t' - s, sub_lt_sub_right hst s, ?_, ?_⟩ <;>
      rw [geodesicLine_mul_dilation, add_sub_cancel]
  · obtain ⟨hz, rfl⟩ := hg
    exact ⟨range_geodesicLine_mul_dilation g s ▸ hz, by rw [mul_smul, dilation_smul_infty]⟩
  · obtain ⟨rfl, hw⟩ := hg
    exact ⟨by rw [mul_smul, dilation_smul_zero], range_geodesicLine_mul_dilation g s ▸ hw⟩
  · obtain ⟨rfl, rfl⟩ := hg
    exact ⟨by rw [mul_smul, dilation_smul_zero], by rw [mul_smul, dilation_smul_infty]⟩

/-- Reversing the orientation of a geodesic line by `pslS` swaps the points it runs between. -/
theorem isGeodesicFromTo_mul_pslS_iff {g : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ} :
    IsGeodesicFromTo (g * pslS) p q ↔ IsGeodesicFromTo g q p := by
  rcases p with z | ξ <;> rcases q with w | η
  · simp only [isGeodesicFromTo_inl_inl, geodesicLine_mul_pslS]
    constructor
    · rintro ⟨s, t, hst, hs, ht⟩
      exact ⟨-t, -s, neg_lt_neg hst, ht, hs⟩
    · rintro ⟨s, t, hst, hs, ht⟩
      exact ⟨-t, -s, neg_lt_neg hst, by rwa [neg_neg], by rwa [neg_neg]⟩
  all_goals simp [range_geodesicLine_mul_pslS, mul_smul, and_comm]

/-- Any two distinct points of `ℍ ∪ ∂ℍ` are joined by a geodesic line. -/
theorem exists_isGeodesicFromTo {p q : ℍ ⊕ OnePoint ℝ} (hpq : p ≠ q) :
    ∃ g : PSL(2, ℝ), IsGeodesicFromTo g p q := by
  rcases p with z | ξ <;> rcases q with w | η
  · exact ⟨_, isGeodesicFromTo_geodesicBetween fun hzw ↦ hpq (congrArg _ hzw)⟩
  · obtain ⟨g, hg₀, hg⟩ := exists_geodesicLine_zero_eq_and_smul_infty_eq z η
    exact ⟨g, ⟨0, hg₀⟩, hg⟩
  · obtain ⟨g, hg₀, hg⟩ := exists_geodesicLine_zero_eq_and_smul_infty_eq w ξ
    exact ⟨g * pslS, isGeodesicFromTo_mul_pslS_iff.2 ⟨⟨0, hg₀⟩, hg⟩⟩
  · exact OnePoint.exists_psl_smul_zero_infty_eq fun hξη ↦ hpq (congrArg _ hξη)

/-- Two elements whose reparametrisations by dilations agree differ by a dilation. -/
private theorem exists_eq_mul_dilation_of_mul_dilation_eq {g g' : PSL(2, ℝ)} {s s' : ℝ}
    (h : g * ↑(dilation s) = g' * ↑(dilation s')) : ∃ u : ℝ, g' = g * ↑(dilation u) := by
  have hd : (↑(dilation (s - s')) : PSL(2, ℝ)) = ↑(dilation s) * (↑(dilation s'))⁻¹ := by
    rw [sub_eq_add_neg, dilation_add, ← dilation_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  refine ⟨s - s', ?_⟩
  rw [hd, ← mul_assoc, h]
  group

/-- Uniqueness of the geodesic line from a point of `ℍ` to an ideal point. -/
private theorem exists_eq_mul_dilation_inl_inr {g g' : PSL(2, ℝ)} {z : ℍ} {η : OnePoint ℝ}
    (hg : IsGeodesicFromTo g (.inl z) (.inr η)) (hg' : IsGeodesicFromTo g' (.inl z) (.inr η)) :
    ∃ s : ℝ, g' = g * ↑(dilation s) := by
  obtain ⟨⟨s, rfl⟩, rfl⟩ := hg
  obtain ⟨⟨s', hs'⟩, h'⟩ := hg'
  refine exists_eq_mul_dilation_of_mul_dilation_eq (s := s) (s' := s')
    (eq_of_geodesicLine_zero_eq_of_smul_infty_eq ?_ ?_)
  · rw [geodesicLine_mul_dilation, geodesicLine_mul_dilation, add_zero, add_zero, hs']
  · rw [mul_smul, mul_smul, dilation_smul_infty, dilation_smul_infty, h']

/-- **Uniqueness of the geodesic through two points of `ℍ ∪ ∂ℍ`**: two geodesic lines running
from `p` to `q` differ by a reparametrisation. -/
theorem IsGeodesicFromTo.exists_eq_mul_dilation {g g' : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) (hg' : IsGeodesicFromTo g' p q) :
    ∃ s : ℝ, g' = g * ↑(dilation s) := by
  rcases p with z | ξ <;> rcases q with w | η
  · obtain ⟨s, t, hst, rfl, rfl⟩ := hg
    obtain ⟨s', t', hst', hs', ht'⟩ := hg'
    refine exists_eq_mul_dilation_of_mul_dilation_eq (s := s) (s' := s') ?_
    rw [← geodesicBetween_geodesicLine_of_lt g hst, ← geodesicBetween_geodesicLine_of_lt g' hst',
      hs', ht']
  · exact exists_eq_mul_dilation_inl_inr hg hg'
  · -- reverse both lines with `pslS` and use the previous case
    obtain ⟨u, hu⟩ := exists_eq_mul_dilation_inl_inr (isGeodesicFromTo_mul_pslS_iff.2 hg)
      (isGeodesicFromTo_mul_pslS_iff.2 hg')
    refine ⟨-u, ?_⟩
    calc g' = g' * pslS * pslS := by rw [mul_assoc, pslS_mul_self, mul_one]
      _ = g * ↑(dilation (-u)) := by rw [hu, ← pslS_mul_dilation_mul_pslS]; group
  · obtain ⟨rfl, rfl⟩ := hg
    exact exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq hg'.1.symm hg'.2.symm

/-- Two geodesic lines running from `p` to `q` have the same left half-plane. -/
theorem IsGeodesicFromTo.leftHalfPlane_eq {g g' : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) (hg' : IsGeodesicFromTo g' p q) :
    leftHalfPlane g' = leftHalfPlane g := by
  obtain ⟨s, rfl⟩ := hg.exists_eq_mul_dilation hg'
  exact leftHalfPlane_mul_dilation g s

/-- Two geodesic lines running from `p` to `q` have the same left ideal arc. -/
theorem IsGeodesicFromTo.boundaryLeftHalfPlane_eq {g g' : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) (hg' : IsGeodesicFromTo g' p q) :
    boundaryLeftHalfPlane g' = boundaryLeftHalfPlane g := by
  obtain ⟨s, rfl⟩ := hg.exists_eq_mul_dilation hg'
  exact boundaryLeftHalfPlane_mul_dilation g s

/-- Two geodesic lines running from `p` to `q` have the same image. -/
theorem IsGeodesicFromTo.range_geodesicLine_eq {g g' : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) (hg' : IsGeodesicFromTo g' p q) :
    Set.range (geodesicLine g') = Set.range (geodesicLine g) := by
  obtain ⟨s, rfl⟩ := hg.exists_eq_mul_dilation hg'
  exact range_geodesicLine_mul_dilation g s

/-! ### The chosen geodesic from `p` to `q` -/

open scoped Classical in
/-- A geodesic line from `p` to `q`, for distinct points `p`, `q` of `ℍ ∪ ∂ℍ`
(`isGeodesicFromTo_geodesicFromTo`); the identity if `p = q`. -/
def geodesicFromTo (p q : ℍ ⊕ OnePoint ℝ) : PSL(2, ℝ) :=
  if h : ∃ g : PSL(2, ℝ), IsGeodesicFromTo g p q then h.choose else 1

/-- The junk value of `geodesicFromTo` on equal points. -/
@[simp]
theorem geodesicFromTo_self (p : ℍ ⊕ OnePoint ℝ) : geodesicFromTo p p = 1 := by
  have h : ¬∃ g : PSL(2, ℝ), IsGeodesicFromTo g p p := fun ⟨_, hg⟩ ↦ hg.ne rfl
  simp only [geodesicFromTo, h, ↓reduceDIte]

/-- `geodesicFromTo p q` runs from `p` to `q`. -/
theorem isGeodesicFromTo_geodesicFromTo {p q : ℍ ⊕ OnePoint ℝ} (hpq : p ≠ q) :
    IsGeodesicFromTo (geodesicFromTo p q) p q := by
  have h := exists_isGeodesicFromTo hpq
  simp only [geodesicFromTo, h, ↓reduceDIte]
  exact h.choose_spec

/-- Between two points of `ℍ`, `geodesicFromTo` has the half-planes of `geodesicBetween`. -/
theorem leftHalfPlane_geodesicFromTo_inl_inl {z w : ℍ} (hzw : z ≠ w) :
    leftHalfPlane (geodesicFromTo (.inl z) (.inl w)) = leftHalfPlane (geodesicBetween z w) :=
  (isGeodesicFromTo_geodesicBetween hzw).leftHalfPlane_eq
    (isGeodesicFromTo_geodesicFromTo (Sum.inl_injective.ne hzw))

/-- The left half-plane of `geodesicFromTo` transforms naturally under the action. -/
theorem leftHalfPlane_geodesicFromTo_smul (h : PSL(2, ℝ)) {p q : ℍ ⊕ OnePoint ℝ} (hpq : p ≠ q) :
    leftHalfPlane (geodesicFromTo (h • p) (h • q)) = h • leftHalfPlane (geodesicFromTo p q) := by
  rw [smul_leftHalfPlane]
  exact ((isGeodesicFromTo_geodesicFromTo hpq).smul h).leftHalfPlane_eq
    (isGeodesicFromTo_geodesicFromTo ((MulAction.injective h).ne hpq))

/-! ### Points of `ℍ ∪ ∂ℍ` strictly to the left of a geodesic line -/

/-- The points of `ℍ ∪ ∂ℍ` strictly to the left of `geodesicLine g`: the open left half-plane
together with the open arc of ideal points on its left. -/
def extLeftHalfPlane (g : PSL(2, ℝ)) : Set (ℍ ⊕ OnePoint ℝ) :=
  Set.sumEquiv.symm (leftHalfPlane g, boundaryLeftHalfPlane g)

@[simp]
theorem inl_mem_extLeftHalfPlane_iff {g : PSL(2, ℝ)} {z : ℍ} :
    Sum.inl z ∈ extLeftHalfPlane g ↔ z ∈ leftHalfPlane g := by
  simp [extLeftHalfPlane, Set.sumEquiv_symm_apply]

@[simp]
theorem inr_mem_extLeftHalfPlane_iff {g : PSL(2, ℝ)} {ξ : OnePoint ℝ} :
    Sum.inr ξ ∈ extLeftHalfPlane g ↔ ξ ∈ boundaryLeftHalfPlane g := by
  simp [extLeftHalfPlane, Set.sumEquiv_symm_apply]

/-- Translating the points strictly to the left of `g` by `h` gives those strictly to the left
of `h * g`. -/
@[simp]
theorem smul_extLeftHalfPlane (h g : PSL(2, ℝ)) :
    h • extLeftHalfPlane g = extLeftHalfPlane (h * g) := by
  rw [extLeftHalfPlane, extLeftHalfPlane, Set.sumEquiv_symm_apply, Set.sumEquiv_symm_apply,
    Set.smul_set_union, ← Set.image_smul_comm _ _ _ fun z ↦ (Sum.smul_inl h z).symm,
    ← Set.image_smul_comm _ _ _ fun ξ ↦ (Sum.smul_inr h ξ).symm, smul_leftHalfPlane,
    smul_boundaryLeftHalfPlane]

/-- Two geodesic lines running from `p` to `q` have the same points strictly on their left. -/
theorem IsGeodesicFromTo.extLeftHalfPlane_eq {g g' : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) (hg' : IsGeodesicFromTo g' p q) :
    extLeftHalfPlane g' = extLeftHalfPlane g := by
  rw [extLeftHalfPlane, extLeftHalfPlane, hg.leftHalfPlane_eq hg',
    hg.boundaryLeftHalfPlane_eq hg']

/-- Geodesic lines with the same image differ by a reparametrisation, possibly after reversing
the orientation of one of them. -/
theorem exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq {g k : PSL(2, ℝ)}
    (h : Set.range (geodesicLine g) = Set.range (geodesicLine k)) :
    (∃ s : ℝ, k = g * ↑(dilation s)) ∨ ∃ s : ℝ, k = g * pslS * ↑(dilation s) := by
  obtain ⟨s, hs⟩ := h ▸ (Set.mem_range_self 0 : geodesicLine g 0 ∈ Set.range (geodesicLine g))
  obtain ⟨t, ht⟩ := h ▸ (Set.mem_range_self 1 : geodesicLine g 1 ∈ Set.range (geodesicLine g))
  have hst : s ≠ t := fun heq ↦
    zero_ne_one (geodesicLine_injective g (hs.symm.trans (heq ▸ ht)))
  have hg : IsGeodesicFromTo g (.inl (geodesicLine g 0)) (.inl (geodesicLine g 1)) :=
    ⟨0, 1, zero_lt_one, rfl, rfl⟩
  rcases lt_or_gt_of_ne hst with hst | hts
  · exact Or.inl (hg.exists_eq_mul_dilation ⟨s, t, hst, hs, ht⟩)
  · exact Or.inr ((isGeodesicFromTo_mul_pslS_iff.2 hg).exists_eq_mul_dilation
      ⟨t, s, hts, ht, hs⟩)

/-- Geodesic lines with the same image have the same extended left half-plane, possibly after
reversing the orientation of one of them. -/
theorem extLeftHalfPlane_eq_or_eq_mul_pslS_of_range_eq {g k : PSL(2, ℝ)}
    (h : Set.range (geodesicLine g) = Set.range (geodesicLine k)) :
    extLeftHalfPlane k = extLeftHalfPlane g ∨
      extLeftHalfPlane k = extLeftHalfPlane (g * pslS) := by
  rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq h with
    ⟨s, rfl⟩ | ⟨s, rfl⟩
  · left
    rw [extLeftHalfPlane, extLeftHalfPlane, leftHalfPlane_mul_dilation,
      boundaryLeftHalfPlane_mul_dilation]
  · right
    rw [extLeftHalfPlane, extLeftHalfPlane, leftHalfPlane_mul_dilation,
      boundaryLeftHalfPlane_mul_dilation]

/-- The points strictly to the left of `geodesicFromTo` transform naturally under the action. -/
theorem extLeftHalfPlane_geodesicFromTo_smul (h : PSL(2, ℝ)) {p q : ℍ ⊕ OnePoint ℝ}
    (hpq : p ≠ q) :
    extLeftHalfPlane (geodesicFromTo (h • p) (h • q)) =
      h • extLeftHalfPlane (geodesicFromTo p q) := by
  rw [smul_extLeftHalfPlane]
  exact ((isGeodesicFromTo_geodesicFromTo hpq).smul h).extLeftHalfPlane_eq
    (isGeodesicFromTo_geodesicFromTo ((MulAction.injective h).ne hpq))

/-- A point strictly to the left of a geodesic line is not one of the two points it runs
between. -/
theorem IsGeodesicFromTo.left_notMem_extLeftHalfPlane {g : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) : p ∉ extLeftHalfPlane g := by
  rcases p with z | ξ
  · rw [inl_mem_extLeftHalfPlane_iff]
    exact Set.disjoint_right.1 (disjoint_leftHalfPlane_range_geodesicLine g) hg.left_mem_range
  · rw [inr_mem_extLeftHalfPlane_iff, ← hg.smul_zero_eq]
    exact smul_zero_notMem_boundaryLeftHalfPlane g

/-- A point strictly to the left of a geodesic line is not one of the two points it runs
between. -/
theorem IsGeodesicFromTo.right_notMem_extLeftHalfPlane {g : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) : q ∉ extLeftHalfPlane g := by
  rcases q with w | η
  · rw [inl_mem_extLeftHalfPlane_iff]
    exact Set.disjoint_right.1 (disjoint_leftHalfPlane_range_geodesicLine g) hg.right_mem_range
  · rw [inr_mem_extLeftHalfPlane_iff, ← hg.smul_infty_eq]
    exact smul_infty_notMem_boundaryLeftHalfPlane g

/-! ### Points of `ℍ ∪ ∂ℍ` weakly to the left of a geodesic line -/

/-- The points of `ℍ ∪ ∂ℍ` weakly to the left of `geodesicLine g`: the closed left half-plane
together with the closed arc of ideal points on its left, which is the open arc
`boundaryLeftHalfPlane g` together with the two endpoints `g • 0` and `g • ∞` of the line. -/
def extClosedLeftHalfPlane (g : PSL(2, ℝ)) : Set (ℍ ⊕ OnePoint ℝ) :=
  Set.sumEquiv.symm (closure (leftHalfPlane g),
    insert (g • ((0 : ℝ) : OnePoint ℝ)) (insert (g • ∞) (boundaryLeftHalfPlane g)))

/-- A point of `ℍ` is weakly to the left of `geodesicLine g` exactly when it lies in the closed
left half-plane. -/
@[simp]
theorem inl_mem_extClosedLeftHalfPlane_iff {g : PSL(2, ℝ)} {z : ℍ} :
    Sum.inl z ∈ extClosedLeftHalfPlane g ↔ z ∈ closure (leftHalfPlane g) := by
  simp [extClosedLeftHalfPlane, Set.sumEquiv_symm_apply]

/-- An ideal point is weakly to the left of `geodesicLine g` exactly when it is one of the two
endpoints `g • 0`, `g • ∞` or lies on the open ideal arc to the left. -/
@[simp]
theorem inr_mem_extClosedLeftHalfPlane_iff {g : PSL(2, ℝ)} {ξ : OnePoint ℝ} :
    Sum.inr ξ ∈ extClosedLeftHalfPlane g ↔
      ξ = g • ((0 : ℝ) : OnePoint ℝ) ∨ ξ = g • ∞ ∨ ξ ∈ boundaryLeftHalfPlane g := by
  simp [extClosedLeftHalfPlane, Set.sumEquiv_symm_apply]

/-- Translating the points weakly to the left of `g` by `h` gives those weakly to the left of
`h * g`. -/
@[simp]
theorem smul_extClosedLeftHalfPlane (h g : PSL(2, ℝ)) :
    h • extClosedLeftHalfPlane g = extClosedLeftHalfPlane (h * g) := by
  rw [extClosedLeftHalfPlane, extClosedLeftHalfPlane, Set.sumEquiv_symm_apply,
    Set.sumEquiv_symm_apply, Set.smul_set_union,
    ← Set.image_smul_comm _ _ _ fun z ↦ (Sum.smul_inl h z).symm,
    ← Set.image_smul_comm _ _ _ fun ξ ↦ (Sum.smul_inr h ξ).symm, ← closure_smul,
    smul_leftHalfPlane, Set.smul_set_insert, Set.smul_set_insert, smul_boundaryLeftHalfPlane,
    mul_smul, mul_smul]

/-- A point strictly to the left of a geodesic line is weakly to its left. -/
theorem extLeftHalfPlane_subset_extClosedLeftHalfPlane (g : PSL(2, ℝ)) :
    extLeftHalfPlane g ⊆ extClosedLeftHalfPlane g := by
  rintro (z | ξ) hp
  · rw [inl_mem_extClosedLeftHalfPlane_iff]
    exact subset_closure (inl_mem_extLeftHalfPlane_iff.1 hp)
  · rw [inr_mem_extClosedLeftHalfPlane_iff]
    exact Or.inr (Or.inr (inr_mem_extLeftHalfPlane_iff.1 hp))

/-- The point a geodesic line runs from is weakly to its left. -/
theorem IsGeodesicFromTo.left_mem_extClosedLeftHalfPlane {g : PSL(2, ℝ)}
    {p q : ℍ ⊕ OnePoint ℝ} (hg : IsGeodesicFromTo g p q) : p ∈ extClosedLeftHalfPlane g := by
  rcases p with z | ξ
  · rw [inl_mem_extClosedLeftHalfPlane_iff, closure_leftHalfPlane]
    exact Or.inr hg.left_mem_range
  · rw [inr_mem_extClosedLeftHalfPlane_iff]
    exact Or.inl hg.smul_zero_eq.symm

/-- The point a geodesic line runs to is weakly to its left. -/
theorem IsGeodesicFromTo.right_mem_extClosedLeftHalfPlane {g : PSL(2, ℝ)}
    {p q : ℍ ⊕ OnePoint ℝ} (hg : IsGeodesicFromTo g p q) : q ∈ extClosedLeftHalfPlane g := by
  rcases q with w | η
  · rw [inl_mem_extClosedLeftHalfPlane_iff, closure_leftHalfPlane]
    exact Or.inr hg.right_mem_range
  · rw [inr_mem_extClosedLeftHalfPlane_iff]
    exact Or.inr (Or.inl hg.smul_infty_eq.symm)

/-- A point of `ℍ` is weakly to the left of the geodesic from `p` to `q` exactly when it is not
strictly to the left of the reversed geodesic. -/
theorem mem_closure_leftHalfPlane_geodesicFromTo_iff {p q : ℍ ⊕ OnePoint ℝ}
    (hpq : p ≠ q) (z : ℍ) :
    z ∈ closure (leftHalfPlane (geodesicFromTo p q)) ↔
      .inl z ∉ extLeftHalfPlane (geodesicFromTo q p) := by
  rw [(isGeodesicFromTo_mul_pslS_iff.2 (isGeodesicFromTo_geodesicFromTo hpq)).extLeftHalfPlane_eq
      (isGeodesicFromTo_geodesicFromTo hpq.symm),
    inl_mem_extLeftHalfPlane_iff, leftHalfPlane_mul_pslS, mem_closure_leftHalfPlane_iff,
    mem_rightHalfPlane_iff, not_lt]

/-! ### The side form at points of `ℍ ∪ ∂ℍ` -/

/-- A point other than `∞` is strictly to the left of a geodesic line exactly where the side form
of the line is negative. -/
theorem mem_extLeftHalfPlane_iff_sideForm_toComplex_neg {g : PSL(2, ℝ)} {p : ℍ ⊕ OnePoint ℝ}
    (hp : p ≠ .inr ∞) : p ∈ extLeftHalfPlane g ↔ sideForm g (toComplex p) < 0 := by
  rcases p with z | ξ
  · rw [toComplex_inl, inl_mem_extLeftHalfPlane_iff, mem_leftHalfPlane_iff_sideForm_neg]
  · obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun hξ ↦ hp (congrArg _ hξ)
    rw [toComplex_inr_coe, inr_mem_extLeftHalfPlane_iff, coe_mem_boundaryLeftHalfPlane_iff]

/-- The side form of a geodesic line vanishes at the point it runs from, unless that point is
`∞`. -/
theorem IsGeodesicFromTo.sideForm_toComplex_left {g : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) (hp : p ≠ .inr ∞) : sideForm g (toComplex p) = 0 := by
  rcases p with z | ξ
  · rw [toComplex_inl]
    exact (mem_range_geodesicLine_iff_sideForm_eq_zero g z).1 hg.left_mem_range
  · obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun hξ ↦ hp (congrArg _ hξ)
    rw [toComplex_inr_coe]
    exact sideForm_eq_zero_of_smul_zero_eq hg.smul_zero_eq

/-- The side form of a geodesic line vanishes at the point it runs to, unless that point is
`∞`. -/
theorem IsGeodesicFromTo.sideForm_toComplex_right {g : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) (hq : q ≠ .inr ∞) : sideForm g (toComplex q) = 0 := by
  rcases q with w | η
  · rw [toComplex_inl]
    exact (mem_range_geodesicLine_iff_sideForm_eq_zero g w).1 hg.right_mem_range
  · obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun hη ↦ hq (congrArg _ hη)
    rw [toComplex_inr_coe]
    exact sideForm_eq_zero_of_smul_infty_eq hg.smul_infty_eq

/-- A point other than `∞` weakly to the left of a geodesic line is where its side form is
nonpositive. -/
theorem sideForm_toComplex_nonpos_of_mem_extClosedLeftHalfPlane {g : PSL(2, ℝ)}
    {p : ℍ ⊕ OnePoint ℝ} (hp : p ≠ .inr ∞) (h : p ∈ extClosedLeftHalfPlane g) :
    sideForm g (toComplex p) ≤ 0 := by
  rcases p with z | ξ
  · rw [toComplex_inl]
    exact (mem_closure_leftHalfPlane_iff_sideForm_nonpos g z).1
      (inl_mem_extClosedLeftHalfPlane_iff.1 h)
  · obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun hξ ↦ hp (congrArg _ hξ)
    rw [toComplex_inr_coe]
    rcases inr_mem_extClosedLeftHalfPlane_iff.1 h with h₀ | h₁ | h
    · exact (sideForm_eq_zero_of_smul_zero_eq h₀.symm).le
    · exact (sideForm_eq_zero_of_smul_infty_eq h₁.symm).le
    · exact ((coe_mem_boundaryLeftHalfPlane_iff g x).1 h).le

/-- On a geodesic line with `∞` strictly on its left, the points it runs between occur from left
to right. -/
theorem IsGeodesicFromTo.re_toComplex_lt {g : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p q) (h : (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane g) :
    (toComplex p).re < (toComplex q).re := by
  -- both endpoints are real, since `∞` is strictly on the left
  have h₀ : g • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := fun h₀ ↦
    smul_zero_notMem_boundaryLeftHalfPlane g (by rwa [h₀])
  have h₁ : g • (∞ : OnePoint ℝ) ≠ ∞ := fun h₁ ↦
    smul_infty_notMem_boundaryLeftHalfPlane g (by rwa [h₁])
  obtain ⟨e₀, he₀⟩ := OnePoint.ne_infty_iff_exists.1 h₀
  obtain ⟨e₁, he₁⟩ := OnePoint.ne_infty_iff_exists.1 h₁
  have he := (infty_mem_boundaryLeftHalfPlane_iff he₀.symm he₁.symm).1 h
  rcases p with z | ξ <;> rcases q with w | η
  · obtain ⟨s, t, hst, rfl, rfl⟩ := hg
    rw [toComplex_inl, toComplex_inl]
    exact strictMono_re_geodesicLine he₀.symm he₁.symm he hst
  · obtain ⟨⟨t, rfl⟩, rfl⟩ := hg
    rw [← he₁, toComplex_inl, toComplex_inr_coe, coe_re, Complex.ofReal_re]
    exact re_geodesicLine_lt he₀.symm he₁.symm he t
  · obtain ⟨rfl, ⟨t, rfl⟩⟩ := hg
    rw [← he₀, toComplex_inl, toComplex_inr_coe, coe_re, Complex.ofReal_re]
    exact lt_re_geodesicLine he₀.symm he₁.symm he t
  · obtain ⟨rfl, rfl⟩ := hg
    rwa [← he₀, ← he₁, toComplex_inr_coe, toComplex_inr_coe, Complex.ofReal_re,
      Complex.ofReal_re]

/-- A geodesic line running from `p` to `q`, neither of them `∞`, has `∞` strictly on its left
exactly when `Re p < Re q`. -/
theorem IsGeodesicFromTo.infty_mem_boundaryLeftHalfPlane_iff_re_lt {g : PSL(2, ℝ)}
    {p q : ℍ ⊕ OnePoint ℝ} (hg : IsGeodesicFromTo g p q) (hp : p ≠ .inr ∞) (hq : q ≠ .inr ∞) :
    (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane g ↔ (toComplex p).re < (toComplex q).re := by
  refine ⟨hg.re_toComplex_lt, fun hre ↦ ?_⟩
  have hp₀ := hg.sideForm_toComplex_left hp
  have hq₀ := hg.sideForm_toComplex_right hq
  -- neither endpoint of the line is `∞`: the line would be vertical, with `Re p = Re q`
  have h₀ : g • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := fun h₀ ↦ by
    obtain ⟨e, he⟩ := OnePoint.ne_infty_iff_exists.1 fun h₁ : g • (∞ : OnePoint ℝ) = ∞ ↦
      OnePoint.coe_ne_infty (0 : ℝ) (MulAction.injective g (h₀.trans h₁.symm))
    rw [sideForm_eq_of_smul_zero_eq_infty h₀ he.symm] at hp₀ hq₀
    linarith
  have h₁ : g • (∞ : OnePoint ℝ) ≠ ∞ := fun h₁ ↦ by
    obtain ⟨e, he⟩ := OnePoint.ne_infty_iff_exists.1 fun h₀ : g • ((0 : ℝ) : OnePoint ℝ) = ∞ ↦
      OnePoint.coe_ne_infty (0 : ℝ) (MulAction.injective g (h₀.trans h₁.symm))
    rw [sideForm_eq_of_smul_infty_eq_infty he.symm h₁] at hp₀ hq₀
    linarith
  obtain ⟨e₀, he₀⟩ := OnePoint.ne_infty_iff_exists.1 h₀
  obtain ⟨e₁, he₁⟩ := OnePoint.ne_infty_iff_exists.1 h₁
  have hne : e₀ ≠ e₁ := fun h ↦ OnePoint.coe_ne_infty (0 : ℝ)
    (MulAction.injective g (he₀.symm.trans ((congrArg _ h).trans he₁)))
  rw [infty_mem_boundaryLeftHalfPlane_iff he₀.symm he₁.symm]
  -- otherwise `∞` is on the left of the reversed line, which runs from `q` to `p`
  refine hne.lt_or_gt.resolve_right fun h ↦ ?_
  have hinf : (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane (g * pslS) :=
    (infty_mem_boundaryLeftHalfPlane_iff (by rw [mul_smul, pslS_smul_zero, he₁])
      (by rw [mul_smul, pslS_smul_infty, he₀])).2 h
  exact (isGeodesicFromTo_mul_pslS_iff.2 hg |>.re_toComplex_lt hinf).not_gt hre

/-! ### Geodesic lines with `∞` as an endpoint -/

/-- A geodesic line running from `∞` to a point `q ≠ ∞` is the vertical line through `q`, with
side form `Re q - Re z`. -/
theorem IsGeodesicFromTo.sideForm_eq_of_inr_infty_left {g : PSL(2, ℝ)} {q : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g (.inr ∞) q) (z : ℂ) :
    sideForm g z = (toComplex q).re - z.re := by
  have h₀ : g • ((0 : ℝ) : OnePoint ℝ) = ∞ := hg.smul_zero_eq
  have h₁ : g • (∞ : OnePoint ℝ) ≠ ∞ := fun h₁ ↦
    OnePoint.coe_ne_infty 0 (MulAction.injective g (h₀.trans h₁.symm))
  obtain ⟨e, he⟩ := OnePoint.ne_infty_iff_exists.1 h₁
  have hq₀ := hg.sideForm_toComplex_right hg.ne.symm
  rw [sideForm_eq_of_smul_zero_eq_infty h₀ he.symm] at hq₀ ⊢
  rw [sub_eq_zero.1 hq₀]

/-- A geodesic line running from a point `p ≠ ∞` to `∞` is the vertical line through `p`, with
side form `Re z - Re p`. -/
theorem IsGeodesicFromTo.sideForm_eq_of_inr_infty_right {g : PSL(2, ℝ)} {p : ℍ ⊕ OnePoint ℝ}
    (hg : IsGeodesicFromTo g p (.inr ∞)) (z : ℂ) :
    sideForm g z = z.re - (toComplex p).re := by
  have h₁ : g • (∞ : OnePoint ℝ) = ∞ := hg.smul_infty_eq
  have h₀ : g • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := fun h₀ ↦
    OnePoint.coe_ne_infty 0 (MulAction.injective g (h₀.trans h₁.symm))
  obtain ⟨e, he⟩ := OnePoint.ne_infty_iff_exists.1 h₀
  have hp₀ := hg.sideForm_toComplex_left hg.ne
  rw [sideForm_eq_of_smul_infty_eq_infty he.symm h₁] at hp₀ ⊢
  rw [sub_eq_zero.1 hp₀]

/-- For a geodesic line running from `p` to `q` and from `p` to `r`, where `q` is not `∞` and `p`
and `q` have distinct real parts, the real part of `toComplex r` lies on the same side of `Re p` as
`Re q`. -/
theorem IsGeodesicFromTo.re_toComplex_lt_iff {g : PSL(2, ℝ)} {p q r : ℍ ⊕ OnePoint ℝ}
    (hpq : IsGeodesicFromTo g p q) (hpr : IsGeodesicFromTo g p r) (hq : q ≠ .inr ∞)
    (hre : (toComplex p).re ≠ (toComplex q).re) :
    (toComplex p).re < (toComplex r).re ↔ (toComplex p).re < (toComplex q).re := by
  by_cases hp : p = .inr ∞
  · -- the line is vertical, so `r` and `q` have the same real part
    subst hp
    have h := (hpq.sideForm_eq_of_inr_infty_left 0).symm.trans (hpr.sideForm_eq_of_inr_infty_left 0)
    simp only [Complex.zero_re, sub_zero] at h
    simp [h]
  -- `∞` lies strictly on the left of the line or of its reversal, whichever runs rightwards
  refine ⟨fun h ↦ hre.lt_or_gt.resolve_right fun hqp ↦ ?_, fun h ↦
    hpr.re_toComplex_lt ((hpq.infty_mem_boundaryLeftHalfPlane_iff_re_lt hp hq).2 h)⟩
  have hinf :=
    ((isGeodesicFromTo_mul_pslS_iff.2 hpq).infty_mem_boundaryLeftHalfPlane_iff_re_lt hq hp).2 hqp
  exact (isGeodesicFromTo_mul_pslS_iff.2 hpr |>.re_toComplex_lt hinf).not_gt h

/-! ### Geodesic lines with `∞` strictly on their left -/

/-- A geodesic line with `∞` strictly on its left is a semicircle: its side form is a positive
multiple of `ρ² - |z - m|²` for its centre `m` and radius `ρ > 0`. -/
theorem exists_sideForm_eq_of_infty_mem_boundaryLeftHalfPlane {g : PSL(2, ℝ)}
    (h : (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane g) :
    ∃ m ρ κ : ℝ, 0 < ρ ∧ 0 < κ ∧
      ∀ z : ℂ, sideForm g z = κ * (ρ ^ 2 - Complex.normSq (z - m)) := by
  have h₀ : g • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := fun h₀ ↦
    smul_zero_notMem_boundaryLeftHalfPlane g (by rwa [h₀])
  have h₁ : g • (∞ : OnePoint ℝ) ≠ ∞ := fun h₁ ↦
    smul_infty_notMem_boundaryLeftHalfPlane g (by rwa [h₁])
  obtain ⟨e₀, he₀⟩ := OnePoint.ne_infty_iff_exists.1 h₀
  obtain ⟨e₁, he₁⟩ := OnePoint.ne_infty_iff_exists.1 h₁
  have he := (infty_mem_boundaryLeftHalfPlane_iff he₀.symm he₁.symm).1 h
  obtain ⟨κ, hκ, hform⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty he₀.symm he₁.symm
  exact ⟨(e₀ + e₁) / 2, (e₁ - e₀) / 2, κ * (e₁ - e₀), by linarith, mul_pos hκ (sub_pos.2 he),
    hform⟩

/-- Along a geodesic line running up to `∞`, the points go to `i∞`. -/
theorem tendsto_geodesicLine_atTop_atImInfty {g : PSL(2, ℝ)} (hg : g • (∞ : OnePoint ℝ) = ∞) :
    Filter.Tendsto (geodesicLine g) Filter.atTop atImInfty := by
  obtain ⟨μ, hμ, c, hc⟩ := exists_coe_smul_eq_mul_add_of_smul_infty hg
  have him (t : ℝ) : (geodesicLine g t).im = μ * Real.exp t := by
    rw [← mul_one g, ← smul_geodesicLine, ← coe_im, hc, geodesicLine_one_apply]
    simp
  refine Filter.tendsto_comap_iff.2 ?_
  simp only [Function.comp_def, him]
  exact Real.tendsto_exp_atTop.const_mul_atTop hμ

/-- Backwards along a geodesic line running down from `∞`, the points go to `i∞`. -/
theorem tendsto_geodesicLine_atBot_atImInfty {g : PSL(2, ℝ)}
    (hg : g • ((0 : ℝ) : OnePoint ℝ) = ∞) :
    Filter.Tendsto (geodesicLine g) Filter.atBot atImInfty := by
  have h := (tendsto_geodesicLine_atTop_atImInfty (g := g * pslS)
    (by rw [mul_smul, pslS_smul_infty, hg])).comp Filter.tendsto_neg_atBot_atTop
  refine h.congr fun t ↦ ?_
  rw [Function.comp_apply, geodesicLine_mul_pslS, neg_neg]

/-- Backwards along a geodesic line starting from a real ideal point `x`, the points converge in
`ℂ` to `x`. -/
theorem tendsto_geodesicLine_atBot_coe {g : PSL(2, ℝ)} {x : ℝ}
    (hg : g • ((0 : ℝ) : OnePoint ℝ) = (x : OnePoint ℝ)) :
    Filter.Tendsto (fun t : ℝ ↦ (geodesicLine g t : ℂ)) Filter.atBot (𝓝 (x : ℂ)) := by
  induction g using QuotientGroup.induction_on with | H a =>
  obtain ⟨hd, hb⟩ := Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff.1 hg
  have hexp : Filter.Tendsto (fun t : ℝ ↦ (⟨0, Real.exp t⟩ : ℂ)) Filter.atBot (𝓝 0) := by
    have h : (fun t : ℝ ↦ (⟨0, Real.exp t⟩ : ℂ)) = fun t ↦ (Real.exp t : ℂ) * Complex.I :=
      funext fun t ↦ by rw [Complex.mk_eq_add_mul_I, Complex.ofReal_zero, zero_add]
    rw [h]
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot).mul_const
      Complex.I
  have hlin (c d : ℝ) :
      Filter.Tendsto (fun t : ℝ ↦ (c : ℂ) * ⟨0, Real.exp t⟩ + d) Filter.atBot (𝓝 (d : ℂ)) := by
    simpa using (tendsto_const_nhds.mul hexp).add tendsto_const_nhds
  have hdiv := (hlin (a 0 0) (a 0 1)).div (hlin (a 1 0) (a 1 1)) (Complex.ofReal_ne_zero.2 hd)
  rw [hb, Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hd)] at hdiv
  exact hdiv.congr fun t ↦ by
    simp [geodesicLine_def, UpperHalfPlane.pslMk_smul,
      UpperHalfPlane.coe_specialLinearGroup_apply, hb]

/-- Along a geodesic line ending at a real ideal point `x`, the points converge in `ℂ` to `x`. -/
theorem tendsto_geodesicLine_atTop_coe {g : PSL(2, ℝ)} {x : ℝ}
    (hg : g • (∞ : OnePoint ℝ) = (x : OnePoint ℝ)) :
    Filter.Tendsto (fun t : ℝ ↦ (geodesicLine g t : ℂ)) Filter.atTop (𝓝 (x : ℂ)) := by
  have h := (tendsto_geodesicLine_atBot_coe (g := g * pslS)
    (by rw [mul_smul, pslS_smul_zero, hg])).comp Filter.tendsto_neg_atTop_atBot
  refine h.congr fun t ↦ ?_
  rw [Function.comp_apply, geodesicLine_mul_pslS, neg_neg]

/-- A geodesic line with `∞` strictly on its left has every sufficiently high point of `ℍ` in its
open left half-plane: the line is a semicircle, so it lies below the height of its radius. -/
theorem eventually_mem_leftHalfPlane_of_infty_mem_boundaryLeftHalfPlane {g : PSL(2, ℝ)}
    (h : (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane g) :
    ∀ᶠ z in atImInfty, z ∈ leftHalfPlane g := by
  obtain ⟨m, ρ, κ, hρ, hκ, hform⟩ := exists_sideForm_eq_of_infty_mem_boundaryLeftHalfPlane h
  refine (atImInfty_mem (leftHalfPlane g)).2 ⟨ρ + 1, fun z hz ↦ ?_⟩
  rw [mem_leftHalfPlane_iff_sideForm_neg, hform]
  have hsq : ρ ^ 2 < Complex.normSq ((z : ℂ) - m) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      coe_re, coe_im]
    nlinarith [mul_self_nonneg (z.re - m)]
  exact mul_neg_of_pos_of_neg hκ (by linarith)

end TauCeti.UpperHalfPlane
