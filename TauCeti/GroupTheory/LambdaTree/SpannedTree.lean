/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LambdaTree.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Order.Setoid.Basic
import TauCeti.GroupTheory.LambdaTree.GromovProduct

/-!
# The `Λ`-tree spanned by a `0`-hyperbolic pseudometric

Let `δ` be a pseudometric on a type `I` with values in a linearly ordered abelian group `Λ`, and
let `i₀ : I`. The Gromov product of `x` and `y` based at `i₀` is
`(x · y) = (δ i₀ x + δ i₀ y - δ x y) / 2`. Suppose that `δ` is `0`-hyperbolic with respect to
`i₀`, that is `min ((x · y), (y · z)) ≤ (x · z)` for all `x`, `y`, `z`. Attach to each `x : I` a
segment of length `δ i₀ x`, whose points are the pairs `(x, a)` with `0 ≤ a ≤ δ i₀ x`, and glue
`(x, a)` to `(y, a)` whenever `a ≤ (x · y)`. If `(x · y)` lies in `Λ`, the common part of the
segments of `x` and `y` is an initial segment of length `(x · y)`; otherwise neither segment has a
point at distance `(x · y)` from its origin. The distance

`d (x, a) (y, b) = a + b - 2 min (a, b, (x · y))`

makes the result a geodesic `Λ`-metric space `δ.SpannedTree i₀`. The ends `(x, δ i₀ x)` of the
segments form a copy of `(I, δ)`, up to the identification of points at distance `0`, and the space
is the union of the segments from the end of `i₀` to the other ends. It is a `Λ`-tree if and only
if the Gromov products lie in `Λ`.

All comparisons with `(x · y)` are stated for its double `δ i₀ x + δ i₀ y - δ x y`, which lies in
`Λ`. So the construction of the metric and of its segments does not need the Gromov products to lie
in `Λ`. The quotient and the functions on it (`SpannedTree.mk`, `SpannedTree.lift`) are defined
without assuming that the order of `Λ` is compatible with its addition (`IsOrderedAddMonoid Λ`); the
description above, by the gluing and by the metric, uses this compatibility.

For a Lyndon length function `l` on a group and `δ g f = l (g⁻¹ * f)`, `i₀ = 1`, this is Chiswell's
tree `TauCeti.LyndonLength.ChiswellTree`.

## Main definitions

* `PseudoMetric.SpannedTree δ i₀`: the quotient of `{(x, a) | 0 ≤ a ≤ δ i₀ x}`.
* `PseudoMetric.SpannedTree.mk`: the class of `(x, a)`.
* `PseudoMetric.SpannedTree.tip`: the class of `(x, δ i₀ x)`, the end of the segment of `x`.
* `PseudoMetric.SpannedTree.lift`: the function on the quotient induced by a function of the pairs
  that takes the same value on any two pairs with the same class
  (`SpannedTree.lift_mk`, `SpannedTree.lift_tip`, `SpannedTree.lift_unique`).
* `PseudoMetric.spannedMetric`: the `Λ`-metric of the quotient, for a `0`-hyperbolic `δ`.

## Main results

* `PseudoMetric.SpannedTree.mk_eq_mk_iff_forall`: for every `δ`, the classes of `(x, a)` and
  `(y, b)` are equal if and only if the two pairs are at the same distances from all the pairs.
* `PseudoMetric.SpannedTree.mk_eq_mk_iff`: when `δ` is `0`-hyperbolic with respect to `i₀`, the
  classes of `(x, a)` and `(y, b)` are equal if and only if `a = b ≤ (x · y)`.
* `PseudoMetric.spannedMetric_mk_mk`: the distance between two classes.
* `PseudoMetric.spannedMetric_tip_tip`: the distance between the ends of `x` and `y` is `δ x y`.
* `PseudoMetric.spannedMetric_tip_base_mk`, `PseudoMetric.spannedMetric_mk_tip_self`: the class of
  `(x, a)` is at distance `a` from the end of `i₀` and at distance `δ i₀ x - a` from the end of `x`.
* `PseudoMetric.isGeodesic_spannedMetric`: the metric is geodesic.
* `PseudoMetric.isTree_spannedMetric_iff`: the space is a `Λ`-tree if and only if the Gromov
  products of `δ` based at `i₀` lie in `Λ`.

## References

* I. Chiswell, *Abstract length functions in groups*, Math. Proc. Cambridge Philos. Soc. 80
  (1976), 451–463.
* I. Chiswell, *Introduction to Λ-trees*, World Scientific, 2001, §2.4.
-/

public section

open Set TauCeti TauCeti.LambdaMetric

namespace PseudoMetric

variable {I Λ : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  (δ : PseudoMetric I Λ) (i₀ : I)

/-- The distance `a + b - 2 min (a, b, (x · y))` between the pairs `(x, a)` and `(y, b)`, before
passing to the quotient. -/
private def pairDist (p q : (x : I) × Icc (0 : Λ) (δ i₀ x)) : Λ :=
  p.2 + q.2 - min (2 • (p.2 : Λ)) (min (2 • (q.2 : Λ)) (δ i₀ p.1 + δ i₀ q.1 - δ p.1 q.1))

variable {δ i₀}

private theorem pairDist_self (p : (x : I) × Icc (0 : Λ) (δ i₀ x)) : pairDist δ i₀ p p = 0 := by
  have := p.2.property.2
  simp only [pairDist, δ.refl, sub_zero, two_nsmul]
  grind

omit [IsOrderedAddMonoid Λ] in
private theorem pairDist_comm (p q : (x : I) × Icc (0 : Λ) (δ i₀ x)) :
    pairDist δ i₀ p q = pairDist δ i₀ q p := by
  simp only [pairDist, two_nsmul, δ.symm p.1 q.1]
  grind

private theorem pairDist_eq_zero_iff {p q : (x : I) × Icc (0 : Λ) (δ i₀ x)} :
    pairDist δ i₀ p q = 0 ↔
      (p.2 : Λ) = q.2 ∧ 2 • (p.2 : Λ) ≤ δ i₀ p.1 + δ i₀ q.1 - δ p.1 q.1 := by
  simp only [pairDist, two_nsmul]
  grind

private theorem sub_le_pairDist (p q : (x : I) × Icc (0 : Λ) (δ i₀ x)) :
    (p.2 : Λ) - q.2 ≤ pairDist δ i₀ p q := by
  simp only [pairDist, two_nsmul]
  grind

variable (δ i₀) in
/-- The space spanned by a pseudometric `δ` on `I` and a point `i₀` of `I`: the quotient of the set
of pairs `(x, a)` with `0 ≤ a ≤ δ i₀ x` that identifies two pairs at the same distances
`a + b - 2 min (a, b, (x · y))` from all the pairs, where `(x · y)` is the Gromov product based at
`i₀`. When `Λ` is an ordered group (`IsOrderedAddMonoid Λ`) and `δ` is `0`-hyperbolic with respect
to `i₀`, this identifies `(x, a)` and `(y, b)` if and only if `a = b ≤ (x · y)`
(`PseudoMetric.SpannedTree.mk_eq_mk_iff`), and `PseudoMetric.spannedMetric` is a geodesic
`Λ`-metric on the quotient. -/
def SpannedTree : Type _ :=
  Quotient (Setoid.ker (pairDist δ i₀))

namespace SpannedTree

/-- The class of the pair `(x, a)`, for `0 ≤ a ≤ δ i₀ x`. -/
def mk (x : I) (a : Icc (0 : Λ) (δ i₀ x)) : δ.SpannedTree i₀ :=
  Quotient.mk (Setoid.ker (pairDist δ i₀)) ⟨x, a⟩

omit [IsOrderedAddMonoid Λ] in
/-- Every point of the spanned space is the class of a pair `(x, a)`. -/
@[elab_as_elim, induction_eliminator]
protected theorem ind {motive : δ.SpannedTree i₀ → Prop} (mk : ∀ x a, motive (mk x a))
    (p : δ.SpannedTree i₀) : motive p :=
  Quotient.ind (fun p ↦ mk p.1 p.2) p

variable (δ i₀) in
/-- The end `(x, δ i₀ x)` of the segment of `x`. The end of `i₀` is the common origin of the
segments (`PseudoMetric.SpannedTree.mk_zero`). -/
def tip (x : I) : δ.SpannedTree i₀ :=
  mk x ⟨δ i₀ x, δ.nonneg i₀ x, le_rfl⟩

instance : Inhabited (δ.SpannedTree i₀) :=
  ⟨mk i₀ ⟨δ i₀ i₀, by simp⟩⟩

/-- The end of the segment of `x` is the class of `(x, δ i₀ x)`. -/
@[simp]
theorem mk_self (x : I) (h : δ i₀ x ∈ Icc 0 (δ i₀ x)) : mk x ⟨δ i₀ x, h⟩ = tip δ i₀ x :=
  (rfl)

/-- All pairs `(x, 0)` have the same class, the end of `i₀`. -/
@[simp]
theorem mk_zero (x : I) (hx : (0 : Λ) ∈ Icc 0 (δ i₀ x)) : mk x ⟨0, hx⟩ = tip δ i₀ i₀ := by
  refine Quotient.sound (funext fun r ↦ ?_)
  have hr := r.2.property.1
  have hx := δ.triangle x i₀ r.1
  rw [δ.symm x i₀] at hx
  simp only [pairDist, δ.refl, two_nsmul]
  grind

omit [IsOrderedAddMonoid Λ] in
/-- The classes of `(x, a)` and `(y, b)` are equal if and only if the two pairs are at the same
distances `a + c - 2 min (a, c, (x · z))` and `b + c - 2 min (b, c, (y · z))` from every pair
`(z, c)`, without any hypothesis on `δ`. When `Λ` is an ordered group (`IsOrderedAddMonoid Λ`) and
`δ` is `0`-hyperbolic with respect to `i₀`, this simplifies to
`PseudoMetric.SpannedTree.mk_eq_mk_iff`. -/
theorem mk_eq_mk_iff_forall {x y : I} {a : Icc (0 : Λ) (δ i₀ x)} {b : Icc (0 : Λ) (δ i₀ y)} :
    mk x a = mk y b ↔ ∀ (z : I) (c : Icc (0 : Λ) (δ i₀ z)),
      (a : Λ) + c - min (2 • (a : Λ)) (min (2 • (c : Λ)) (δ i₀ x + δ i₀ z - δ x z)) =
        b + c - min (2 • (b : Λ)) (min (2 • (c : Λ)) (δ i₀ y + δ i₀ z - δ y z)) :=
  Quotient.eq.trans <| funext_iff.trans Sigma.forall

/-- Pairs `(x, a)` and `(y, b)` with the same class satisfy `a = b ≤ (x · y)`, without any
hypothesis on `δ`. The converse holds when `δ` is `0`-hyperbolic with respect to `i₀`
(`PseudoMetric.SpannedTree.mk_eq_mk_iff`). -/
theorem eq_and_two_nsmul_le_of_mk_eq_mk {x y : I} {a : Icc (0 : Λ) (δ i₀ x)}
    {b : Icc (0 : Λ) (δ i₀ y)} (h : mk x a = mk y b) :
    (a : Λ) = b ∧ 2 • (a : Λ) ≤ δ i₀ x + δ i₀ y - δ x y :=
  pairDist_eq_zero_iff.1 <| (congrFun (Quotient.exact h) ⟨y, b⟩).trans (pairDist_self _)

section lift

variable {β : Sort*}

omit [IsOrderedAddMonoid Λ] in
/-- A function of the pairs `(x, a)` taking the same value on any two pairs with the same class
descends to the spanned space. When `Λ` is an ordered group (`IsOrderedAddMonoid Λ`), it is enough
that it takes the same value on `(x, a)` and `(y, b)` whenever `a = b ≤ (x · y)`, by
`PseudoMetric.SpannedTree.eq_and_two_nsmul_le_of_mk_eq_mk`. -/
def lift (φ : ∀ x : I, Icc (0 : Λ) (δ i₀ x) → β)
    (hφ : ∀ ⦃x y : I⦄ ⦃a : Icc (0 : Λ) (δ i₀ x)⦄ ⦃b : Icc (0 : Λ) (δ i₀ y)⦄,
      mk x a = mk y b → φ x a = φ y b) :
    δ.SpannedTree i₀ → β :=
  Quotient.lift (fun p ↦ φ p.1 p.2) fun _ _ h ↦ hφ (Quotient.sound h)

omit [IsOrderedAddMonoid Λ] in
/-- The function induced by `φ` takes the value `φ x a` at the class of `(x, a)`. -/
@[simp]
theorem lift_mk (φ : ∀ x : I, Icc (0 : Λ) (δ i₀ x) → β) (hφ) (x : I)
    (a : Icc (0 : Λ) (δ i₀ x)) : lift φ hφ (mk x a) = φ x a :=
  (rfl)

/-- The function induced by `φ` takes the value `φ x (δ i₀ x)` at the end of the segment of `x`. -/
@[simp]
theorem lift_tip (φ : ∀ x : I, Icc (0 : Λ) (δ i₀ x) → β) (hφ) (x : I) :
    lift φ hφ (tip δ i₀ x) = φ x ⟨δ i₀ x, δ.nonneg i₀ x, le_rfl⟩ :=
  lift_mk ..

omit [IsOrderedAddMonoid Λ] in
/-- A function on the spanned space taking the value `φ x a` at the class of each pair `(x, a)` is
the function induced by `φ`. -/
theorem lift_unique {φ : ∀ x : I, Icc (0 : Λ) (δ i₀ x) → β} (hφ) {ψ : δ.SpannedTree i₀ → β}
    (hψ : ∀ x a, ψ (mk x a) = φ x a) : ψ = lift φ hφ :=
  funext fun p ↦ by induction p with | mk x a => rw [hψ, lift_mk]

end lift

end SpannedTree

section ZeroHyperbolic

variable (h : ∀ x y z, min (δ i₀ x + δ i₀ y - δ x y) (δ i₀ y + δ i₀ z - δ y z) ≤
  δ i₀ x + δ i₀ z - δ x z)

omit [IsOrderedAddMonoid Λ] in
include h in
/-- The pairs are `0`-hyperbolic with respect to the pairs `(x, 0)`, from which `(x, a)` is at
distance `a`. -/
private theorem min_add_sub_pairDist_le (p q r : (x : I) × Icc (0 : Λ) (δ i₀ x)) :
    min ((p.2 : Λ) + q.2 - pairDist δ i₀ p q) ((q.2 : Λ) + r.2 - pairDist δ i₀ q r) ≤
      (p.2 : Λ) + r.2 - pairDist δ i₀ p r := by
  have := h p.1 q.1 r.1
  simp only [pairDist, sub_sub_cancel]
  grind

include h in
private theorem pairDist_triangle (p q r : (x : I) × Icc (0 : Λ) (δ i₀ x)) :
    pairDist δ i₀ p r ≤ pairDist δ i₀ p q + pairDist δ i₀ q r := by
  grind [min_add_sub_pairDist_le h p q r, sub_le_pairDist p q, sub_le_pairDist r q,
    pairDist_comm r q]

include h in
private theorem pairDist_eq_of_eq_zero {p q : (x : I) × Icc (0 : Λ) (δ i₀ x)}
    (hpq : pairDist δ i₀ p q = 0) : pairDist δ i₀ p = pairDist δ i₀ q := by
  funext r
  grind [pairDist_triangle h p q r, pairDist_triangle h q p r, pairDist_comm p q]

variable (δ) in
/-- The `Λ`-metric of the space spanned by a pseudometric `δ` that is `0`-hyperbolic with respect to
`i₀`: the distance between the classes of `(x, a)` and `(y, b)` is `a + b - 2 min (a, b, (x · y))`,
where `(x · y)` is the Gromov product based at `i₀` (`PseudoMetric.spannedMetric_mk_mk`). -/
def spannedMetric : LambdaMetric Λ (δ.SpannedTree i₀) where
  toFun := Quotient.lift₂ (pairDist δ i₀) fun _ q p' _ hp hq ↦
    (congrFun hp q).trans <| (pairDist_comm ..).trans <|
      (congrFun hq p').trans (pairDist_comm ..)
  refl' := Quotient.ind pairDist_self
  symm' := Quotient.ind₂ pairDist_comm
  triangle' p q r := Quotient.inductionOn₃ p q r (pairDist_triangle h)
  eq_of_eq_zero' {p q} := Quotient.inductionOn₂ p q fun _ _ hpq ↦
    Quotient.sound (pairDist_eq_of_eq_zero h hpq)

/-- The distance between the classes of `(x, a)` and `(y, b)` is `a + b - 2 min (a, b, (x · y))`;
here twice the minimum is written out in `Λ`. -/
theorem spannedMetric_mk_mk (x y : I) (a : Icc (0 : Λ) (δ i₀ x)) (b : Icc (0 : Λ) (δ i₀ y)) :
    δ.spannedMetric h (SpannedTree.mk x a) (SpannedTree.mk y b) =
      a + b - min (2 • (a : Λ)) (min (2 • (b : Λ)) (δ i₀ x + δ i₀ y - δ x y)) :=
  (rfl)

include h in
/-- When `δ` is `0`-hyperbolic with respect to `i₀`, the classes of `(x, a)` and `(y, b)` are equal
if and only if `a = b ≤ (x · y)`. -/
theorem SpannedTree.mk_eq_mk_iff {x y : I} {a : Icc (0 : Λ) (δ i₀ x)}
    {b : Icc (0 : Λ) (δ i₀ y)} :
    SpannedTree.mk x a = SpannedTree.mk y b ↔ (a : Λ) = b ∧ 2 • (a : Λ) ≤ δ i₀ x + δ i₀ y - δ x y :=
  (δ.spannedMetric h).eq_zero_iff.symm.trans pairDist_eq_zero_iff

/-- The distance between the ends of the segments of `x` and `y` is `δ x y`. -/
@[simp]
theorem spannedMetric_tip_tip (x y : I) :
    δ.spannedMetric h (SpannedTree.tip δ i₀ x) (SpannedTree.tip δ i₀ y) = δ x y := by
  have hx := δ.triangle i₀ x y
  have hy := δ.triangle i₀ y x
  rw [δ.symm y x] at hy
  simp only [SpannedTree.tip, spannedMetric_mk_mk, two_nsmul]
  rw [min_eq_right, min_eq_right, sub_sub_cancel] <;> grind

/-- The class of `(x, a)` is at distance `a` from the end of `i₀`. -/
@[simp]
theorem spannedMetric_tip_base_mk (x : I) (a : Icc (0 : Λ) (δ i₀ x)) :
    δ.spannedMetric h (SpannedTree.tip δ i₀ i₀) (SpannedTree.mk x a) = a := by
  have := a.property.1
  simp only [SpannedTree.tip, spannedMetric_mk_mk, δ.refl, two_nsmul]
  grind

/-- Along the pairs `(x, a)` with `x` fixed, the distance is `|a - b|`. -/
@[simp]
theorem spannedMetric_mk_mk_self (x : I) (a b : Icc (0 : Λ) (δ i₀ x)) :
    δ.spannedMetric h (SpannedTree.mk x a) (SpannedTree.mk x b) = |(a : Λ) - b| := by
  simp only [spannedMetric_mk_mk, δ.refl, sub_zero, two_nsmul]
  grind [a.property.2, b.property.2]

/-- The class of `(x, a)` is at distance `δ i₀ x - a` from the end of the segment of `x`. With
`PseudoMetric.spannedMetric_tip_base_mk`, it lies between the end of `i₀` and the end of `x`. -/
@[simp]
theorem spannedMetric_mk_tip_self (x : I) (a : Icc (0 : Λ) (δ i₀ x)) :
    δ.spannedMetric h (SpannedTree.mk x a) (SpannedTree.tip δ i₀ x) = δ i₀ x - a := by
  rw [SpannedTree.tip, spannedMetric_mk_mk_self, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 a.property.2)]

/-! ### Geodesicity and the `Λ`-tree property -/

/-- The ray `r ↦ SpannedTree.mk x (projIcc 0 (δ i₀ x) _ r)`. -/
private def ray (x : I) (r : Λ) : δ.SpannedTree i₀ :=
  SpannedTree.mk x (projIcc 0 (δ i₀ x) (δ.nonneg i₀ x) r)

private theorem ray_of_mem (x : I) {r : Λ} (hr : r ∈ Icc 0 (δ i₀ x)) :
    ray x r = SpannedTree.mk x ⟨r, hr⟩ := by
  rw [ray, projIcc_of_mem _ hr]

private theorem spannedMetric_ray_self (x : I) {a b : Λ} (ha : a ∈ Icc 0 (δ i₀ x))
    (hb : b ∈ Icc 0 (δ i₀ x)) : δ.spannedMetric h (ray x a) (ray x b) = |a - b| := by
  rw [ray_of_mem x ha, ray_of_mem x hb, spannedMetric_mk_mk_self]

/-- The classes of `(x, s)` and `(x, t)` are joined by a segment. -/
private theorem exists_isSegment_mk_self (x : I) (s t : Icc (0 : Λ) (δ i₀ x)) :
    ∃ σ, (δ.spannedMetric h).IsSegment σ (SpannedTree.mk x s) (SpannedTree.mk x t) := by
  wlog hst : s ≤ t generalizing s t
  · obtain ⟨σ, hσ⟩ := this t s (le_of_not_ge hst)
    exact ⟨σ, hσ.symm⟩
  exact ⟨_, isSegment_iff_exists_Icc.2 ⟨s, t, ray x, hst, by simp [ray], by simp [ray],
    isometricOn_iff _ |>.2 fun r hr r' hr' ↦ spannedMetric_ray_self h x
      ⟨s.property.1.trans hr.1, hr.2.trans t.property.2⟩
      ⟨s.property.1.trans hr'.1, hr'.2.trans t.property.2⟩, rfl⟩⟩

/-- The classes of `(x, s)` and `(y, t)` with `(x · y) < s` and `(x · y) < t` are joined by a
segment. It goes down the ray of `x` through the pairs `(x, a)` with `(x · y) ≤ a`, then up the ray
of `y` through the pairs `(y, b)` with `(x · y) < b`. All these conditions are stated for the double
of `(x · y)`, since `(x · y)` need not lie in `Λ`. -/
private theorem exists_isSegment_mk_of_lt {x y : I} {s : Icc (0 : Λ) (δ i₀ x)}
    {t : Icc (0 : Λ) (δ i₀ y)} (hDs : δ i₀ x + δ i₀ y - δ x y < 2 • (s : Λ))
    (hDt : δ i₀ x + δ i₀ y - δ x y < 2 • (t : Λ)) :
    ∃ σ, (δ.spannedMetric h).IsSegment σ (SpannedTree.mk x s) (SpannedTree.mk y t) := by
  have hD₀ : 0 ≤ δ i₀ x + δ i₀ y - δ x y := by grind [δ.triangle x i₀ y, δ.symm x i₀]
  have hdist := spannedMetric_mk_mk h x y s t
  set D := δ i₀ x + δ i₀ y - δ x y with hD
  have hs := s.property
  have ht := t.property
  simp only [two_nsmul, mem_Icc] at hDs hDt hdist hs ht
  replace hdist : δ.spannedMetric h (SpannedTree.mk x s) (SpannedTree.mk y t) = s + t - D := by
    grind
  let φ : Λ → δ.SpannedTree i₀ := fun r ↦
    if D ≤ 2 • ((s : Λ) - r) then ray x (s - r) else ray y (r - s + D)
  refine ⟨_, isSegment_iff.2 ⟨φ, ?_, ?_, isometricOn_iff _ |>.2 ?_, rfl⟩⟩
  · simp [φ, two_nsmul, hDs.le, ray_of_mem x s.property]
  · have hswitch : ¬D ≤ 2 • ((s : Λ) - (s + t - D)) := by rw [two_nsmul]; grind
    have hend : (s : Λ) + t - D - s + D = t := by grind
    simp only [φ, hdist, hswitch, hend, ite_false, ray_of_mem y t.property]
  · rw [hdist]
    intro a ha b hb
    wlog hab : a ≤ b generalizing a b
    · rw [(δ.spannedMetric h).symm, abs_sub_comm]
      exact this b hb a ha (le_of_not_ge hab)
    simp only [φ, two_nsmul]
    split_ifs with ha' hb' hb'
    · rw [spannedMetric_ray_self h x ⟨by grind, by grind⟩ ⟨by grind, by grind⟩]
      grind
    · rw [ray_of_mem x ⟨by grind, by grind⟩, ray_of_mem y ⟨by grind, by grind⟩,
        spannedMetric_mk_mk, ← hD]
      simp only [two_nsmul]
      grind
    · grind
    · rw [spannedMetric_ray_self h y ⟨by grind, by grind⟩ ⟨by grind, by grind⟩]
      grind

/-- The metric of the spanned space is geodesic, whether or not the Gromov products lie in `Λ`. -/
theorem isGeodesic_spannedMetric : (δ.spannedMetric h).IsGeodesic := by
  refine isGeodesic_iff.2 fun p q ↦ ?_
  induction p with | mk x s
  induction q with | mk y t
  by_cases hs : 2 • (s : Λ) ≤ δ i₀ x + δ i₀ y - δ x y
  · have hsy : (s : Λ) ≤ δ i₀ y := by rw [two_nsmul] at hs; grind [δ.triangle i₀ y x, δ.symm x y]
    rw [(SpannedTree.mk_eq_mk_iff h (a := s) (b := ⟨s, s.property.1, hsy⟩)).2 ⟨rfl, hs⟩]
    exact exists_isSegment_mk_self h y _ t
  by_cases ht : 2 • (t : Λ) ≤ δ i₀ x + δ i₀ y - δ x y
  · have htx : (t : Λ) ≤ δ i₀ x := by rw [two_nsmul] at ht; grind [δ.triangle i₀ x y]
    rw [← (SpannedTree.mk_eq_mk_iff h (a := ⟨t, t.property.1, htx⟩) (b := t)).2 ⟨rfl, ht⟩]
    exact exists_isSegment_mk_self h x s _
  exact exists_isSegment_mk_of_lt h (lt_of_not_ge hs) (lt_of_not_ge ht)

/-- The spanned space is a `Λ`-tree if and only if the Gromov products of `δ` based at `i₀` lie in
`Λ`. -/
theorem isTree_spannedMetric_iff :
    (δ.spannedMetric h).IsTree ↔ ∀ x y, Even (δ i₀ x + δ i₀ y - δ x y) := by
  refine ⟨fun hd x y ↦ ?_, fun heven ↦
    (isGeodesic_spannedMetric h).isTree (SpannedTree.tip δ i₀ i₀) (fun p q ↦ ?_) fun p q r ↦ ?_⟩
  · simpa only [spannedMetric_tip_tip] using
      hd.even_dist_add_dist_sub_dist (SpannedTree.tip δ i₀ i₀) (SpannedTree.tip δ i₀ x)
        (SpannedTree.tip δ i₀ y)
  · induction p with | mk x a
    induction q with | mk y b
    obtain ⟨c, hc⟩ := heven x y
    refine ⟨min (a : Λ) (min (b : Λ) c), ?_⟩
    rw [spannedMetric_tip_base_mk, spannedMetric_tip_base_mk, spannedMetric_mk_mk, hc]
    simp only [two_nsmul]
    grind
  · induction p with | mk x a
    induction q with | mk y b
    induction r with | mk z c
    simp only [spannedMetric_tip_base_mk]
    exact min_add_sub_pairDist_le h ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩

end ZeroHyperbolic

end PseudoMetric
