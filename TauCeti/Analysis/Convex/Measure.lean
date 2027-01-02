/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Analysis.Normed.Affine.Simplex

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Convex
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Measure of convex sets

In a Hausdorff finite-dimensional real topological vector space carrying a measure positive on
nonempty open sets, an open set contained almost everywhere in a convex set lies in its interior
(`IsOpen.subset_interior_of_ae_le`): positivity on open sets puts the open set in the closure of
the convex set, and in finite dimension `interior (closure s) = interior s`.

The frontier of a convex set in a finite-dimensional real normed space is null for any additive
Haar measure (`Convex.addHaar_frontier`). Consequently, almost every point of the set is in its
interior (`Convex.ae_mem_interior`), so a subset of the convex set agrees almost everywhere with
its intersection with the interior (`Convex.inter_interior_ae_eq`), and the interior meets every
set that the convex set meets in positive measure
(`Convex.interior_inter_nonempty_of_addHaar_inter_ne_zero`). Restricting Haar measure to a convex
set agrees with restricting to its interior (`Convex.restrict_eq_restrict_interior`), hence is
carried by the interior (`Convex.ae_restrict_mem_interior`), so weighting
`μ.restrict s` by `g` agrees with weighting `μ` by `(interior s).indicator g`
(`Convex.withDensity_restrict_eq_withDensity_indicator_interior`), is carried by `interior s`
(`Convex.ae_withDensity_restrict_mem_interior`), and has `(interior s).indicator g` nonzero almost
everywhere on `closure s` exactly when `g` is nonzero almost everywhere for `μ.restrict s`
(`Convex.ae_mem_closure_imp_indicator_interior_ne_zero_iff`). A convex set has positive Haar
measure exactly when its interior is nonempty, equivalently when its affine span is the whole space
(`Convex.addHaar_pos_iff_interior_nonempty`, `Convex.addHaar_pos_iff_affineSpan_eq_top`).

In dimension `d`, the convex hull of at most `d` points lies in a proper affine subspace, so it is a
null set (`Finset.addHaar_convexHull_eq_zero_of_card_le`).

For the same reason, convex sets with disjoint interiors are almost everywhere disjoint
(`Convex.aedisjoint_of_disjoint_interior`), and so are unions of countably many of them
(`TauCeti.aedisjoint_iUnion_of_convex`). Hence Haar measure is additive over countable families of
convex sets with pairwise disjoint interiors (`TauCeti.addHaar_iUnion_of_convex`), and finitely
many interior-disjoint translates of a convex set `K` have total measure `card ι * μ K`
(`Convex.addHaar_iUnion_vadd`). These are the volume computations for packings of lattice
translates of a convex body in the proof of the upper half of Minkowski's second theorem by
M. Henk, *Successive minima and lattice points*, Rend. Circ. Mat. Palermo (2) Suppl. 70 (2002),
377–384, §3, arXiv:math/0204158.

For a simplex of positive dimension, the closed simplex minus the open simplex is the union of the
closed facets, each contained in a proper affine subspace, so it is null for every additive Haar
measure (`Affine.Simplex.addHaar_closedInterior_sdiff_interior`). Hence the open and closed
simplices agree almost everywhere (`Affine.Simplex.interior_ae_eq_closedInterior`).

A convex set containing a ball of radius `r > 0`, with a point of its closure at distance `L` from
the centre, has measure at least `2 ^ (-(n + 1)) * μ (ball 0 1) * L * r ^ (n - 1)`, which is the
order of the volume of the cone spanned by the ball and the point
(`Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le`). This is the volume estimate behind the
Aleksandrov maximum principle for the Monge–Ampère equation.

A convex set containing a ball of radius `ρ ≥ 0` has the **measure density property**: it fills at
least the fraction `(ρ / R) ^ n` of every closed ball centred in its closure of radius at most `R`,
for `R` at least the distance from the centre to the far side of the ball
(`Convex.ofReal_div_pow_mul_addHaar_closedBall_le_addHaar_closedBall_inter`). This is the geometric
input of estimates up to the boundary of a convex domain, such as Morrey's inequality.

A convex set with nonempty interior in a finite-dimensional real normed space has finite
Haar measure exactly when it is bounded. Consequently, a set of positive finite measure
which agrees almost everywhere with a convex set has a compact convex representative
with nonempty interior. No Borel measurability or closedness of the original set is needed.
This permits geometric arguments on compact convex sets to apply to essentially convex sets.

The boundedness argument uses `Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le`, the
ball-and-point volume estimate. The representative is the closure of the convex set;
Mathlib's `Convex.addHaar_frontier` ensures that taking this closure changes only a null set.

Two consequences reduce statements about the measure of convex sets to compact convex sets: in a
Minkowski sum of convex sets a summand may be replaced by its closure
(`Convex.addHaar_closure_add`), and an unbounded convex set has measure `0` or `∞`, hence
real-valued measure `0` (`Convex.addHaar_real_eq_zero_of_not_isBounded`).
-/

public section

open MeasureTheory MeasureTheory.Measure Set Metric Module Filter
open scoped ENNReal

/-- In a Hausdorff finite-dimensional real topological vector space, an open set contained almost
everywhere in a convex set for a measure positive on nonempty open sets lies in its interior.
Neither set need be measurable. -/
theorem IsOpen.subset_interior_of_ae_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {U s : Set E} (hU : IsOpen U) (hs : Convex ℝ s) (hUs : U ≤ᵐ[μ] s) :
    U ⊆ interior s :=
  hs.interior_closure ▸ interior_maximal (hU.subset_closure_of_ae_le hUs) hU

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- Restricting an additive Haar measure on a finite-dimensional real normed space to a convex set
`s` agrees with restricting it to `interior s`. The set `s` need not be Borel measurable. -/
theorem Convex.restrict_eq_restrict_interior (hs : Convex ℝ s) (μ : Measure E)
    [IsAddHaarMeasure μ] : μ.restrict s = μ.restrict (interior s) :=
  Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ)).symm

/-- The restriction of an additive Haar measure on a finite-dimensional real normed space to a
convex set `s` is carried by `interior s`. The set `s` need not be Borel measurable. -/
theorem Convex.ae_restrict_mem_interior (hs : Convex ℝ s) (μ : Measure E) [IsAddHaarMeasure μ] :
    ∀ᵐ x ∂μ.restrict s, x ∈ interior s := by
  rw [hs.restrict_eq_restrict_interior μ]
  exact ae_restrict_mem isOpen_interior.measurableSet

/-- Weighting the restriction of an additive Haar measure on a finite-dimensional real normed space
to a convex set `s` by `g` agrees with weighting the ambient measure by `(interior s).indicator g`.
Neither `s` nor `g` need be measurable. -/
theorem Convex.withDensity_restrict_eq_withDensity_indicator_interior (hs : Convex ℝ s)
    (μ : Measure E) [IsAddHaarMeasure μ] (g : E → ℝ≥0∞) :
    (μ.restrict s).withDensity g = μ.withDensity ((interior s).indicator g) := by
  rw [hs.restrict_eq_restrict_interior μ, ← withDensity_indicator isOpen_interior.measurableSet]

/-- Weighting the restriction of an additive Haar measure on a finite-dimensional real normed space
to a convex set `s` by `g` gives a measure carried by `interior s`. Neither `s` nor `g` need be
measurable. -/
theorem Convex.ae_withDensity_restrict_mem_interior (hs : Convex ℝ s) (μ : Measure E)
    [IsAddHaarMeasure μ] (g : E → ℝ≥0∞) :
    ∀ᵐ x ∂(μ.restrict s).withDensity g, x ∈ interior s := by
  rw [hs.restrict_eq_restrict_interior μ]
  exact (withDensity_absolutelyContinuous _ g).ae_le (ae_restrict_mem isOpen_interior.measurableSet)

/-- In a real space of dimension `d`, the convex hull of at most `d` points is a null set. -/
theorem Finset.addHaar_convexHull_eq_zero_of_card_le {s : Finset E} (hs : s.card ≤ finrank ℝ E)
    (μ : Measure E) [IsAddHaarMeasure μ] : μ (convexHull ℝ (s : Set E)) = 0 :=
  measure_mono_null (convexHull_subset_affineSpan _) <| μ.addHaar_affineSubspace _ <| by
    simpa using affineSpan_image_ne_top_of_encard_le_finrank ℝ (s := (s : Set E)) (by simpa) id

variable {μ : Measure E} [IsAddHaarMeasure μ]

/-- Almost every point of a convex set in a finite-dimensional real normed space is an interior
point, since the frontier of the set is null for every additive Haar measure. -/
theorem Convex.ae_mem_interior (hs : Convex ℝ s) : ∀ᵐ x ∂μ, x ∈ s → x ∈ interior s :=
  (interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ)).symm.subset

/-- A subset of a convex set `s` in a finite-dimensional real normed space differs from its
intersection with `interior s` by a null set, since the frontier of `s` is null for every additive
Haar measure. -/
theorem Convex.inter_interior_ae_eq (hs : Convex ℝ s) {t : Set E} (ht : t ⊆ s) :
    t ∩ interior s =ᵐ[μ] t := by
  simpa [inter_eq_left.2 ht] using ae_eq_set_inter (EventuallyEqSet.rfl : t =ᵐ[μ] t)
    (interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ))

/-- For a convex set `s` and an additive Haar measure `μ` on a finite-dimensional real normed space,
`(interior s).indicator g` is nonzero `μ`-almost everywhere on `closure s` if and only if `g` is
nonzero almost everywhere for `μ.restrict s`. Neither `s` nor `g` need be measurable. -/
theorem Convex.ae_mem_closure_imp_indicator_interior_ne_zero_iff {α : Type*} [Zero α]
    (hs : Convex ℝ s) {g : E → α} :
    (∀ᵐ x ∂μ, x ∈ closure s → (interior s).indicator g x ≠ 0) ↔
      ∀ᵐ x ∂μ.restrict s, g x ≠ 0 := by
  rw [ae_restrict_iff'₀ (hs.nullMeasurableSet μ)]
  refine eventually_congr ?_
  filter_upwards [interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ),
    closure_ae_eq_of_null_frontier (hs.addHaar_frontier μ)] with x hxi hxc
  by_cases hx : x ∈ s
  · simp [hx, hxc.mpr hx, hxi.mpr hx]
  · simp [hx, mt hxc.mp hx]

/-- If a convex set in a finite-dimensional real normed space meets a set `t` in positive additive
Haar measure, then its interior meets `t`, since almost every point of the convex set is
interior. -/
theorem Convex.interior_inter_nonempty_of_addHaar_inter_ne_zero (hs : Convex ℝ s) {t : Set E}
    (h : μ (s ∩ t) ≠ 0) : (interior s ∩ t).Nonempty := by
  by_contra hne
  have hnull : μ (s \ interior s) = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hs.ae_mem_interior.mono fun x hx h ↦ h.2 (hx h.1))
  exact h (measure_mono_null (fun x (hx : x ∈ s ∩ t) ↦
    (⟨hx.1, fun hi ↦ hne ⟨x, hi, hx.2⟩⟩ : x ∈ s \ interior s)) hnull)

/-- A convex set in a finite-dimensional real normed space has zero additive Haar measure exactly
when its interior is empty. -/
theorem Convex.addHaar_eq_zero_iff_interior_eq_empty (hs : Convex ℝ s) :
    μ s = 0 ↔ interior s = ∅ := by
  rw [← measure_interior_of_null_frontier (hs.addHaar_frontier μ)]
  exact isOpen_interior.measure_eq_zero_iff μ

/-- A convex set in a finite-dimensional real normed space has positive additive Haar measure
exactly when its interior is nonempty. -/
theorem Convex.addHaar_pos_iff_interior_nonempty (hs : Convex ℝ s) :
    0 < μ s ↔ (interior s).Nonempty := by
  simpa only [pos_iff_ne_zero, ← Set.ne_empty_iff_nonempty] using
    not_congr hs.addHaar_eq_zero_iff_interior_eq_empty

/-- A convex set in a finite-dimensional real normed space has positive additive Haar measure
exactly when its affine span is the whole space. -/
theorem Convex.addHaar_pos_iff_affineSpan_eq_top (hs : Convex ℝ s) :
    0 < μ s ↔ affineSpan ℝ s = ⊤ := by
  rw [hs.addHaar_pos_iff_interior_nonempty, hs.interior_nonempty_iff_affineSpan_eq_top]

/-- **A convex set containing a ball and a point is large.** In a finite-dimensional real normed
space `E` of dimension `n`, if a convex set `s` contains the ball of radius `r > 0` about `x` and
`y` lies in the closure of `s`, then `dist y x * r ^ (n - 1) * μ (ball 0 1) ≤ 2 ^ (n + 1) * μ s` for
every additive Haar measure `μ`. -/
theorem Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le (hs : Convex ℝ s) {x y : E}
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ s) (hy : y ∈ closure s) :
    ENNReal.ofReal (dist y x * r ^ (finrank ℝ E - 1)) * μ (ball 0 1) ≤
      2 ^ (finrank ℝ E + 1) * μ s := by
  set n := finrank ℝ E
  set L := dist y x
  rcases (dist_nonneg : 0 ≤ L).eq_or_lt with hL | hL
  · simp [L, dist_eq_zero.1 hL.symm]
  have : Nontrivial E := ⟨y, x, dist_pos.1 hL⟩
  -- The set `s` contains the balls of radius `r / 2` about the points of the segment from `x` to
  -- the midpoint of `x` and `y`. The centres `c j = x + (j * r / L) • (y - x)` for
  -- `j ≤ m = ⌊L / (2 * r)⌋` lie on that half-segment at mutual distance at least `r`, so the
  -- `m + 1 > L / (2 * r)` balls about them are pairwise disjoint.
  set m := ⌊L / (2 * r)⌋₊
  set c : ℕ → E := fun j => x + ((j : ℝ) * r / L) • (y - x)
  have hsub : ∀ j ∈ Finset.range (m + 1), ball (c j) (r / 2) ⊆ s := fun j hj => by
    set t := (j : ℝ) * r / L
    have ht₀ : 0 ≤ t := by positivity
    have ht : t ≤ 1 / 2 := by
      have hj : (j : ℝ) ≤ L / (2 * r) :=
        (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans
          (Nat.floor_le (by positivity))
      rw [div_le_iff₀ hL]
      rw [le_div_iff₀ (by positivity)] at hj
      linarith
    exact (ball_subset_ball (by nlinarith)).trans <|
      (TauCeti.ball_add_smul_sub_subset_interior_of_forall_starConvex
        (fun _ hz => hs.starConvex (hball hz)) hy ht₀ (by linarith)).trans interior_subset
  -- The centres are `x + j • v` with `v = (r / L) • (y - x)` of norm `r`.
  have hv : ‖(r / L) • (y - x)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm]
    exact div_mul_cancel₀ r hL.ne'
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint fun j => ball (c j) (r / 2) := by
    have h := (TauCeti.pairwise_disjoint_ball_add_natCast_smul x ((r / L) • (y - x))).set_pairwise
      (Finset.range (m + 1) : Set ℕ)
    intro i hi j hj hij
    simpa only [hv, c, smul_smul, mul_div_assoc] using h hi hj hij
  calc ENNReal.ofReal (L * r ^ (n - 1)) * μ (ball 0 1)
      ≤ ENNReal.ofReal (2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n)) * μ (ball 0 1) := by
        gcongr ENNReal.ofReal ?_ * _
        exact TauCeti.mul_pow_le_two_pow_mul_succ_mul_pow hr finrank_pos (Nat.lt_floor_add_one _)
    _ = 2 ^ (n + 1) * ∑ j ∈ Finset.range (m + 1), μ (ball (c j) (r / 2)) := by
        simp only [addHaar_ball μ _ (by positivity : 0 ≤ r / 2), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        push_cast
        rw [ENNReal.ofReal_add (by positivity) zero_le_one]
        simp [mul_assoc, n]
    _ = 2 ^ (n + 1) * μ (⋃ j ∈ Finset.range (m + 1), ball (c j) (r / 2)) := by
        rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball]
    _ ≤ 2 ^ (n + 1) * μ s := by
        gcongr
        exact iUnion₂_subset hsub

/-- **The measure density property of a convex set.** In a finite-dimensional real normed space
`E` of dimension `n`, let the convex set `s` contain the ball of radius `ρ ≥ 0` about `z`, and let
`x` lie in the closure of `s`. If `r ≤ R` and `dist x z + ρ ≤ R`, then `s` fills at least the
fraction `(ρ / R) ^ n` of `closedBall x r`, for every additive Haar measure `μ`: for
`0 < r` the closed ball contains the ball of radius `(r / R) ρ` about `x + (r / R) • (z - x)`, which
lies in `s`, and for `r ≤ 0` both sides are zero in positive dimension. -/
theorem Convex.ofReal_div_pow_mul_addHaar_closedBall_le_addHaar_closedBall_inter
    (hs : Convex ℝ s) {x z : E} {ρ r R : ℝ} (hρ : 0 ≤ ρ) (hball : ball z ρ ⊆ s)
    (hx : x ∈ closure s) (hrR : r ≤ R) (hR : dist x z + ρ ≤ R) :
    ENNReal.ofReal ((ρ / R) ^ finrank ℝ E) * μ (closedBall x r) ≤ μ (closedBall x r ∩ s) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hs' : s = univ :=
      Subsingleton.eq_univ_of_nonempty (closure_nonempty_iff.1 ⟨x, hx⟩)
    simp [hs', Module.finrank_zero_of_subsingleton]
  rcases le_or_gt r 0 with hr | hr
  · have h0 : μ (closedBall x r) = 0 :=
      measure_mono_null (closedBall_subset_closedBall hr) (by simp)
    simp [h0]
  have hR₀ : 0 < R := hr.trans_le hrR
  set t := r / R
  have ht₀ : 0 < t := div_pos hr hR₀
  have hsub : ball (x + t • (z - x)) (t * ρ) ⊆ closedBall x r ∩ s :=
    (hs.ball_add_smul_sub_subset_interior_inter_ball hball hx
      (by rwa [← dist_eq_norm, dist_comm]) hr.le hrR).trans fun _ hw =>
      ⟨ball_subset_closedBall hw.2, interior_subset hw.1⟩
  have hscale : ρ / R * r = t * ρ := by simp only [t]; ring
  calc ENNReal.ofReal ((ρ / R) ^ finrank ℝ E) * μ (closedBall x r)
      = μ (ball (x + t • (z - x)) (t * ρ)) := by
        rw [Measure.addHaar_closedBall μ x hr.le,
          Measure.addHaar_ball μ _ (mul_nonneg ht₀.le hρ), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow, hscale]
    _ ≤ μ (closedBall x r ∩ s) := measure_mono hsub

open Function
open scoped Pointwise

/-- Two convex sets in a finite-dimensional real normed space whose interiors are disjoint meet in
a null set for every additive Haar measure, since each differs from its interior by a subset of
its null frontier. The sets need not be closed, bounded or full-dimensional. -/
theorem Convex.aedisjoint_of_disjoint_interior (hs : Convex ℝ s) {t : Set E} (ht : Convex ℝ t)
    (h : Disjoint (interior s) (interior t)) : AEDisjoint μ s t :=
  h.aedisjoint.congr (interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ)).symm
    (interior_ae_eq_of_null_frontier (ht.addHaar_frontier μ)).symm

namespace TauCeti

/-- **Unions of convex sets with disjoint interiors.** If every interior of a member of the
countable family `A` is disjoint from every interior of a member of the countable family `B`, and
all members are convex, then the unions `⋃ i, A i` and `⋃ j, B j` meet in a null set for every
additive Haar measure. The unions need not be convex, and the members need not be closed or
bounded. -/
theorem aedisjoint_iUnion_of_convex {ι κ : Sort*} [Countable ι] [Countable κ] {A : ι → Set E}
    {B : κ → Set E} (hA : ∀ i, Convex ℝ (A i)) (hB : ∀ j, Convex ℝ (B j))
    (h : ∀ i j, Disjoint (interior (A i)) (interior (B j))) :
    AEDisjoint μ (⋃ i, A i) (⋃ j, B j) :=
  AEDisjoint.iUnion_left_iff.2 fun i ↦ AEDisjoint.iUnion_right_iff.2 fun j ↦
    (hA i).aedisjoint_of_disjoint_interior (hB j) (h i j)

/-- **Additivity over convex sets with disjoint interiors.** For a countable family of convex
sets whose interiors are pairwise disjoint, the additive Haar measure of the union is the sum of
the measures of the members, although the members may share boundary points. -/
theorem addHaar_iUnion_of_convex {ι : Type*} [Countable ι] {A : ι → Set E}
    (hA : ∀ i, Convex ℝ (A i)) (h : Pairwise (Disjoint on fun i ↦ interior (A i))) :
    μ (⋃ i, A i) = ∑' i, μ (A i) :=
  measure_iUnion₀ (fun _ _ hij ↦ (hA _).aedisjoint_of_disjoint_interior (hA _) (h hij))
    fun i ↦ (hA i).nullMeasurableSet μ

end TauCeti

namespace Affine.Simplex

variable {n : ℕ}

variable (μ) in
/-- The closed facets of a simplex of positive dimension, which make up the closed simplex minus
the open simplex, form a null set for any additive Haar measure. -/
theorem addHaar_closedInterior_sdiff_interior [NeZero n] (s : Simplex ℝ E n) :
    μ (s.closedInterior \ s.interior) = 0 := by
  rw [s.closedInterior_sdiff_interior]
  refine measure_iUnion_null fun i => measure_mono_null
    (s.faceOpposite i).closedInterior_subset_affineSpan
    (Measure.addHaar_affineSubspace μ _ fun htop => s.points_notMem_affineSpan_faceOpposite i ?_)
  rw [htop]
  exact AffineSubspace.mem_top ℝ E _

/-- The open and closed simplices of positive dimension agree almost everywhere for any additive
Haar measure. -/
theorem interior_ae_eq_closedInterior [NeZero n] (s : Simplex ℝ E n) :
    s.interior =ᵐ[μ] s.closedInterior := by
  rw [ae_eq_set]
  exact ⟨by simp [sdiff_eq_empty.mpr s.interior_subset_closedInterior],
    s.addHaar_closedInterior_sdiff_interior μ⟩

/-- A function in Lᵖ of the open cell is integrable on the closed simplex for `p ≥ 1`. -/
theorem integrableOn_closedInterior_of_memLp {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (K : Simplex ℝ E n) {f : E → F} (hf : MemLp f p (μ.restrict (K.cellOpen : Set E))) :
    IntegrableOn f K.closedInterior μ := by
  have : IsFiniteMeasure (μ.restrict K.closedInterior) :=
    isFiniteMeasure_restrict.mpr K.isCompact_closedInterior.measure_lt_top.ne
  rw [coe_cellOpen, ← K.convex_closedInterior.restrict_eq_restrict_interior μ] at hf
  exact hf.integrable Fact.out

end Affine.Simplex

/-- **Volume of interior-disjoint translates.** If the translates `v i +ᵥ interior K` of the
interior of a convex set `K` are pairwise disjoint, then the union of the finitely many translates
`v i +ᵥ K` has `card ι` times the additive Haar measure of `K`. The translates may share boundary
points, and `K` need not be closed, bounded or full-dimensional. -/
theorem Convex.addHaar_iUnion_vadd {K : Set E} (hK : Convex ℝ K) {ι : Type*} [Fintype ι]
    {v : ι → E} (h : Pairwise (Disjoint on fun i ↦ v i +ᵥ interior K)) :
    μ (⋃ i, v i +ᵥ K) = Fintype.card ι * μ K := by
  rw [TauCeti.addHaar_iUnion_of_convex (fun i ↦ hK.vadd (v i))
    (by simpa only [interior_vadd] using h)]
  simp

open Bornology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ] {s : Set E}

/-- A convex set with nonempty interior has finite Haar measure if and only if it is bounded.
The interior hypothesis is essential: an unbounded proper subspace has zero ambient measure. -/
theorem isBounded_iff_measure_ne_top_of_convex (hs : Convex ℝ s)
    (hi : (interior s).Nonempty) : IsBounded s ↔ μ s ≠ ∞ := by
  refine ⟨fun hb ↦ hb.measure_lt_top.ne, fun hfin ↦ ?_⟩
  obtain ⟨x, hx⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hunit : 0 < (μ (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_ne_top
  have hcoeff : 0 < r ^ (finrank ℝ E - 1) * (μ (ball (0 : E) 1)).toReal :=
    mul_pos (pow_pos hr _) hunit
  refine (isBounded_iff_subset_closedBall x).2
    ⟨(2 ^ (finrank ℝ E + 1) * (μ s).toReal) /
      (r ^ (finrank ℝ E - 1) * (μ (ball (0 : E) 1)).toReal), fun y hy ↦ ?_⟩
  rw [mem_closedBall, le_div_iff₀ hcoeff]
  have h := ENNReal.toReal_mono (by finiteness :
      (2 : ℝ≥0∞) ^ (finrank ℝ E + 1) * μ s ≠ ∞)
    (hs.ofReal_dist_mul_pow_mul_addHaar_ball_le hr hball (subset_closure hy))
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal,
    dist_nonneg, le_of_lt hr, mul_assoc] using h

/-- Every positive finite-measure set that agrees almost everywhere with a convex set
has a compact convex representative with nonempty interior. In particular, this applies
to convex sets themselves. Equality is with respect to the given additive Haar measure. -/
theorem exists_isCompact_convex_ae_eq (hpos : 0 < μ s) (hfin : μ s ≠ ∞)
    (hc : ∃ C : Set E, Convex ℝ C ∧ s =ᵐ[μ] C) :
    ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ s =ᵐ[μ] K := by
  obtain ⟨C, hC, heq⟩ := hc
  have hvol : μ C = μ s := (measure_congr heq).symm
  have hi : (interior C).Nonempty := by
    by_contra hempty
    have hz : μ C = 0 := by
      rw [← measure_interior_of_null_frontier (hC.addHaar_frontier μ),
        Set.not_nonempty_iff_eq_empty.1 hempty, measure_empty]
    exact (hpos.ne' (hvol.symm.trans hz))
  have hb := (isBounded_iff_measure_ne_top_of_convex μ hC hi).2 (hvol.trans_ne hfin)
  exact ⟨closure C, isCompact_of_isClosed_isBounded isClosed_closure hb.closure, hC.closure,
    hi.mono (interior_mono subset_closure),
    heq.trans (closure_ae_eq_of_null_frontier (hC.addHaar_frontier μ)).symm⟩

end MeasureTheory.Measure

namespace Convex

variable (μ)

/-- Replacing a convex set `s` by its closure does not change the Haar measure of its Minkowski
sum with a convex set `t`. -/
theorem addHaar_closure_add (hs : Convex ℝ s) (ht : Convex ℝ t) :
    μ (closure s + t) = μ (s + t) := by
  refine le_antisymm ?_ (measure_mono (add_subset_add_right subset_closure))
  rw [← measure_closure_of_null_frontier ((hs.add ht).addHaar_frontier μ)]
  refine measure_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact map_mem_closure₂ continuous_add hx (subset_closure hy) fun _ ha _ hb ↦ add_mem_add ha hb

/-- An unbounded convex set has Haar measure `0` or `∞`, so its real-valued measure is `0`. -/
theorem addHaar_real_eq_zero_of_not_isBounded (hs : Convex ℝ s) (hb : ¬ IsBounded s) :
    μ.real s = 0 := by
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff, hs.addHaar_eq_zero_iff_interior_eq_empty]
  refine (interior s).eq_empty_or_nonempty.imp_right fun hi ↦ ?_
  by_contra hfin
  exact hb ((μ.isBounded_iff_measure_ne_top_of_convex hs hi).2 hfin)

end Convex
