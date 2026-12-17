/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.InnerProductSpace.Margin

/-!
# Talagrand's convex distance

Let `A` be a set of points of a finite product `∀ i, α i` and `x` a point of the product.
A vector of weights `a i ≥ 0` defines the weighted Hamming distance
`⨅ y ∈ A, ∑ i, a i * 1{x i ≠ y i}` from `x` to `A`. The *convex distance* from `x` to `A` is the
supremum of these distances over all weights with `∑ i, a i ^ 2 ≤ 1`. The weights may depend on `x`,
which is what makes concentration inequalities for the convex distance stronger than those for a
fixed weighted Hamming distance.

The convex distance takes values in `ℝ≥0∞`. It is `∞` exactly when `A` is empty, and `0` exactly
when `x ∈ A`. No structure on the factors `α i` is needed.

The main result identifies the convex distance with a Euclidean distance: for nonempty `A` it is
the distance from the origin to the convex hull of the disagreement patterns `(1{x i ≠ y i})ᵢ`,
`y ∈ A`, in `EuclideanSpace ℝ ι`. The patterns form a finite set, so this is an instance of the
duality between the distance from the origin to a convex hull and the largest margin of a direction
in the unit ball; the best direction points to the nearest point of the hull, so it has nonnegative
coordinates because the patterns do.

The supremum over the weights and the infimum over `A` cannot be exchanged. The infimum over
`y ∈ A` of the suprema is the square root of the Hamming distance from `x` to `A`. This is an
upper bound for the convex distance (`TauCeti.convexDistance_le_sqrt_hammingDist`), with equality if
`A` is a single point, but in general not otherwise: for `x = (1, 1)` and `A = {(0, 1), (1, 0)}` the
convex distance is `1 / √2` and the upper bound is `1`.

## Main definitions

* `TauCeti.convexDistance A x`: Talagrand's convex distance from `x` to `A`.

## Main results

* `TauCeti.convexDistance_eq_top_iff`, `TauCeti.convexDistance_eq_zero_iff`: the convex distance is
  infinite exactly for `A = ∅`, and zero exactly for `x ∈ A`.
* `TauCeti.convexDistance_anti`: the convex distance decreases when the set grows.
* `TauCeti.convexDistance_eq_infDist_convexHull`: the convex distance as the Euclidean distance from
  the origin to the convex hull of the disagreement patterns.
* `TauCeti.convexDistance_singleton`: the convex distance to a point is the square root of the
  Hamming distance.

## References

* M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs 89,
  American Mathematical Society, 2001, §4.2.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, §7.4.
* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publ. Math. IHÉS 81 (1995), 73–205.
-/

public section

open Metric Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] {α : ι → Type*}

open scoped Classical in
/-- **Talagrand's convex distance** from `x` to `A`: the supremum, over the weights `a i ≥ 0` with
`∑ i, a i ^ 2 ≤ 1`, of the weighted Hamming distance from `x` to `A`. It is `∞` for `A = ∅`. -/
noncomputable def convexDistance (A : Set (∀ i, α i)) (x : ∀ i, α i) : ℝ≥0∞ :=
  ⨆ (a : ι → ℝ≥0) (_ : ∑ i, a i ^ 2 ≤ 1), ⨅ y ∈ A, ∑ i, if x i = y i then 0 else (a i : ℝ≥0∞)

/-- The defining formula of the convex distance, for any decidable equality on the factors. -/
theorem convexDistance_def [∀ i, DecidableEq (α i)] (A : Set (∀ i, α i)) (x : ∀ i, α i) :
    convexDistance A x = ⨆ (a : ι → ℝ≥0) (_ : ∑ i, a i ^ 2 ≤ 1),
      ⨅ y ∈ A, ∑ i, if x i = y i then 0 else (a i : ℝ≥0∞) := by
  unfold convexDistance
  congr!

/-- The weighted Hamming distance from `x` to `A` is at most the convex distance if the weights `a`
satisfy `∑ i, a i ^ 2 ≤ 1`. -/
theorem iInf_sum_le_convexDistance [∀ i, DecidableEq (α i)] (A : Set (∀ i, α i)) (x : ∀ i, α i)
    {a : ι → ℝ≥0} (ha : ∑ i, a i ^ 2 ≤ 1) :
    ⨅ y ∈ A, ∑ i, (if x i = y i then 0 else (a i : ℝ≥0∞)) ≤ convexDistance A x := by
  rw [convexDistance_def]
  exact le_iSup₂_of_le a ha le_rfl

/-- The convex distance decreases when the set grows. -/
theorem convexDistance_anti {A B : Set (∀ i, α i)} (h : A ⊆ B) (x : ∀ i, α i) :
    convexDistance B x ≤ convexDistance A x := by
  classical
  simp only [convexDistance_def]
  exact iSup₂_mono fun _ _ ↦ biInf_mono h

/-- The convex distance to the empty set is infinite. -/
@[simp]
theorem convexDistance_empty (x : ∀ i, α i) : convexDistance ∅ x = ∞ := by
  classical
  have h := iInf_sum_le_convexDistance ∅ x (a := 0) (by simp)
  simpa using h

/-- The inner product of a weight vector with a disagreement pattern is a weighted Hamming
distance. -/
private theorem sum_ite_eq_ofReal_inner [∀ i, DecidableEq (α i)] (a : ι → ℝ≥0) (x y : ∀ i, α i) :
    ∑ i, (if x i = y i then 0 else (a i : ℝ≥0∞)) =
      ENNReal.ofReal
        ⟪toLp 2 fun i ↦ (a i : ℝ), toLp 2 fun i ↦ if x i = y i then (0 : ℝ) else 1⟫ := by
  rw [PiLp.inner_apply,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by by_cases h : x i = y i <;> simp [h]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y i <;> simp [h]

/-- The constraint on the weights says that they form a vector in the Euclidean unit ball. -/
private theorem norm_toLp_coe_le_one_iff (a : ι → ℝ≥0) :
    ‖toLp 2 fun i ↦ (a i : ℝ)‖ ≤ 1 ↔ ∑ i, a i ^ 2 ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, ← NNReal.coe_le_coe]
  rw [WithLp.ofLp_toLp, NNReal.coe_sum, NNReal.coe_one]
  simp only [NNReal.coe_pow]

/-- **The convex-hull form of the convex distance.** For nonempty `A`, the convex distance from `x`
to `A` is the Euclidean distance from the origin to the convex hull of the disagreement patterns
`(1{x i ≠ y i})ᵢ`, `y ∈ A`. For `A = ∅` the convex distance is `∞`, and the right-hand side is the
junk value `0`. -/
theorem convexDistance_eq_infDist_convexHull [∀ i, DecidableEq (α i)] {A : Set (∀ i, α i)}
    (hA : A.Nonempty) (x : ∀ i, α i) :
    convexDistance A x = ENNReal.ofReal (infDist (0 : EuclideanSpace ℝ ι)
      (convexHull ℝ ((fun y ↦ toLp 2 fun i ↦ if x i = y i then (0 : ℝ) else 1) '' A))) := by
  set S : Set (EuclideanSpace ℝ ι) :=
    (fun y ↦ toLp 2 fun i ↦ if x i = y i then (0 : ℝ) else 1) '' A
  -- There are finitely many patterns, since all coordinates are `0` or `1`.
  have hfin : S.Finite := by
    refine ((Set.Finite.pi' fun _ : ι ↦ toFinite ({0, 1} : Set ℝ)).image (toLp 2)).subset ?_
    rintro _ ⟨y, -, rfl⟩
    exact ⟨_, fun i ↦ by by_cases h : x i = y i <;> simp [h], rfl⟩
  have := hfin.fintype
  have : Nonempty S := (hA.image _).to_subtype
  have hrange : range ((↑) : S → EuclideanSpace ℝ ι) = S := Subtype.range_coe
  apply le_antisymm
  · -- Nonnegative weights form a direction in the unit ball, whose margin is at most the distance.
    rw [convexDistance_def]
    refine iSup₂_le fun a ha ↦ ?_
    obtain ⟨⟨_, y, hy, rfl⟩, hmargin⟩ :=
      exists_margin_eq_inner ((↑) : S → EuclideanSpace ℝ ι) (toLp 2 fun i ↦ (a i : ℝ))
    refine (iInf₂_le y hy).trans ?_
    rw [sum_ite_eq_ofReal_inner, ← hmargin]
    have hle := margin_le_infDist ((↑) : S → EuclideanSpace ℝ ι) ((norm_toLp_coe_le_one_iff a).2 ha)
    rw [hrange] at hle
    exact ENNReal.ofReal_le_ofReal hle
  · -- The nearest point `c` of the hull has nonnegative coordinates; normalize it.
    obtain ⟨c, hc, hdist⟩ := (hfin.isCompact_convexHull (𝕜 := ℝ)).exists_infDist_eq_dist
      (hA.image _).convexHull 0
    rw [dist_zero_left] at hdist
    have hnonneg (i : ι) : 0 ≤ c i := by
      refine convexHull_min (t := {v : EuclideanSpace ℝ ι | 0 ≤ v i}) ?_ ?_ hc
      · rintro _ ⟨y, -, rfl⟩
        by_cases h : x i = y i <;> simp [h]
      · exact convex_halfSpace_ge (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).isLinear 0
    set w : EuclideanSpace ℝ ι := ‖c‖⁻¹ • c with hw_def
    have hw : toLp 2 (fun i ↦ ((w i).toNNReal : ℝ)) = w := by
      ext i
      rw [PiLp.toLp_apply, hw_def, PiLp.smul_apply, smul_eq_mul]
      exact Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.2 (norm_nonneg c)) (hnonneg i))
    have hsum : ∑ i, (w i).toNNReal ^ 2 ≤ 1 := by
      rw [← norm_toLp_coe_le_one_iff, hw]
      exact mem_closedBall_zero_iff.1 (inv_norm_smul_mem_unitClosedBall c)
    refine le_trans (le_iInf₂ fun y hy ↦ ?_) (iInf_sum_le_convexDistance A x hsum)
    rw [sum_ite_eq_ofReal_inner, hw, hdist,
      ← margin_inv_norm_smul_eq ((↑) : S → EuclideanSpace ℝ ι) (by rwa [hrange])
        (by rw [hrange, hdist])]
    exact ENNReal.ofReal_le_ofReal
      (margin_le_inner (Subtype.val : S → EuclideanSpace ℝ ι) w ⟨_, mem_image_of_mem _ hy⟩)

/-- The convex distance to `A` is infinite if and only if `A` is empty. -/
@[simp]
theorem convexDistance_eq_top_iff {A : Set (∀ i, α i)} {x : ∀ i, α i} :
    convexDistance A x = ∞ ↔ A = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ convexDistance_empty x⟩
  classical
  contrapose! h
  rw [convexDistance_eq_infDist_convexHull h]
  exact ENNReal.ofReal_ne_top

/-- The convex distance to a single point is the square root of the Hamming distance. -/
@[simp]
theorem convexDistance_singleton [∀ i, DecidableEq (α i)] (x y : ∀ i, α i) :
    convexDistance {y} x = ENNReal.ofReal √(hammingDist x y) := by
  rw [convexDistance_eq_infDist_convexHull (singleton_nonempty y), image_singleton,
    convexHull_singleton, infDist_singleton, dist_zero_left, EuclideanSpace.norm_eq]
  congr 2
  simp [hammingDist, Finset.sum_ite]

/-- The convex distance to `A` is at most the square root of the Hamming distance to any point
of `A`. -/
theorem convexDistance_le_sqrt_hammingDist [∀ i, DecidableEq (α i)] {A : Set (∀ i, α i)}
    (x : ∀ i, α i) {y : ∀ i, α i} (hy : y ∈ A) :
    convexDistance A x ≤ ENNReal.ofReal √(hammingDist x y) :=
  (convexDistance_anti (singleton_subset_iff.2 hy) x).trans_eq (convexDistance_singleton x y)

/-- The convex distance from `x` to `A` vanishes if and only if `x ∈ A`. -/
@[simp]
theorem convexDistance_eq_zero_iff {A : Set (∀ i, α i)} {x : ∀ i, α i} :
    convexDistance A x = 0 ↔ x ∈ A := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hx
    -- Equal positive weights `c` give every point of `A` weighted distance at least `c`.
    obtain ⟨c, hc, hsum⟩ : ∃ c : ℝ≥0, 0 < c ∧ ∑ _i : ι, c ^ 2 ≤ 1 := by
      refine ⟨(Fintype.card ι + 1 : ℝ≥0)⁻¹, by positivity, ?_⟩
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv]
      exact div_le_one_of_le₀ (le_self_add.trans (le_self_pow₀ le_add_self two_ne_zero)) zero_le
    have hle : (c : ℝ≥0∞) ≤ convexDistance A x := by
      refine le_trans (le_iInf₂ fun y hy ↦ ?_) (iInf_sum_le_convexDistance A x hsum)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_of_mem_of_not_mem hy hx).symm
      calc (c : ℝ≥0∞) = if x i = y i then 0 else (c : ℝ≥0∞) := by simp [hi]
        _ ≤ _ := Finset.single_le_sum (f := fun i ↦ if x i = y i then 0 else (c : ℝ≥0∞))
          (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    exact hc.ne' (by simpa [h] using hle)
  · simpa using convexDistance_le_sqrt_hammingDist x h

end TauCeti
