/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.TwoTypeWeight
public import TauCeti.Probability.CombinatorialMap.JansonStefanssonLaw

import TauCeti.Analysis.Analytic.ENNRealSeries
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# The two-type law of the mobile of a Boltzmann map

The mobile of a rooted pointed bipartite map is a plane tree whose vertices are white at even depth
and black at odd depth. The black vertices stand for the faces, and a face of degree `2k` becomes a
black vertex with `k - 1` children. Let `q : ℕ → ℝ≥0∞` be admissible face weights, let `Z` be the
total weight `TauCeti.CombinatorialMap.jsPartition q` of all plane trees and let
`f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`. Consider the rooted pointed
bipartite maps whose root edge is oriented away from the marked vertex, together with the map with
one vertex, and draw one of them with probability proportional to its weight. When `q k ≠ 0` for
some `k ≥ 2`, Marckert and Miermont show that its mobile is an alternating two-type branching tree.
The numbers of children of its vertices have the *Boltzmann pair* of offspring laws

* `μ₀ {k} = Z⁻¹ (1 - Z⁻¹)^k` for the white vertices, a geometric law;
* `μ₁ {k} = C(2k + 1, k) q_{k+1} Z^k / f(Z)` for the black vertices.

Their result excludes the case where `q k = 0` for all `k ≥ 2`, but the statements below about plane
trees include it. If then `q 1 ≠ 0`, only faces of degree `2` have nonzero weight, and `μ₁` is the
point mass at `0`: the black vertices are leaves. If also `q 1 = 0`, the map with one vertex is the
only one of nonzero weight. Its mobile is a single white vertex, `μ₀` is the point mass at `0`, and
`μ₁` is the zero measure and not a probability law.

This file defines the two laws and shows that the Janson–Stefánsson bijection carries the two-type
weights of the pair to the Bienaymé–Galton–Watson (BGW) law with the offspring law
`TauCeti.CombinatorialMap.jsOffspringLaw q`. So these two-type weights add up to `1`. When `μ₁` is a
probability measure, this says that the alternating two-type branching tree with the offspring laws
`μ₀` and `μ₁` is almost surely finite. The statements are about plane trees only, and the
correspondence with maps does not enter them.

## Main definitions

* `TauCeti.CombinatorialMap.whiteOffspringLaw q`: the law `μ₀`.
* `TauCeti.CombinatorialMap.blackOffspringLaw q`: the law `μ₁`.

## Main results

* `TauCeti.CombinatorialMap.IsAdmissible.whiteOffspringLaw_eq_geometricMeasure`: `μ₀` is the
  geometric law with parameter `1 / Z`.
* `TauCeti.CombinatorialMap.IsAdmissible.isProbabilityMeasure_blackOffspringLaw_iff`: `μ₁` is a
  probability measure exactly when some `q k` with `k ≥ 1` is nonzero.
* `TauCeti.CombinatorialMap.twoTypeWeight_eq_bgwLaw_jsWhite`: the two-type weight of a tree is the
  probability of its Janson–Stefánsson tree under the BGW law.
* `TauCeti.CombinatorialMap.IsAdmissible.tsum_twoTypeWeight`: the two-type weights add up to `1`.
* The product of the means of `μ₀` and `μ₁` is `Z² f'(Z)` when `q` is admissible, where `f'` is the
  formal derivative series of `f`
  (`offspringMean_whiteOffspringLaw_mul_offspringMean_blackOffspringLaw` in the namespace
  `TauCeti.CombinatorialMap.IsAdmissible`). It is at most one, and it is one exactly when the
  offspring law `jsOffspringLaw q` is critical.

## References

* J.-F. Marckert, G. Miermont, *Invariance principles for random bipartite planar maps*, Ann.
  Probab. 35 (2007), 1642–1705, Section 2.2 and Propositions 5 and 7.
* S. Janson, S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*, Ann.
  Probab. 43 (2015), 1045–1081, Appendix.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory TauCeti.PlaneTree TauCeti.Probability
open scoped ENNReal

namespace TauCeti.CombinatorialMap

variable {q : ℕ → ℝ≥0∞}

/-! ### The two offspring laws -/

/-- The offspring law of the white vertices of the mobile for the face weights `q`: the tilted law
of the constant weights `1` at `1 - Z⁻¹`, where `Z = jsPartition q`. Its mass at `k` is
`Z⁻¹ * (1 - Z⁻¹) ^ k`, and it is the zero measure when `Z = ∞`. -/
noncomputable def whiteOffspringLaw (q : ℕ → ℝ≥0∞) : Measure ℕ :=
  tiltedLaw (fun _ ↦ 1) (1 - (jsPartition q)⁻¹)

/-- The offspring law of the white vertices is a tilted law of the constant weights `1`. -/
theorem whiteOffspringLaw_def (q : ℕ → ℝ≥0∞) :
    whiteOffspringLaw q = tiltedLaw (fun _ ↦ 1) (1 - (jsPartition q)⁻¹) := (rfl)

/-- The offspring law of the black vertices of the mobile for the face weights `q`: the tilted law
of the weights `C(2k + 1, k) q_{k+1}` at `Z = jsPartition q`. Its mass at `k` is
`C(2k + 1, k) q_{k+1} Z^k / f(Z)`, where `f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`, and it is the zero
measure when `f(Z)` is `0` or `∞`. -/
noncomputable def blackOffspringLaw (q : ℕ → ℝ≥0∞) : Measure ℕ :=
  tiltedLaw (fun k ↦ (2 * k + 1).choose k * q (k + 1)) (jsPartition q)

/-- The offspring law of the black vertices is the tilted law of the weights `C(2k + 1, k) q_{k+1}`
at the total weight `jsPartition q`. -/
theorem blackOffspringLaw_def (q : ℕ → ℝ≥0∞) :
    blackOffspringLaw q =
      tiltedLaw (fun k ↦ (2 * k + 1).choose k * q (k + 1)) (jsPartition q) := (rfl)

private theorem tsum_one_mul_one_sub_inv_pow (q : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, 1 * (1 - (jsPartition q)⁻¹) ^ k = jsPartition q := by
  simp_rw [one_mul]
  rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top
    (ENNReal.inv_le_one.2 (one_le_jsPartition q)), inv_inv]

/-- The mass of the offspring law of the white vertices at `k`. -/
@[simp]
theorem whiteOffspringLaw_singleton (q : ℕ → ℝ≥0∞) (k : ℕ) :
    whiteOffspringLaw q {k} = (jsPartition q)⁻¹ * (1 - (jsPartition q)⁻¹) ^ k := by
  rw [whiteOffspringLaw_def, tiltedLaw_singleton, tsum_one_mul_one_sub_inv_pow, one_mul,
    ENNReal.div_eq_inv_mul]

/-- The offspring law of the white vertices is a probability measure exactly when the face weights
are admissible. -/
theorem isProbabilityMeasure_whiteOffspringLaw_iff :
    IsProbabilityMeasure (whiteOffspringLaw q) ↔ IsAdmissible q := by
  rw [whiteOffspringLaw_def, isProbabilityMeasure_tiltedLaw_iff, tsum_one_mul_one_sub_inv_pow,
    isAdmissible_iff, and_iff_right (jsPartition_ne_zero q)]

/-- The offspring law of the white vertices is the zero measure exactly when the face weights are
not admissible. -/
theorem whiteOffspringLaw_eq_zero_iff : whiteOffspringLaw q = 0 ↔ ¬IsAdmissible q := by
  rw [whiteOffspringLaw_def, tiltedLaw_eq_zero_iff, tsum_one_mul_one_sub_inv_pow, isAdmissible_iff,
    not_not, or_iff_right (jsPartition_ne_zero q)]

/-- For admissible face weights, the offspring law of the white vertices is the geometric law with
parameter `1 / Z`. -/
theorem IsAdmissible.whiteOffspringLaw_eq_geometricMeasure (hq : IsAdmissible q)
    {p : unitInterval} (hp : (p : ℝ) = (jsPartition q).toReal⁻¹) :
    whiteOffspringLaw q = geometricMeasure p := by
  have hZ := isAdmissible_iff.1 hq
  have hofReal : ENNReal.ofReal p = (jsPartition q)⁻¹ := by
    rw [hp, ← ENNReal.toReal_inv, ENNReal.ofReal_toReal (by simp)]
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [hZ, eq_comm (a := (0 : ℝ≥0∞))] at hofReal
  rw [whiteOffspringLaw_def, ← tiltedLaw_one_eq_geometricMeasure hp0,
    ENNReal.ofReal_sub _ p.property.1, ENNReal.ofReal_one, hofReal]

/-- The mass of the offspring law of the black vertices at `k`. -/
@[simp]
theorem blackOffspringLaw_singleton (q : ℕ → ℝ≥0∞) (k : ℕ) :
    blackOffspringLaw q {k} = (2 * k + 1).choose k * q (k + 1) * jsPartition q ^ k /
      ∑' j, (2 * j + 1).choose j * q (j + 1) * jsPartition q ^ j := by
  rw [blackOffspringLaw_def, tiltedLaw_singleton]

/-- For admissible face weights, the mass at `k` of the offspring law of the black vertices is
`p_{k+1} / (1 - p_0)`, where `p` is the offspring law `jsOffspringLaw q` of the Janson–Stefánsson
tree. -/
theorem IsAdmissible.blackOffspringLaw_singleton_eq_div (hq : IsAdmissible q) (k : ℕ) :
    blackOffspringLaw q {k} = jsOffspringLaw q {k + 1} / (1 - jsOffspringLaw q {0}) := by
  rw [blackOffspringLaw_singleton, hq.tsum_choose_mul_jsPartition_pow,
    hq.jsOffspringLaw_singleton_succ, jsOffspringLaw_singleton_zero]

/-- For admissible face weights, `(1 - Z⁻¹) μ₁ {k} = p_{k+1}`, where `μ₁` is the offspring law of
the black vertices and `p` is the offspring law `jsOffspringLaw q`. This also holds when `Z = 1`,
where both sides are zero. -/
theorem IsAdmissible.one_sub_inv_mul_blackOffspringLaw_singleton (hq : IsAdmissible q) (k : ℕ) :
    (1 - (jsPartition q)⁻¹) * blackOffspringLaw q {k} = jsOffspringLaw q {k + 1} := by
  rw [hq.blackOffspringLaw_singleton_eq_div, jsOffspringLaw_singleton_zero]
  refine ENNReal.mul_div_cancel' (fun h ↦ ?_) fun h ↦ absurd h (by finiteness)
  -- If `1 - Z⁻¹ = 0`, then every term of the series `f(Z) = 1 - Z⁻¹` vanishes.
  rw [hq.jsOffspringLaw_singleton_succ]
  exact tsum_eq_zero_iff.1 (hq.tsum_choose_mul_jsPartition_pow.trans h) k

/-- For admissible face weights, the offspring law of the black vertices is a probability measure
exactly when some face degree `2k` with `k ≥ 1` has nonzero weight. Otherwise it is the zero
measure (`TauCeti.CombinatorialMap.IsAdmissible.blackOffspringLaw_eq_zero_iff`). -/
theorem IsAdmissible.isProbabilityMeasure_blackOffspringLaw_iff (hq : IsAdmissible q) :
    IsProbabilityMeasure (blackOffspringLaw q) ↔ ∃ k ≠ 0, q k ≠ 0 := by
  rw [blackOffspringLaw_def, isProbabilityMeasure_tiltedLaw_iff,
    hq.tsum_choose_mul_jsPartition_pow, and_iff_left (by finiteness), ← one_lt_jsPartition_iff,
    Ne, tsub_eq_zero_iff_le, not_le, ENNReal.inv_lt_one]

/-- For admissible face weights, the offspring law of the black vertices is the zero measure exactly
when all face degrees `2k` with `k ≥ 1` have weight zero. -/
theorem IsAdmissible.blackOffspringLaw_eq_zero_iff (hq : IsAdmissible q) :
    blackOffspringLaw q = 0 ↔ ∀ k ≠ 0, q k = 0 := by
  rw [← not_iff_not, ← not_exists_not, not_not]
  simp only [Classical.not_imp]
  rw [← hq.isProbabilityMeasure_blackOffspringLaw_iff, blackOffspringLaw_def,
    isProbabilityMeasure_tiltedLaw_iff, tiltedLaw_eq_zero_iff, not_or]

/-- For admissible face weights such that only the faces of degree `2(k + 1)` have nonzero weight,
every black vertex has `k` children. -/
theorem IsAdmissible.blackOffspringLaw_single {k : ℕ} {a : ℝ≥0∞}
    (hq : IsAdmissible (Pi.single (k + 1) a)) (ha : a ≠ 0) :
    blackOffspringLaw (Pi.single (k + 1) a) = dirac k := by
  have h := hq.isProbabilityMeasure_blackOffspringLaw_iff.2 ⟨k + 1, k.succ_ne_zero, by simpa⟩
  rw [blackOffspringLaw_def, isProbabilityMeasure_tiltedLaw_iff] at h
  exact tiltedLaw_eq_dirac (fun j hj ↦ by simp [hj]) h.1 h.2

/-! ### The two-type weights -/

/-- **The two-type law of the mobile.** The two-type weight of a plane tree for the Boltzmann pair
of offspring laws is the probability of its Janson–Stefánsson tree under the BGW law with offspring
law `jsOffspringLaw q`. Janson–Stefánsson, Appendix, and Marckert–Miermont, Proposition 7, treat
admissible `q` with `q k ≠ 0` for some `k ≥ 2`; the identity holds for every `q`. When `q` is not
admissible, both sides are zero. -/
theorem twoTypeWeight_eq_bgwLaw_jsWhite (q : ℕ → ℝ≥0∞) (t : PlaneTree Unit) :
    t.twoTypeWeight (fun k ↦ whiteOffspringLaw q {k}) (fun k ↦ blackOffspringLaw q {k}) =
      bgwLaw (jsOffspringLaw q) {t.jsWhite.toLocallyFinite} := by
  by_cases hq : IsAdmissible q
  · have := isProbabilityMeasure_jsOffspringLaw_iff.2 hq
    rw [bgwLaw_singleton, ← weight_def, ← twoTypeWeight_geometric (c := 1 - (jsPartition q)⁻¹)
      (w₁ := fun k ↦ blackOffspringLaw q {k})]
    · simp only [whiteOffspringLaw_singleton, jsOffspringLaw_singleton_zero]
    · exact hq.one_sub_inv_mul_blackOffspringLaw_singleton
  · have hZ : jsPartition q = ∞ := not_not.1 (mt isAdmissible_iff.2 hq)
    obtain ⟨a, ts⟩ := t
    rw [bgwLaw_jsOffspringLaw_singleton, hZ, ENNReal.div_top, whiteOffspringLaw_eq_zero_iff.2 hq]
    simp

/-- For admissible face weights, the two-type weights of all plane trees for the Boltzmann pair of
offspring laws add up to `1`. When `q k ≠ 0` for some `k ≥ 1`, both laws are probability measures,
and this says that the alternating two-type branching tree with these laws is almost surely finite.
When `q` is not admissible, all these weights are zero. -/
theorem IsAdmissible.tsum_twoTypeWeight (hq : IsAdmissible q) :
    ∑' t : PlaneTree Unit,
      t.twoTypeWeight (fun k ↦ whiteOffspringLaw q {k}) (fun k ↦ blackOffspringLaw q {k}) = 1 := by
  simp only [twoTypeWeight_eq_bgwLaw_jsWhite]
  rw [tsum_comp_eq_tsum_of_bijective jsWhite_bijective fun t ↦
    bgwLaw (jsOffspringLaw q) {t.toLocallyFinite}]
  simp only [bgwLaw_jsOffspringLaw_singleton, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← totalWeight_def,
    ENNReal.mul_inv_cancel (jsPartition_ne_zero q) (isAdmissible_iff.1 hq)]

/-! ### Means and criticality -/

/-- For admissible face weights, a white vertex has `Z - 1` children in the mean. -/
theorem IsAdmissible.offspringMean_whiteOffspringLaw (hq : IsAdmissible q) :
    (whiteOffspringLaw q).offspringMean = jsPartition q - 1 := by
  have hZ := isAdmissible_iff.1 hq
  have h1 : 1 ≤ (jsPartition q).toReal := by
    simpa using ENNReal.toReal_mono hZ (one_le_jsPartition q)
  let p : unitInterval := ⟨(jsPartition q).toReal⁻¹, by positivity, inv_le_one_of_one_le₀ h1⟩
  -- This is the mean of the geometric law with parameter `p`.
  have hp : (1 - (p : ℝ)) / p = (jsPartition q).toReal - 1 := by
    simp only [p]
    field_simp
  rw [hq.whiteOffspringLaw_eq_geometricMeasure (p := p) rfl, offspringMean_def,
    lintegral_cast_geometricMeasure, hp, ENNReal.ofReal_sub _ zero_le_one,
    ENNReal.ofReal_toReal hZ, ENNReal.ofReal_one]

/-- The mean of the offspring law of the black vertices is `Z f'(Z) / f(Z)`, where
`f'(z) = ∑ (k + 1) C(2k + 3, k + 1) q_{k+2} z^k` is the formal derivative series of
`f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`, and both series are evaluated in `[0, ∞]`. -/
theorem offspringMean_blackOffspringLaw (q : ℕ → ℝ≥0∞) :
    (blackOffspringLaw q).offspringMean =
      (jsPartition q *
        ∑' k : ℕ, (k + 1) * ((2 * k + 3).choose (k + 1) * q (k + 2)) * jsPartition q ^ k) /
        ∑' k, (2 * k + 1).choose k * q (k + 1) * jsPartition q ^ k := by
  rw [blackOffspringLaw_def, offspringMean_tiltedLaw,
    ENNReal.tsum_natCast_mul_mul_pow fun k ↦ (2 * k + 1).choose k * q (k + 1)]
  simp only [mul_add, add_assoc, Nat.reduceMul, Nat.reduceAdd]

/-- For admissible face weights, the product of the means of the Boltzmann pair of offspring laws is
`Z² f'(Z)`, where `f'(z) = ∑ (k + 1) C(2k + 3, k + 1) q_{k+2} z^k` is the formal derivative series
of `f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`. When `Z` is the radius of convergence of `f`, the value
`f'(Z)` is the left derivative of `f` at `Z`. -/
theorem IsAdmissible.offspringMean_whiteOffspringLaw_mul_offspringMean_blackOffspringLaw
    (hq : IsAdmissible q) :
    (whiteOffspringLaw q).offspringMean * (blackOffspringLaw q).offspringMean =
      jsPartition q ^ 2 *
        ∑' k : ℕ, (k + 1) * ((2 * k + 3).choose (k + 1) * q (k + 2)) * jsPartition q ^ k := by
  have hZ := isAdmissible_iff.1 hq
  have hwhite : jsPartition q - 1 = jsPartition q * (1 - (jsPartition q)⁻¹) := by
    rw [ENNReal.mul_sub fun _ _ ↦ hZ, mul_one, ENNReal.mul_inv_cancel (jsPartition_ne_zero q) hZ]
  rw [hq.offspringMean_whiteOffspringLaw, offspringMean_blackOffspringLaw,
    hq.tsum_choose_mul_jsPartition_pow, hwhite, mul_assoc,
    ENNReal.mul_div_cancel' (fun h ↦ ?_) fun h ↦ absurd h (by finiteness), sq, mul_assoc]
  -- If `1 - Z⁻¹ = 0`, then `Z = 1` and all the face weights vanish.
  have hq0 : ∀ k ≠ 0, q k = 0 := by
    rw [tsub_eq_zero_iff_le, ← not_lt, ENNReal.inv_lt_one, one_lt_jsPartition_iff] at h
    push Not at h
    exact h
  simp [hq0]

/-- The product of the means of the Boltzmann pair of offspring laws is at most one. When `q` is not
admissible, this product is zero. -/
theorem offspringMean_whiteOffspringLaw_mul_offspringMean_blackOffspringLaw_le_one (q : ℕ → ℝ≥0∞) :
    (whiteOffspringLaw q).offspringMean * (blackOffspringLaw q).offspringMean ≤ 1 := by
  by_cases hq : IsAdmissible q
  · rw [hq.offspringMean_whiteOffspringLaw_mul_offspringMean_blackOffspringLaw]
    exact (eq_jsPartition_iff_sq_mul_le_one hq.isLeast_jsPartition.1).1 rfl
  · simp [whiteOffspringLaw_eq_zero_iff.2 hq]

/-- **Criticality of the two-type law.** The product of the means of the Boltzmann pair of offspring
laws is one exactly when the offspring law `jsOffspringLaw q` of the Janson–Stefánsson tree has mean
one. Both conditions fail when `q` is not admissible. -/
theorem offspringMean_whiteOffspringLaw_mul_offspringMean_blackOffspringLaw_eq_one_iff :
    (whiteOffspringLaw q).offspringMean * (blackOffspringLaw q).offspringMean = 1 ↔
      (jsOffspringLaw q).offspringMean = 1 := by
  by_cases hq : IsAdmissible q
  · rw [hq.offspringMean_whiteOffspringLaw_mul_offspringMean_blackOffspringLaw,
      offspringMean_jsOffspringLaw_eq_one_iff]
  · have hZ : jsPartition q = ∞ := not_not.1 (mt isAdmissible_iff.2 hq)
    simp [whiteOffspringLaw_eq_zero_iff.2 hq, jsOffspringLaw_def, hZ]

end TauCeti.CombinatorialMap
