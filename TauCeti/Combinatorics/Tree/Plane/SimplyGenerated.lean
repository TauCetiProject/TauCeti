/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Fringe
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Combinatorics.Tree.Plane.Enumeration

/-!
# Simply generated plane trees

The simply generated law of a weight sequence on unlabelled plane trees of a fixed size assigns
to each tree mass proportional to its product weight. It is normalized by the partition function,
and is the zero measure when that normalizer is zero or infinite. Every set of unlabelled plane
trees is measurable for the discrete measurable-space structure used here.

The tilt `w k ↦ a * b ^ k * w k` multiplies the weight of every tree of size `n` by
`a ^ n * b ^ (n - 1)` (`TauCeti.PlaneTree.weight_tilt`) and the partition function by the same
factor (`TauCeti.PlaneTree.partitionFunction_tilt`), hence leaves the normalized law unchanged
when `a` and `b` are finite and nonzero. The constant weight sequence one gives the uniform law on
trees of each positive size. Every simply generated law is invariant under the mirror image.

## Main definitions

* `TauCeti.PlaneTree.simplyGeneratedLaw w n`: the normalized sum of weighted Dirac masses at the
  unlabelled plane trees with `n` vertices.
* `TauCeti.PlaneTree.simplyGeneratedLaw_def`: its defining formula.

## Main results

* `TauCeti.PlaneTree.simplyGeneratedLaw_apply` and
  `TauCeti.PlaneTree.simplyGeneratedLaw_singleton`: evaluation on sets and at a tree.
* `TauCeti.PlaneTree.ae_size_eq_simplyGeneratedLaw`: almost every tree has the prescribed size.
* `TauCeti.PlaneTree.lintegral_simplyGeneratedLaw`: integrals as normalized weighted sums.
* `TauCeti.PlaneTree.isProbabilityMeasure_simplyGeneratedLaw`: the law is a probability measure
  when its normalizer is nonzero and finite.
* `TauCeti.PlaneTree.simplyGeneratedLaw_eq_zero_iff`: the law is the zero measure exactly when
  its normalizer is zero or infinite.
* `TauCeti.PlaneTree.isZeroOrProbabilityMeasure_simplyGeneratedLaw`: every simply generated law
  is zero or a probability measure.
* `TauCeti.PlaneTree.map_mirror_simplyGeneratedLaw`: invariance of the law under mirroring.
* `TauCeti.PlaneTree.simplyGeneratedLaw_tilt`: invariance of the law under a tilt.
* `TauCeti.PlaneTree.simplyGeneratedLaw_one_singleton`: uniform point masses for the constant
  weight one, using the Catalan normalizer from `Weight.lean`.
* `TauCeti.PlaneTree.lintegral_fringeCount_simplyGeneratedLaw`: the expected number of fringe
  subtrees equal to a given tree.
* `TauCeti.PlaneTree.lintegral_fringeSum_simplyGeneratedLaw` and
  `TauCeti.PlaneTree.integral_fringeSum_simplyGeneratedLaw`: the expectation of an additive
  functional, for toll functions with values in `[0, ∞]` and in a Banach space.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), equations (2.3)–(2.5), p. 6, (4.1)–(4.3), p. 9,
  and Example 9.1, p. 26.
* S. Janson, *Asymptotic normality of fringe subtrees and additive functionals in conditioned
  Galton–Watson trees*, arXiv:1312.1211v1 (2013), (4.4)–(4.7), p. 14, and Lemma 5.1, p. 16, for the
  expected number of fringe subtrees, and (1.5), p. 2, for additive functionals.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Tree.SimplyGenerated`, definition
  `BGW.PlaneTree.simplyGeneratedPMF`: an earlier Lean formalization of simply generated laws, as
  a `PMF` on the trees of a fixed size in a W-type encoding of plane trees.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.PlaneTree

/-- The discrete measurable-space structure on unlabelled plane trees. -/
instance instMeasurableSpace : MeasurableSpace (PlaneTree Unit) := ⊤

/-- The simply generated law on unlabelled plane trees with `n` vertices, with mass
`t.weight w / partitionFunction w n` at each such tree `t`. It is the zero measure when
`partitionFunction w n` is zero or infinite. -/
def simplyGeneratedLaw (w : ℕ → ℝ≥0∞) (n : ℕ) : Measure (PlaneTree Unit) :=
  (partitionFunction w n)⁻¹ •
    Measure.sum fun t : {t : PlaneTree Unit // t.size = n} ↦
      t.val.weight w • Measure.dirac t.val

/-- The defining formula of `simplyGeneratedLaw`. -/
theorem simplyGeneratedLaw_def (w : ℕ → ℝ≥0∞) (n : ℕ) :
    simplyGeneratedLaw w n =
      (partitionFunction w n)⁻¹ •
        Measure.sum fun t : {t : PlaneTree Unit // t.size = n} ↦
          t.val.weight w • Measure.dirac t.val := (rfl)

/-- The mass of a set under a simply generated law is the normalized sum of the weights of its
size-`n` trees. Every set is measurable for the discrete measurable-space structure. -/
theorem simplyGeneratedLaw_apply (w : ℕ → ℝ≥0∞) (n : ℕ) (s : Set (PlaneTree Unit)) :
    simplyGeneratedLaw w n s =
      (∑' t : {t : PlaneTree Unit // t.size = n}, s.indicator (weight w) t.val) /
        partitionFunction w n := by
  rw [simplyGeneratedLaw_def, _root_.smul_apply,
    Measure.sum_apply_of_countable]
  simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [ENNReal.div_eq_inv_mul]
  congr 1
  refine tsum_congr fun t ↦ ?_
  simp only [← Set.indicator_mul_right s (weight w) 1, Pi.one_apply, mul_one]

/-- The integral against a simply generated law is the normalized weighted sum over the trees with
`n` vertices. -/
theorem lintegral_simplyGeneratedLaw (w : ℕ → ℝ≥0∞) (n : ℕ) (f : PlaneTree Unit → ℝ≥0∞) :
    ∫⁻ t, f t ∂(simplyGeneratedLaw w n) =
      (∑' t : {t : PlaneTree Unit // t.size = n}, f t.val * t.val.weight w) /
        partitionFunction w n := by
  rw [simplyGeneratedLaw_def, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul,
    ENNReal.div_eq_inv_mul]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

/-- The mass of a simply generated law at a tree is its normalized weight when the tree has the
conditioned size, and is zero otherwise. -/
@[simp] theorem simplyGeneratedLaw_singleton (w : ℕ → ℝ≥0∞) (n : ℕ) (t : PlaneTree Unit) :
    simplyGeneratedLaw w n {t} =
      if t.size = n then t.weight w / partitionFunction w n else 0 := by
  rw [simplyGeneratedLaw_apply]
  split_ifs with ht
  · rw [tsum_eq_single ⟨t, ht⟩ fun u hu ↦ Set.indicator_of_notMem
        (fun h ↦ hu (Subtype.ext (Set.eq_of_mem_singleton h))) _,
      Set.indicator_of_mem (Set.mem_singleton t)]
  · have hzero (u : {u : PlaneTree Unit // u.size = n}) :
        ({t} : Set (PlaneTree Unit)).indicator (weight w) u.val = 0 :=
      Set.indicator_of_notMem (fun h ↦ by
        rw [Set.mem_singleton_iff] at h
        exact ht (h ▸ u.property)) _
    rw [tsum_congr hzero, tsum_zero, ENNReal.zero_div]

/-- Under the simply generated law of size `n`, almost every tree has `n` vertices. -/
theorem ae_size_eq_simplyGeneratedLaw (w : ℕ → ℝ≥0∞) (n : ℕ) :
    ∀ᵐ t ∂simplyGeneratedLaw w n, t.size = n := by
  rw [ae_iff, simplyGeneratedLaw_apply, tsum_eq_zero_iff.2, ENNReal.zero_div]
  exact fun t ↦ Set.indicator_of_notMem (by simp [t.property]) _

/-- A simply generated law is a probability measure when its normalizer is nonzero and finite. -/
theorem isProbabilityMeasure_simplyGeneratedLaw (w : ℕ → ℝ≥0∞) (n : ℕ)
    (hZ : partitionFunction w n ≠ 0) (hZ' : partitionFunction w n ≠ ⊤) :
    IsProbabilityMeasure (simplyGeneratedLaw w n) := by
  constructor
  rw [simplyGeneratedLaw_apply]
  simp only [Set.indicator_univ]
  rw [← partitionFunction_def, ENNReal.div_self hZ hZ']

/-- A simply generated law is the zero measure exactly when its normalizer is zero or
infinite. -/
theorem simplyGeneratedLaw_eq_zero_iff (w : ℕ → ℝ≥0∞) (n : ℕ) :
    simplyGeneratedLaw w n = 0 ↔ partitionFunction w n = 0 ∨ partitionFunction w n = ⊤ := by
  rw [← Measure.measure_univ_eq_zero, simplyGeneratedLaw_apply]
  simp only [Set.indicator_univ]
  rw [← partitionFunction_def, ENNReal.div_eq_zero_iff]

/-- Every simply generated law is either the zero measure or a probability measure. -/
instance isZeroOrProbabilityMeasure_simplyGeneratedLaw (w : ℕ → ℝ≥0∞) (n : ℕ) :
    IsZeroOrProbabilityMeasure (simplyGeneratedLaw w n) := by
  have hZ : partitionFunction w n = (Measure.sum fun t : {t : PlaneTree Unit // t.size = n} ↦
      t.val.weight w • Measure.dirac t.val) Set.univ := by
    rw [partitionFunction_def, Measure.sum_apply_of_countable]
    simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_univ,
      Pi.one_apply, mul_one]
  rw [simplyGeneratedLaw_def, hZ]
  infer_instance

/-- There are no trees with zero vertices, so every simply generated law at size zero is zero. -/
@[simp] theorem simplyGeneratedLaw_zero (w : ℕ → ℝ≥0∞) : simplyGeneratedLaw w 0 = 0 := by
  exact (simplyGeneratedLaw_eq_zero_iff w 0).2 (Or.inl (partitionFunction_zero w))

/-- Every simply generated law is invariant under mirroring. -/
@[simp] theorem map_mirror_simplyGeneratedLaw (w : ℕ → ℝ≥0∞) (n : ℕ) :
    (simplyGeneratedLaw w n).map PlaneTree.mirror = simplyGeneratedLaw w n := by
  apply Measure.ext_of_singleton
  intro t
  rw [Measure.map_apply measurable_from_top (MeasurableSet.singleton t),
    ← PlaneTree.mirror_involutive.image_eq_preimage_symm, Set.image_singleton]
  simp

/-- Finite nonzero tilt parameters do not change a simply generated law (Janson, (4.1)–(4.3)):
the weights `a * b ^ k * w k` and `w k` give the same law at every size. -/
theorem simplyGeneratedLaw_tilt (w : ℕ → ℝ≥0∞) {a b : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ⊤)
    (hb : b ≠ 0) (hb' : b ≠ ⊤) (n : ℕ) :
    simplyGeneratedLaw (fun k ↦ a * b ^ k * w k) n = simplyGeneratedLaw w n := by
  have hc : a ^ n * b ^ (n - 1) ≠ 0 :=
    mul_ne_zero (ENNReal.pow_ne_zero ha _) (ENNReal.pow_ne_zero hb _)
  have hc' : a ^ n * b ^ (n - 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ha') (ENNReal.pow_ne_top hb')
  apply Measure.ext_of_singleton
  intro t
  rw [simplyGeneratedLaw_singleton, simplyGeneratedLaw_singleton]
  split_ifs with ht
  · rw [weight_tilt, partitionFunction_tilt, ht]
    exact ENNReal.mul_div_mul_left _ _ hc hc'
  · rfl

/-- The constant weight one gives the same mass `(catalan (n - 1))⁻¹` to every tree with `n`
vertices: the law is uniform. -/
theorem simplyGeneratedLaw_one_singleton {n : ℕ} (t : PlaneTree Unit)
    (ht : t.size = n) :
    simplyGeneratedLaw (fun _ ↦ 1) n {t} = (catalan (n - 1) : ℝ≥0∞)⁻¹ := by
  have hn : 1 ≤ n := by rw [← ht]; exact t.size_pos
  rw [simplyGeneratedLaw_singleton, ite_eq_left ht, partitionFunction_one hn]
  rw [weight_one, one_div]

/-- The expected number of fringe subtrees equal to `s` in the simply generated tree with `n`
vertices, for a tree `s` with at most `n` vertices. Both sides are `0` when the normalizer
`partitionFunction w n` is infinite; when it is `0`, so is the numerator. -/
theorem lintegral_fringeCount_simplyGeneratedLaw (w : ℕ → ℝ≥0∞) {n : ℕ} {s : PlaneTree Unit}
    (hs : s.size ≤ n) :
    ∫⁻ t, s.fringeCount t ∂simplyGeneratedLaw w n =
      s.weight w * (∑' x : {x : Fin (n - s.size) → ℕ // ∑ i, x i = n - s.size},
        ∏ i, w (x.val i)) / partitionFunction w n := by
  rw [← tsum_weight_mul_fringeCount w hs, lintegral_simplyGeneratedLaw]
  simp only [mul_comm]

/-- Under the simply generated law of size `n`, an additive functional is almost surely a finite
sum over the trees with at most `n` vertices. -/
private theorem ae_fringeSum_eq_sum {M : Type*} [AddCommMonoid M] (w : ℕ → ℝ≥0∞) (n : ℕ)
    (f : PlaneTree Unit → M) [Fintype {s : PlaneTree Unit // s.size ≤ n}] :
    ∀ᵐ t ∂simplyGeneratedLaw w n, fringeSum f t =
      ∑ s : {s : PlaneTree Unit // s.size ≤ n}, s.val.fringeCount t • f s.val := by
  filter_upwards [ae_size_eq_simplyGeneratedLaw w n] with t ht
  rw [fringeSum_eq_finsum, ← finsum_eq_sum_of_fintype,
    finsum_subtype_eq_finsum_cond (f := fun s ↦ s.fringeCount t • f s) (fun s ↦ s.size ≤ n)]
  refine finsum_congr fun s ↦ ?_
  by_cases hs : s.size ≤ n
  · simp [hs]
  · simp [hs, fringeCount_eq_zero_of_size_lt (ht.trans_lt (not_le.1 hs))]

/-- The expectation of an additive functional with a nonnegative toll function in the simply
generated tree with `n` vertices. -/
theorem lintegral_fringeSum_simplyGeneratedLaw (w : ℕ → ℝ≥0∞) (n : ℕ)
    (f : PlaneTree Unit → ℝ≥0∞) :
    ∫⁻ t, fringeSum f t ∂simplyGeneratedLaw w n =
      ∑' s : {s : PlaneTree Unit // s.size ≤ n},
        s.val.weight w * (∑' x : {x : Fin (n - s.val.size) → ℕ // ∑ i, x i = n - s.val.size},
          ∏ i, w (x.val i)) / partitionFunction w n * f s.val := by
  have := Fintype.ofFinite {s : PlaneTree Unit // s.size ≤ n}
  rw [lintegral_congr_ae (ae_fringeSum_eq_sum w n f), tsum_fintype,
    lintegral_finsetSum _ fun s _ ↦ measurable_from_top]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [nsmul_eq_mul]
  rw [lintegral_mul_const _ measurable_from_top,
    lintegral_fringeCount_simplyGeneratedLaw w s.property]

/-- The expectation of an additive functional in the simply generated tree with `n` vertices. The
sum has finitely many terms, so the toll function need not be bounded. -/
theorem integral_fringeSum_simplyGeneratedLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (w : ℕ → ℝ≥0∞) (n : ℕ) (f : PlaneTree Unit → E) :
    ∫ t, fringeSum f t ∂simplyGeneratedLaw w n =
      ∑' s : {s : PlaneTree Unit // s.size ≤ n},
        (s.val.weight w * (∑' x : {x : Fin (n - s.val.size) → ℕ // ∑ i, x i = n - s.val.size},
          ∏ i, w (x.val i)) / partitionFunction w n).toReal • f s.val := by
  have := Fintype.ofFinite {s : PlaneTree Unit // s.size ≤ n}
  have hint (s : PlaneTree Unit) :
      Integrable (fun t ↦ (s.fringeCount t : ℝ)) (simplyGeneratedLaw w n) := by
    refine Integrable.of_bound measurable_from_top.aestronglyMeasurable (n : ℝ) ?_
    filter_upwards [ae_size_eq_simplyGeneratedLaw w n] with t ht
    simpa [ht] using s.fringeCount_le_size t
  have hae : ∀ᵐ t ∂simplyGeneratedLaw w n, fringeSum f t =
      ∑ s : {s : PlaneTree Unit // s.size ≤ n}, (s.val.fringeCount t : ℝ) • f s.val := by
    filter_upwards [ae_fringeSum_eq_sum w n f] with t ht
    simpa only [Nat.cast_smul_eq_nsmul] using ht
  rw [integral_congr_ae hae, tsum_fintype,
    integral_finsetSum _ fun s _ ↦ (hint s.val).smul_const _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_smul_const, ← lintegral_fringeCount_simplyGeneratedLaw w s.property,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      measurable_from_top.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]

end TauCeti.PlaneTree
