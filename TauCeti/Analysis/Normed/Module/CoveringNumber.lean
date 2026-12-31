/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.Covering.PackingNumber

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
import TauCeti.Analysis.Normed.Group.Cover

/-!
# Volumetric bounds on covering and packing numbers

In a real seminormed space `E` of finite dimension `n`, a set of points of a closed ball of radius
`r` any two of which are more than `ε > 0` apart has at most `(1 + 2 r / ε) ^ n` elements. Indeed,
passing to the separation quotient of `E`, a normed space of dimension at most `n`, we may assume
that `E` is normed. The closed balls of radius `ε / 2` around these points are then pairwise
disjoint and lie in the closed ball of radius `r + ε / 2` around the centre
(`Metric.IsSeparated.card_mul_le_measure_cthickening`), and a Haar measure scales the volume of a
ball of radius `ρ` by `ρ ^ n`. Hence the packing number, and with it the covering number, of a
subset of a ball is at most `(1 + 2 r / ε) ^ n`. The volumetric lower bounds on covers of a closed
ball need a norm: for the zero seminorm every ball is covered by a single point.

In particular the unit sphere of `E` has an `η`-net of at most `(1 + 2 / η) ^ n` points, for every
`η > 0`. Adding the negatives of its points gives a net closed under negation. Nets of this size
on the Euclidean sphere `Sⁿ⁻¹` drive the passage from concentration of
measure at single points to uniform estimates on whole subspaces, as in the proof of Dvoretzky's
theorem on almost Euclidean sections of finite-dimensional normed spaces.

The same bound holds for the image of an abelian group of rank at most `r` under an additive map
`f` to a real vector space with a seminorm `p`, with `r` in place of the dimension: if
`p (f x) ≤ C` for `x ∈ s` and `p (f x - f y) ≥ δ > 0` for distinct `x, y ∈ s`, then `s` has at
most `(1 + 2 C / δ) ^ r` elements. Indeed the real span of the image of `f` has dimension at most
`r`, and `p` makes it a seminormed space. The group need not be finitely generated, `p` need not
be a norm, and the separation `δ` may be attained. A typical instance is a multiplicative group
of finite rank whose logarithmic height is a seminorm of its logarithms.

## Main results

* `TauCeti.card_le_of_isSeparated_of_subset_closedBall`: an `ε`-separated finite subset of a closed
  ball of radius `r` has at most `(1 + 2 r / ε) ^ n` elements.
* `TauCeti.card_le_of_le_dist_of_subset_closedBall`: the same bound when distinct points are at
  distance at least `ε`.
* `TauCeti.encard_le_of_le_dist_of_subset_closedBall`: extended-cardinality version for an arbitrary
  indexed family whose image lies in a closed ball of radius `R` and is pairwise at distance at
  least `m > 0`.
* `TauCeti.packingNumber_le_of_subset_closedBall`,
  `TauCeti.coveringNumber_le_of_subset_closedBall`: the corresponding bounds on the packing and
  covering numbers of a subset of a closed ball.
* `TauCeti.coveringNumber_le_mul_inv_rpow_of_subset_closedBall`: the covering bound in the form
  `(3 r) ^ n ε ^ (-n)` at scales `ε ≤ r`.
* `TauCeti.coveringNumber_le_of_subset_closedBall_mul_rpow`: at a scale `ε ≤ 1`, a subset of a
  closed ball of radius `C ε ^ γ` has covering number at most `(1 + 2 C) ^ n ε ^ (-n (1 - γ))`.
* `TauCeti.exists_finset_isCover_of_subset_closedBall`: a subset of a closed ball of radius `r`
  has an `ε`-net consisting of at most `(1 + 2 r / ε) ^ n` of its points.
* `TauCeti.exists_finset_subset_forall_dist_le_of_subset_closedBall`: the same with real radii,
  stated with distances; `TauCeti.exists_finset_subset_closedBall_forall_dist_le` and
  `TauCeti.exists_finset_subset_sphere_forall_dist_le` are its cases of a closed ball and of a
  sphere.
* `TauCeti.exists_finset_subset_sphere_natCast_mul_forall_dist_le`: for a natural number `c ≠ 0`,
  the sphere of radius `c δ` has a net at distance `δ` of at most `(1 + 2 c) ^ n` of its points.
* `TauCeti.exists_finset_isCover_of_forall_exists_sum`: a set of sums of vectors of norm at most
  `R i` from finite-dimensional subspaces `W i` has a cover of radius `∑ ε i` consisting of at most
  `∏ (1 + 2 R i / ε i) ^ dim (W i)` points.
* `TauCeti.card_le_of_isSeparated_of_subset_pi_closedBall`,
  `TauCeti.exists_finset_isCover_of_subset_pi_closedBall`: the packing bound and the nets for a
  subset of a finite product of closed balls of radii `r i` in spaces `E i`, with the supremum norm.
  The size is at most `∏ (1 + 2 r i / ε) ^ dim (E i)`.
* `TauCeti.exists_finset_subset_forall_dist_le_of_mem_closedBall`: the same for finitely many maps
  `f i : X → E i` at scales `ρ i` that depend on `i`, with bound
  `∏ (1 + 2 r i / ρ i) ^ dim (E i)`.
* `TauCeti.exists_finset_isCover_sphere`: the unit sphere has an `η`-net consisting of at most
  `(1 + 2 / η) ^ n` of its points.
* `Finset.card_le_mul_card_filter_norm_le_of_subset_closedBall`: the pigeonhole principle for
  differences in finite dimension. A finite set `A` in a closed ball of radius `R` has at most
  `(1 + 2 R / r) ^ n` times as many elements as `A - A` has elements of norm at most `2 r`. In the
  plane this bounds the points of a progression in a disc of radius `l R₀` by `O(l²)` times its
  short differences, the last step of Tao and Vu's bound on weak elements (Lemma 9.1).
* `Finset.card_le_mul_card_filter_norm_le_of_subset_closedBall_of_subset_submodule`: the same
  bound for a finite set in a finite-dimensional subspace `V` of a possibly infinite-dimensional
  space, with the dimension of `V` in the exponent.
* `TauCeti.pow_finrank_le_card_mul_pow_of_isCover_closedBall` and
  `TauCeti.div_pow_finrank_le_externalCoveringNumber_closedBall`: volumetric lower bounds
  `r ^ n ≤ N.card * ε ^ n` and `(r / ε) ^ n ≤ externalCoveringNumber ε (closedBall x r)` on covers
  of a closed ball.
* `Finset.exists_mem_ball_forall_lt_dist`: in a nontrivial real normed space, of any dimension,
  `m` closed balls of radius `ρ ≥ 0` do not cover any open ball of radius `r > m ρ`.
* `Seminorm.card_le_of_rank_le`: a finite subset of an abelian group of rank at most `r`, whose
  image under `f` lies in the `p`-ball of radius `C` and is `δ`-separated for `p`, has at most
  `(1 + 2 C / δ) ^ r` elements.
* `Seminorm.exists_finset_card_le_of_rank_le`: a subset of such a group whose image lies in the
  `p`-ball of radius `C` contains at most `(1 + 2 C / δ) ^ r` points such that every point of the
  subset lies at `p`-distance less than `δ` from one of them.

## References

* R. Vershynin, *High-Dimensional Probability*, §4.2, Proposition 4.2.12 and Corollary 4.2.13.
* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895, Lemma 9.1.
* The volume argument follows Mathlib's `Besicovitch.card_le_of_separated`, which treats
  `1`-separated subsets of the ball of radius `2`.
* `TauCeti.encard_le_of_le_dist_of_subset_closedBall` is adapted from `New.encard_le_of_separated`
  in `src/Lib/General/Analysis/PackingAndSobolev.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
  PBC).
-/

public section

open Filter Metric MeasureTheory Module Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- The volumetric packing bound `card_le_of_isSeparated_of_subset_closedBall` in a normed
space, where a Haar measure scales the volume of a ball of radius `ρ` by `ρ ^ dim E`. -/
private theorem card_le_of_isSeparated_of_subset_closedBall_of_normed {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : E} {r ε : ℝ≥0}
    {s : Finset E} (hε : ε ≠ 0) (hs : IsSeparated ε (s : Set E))
    (hsx : (s : Set E) ⊆ closedBall x r) :
    (s.card : ℝ) ≤ (1 + 2 * r / ε) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  set δ : ℝ := ε / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  have hρ : 0 < r + δ := by positivity
  -- The closed balls of radius `δ = ε / 2` around the points of `s` are disjoint and lie in the
  -- closed ball of radius `r + δ` around `x`.
  have hsub : cthickening δ (s : Set E) ⊆ closedBall x (r + δ) := by
    rw [add_comm]
    exact (cthickening_subset_of_subset δ hsx).trans
      (cthickening_closedBall hδ.le r.val_nonneg x).le
  have key : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal ((r + δ) ^ finrank ℝ E) * μ (ball 0 1) :=
    calc (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1)
        ≤ μ (cthickening δ (s : Set E)) := by
          rw [mul_assoc]
          exact hs.card_mul_le_measure_cthickening subset_rfl fun _ _ ↦
            (μ.addHaar_closedBall _ hδ.le).ge
      _ ≤ μ (closedBall x (r + δ)) := measure_mono hsub
      _ = ENNReal.ofReal ((r + δ) ^ finrank ℝ E) * μ (ball 0 1) :=
          μ.addHaar_closedBall _ hρ.le
  have hcard : (s.card : ℝ) * δ ^ finrank ℝ E ≤ (r + δ) ^ finrank ℝ E := by
    have h := ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : E) zero_lt_one).ne'
        measure_ball_lt_top.ne).1 key)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_natCast] at h
  have hratio : (1 + 2 * r / ε : ℝ) = (r + δ) / δ := by
    rw [hδ_def]
    field_simp
    ring
  rw [hratio, div_pow, le_div_iff₀ (by positivity)]
  exact hcard

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Set E} {x : E} {r ε : ℝ≥0}

/-- **Volumetric packing bound.** In a finite-dimensional real seminormed space, a finite subset
of a closed ball of radius `r` whose points are pairwise more than `ε > 0` apart has at most
`(1 + 2 r / ε) ^ dim E` elements. -/
theorem card_le_of_isSeparated_of_subset_closedBall {s : Finset E} (hε : ε ≠ 0)
    (hs : IsSeparated ε (s : Set E)) (hsx : (s : Set E) ⊆ closedBall x r) :
    (s.card : ℝ) ≤ (1 + 2 * r / ε) ^ finrank ℝ E := by
  -- Pass to the separation quotient `Q`, a normed space of dimension at most `dim E`. The image
  -- `t` of `s` in `Q` has as many points as `s`, is `ε`-separated and lies in the closed ball of
  -- radius `r` around the image `y` of `x`.
  classical
  let Q := SeparationQuotient E
  let t : Finset Q := s.image SeparationQuotient.mk
  let y : Q := SeparationQuotient.mk x
  have hts : t.card = s.card := Finset.card_image_of_injOn fun z hz w hw hzw ↦ by
    by_contra hne
    have h : (ε : ℝ≥0∞) < edist z w := hs hz hw hne
    rw [← SeparationQuotient.edist_mk, hzw, edist_self] at h
    exact ENNReal.not_lt_zero h
  have ht : IsSeparated ε (t : Set Q) := by
    rw [Finset.coe_image]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
    rw [SeparationQuotient.edist_mk]
    exact hs hz hw fun h ↦ hzw (h ▸ rfl)
  have hty : (t : Set Q) ⊆ closedBall y r := by
    rw [Finset.coe_image]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall, SeparationQuotient.dist_mk]
    exact hsx hz
  have hQ : finrank ℝ Q ≤ finrank ℝ E :=
    LinearMap.finrank_le_finrank_of_surjective (f := (SeparationQuotient.mkCLM ℝ E).toLinearMap)
      SeparationQuotient.surjective_mk
  rw [← hts]
  exact (card_le_of_isSeparated_of_subset_closedBall_of_normed hε ht hty).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hQ)

/-- **Volumetric packing bound, attained separation.** In a finite-dimensional real seminormed
space, a finite subset of a closed ball of radius `C ≥ 0` whose distinct points are at distance at
least `δ > 0` has at most `(1 + 2 C / δ) ^ dim E` elements. -/
theorem card_le_of_le_dist_of_subset_closedBall {s : Finset E} {C δ : ℝ} (hC : 0 ≤ C)
    (hδ : 0 < δ) (hs : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → δ ≤ dist y z)
    (hsx : (s : Set E) ⊆ closedBall x C) :
    (s.card : ℝ) ≤ (1 + 2 * C / δ) ^ finrank ℝ E := by
  -- The strict bound at every separation scale `ε < δ`.
  have hcard (ε : ℝ≥0) (hε0 : ε ≠ 0) (hε : (ε : ℝ) < δ) :
      (s.card : ℝ) ≤ (1 + 2 * C / ε) ^ finrank ℝ E := by
    refine card_le_of_isSeparated_of_subset_closedBall (r := ⟨C, hC⟩) hε0
      (fun y hy z hz hyz ↦ ?_) hsx
    beta_reduce
    rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist]
    exact hε.trans_le (hs y hy z hz hyz)
  -- Let `ε` tend to `δ` from below.
  refine ge_of_tendsto (x := 𝓝[<] δ) (f := fun ε ↦ (1 + 2 * C / ε) ^ finrank ℝ E) ?_ ?_
  · exact ((continuousAt_const.add (continuousAt_const.div continuousAt_id hδ.ne')).pow
      _).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT hδ] with ε hε using
      hcard ⟨ε, hε.1.le⟩ (fun h ↦ hε.1.ne' (congrArg NNReal.toReal h)) hε.2

/-- **Volumetric packing bound for indexed families.** In a finite-dimensional real seminormed
space `E`, any subset `S : Set I` whose image under `f : I → E` lies in `Metric.closedBall x R`
and is pairwise at distance at least `m > 0` has extended cardinality at most
`ENNReal.ofReal ((1 + 2 * R / m) ^ Module.finrank ℝ E)`. -/
theorem encard_le_of_le_dist_of_subset_closedBall {I : Type*} {f : I → E} {m R : ℝ} (hm : 0 < m)
    {S : Set I} (hf : S.Pairwise fun i j ↦ m ≤ dist (f i) (f j))
    (hball : ∀ i ∈ S, f i ∈ closedBall x R) :
    S.encard ≤ ENNReal.ofReal ((1 + 2 * R / m) ^ finrank ℝ E) := by
  classical
  by_cases hR : R < 0
  · have hS : S = ∅ := eq_empty_of_forall_notMem fun i hi ↦
      hR.not_ge (dist_nonneg.trans (mem_closedBall.1 (hball i hi)))
    simp [hS]
  push Not at hR
  have hfinset (t : Finset I) (ht : (t : Set I) ⊆ S) :
      (t.card : ℝ) ≤ (1 + 2 * R / m) ^ finrank ℝ E := by
    have hinj : Set.InjOn f t := fun i hi j hj hij ↦ by
      by_contra hne
      have hdist : m ≤ dist (f i) (f j) := hf (ht hi) (ht hj) hne
      rw [hij, dist_self] at hdist
      linarith
    rw [← Finset.card_image_of_injOn hinj]
    refine card_le_of_le_dist_of_subset_closedBall (x := x) hR hm ?_ ?_
    · rintro _ hy _ hz hyz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      exact hf (ht hi) (ht hj) fun h ↦ hyz (congrArg f h)
    · rintro _ hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact hball i (ht hi)
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌊(1 + 2 * R / m) ^ finrank ℝ E⌋₊ + 1)
    have h1 := hfinset t ht
    rw [hcard, Nat.cast_add, Nat.cast_one] at h1
    exact (Nat.lt_floor_add_one _).not_ge h1
  rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hfinset hfin.toFinset (by simp))

/-- The packing number at scale `ε` of a subset of a closed ball of radius `r` in a
finite-dimensional real seminormed space is at most `(1 + 2 r / ε) ^ dim E`. At scale `ε = 0`
the bound is `∞` unless `r = 0` or `dim E = 0`. -/
theorem packingNumber_le_of_subset_closedBall (hA : A ⊆ closedBall x r) :
    (packingNumber ε A : ℝ≥0∞) ≤ (1 + 2 * r / ε) ^ finrank ℝ E := by
  rcases eq_or_ne ε 0 with rfl | hε
  · by_cases h : r ≠ 0 ∧ finrank ℝ E ≠ 0
    · rw [ENNReal.coe_zero, ENNReal.div_zero (by simpa using h.1), add_top,
        ENNReal.top_pow h.2]
      exact le_top
    -- If `r = 0` or `dim E = 0`, any two points of `A` are at distance `0`, so a `0`-separated
    -- subset of `A` has at most one point.
    have hA0 (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ A) : dist a b ≤ 0 := by
      rcases not_and_or.1 h with hr | hd
      · have ha' := mem_closedBall.1 (hA ha)
        have hb' := mem_closedBall'.1 (hA hb)
        rw [not_not.1 hr, NNReal.coe_zero] at ha' hb'
        linarith [dist_triangle a x b]
      · have : Subsingleton E := Module.finrank_zero_iff.1 (not_not.1 hd)
        rw [Subsingleton.elim a b, dist_self]
    refine (packingNumber_le_of_forall_finset_card_le fun s hsA hs ↦ ?_).trans
      (one_le_pow₀ le_self_add)
    refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha b hb ↦ ?_)
    by_contra hab
    have h0 : (0 : ℝ≥0∞) < edist a b := by simpa using hs ha hb hab
    rw [edist_dist, ENNReal.ofReal_pos] at h0
    exact (hA0 a (hsA ha) b (hsA hb)).not_gt h0
  -- The bound, as an extended real number, on the size of a finite separated subset of `A`.
  have hB : ENNReal.ofReal ((1 + 2 * r / ε) ^ finrank ℝ E) =
      (1 + 2 * (r : ℝ≥0∞) / ε) ^ finrank ℝ E := by
    have h : (1 + 2 * r / ε : ℝ) = ((1 + 2 * r / ε : ℝ≥0) : ℝ) := by simp
    rw [ENNReal.ofReal_pow (by positivity), h, ENNReal.ofReal_coe_nnreal]
    simp [ENNReal.coe_div hε]
  refine packingNumber_le_of_forall_finset_card_le fun s hsA hs ↦ ?_
  rw [← hB, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal
    (card_le_of_isSeparated_of_subset_closedBall hε hs (hsA.trans hA))

/-- The covering number at scale `ε` of a subset of a closed ball of radius `r` in a
finite-dimensional real seminormed space is at most `(1 + 2 r / ε) ^ dim E`. At scale `ε = 0`
the bound is `∞` unless `r = 0` or `dim E = 0`. -/
theorem coveringNumber_le_of_subset_closedBall (hA : A ⊆ closedBall x r) :
    (coveringNumber ε A : ℝ≥0∞) ≤ (1 + 2 * r / ε) ^ finrank ℝ E :=
  (ENat.toENNReal_le.2 (coveringNumber_le_packingNumber ε A)).trans
    (packingNumber_le_of_subset_closedBall hA)

/-- At scales `0 < ε ≤ r`, the covering number at scale `ε` of a subset of a closed ball of radius
`r` in a finite-dimensional real seminormed space of dimension `n` is at most `(3 r) ^ n ε ^ (-n)`.
-/
theorem coveringNumber_le_mul_inv_rpow_of_subset_closedBall (hA : A ⊆ closedBall x r) (hε : ε ≠ 0)
    (hεr : ε ≤ r) :
    (coveringNumber ε A : ℝ≥0∞) ≤
      ((3 * r) ^ finrank ℝ E : ℝ≥0) * (ε : ℝ≥0∞)⁻¹ ^ ((finrank ℝ E : ℝ≥0) : ℝ) := by
  have h1 : (1 : ℝ≥0∞) ≤ r / ε := by
    rw [← ENNReal.div_self (ENNReal.coe_ne_zero.2 hε) ENNReal.coe_ne_top]
    gcongr
  calc (coveringNumber ε A : ℝ≥0∞)
      ≤ (1 + 2 * r / ε) ^ finrank ℝ E := coveringNumber_le_of_subset_closedBall hA
    _ ≤ (r / ε + 2 * r / ε) ^ finrank ℝ E := by gcongr
    _ = _ := by
        rw [ENNReal.div_add_div_same, ← one_add_mul, div_eq_mul_inv]
        norm_num [mul_pow]

/-- At a scale `ε ≤ 1`, the covering number of a subset of a closed ball of radius `C ε ^ γ` in a
real seminormed space of finite dimension `n` is at most `(1 + 2 C) ^ n ε ^ (-n (1 - γ))`. The
subtraction is truncated at `0`. For `γ = 0` this bounds the covering numbers of a fixed bounded
set. -/
theorem coveringNumber_le_of_subset_closedBall_mul_rpow {C γ : ℝ≥0} (hε : ε ≤ 1)
    (hA : A ⊆ closedBall x (C * ε ^ (γ : ℝ) : ℝ≥0)) :
    (coveringNumber ε A : ℝ≥0∞) ≤
      (1 + 2 * C) ^ finrank ℝ E * (ε : ℝ≥0∞)⁻¹ ^ ((finrank ℝ E * (1 - γ) : ℝ≥0) : ℝ) := by
  have h1 : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ := ENNReal.one_le_inv.2 (by exact_mod_cast hε)
  have hγ : 1 - (γ : ℝ) ≤ ((1 - γ : ℝ≥0) : ℝ) := by
    rw [sub_le_iff_le_add]; exact_mod_cast le_tsub_add
  have hpow : (ε : ℝ≥0∞) ^ (γ : ℝ) / ε ≤ (ε : ℝ≥0∞)⁻¹ ^ ((1 - γ : ℝ≥0) : ℝ) := by
    rcases eq_or_ne ε 0 with rfl | h0
    · rcases eq_or_ne γ 0 with rfl | hγ0
      · simp
      · simp [ENNReal.zero_rpow_of_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ0))]
    calc (ε : ℝ≥0∞) ^ (γ : ℝ) / ε = (ε : ℝ≥0∞)⁻¹ ^ (1 - (γ : ℝ)) := by
          rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub,
            ENNReal.rpow_sub _ _ (ENNReal.coe_ne_zero.2 h0) ENNReal.coe_ne_top, ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le h1 hγ
  have h2 : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ ((1 - γ : ℝ≥0) : ℝ) := by
    simpa using ENNReal.rpow_le_rpow h1 (1 - γ : ℝ≥0).coe_nonneg
  calc (coveringNumber ε A : ℝ≥0∞)
      ≤ (1 + 2 * ((C * ε ^ (γ : ℝ) : ℝ≥0) : ℝ≥0∞) / ε) ^ finrank ℝ E :=
        coveringNumber_le_of_subset_closedBall hA
    _ ≤ ((1 + 2 * C) * (ε : ℝ≥0∞)⁻¹ ^ ((1 - γ : ℝ≥0) : ℝ)) ^ finrank ℝ E := by
        gcongr
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ γ.coe_nonneg, add_mul, one_mul,
          ← mul_assoc, mul_div_assoc]
        gcongr
    _ = _ := by
        rw [mul_pow, NNReal.coe_mul, mul_comm (_ : ℝ), NNReal.coe_natCast, ENNReal.rpow_mul,
          ENNReal.rpow_natCast]

/-- A subset `A` of a closed ball of radius `r` in a finite-dimensional real seminormed space has
an `ε`-net, for `ε > 0`, consisting of at most `(1 + 2 r / ε) ^ dim E` points of `A`. -/
theorem exists_finset_isCover_of_subset_closedBall (hε : ε ≠ 0) (hA : A ⊆ closedBall x r) :
    ∃ N : Finset E, (N : Set E) ⊆ A ∧ IsCover ε A N ∧
      (N.card : ℝ) ≤ (1 + 2 * r / ε) ^ finrank ℝ E := by
  have hA_top : packingNumber ε A ≠ ⊤ :=
    ENat.toENNReal_ne_top.1 <| ne_top_of_le_ne_top
      (ENNReal.pow_ne_top (by simp [ENNReal.div_eq_top_iff, ENNReal.mul_eq_top, hε]))
      (packingNumber_le_of_subset_closedBall hA)
  obtain ⟨N, hNA, hN, hsep, -⟩ := exists_finset_isCover_isSeparated_card_eq_packingNumber hA_top
  exact ⟨N, hNA, hN, card_le_of_isSeparated_of_subset_closedBall hε hsep (hNA.trans hA)⟩

/-- For real radii `R ≥ 0` and `δ > 0`, a subset `A` of the closed ball of radius `R` about `y` in
a finite-dimensional real seminormed space contains at most `(1 + 2 R / δ) ^ dim E` points such that
every point of `A` lies within distance `δ` of one of them. This is
`TauCeti.exists_finset_isCover_of_subset_closedBall` with real radii and distances. -/
theorem exists_finset_subset_forall_dist_le_of_subset_closedBall {y : E} {R δ : ℝ}
    (hA : A ⊆ closedBall y R) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ N : Finset E, (N : Set E) ⊆ A ∧
      (N.card : ℝ) ≤ (1 + 2 * R / δ) ^ finrank ℝ E ∧
      ∀ z ∈ A, ∃ w ∈ N, dist z w ≤ δ := by
  obtain ⟨N, hNsub, hNcov, hNcard⟩ := exists_finset_isCover_of_subset_closedBall
    (A := A) (x := y) (r := R.toNNReal) (ε := δ.toNNReal) (Real.toNNReal_pos.2 hδ).ne'
    (hA.trans (closedBall_subset_closedBall (Real.le_coe_toNNReal R)))
  rw [Real.coe_toNNReal _ hR, Real.coe_toNNReal _ hδ.le] at hNcard
  refine ⟨N, hNsub, hNcard, fun z hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := hNcov hz
  refine ⟨w, hw, (ENNReal.ofReal_le_ofReal_iff hδ.le).1 ?_⟩
  rw [← edist_dist]
  exact hzw

/-- For real radii `R ≥ 0` and `δ > 0`, the closed ball of radius `R` about `y` in a
finite-dimensional real seminormed space contains at most `(1 + 2 R / δ) ^ dim E` points such that
every point of the ball lies within distance `δ` of one of them. -/
theorem exists_finset_subset_closedBall_forall_dist_le {y : E} {R δ : ℝ} (hR : 0 ≤ R)
    (hδ : 0 < δ) :
    ∃ N : Finset E, (N : Set E) ⊆ closedBall y R ∧
      (N.card : ℝ) ≤ (1 + 2 * R / δ) ^ finrank ℝ E ∧
      ∀ z ∈ closedBall y R, ∃ w ∈ N, dist z w ≤ δ :=
  exists_finset_subset_forall_dist_le_of_subset_closedBall subset_rfl hR hδ

/-- For real radii `R ≥ 0` and `δ > 0`, the sphere of radius `R` about `y` in a finite-dimensional
real seminormed space contains at most `(1 + 2 R / δ) ^ dim E` points such that every point of the
sphere lies within distance `δ` of one of them. -/
theorem exists_finset_subset_sphere_forall_dist_le {y : E} {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ N : Finset E, (N : Set E) ⊆ sphere y R ∧
      (N.card : ℝ) ≤ (1 + 2 * R / δ) ^ finrank ℝ E ∧
      ∀ z ∈ sphere y R, ∃ w ∈ N, dist z w ≤ δ :=
  exists_finset_subset_forall_dist_le_of_subset_closedBall sphere_subset_closedBall hR hδ

/-- For a natural number `c ≠ 0` and a real number `δ`, the sphere of radius `c * δ` about `y` in a
finite-dimensional real seminormed space contains at most `(1 + 2 * c) ^ dim E` points such that
every point of the sphere lies within distance `δ` of one of them. The bound does not depend on
`δ`. For `δ < 0` the sphere is empty. -/
theorem exists_finset_subset_sphere_natCast_mul_forall_dist_le {c : ℕ} (hc : c ≠ 0) (y : E)
    (δ : ℝ) :
    ∃ N : Finset E, (N : Set E) ⊆ sphere y (c * δ) ∧ N.card ≤ (1 + 2 * c) ^ finrank ℝ E ∧
      ∀ z ∈ sphere y (c * δ), ∃ w ∈ N, dist z w ≤ δ := by
  have hc' : (0 : ℝ) < c := by positivity
  rcases lt_trichotomy δ 0 with hδ | rfl | hδ
  · exact ⟨∅, by simp [sphere_eq_empty_of_neg (mul_neg_of_pos_of_neg hc' hδ)]⟩
  · exact ⟨{y}, by simp, by simpa using Nat.one_le_pow _ _ (by lia),
      fun z hz ↦ ⟨y, by simp, by simpa using (mem_sphere.1 hz).le⟩⟩
  · obtain ⟨N, hN, hcard, hdist⟩ := exists_finset_subset_sphere_forall_dist_le (y := y)
      (mul_pos hc' hδ).le hδ
    rw [← mul_assoc, mul_div_cancel_right₀ _ hδ.ne'] at hcard
    exact ⟨N, hN, mod_cast hcard, hdist⟩

/-- **Covering sums of vectors from finite-dimensional subspaces.** Suppose every point of `A` is
a sum `∑ i ∈ s, v i` of vectors `v i` of norm at most `R i` in finite-dimensional subspaces `W i`.
Then `A` has a cover of radius `∑ i ∈ s, ε i` with at most `∏ i ∈ s, (1 + 2 R i / ε i) ^ dim (W i)`
points. The ambient space may be infinite dimensional and the sum of the `W i` need not be
direct. -/
theorem exists_finset_isCover_of_forall_exists_sum {ι E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Finset ι} {W : ι → Submodule ℝ E} {R ε : ι → ℝ≥0} {A : Set E}
    (hW : ∀ i ∈ s, FiniteDimensional ℝ (W i)) (hε : ∀ i ∈ s, ε i ≠ 0)
    (hA : ∀ x ∈ A, ∃ v : ι → E, (∀ i ∈ s, v i ∈ W i ∧ ‖v i‖ ≤ R i) ∧ ∑ i ∈ s, v i = x) :
    ∃ N : Finset E, IsCover (∑ i ∈ s, ε i) A N ∧
      (N.card : ℝ) ≤ ∏ i ∈ s, (1 + 2 * R i / ε i : ℝ) ^ finrank ℝ (W i) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨{0}, fun x hx ↦ ?_, by simp⟩
    obtain ⟨v, -, rfl⟩ := hA x hx
    exact ⟨0, by simp⟩
  | insert j s hj ih =>
    -- Cover the partial sums over `s`, and the ball of radius `R j` in `W j`.
    obtain ⟨N, hN, hNcard⟩ := ih
      (A := {x | ∃ v : ι → E, (∀ i ∈ s, v i ∈ W i ∧ ‖v i‖ ≤ R i) ∧ ∑ i ∈ s, v i = x})
      (fun i hi ↦ hW i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hε i (Finset.mem_insert_of_mem hi)) fun x hx ↦ hx
    have := hW j (Finset.mem_insert_self j s)
    obtain ⟨M, -, hM, hMcard⟩ := exists_finset_isCover_of_subset_closedBall
      (hε j (Finset.mem_insert_self j s)) (subset_refl (closedBall (0 : W j) (R j)))
    refine ⟨Finset.image₂ (fun (w : W j) y ↦ (w : E) + y) M N, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := hA x hx
      obtain ⟨hvj, hvR⟩ := hv j (Finset.mem_insert_self j s)
      obtain ⟨w, hw, hvw⟩ := hM (x := ⟨v j, hvj⟩) (by simpa using hvR)
      obtain ⟨y, hy, hvy⟩ := hN (x := ∑ i ∈ s, v i)
        ⟨v, fun i hi ↦ hv i (Finset.mem_insert_of_mem hi), rfl⟩
      have hvw' : edist (v j) (w : E) ≤ ε j := by simpa [Subtype.edist_eq] using hvw
      have hvy' : edist (∑ i ∈ s, v i) y ≤ (∑ i ∈ s, ε i : ℝ≥0) := by simpa using hvy
      refine ⟨w + y, Finset.mem_coe.2 (Finset.mem_image₂_of_mem hw hy), ?_⟩
      simpa only [Finset.sum_insert hj, ENNReal.coe_add, mem_ofPred_eq] using
        (edist_add_add_le (v j) (∑ i ∈ s, v i) w y).trans (add_le_add hvw' hvy')
    · rw [Finset.prod_insert hj]
      calc ((Finset.image₂ (fun (w : W j) y ↦ (w : E) + y) M N).card : ℝ)
          ≤ M.card * N.card := by exact_mod_cast Finset.card_image₂_le _ M N
        _ ≤ _ := by gcongr

/-- The unit sphere of a finite-dimensional real seminormed space `E` has an `η`-net, for `η > 0`,
consisting of at most `(1 + 2 / η) ^ dim E` points of the sphere. -/
theorem exists_finset_isCover_sphere {η : ℝ≥0} (hη : η ≠ 0) :
    ∃ N : Finset E, (N : Set E) ⊆ sphere 0 1 ∧ IsCover η (sphere (0 : E) 1) N ∧
      (N.card : ℝ) ≤ (1 + 2 / η) ^ finrank ℝ E := by
  simpa using exists_finset_isCover_of_subset_closedBall (r := 1) hη
    (sphere_subset_closedBall (x := (0 : E)))

/-- The unit sphere of a finite-dimensional real seminormed space `E` has a finite `η`-net, for
`η > 0`, consisting of points of the sphere and closed under negation. Over a symmetric net,
the maximum of a linear functional is the maximum of its absolute value. -/
theorem exists_finset_isCover_sphere_neg_mem {η : ℝ≥0} (hη : η ≠ 0) :
    ∃ N : Finset E, (N : Set E) ⊆ sphere 0 1 ∧ IsCover η (sphere (0 : E) 1) N ∧
      ∀ w ∈ N, -w ∈ N := by
  classical
  obtain ⟨M, hMs, hM, -⟩ := exists_finset_isCover_sphere (E := E) hη
  refine ⟨M ∪ M.image Neg.neg, fun w hw ↦ ?_, hM.mono (by simp), fun w hw ↦ ?_⟩ <;>
    rcases Finset.mem_union.1 hw with hw | hw
  · exact hMs hw
  · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hw
    simpa using hMs hw'
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hw
    rw [neg_neg]
    exact Finset.mem_union_left _ hw'

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {x : E} {r ε : ℝ≥0}

/-- **Volumetric covering lower bound.** If a closed ball of radius `r` in a finite-dimensional
real normed space is covered by a finite `ε`-net `N`, then `r ^ dim E ≤ N.card * ε ^ dim E`. -/
theorem pow_finrank_le_card_mul_pow_of_isCover_closedBall {N : Finset E}
    (hcov : IsCover ε (closedBall x r) N) :
    (r : ℝ) ^ finrank ℝ E ≤ N.card * (ε : ℝ) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have key : ENNReal.ofReal ((r : ℝ) ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal ((N.card : ℝ) * (ε : ℝ) ^ finrank ℝ E) * μ (ball 0 1) :=
    calc ENNReal.ofReal ((r : ℝ) ^ finrank ℝ E) * μ (ball 0 1)
        = μ (closedBall x r) := (μ.addHaar_closedBall x r.val_nonneg).symm
      _ ≤ μ (⋃ y ∈ (N : Set E), closedBall y ε) := measure_mono hcov.subset_iUnion_closedBall
      _ ≤ ∑ y ∈ N, μ (closedBall y ε) := measure_biUnion_finset_le N fun y ↦ closedBall y ε
      _ = ∑ _y ∈ N, ENNReal.ofReal ((ε : ℝ) ^ finrank ℝ E) * μ (ball 0 1) :=
          Finset.sum_congr rfl fun y _ ↦ μ.addHaar_closedBall y ε.val_nonneg
      _ = ENNReal.ofReal ((N.card : ℝ) * (ε : ℝ) ^ finrank ℝ E) * μ (ball 0 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  have h := ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne).1 key)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- **Volumetric external covering lower bound.** At scale `ε`, the external covering number of a
closed ball of radius `r` in a finite-dimensional real normed space is at least
`(r / ε) ^ dim E`. -/
theorem div_pow_finrank_le_externalCoveringNumber_closedBall (x : E) (r ε : ℝ≥0) :
    ((r : ℝ≥0∞) / ε) ^ finrank ℝ E ≤ externalCoveringNumber ε (closedBall x r) := by
  rcases eq_top_or_lt_top (externalCoveringNumber ε (closedBall x r)) with htop | hlt
  · simp [htop]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  rw [← hk]
  obtain ⟨N, hNk, hcov⟩ := externalCoveringNumber_le_natCast_iff.mp hk.ge
  have hcard := pow_finrank_le_card_mul_pow_of_isCover_closedBall hcov
  rcases eq_or_ne ε 0 with rfl | hε
  · rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
    · obtain ⟨y, hy, -⟩ := mem_iUnion₂.mp
        (hcov.subset_iUnion_closedBall (mem_closedBall_self r.val_nonneg))
      have hk1 : 1 ≤ k := (Finset.card_pos.mpr ⟨y, hy⟩).trans_le hNk
      simpa [hd] using hk1
    · have hr0 : (r : ℝ) = 0 :=
        eq_zero_of_pow_eq_zero (le_antisymm (by simpa [zero_pow hd] using hcard) (by positivity))
      simp [NNReal.coe_eq_zero.mp hr0, hd]
  · have hdiv : ((r / ε : ℝ) ^ finrank ℝ E) ≤ k := by
      refine ((div_pow (r : ℝ) (ε : ℝ) (finrank ℝ E)).trans_le ?_).trans (Nat.cast_le.mpr hNk)
      rwa [div_le_iff₀ (by positivity)]
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    refine (le_of_eq ?_).trans (ENNReal.ofReal_le_ofReal hdiv)
    rw [ENNReal.ofReal_pow (by positivity), ← NNReal.coe_div, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_div hε]

end Normed

section Pi

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] {x : ∀ i, E i} {ε : ℝ≥0}

/-- **Volumetric packing bound in a product of balls.** In a finite product of finite-dimensional
real normed spaces with the supremum norm, a finite subset of a product of closed balls of radii
`r i` whose points are pairwise more than `ε > 0` apart has at most
`∏ i, (1 + 2 r i / ε) ^ dim (E i)` elements. -/
theorem card_le_of_isSeparated_of_subset_pi_closedBall {r : ι → ℝ≥0} {s : Finset (∀ i, E i)}
    (hε : ε ≠ 0) (hs : IsSeparated ε (s : Set (∀ i, E i)))
    (hsx : (s : Set (∀ i, E i)) ⊆ univ.pi fun i ↦ closedBall (x i) (r i)) :
    (s.card : ℝ) ≤ ∏ i, (1 + 2 * r i / ε : ℝ) ^ finrank ℝ (E i) := by
  let (i : ι) : MeasurableSpace (E i) := borel (E i)
  have (i : ι) : BorelSpace (E i) := ⟨rfl⟩
  have (i : ι) : ProperSpace (E i) := FiniteDimensional.proper_real (E i)
  let μ (i : ι) : Measure (E i) := Measure.addHaar
  set δ : ℝ := ε / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  -- The product measure of a product of closed balls.
  have hvol (y : ∀ i, E i) {R : ι → ℝ} (hR : ∀ i, 0 ≤ R i) :
      Measure.pi μ (univ.pi fun i ↦ closedBall (y i) (R i)) =
        ENNReal.ofReal (∏ i, R i ^ finrank ℝ (E i)) * ∏ i, μ i (ball 0 1) := by
    rw [Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ pow_nonneg (hR i) _,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (μ i).addHaar_closedBall _ (hR i)
  -- The balls of radius `δ = ε / 2` around the points of `s` are disjoint and lie in the product
  -- of the balls of radii `r i + δ`.
  have hsub : cthickening δ (s : Set (∀ i, E i)) ⊆
      univ.pi fun i ↦ closedBall (x i) (r i + δ) := by
    rw [s.finite_toSet.isCompact.cthickening_eq_biUnion_closedBall hδ.le]
    refine iUnion₂_subset fun y hy z hz i _ ↦ mem_closedBall.2 ?_
    calc dist (z i) (x i) ≤ dist (z i) (y i) + dist (y i) (x i) := dist_triangle ..
      _ ≤ δ + r i := add_le_add ((dist_le_pi_dist z y i).trans hz) (hsx hy i (mem_univ i))
      _ = r i + δ := add_comm ..
  have key : ENNReal.ofReal (s.card * ∏ i, δ ^ finrank ℝ (E i)) * ∏ i, μ i (ball 0 1) ≤
      ENNReal.ofReal (∏ i, (r i + δ) ^ finrank ℝ (E i)) * ∏ i, μ i (ball 0 1) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc,
      ← hvol x fun i ↦ add_nonneg (r i).coe_nonneg hδ.le]
    refine (hs.card_mul_le_measure_cthickening subset_rfl fun y _ ↦ ?_).trans (measure_mono hsub)
    rw [closedBall_pi y hδ.le, hvol y fun _ ↦ hδ.le]
  have hcard : s.card * ∏ i, δ ^ finrank ℝ (E i) ≤ ∏ i, (r i + δ) ^ finrank ℝ (E i) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 <|
      (ENNReal.mul_le_mul_iff_left
        (Finset.prod_ne_zero_iff.2 fun i _ ↦ (measure_ball_pos (μ i) 0 zero_lt_one).ne')
        (ENNReal.prod_ne_top fun i _ ↦ measure_ball_lt_top.ne)).1 key
  have hratio (i : ι) : (1 + 2 * r i / ε : ℝ) = (r i + δ) / δ := by
    rw [hδ_def]
    field_simp
    ring
  simp_rw [hratio, div_pow, Finset.prod_div_distrib]
  rwa [le_div_iff₀ (by positivity)]

/-- A subset `A` of a product of closed balls of radii `r i` in finite-dimensional real normed
spaces `E i` has an `ε`-net for the supremum norm, for `ε > 0`, consisting of at most
`∏ i, (1 + 2 r i / ε) ^ dim (E i)` points of `A`. -/
theorem exists_finset_isCover_of_subset_pi_closedBall {r : ι → ℝ≥0} {A : Set (∀ i, E i)}
    (hε : ε ≠ 0) (hA : A ⊆ univ.pi fun i ↦ closedBall (x i) (r i)) :
    ∃ N : Finset (∀ i, E i), (N : Set (∀ i, E i)) ⊆ A ∧ IsCover ε A N ∧
      (N.card : ℝ) ≤ ∏ i, (1 + 2 * r i / ε : ℝ) ^ finrank ℝ (E i) := by
  have hA_top : packingNumber ε A ≠ ⊤ := by
    refine ENat.toENNReal_ne_top.1 <| ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
      packingNumber_le_of_forall_finset_card_le
        (B := ENNReal.ofReal (∏ i, (1 + 2 * r i / ε : ℝ) ^ finrank ℝ (E i))) fun s hsA hs ↦ ?_
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal
      (card_le_of_isSeparated_of_subset_pi_closedBall hε hs (hsA.trans hA))
  obtain ⟨N, hNA, hN, hsep, -⟩ := exists_finset_isCover_isSeparated_card_eq_packingNumber hA_top
  exact ⟨N, hNA, hN, card_le_of_isSeparated_of_subset_pi_closedBall hε hsep (hNA.trans hA)⟩

/-- **Nets for finitely many maps at different scales.** Let `f i : X → E i` be finitely many maps
to finite-dimensional real normed spaces, each sending `A` into a closed ball of radius `r i`. For
scales `ρ i > 0`, some `F ⊆ A` with at most `∏ i, (1 + 2 r i / ρ i) ^ dim (E i)` elements has the
property that every point of `A` has a point of `F` whose images under all the `f i` are within
`ρ i` of its own. -/
theorem exists_finset_subset_forall_dist_le_of_mem_closedBall {X : Type*} {f : ∀ i, X → E i}
    {A : Set X} {r ρ : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hρ : ∀ i, 0 < ρ i)
    (hA : ∀ a ∈ A, ∀ i, f i a ∈ closedBall (x i) (r i)) :
    ∃ F : Finset X, (F : Set X) ⊆ A ∧
      (F.card : ℝ) ≤ ∏ i, (1 + 2 * r i / ρ i) ^ finrank ℝ (E i) ∧
      ∀ a ∈ A, ∃ b ∈ F, ∀ i, dist (f i a) (f i b) ≤ ρ i := by
  classical
  -- Rescale the `i`-th coordinate by `(ρ i)⁻¹` and take a net at scale `1`.
  let φ (a : X) (i : ι) : E i := (ρ i)⁻¹ • f i a
  have hφ (a b : X) (i : ι) : dist (φ a i) (φ b i) = dist (f i a) (f i b) / ρ i := by
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 (hρ i).le), inv_mul_eq_div]
  obtain ⟨N, hNA, hN, hcard⟩ := exists_finset_isCover_of_subset_pi_closedBall (ε := 1)
    (A := φ '' A) (x := fun i ↦ (ρ i)⁻¹ • x i) (r := fun i ↦ (r i / ρ i).toNNReal) one_ne_zero <| by
      rintro _ ⟨a, ha, rfl⟩ i -
      rw [mem_closedBall, dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 (hρ i).le),
        inv_mul_eq_div, Real.coe_toNNReal _ (div_nonneg (hr i) (hρ i).le)]
      exact div_le_div_of_nonneg_right (hA a ha i) (hρ i).le
  obtain ⟨F, hFA, hF, rfl⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn A N hNA
  refine ⟨F, hFA, ?_, fun a ha ↦ ?_⟩
  · rw [Finset.card_image_of_injOn hF] at hcard
    refine hcard.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [Real.coe_toNNReal _ (div_nonneg (hr i) (hρ i).le), NNReal.coe_one, div_one, mul_div_assoc]
  · obtain ⟨_, hy, hab⟩ := hN (mem_image_of_mem φ ha)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    refine ⟨b, hb, fun i ↦ ?_⟩
    have h : dist (φ a) (φ b) ≤ 1 := by
      have h' : edist (φ a) (φ b) ≤ 1 := hab
      rwa [edist_dist, ENNReal.ofReal_le_one] at h'
    exact (div_le_one₀ (hρ i)).1 ((hφ a b i).symm.trans_le ((dist_le_pi_dist _ _ i).trans h))

end Pi

end TauCeti

/-- In a nontrivial real normed space, `m` closed balls of radius `ρ ≥ 0` do not cover an open ball
of radius `r > m ρ`: the open ball contains a point at distance more than `ρ` from each of the `m`
centres. The space may have infinite dimension. -/
theorem Finset.exists_mem_ball_forall_lt_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (N : Finset E) (x : E) {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : N.card * ρ < r) :
    ∃ y ∈ ball x r, ∀ z ∈ N, ρ < dist y z := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  by_contra! h
  -- On the line `t ↦ x + t v`, each closed ball cuts out a set of length at most `2 ρ`.
  have hdist (s t : ℝ) : dist (x + s • v) (x + t • v) = dist s t := by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, dist_eq_norm]
  have hvol (z : E) : volume {t : ℝ | dist (x + t • v) z ≤ ρ} ≤ ENNReal.ofReal (2 * ρ) := by
    refine (Real.volume_le_diam _).trans (ediam_le fun s hs t ht ↦ ?_)
    rw [edist_dist, ← hdist]
    exact ENNReal.ofReal_le_ofReal ((dist_triangle_right _ _ z).trans
      ((add_le_add hs ht).trans_eq (two_mul ρ).symm))
  have hsub : ball (0 : ℝ) r ⊆ ⋃ z ∈ N, {t : ℝ | dist (x + t • v) z ≤ ρ} := by
    intro t ht
    obtain ⟨z, hz, hzt⟩ := h (x + t • v) (by simpa [norm_smul, hv] using ht)
    exact mem_iUnion₂.2 ⟨z, hz, hzt⟩
  have hle := (measure_mono hsub).trans ((measure_biUnion_finset_le N _).trans
    (Finset.sum_le_card_nsmul N _ _ fun z _ ↦ hvol z))
  rw [Real.volume_ball, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  linarith

open scoped Finset Pointwise in
/-- **Pigeonhole principle for differences in a finite-dimensional subspace.** A finite set `A` in
a finite-dimensional subspace `V` of a real seminormed space, lying in a closed ball of radius `R`
whose centre is in `V`, has at most `(1 + 2 R / r) ^ dim V` times as many elements as there are
elements of `A - A` of norm at most `2 r`, for `r > 0`. The ambient space may have infinite
dimension. -/
theorem Finset.card_le_mul_card_filter_norm_le_of_subset_closedBall_of_subset_submodule
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {V : Submodule ℝ E} [FiniteDimensional ℝ V] {A : Finset E} {x : E} {R r : ℝ≥0} (hr : r ≠ 0)
    (hA : (A : Set E) ⊆ closedBall x R) (hAV : (A : Set E) ⊆ V) (hx : x ∈ V) :
    (#A : ℝ) ≤ (1 + 2 * R / r) ^ finrank ℝ V * #{z ∈ A - A | ‖z‖ ≤ 2 * r} := by
  -- An `r`-net in `V` of the points of `A` maps to an `r`-net of `A` in `E`.
  obtain ⟨N, -, hN, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (A := ((↑) : V → E) ⁻¹' A) (x := ⟨x, hx⟩) hr fun a ha ↦ by
      simpa only [mem_closedBall, Subtype.dist_eq] using hA ha
  have hN' : IsCover r (A : Set E) (N.map (Function.Embedding.subtype _) : Set E) := by
    rw [Finset.coe_map, Function.Embedding.coe_subtype, ← image_preimage_eq_of_subset
      (f := ((↑) : V → E)) (s := (A : Set E)) (by rw [Subtype.range_coe_subtype]; exact hAV)]
    exact (isometry_subtypeVal.isCover_image_iff _).2 hN
  calc (#A : ℝ) ≤ #{z ∈ A - A | ‖z‖ ≤ 2 * r} * #(N.map (Function.Embedding.subtype _)) :=
        mod_cast hN'.card_le_card_filter_norm_le_mul_card
    _ ≤ #{z ∈ A - A | ‖z‖ ≤ 2 * r} * (1 + 2 * R / r) ^ finrank ℝ V := by
        rw [Finset.card_map]
        gcongr
    _ = _ := mul_comm _ _

open scoped Finset Pointwise in
/-- **Pigeonhole principle for differences in finite dimension.** A finite set `A` in a closed ball
of radius `R` of a finite-dimensional real seminormed space has at most `(1 + 2 R / r) ^ dim E`
times as many elements as there are elements of `A - A` of norm at most `2 r`, for `r > 0`. -/
theorem Finset.card_le_mul_card_filter_norm_le_of_subset_closedBall {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    {A : Finset E} {x : E} {R r : ℝ≥0} (hr : r ≠ 0) (hA : (A : Set E) ⊆ closedBall x R) :
    (#A : ℝ) ≤ (1 + 2 * R / r) ^ finrank ℝ E * #{z ∈ A - A | ‖z‖ ≤ 2 * r} := by
  simpa only [finrank_top] using
    card_le_mul_card_filter_norm_le_of_subset_closedBall_of_subset_submodule (V := ⊤) hr hA
      (fun _ _ ↦ Submodule.mem_top) Submodule.mem_top

namespace Seminorm

variable {M E : Type*} [AddCommGroup M] [AddCommGroup E] [Module ℝ E]

/-- **Packing in an abelian group of finite rank.** Let `f` be an additive map from an abelian
group `M` of rank at most `r` to a real vector space with a seminorm `p`. A finite subset of `M`
whose image lies in the `p`-ball of radius `C ≥ 0` and whose distinct points have images at
`p`-distance at least `δ > 0` has at most `(1 + 2 C / δ) ^ r` elements. -/
theorem card_le_of_rank_le (p : Seminorm ℝ E) (f : M →+ E) {r : ℕ} (hr : Module.rank ℤ M ≤ r)
    {s : Finset M} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hsC : ∀ x ∈ s, p (f x) ≤ C)
    (hsδ : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ p (f x - f y)) :
    (s.card : ℝ) ≤ (1 + 2 * C / δ) ^ r := by
  classical
  -- The real span `V` of the image of `f` has dimension at most `r`.
  let N := LinearMap.range f.toIntLinearMap
  let V := Submodule.span ℝ (N : Set E)
  have hVr : Module.rank ℝ V ≤ r := by
    simpa using (Cardinal.lift_le.2 (Submodule.rank_span_le_rank (K := ℝ) N)).trans
      ((lift_rank_range_le f.toIntLinearMap).trans (Cardinal.lift_le.2 hr))
  have : FiniteDimensional ℝ V :=
    Module.rank_lt_aleph0_iff.1 (hVr.trans_lt (Cardinal.natCast_lt_aleph0))
  -- Restrict `p` to `V`, making `V` a seminormed space.
  let q : Seminorm ℝ V := p.comp V.subtype
  let _ : SeminormedAddCommGroup V := q.toAddGroupSeminorm.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ V := ⟨fun c v ↦ (map_smul_eq_mul q c v).le⟩
  let g : M → V := fun x ↦ ⟨f x, Submodule.subset_span ⟨x, rfl⟩⟩
  -- The seminorm on `V` is `p` by construction.
  have hg (x : M) : ‖g x‖ = p (f x) := rfl
  have hgsub (x y : M) : ‖g x - g y‖ = p (f x - f y) := rfl
  have hinj : Set.InjOn g s := by
    intro x hx y hy hxy
    by_contra hne
    have h := hsδ x hx y hy hne
    rw [← hgsub, hxy, sub_self, norm_zero] at h
    linarith
  have hlim : (s.card : ℝ) ≤ (1 + 2 * C / δ) ^ finrank ℝ V := by
    rw [← Finset.card_image_of_injOn hinj]
    refine TauCeti.card_le_of_le_dist_of_subset_closedBall (x := 0) hC hδ ?_ ?_
    · simp only [Finset.mem_image]
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hyz
      rw [dist_eq_norm, hgsub]
      exact hsδ y hy z hz fun h ↦ hyz (h ▸ rfl)
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      simpa [hg] using hsC y hy
  refine hlim.trans (pow_le_pow_right₀ ?_ (Module.finrank_le_of_rank_le hVr))
  have := div_nonneg (mul_nonneg zero_le_two hC) hδ.le
  linarith

/-- **Centres in an abelian group of finite rank.** Let `f` be an additive map from an abelian
group `M` of rank at most `r` to a real vector space with a seminorm `p`. If the image of
`A ⊆ M` lies in the `p`-ball of radius `C ≥ 0`, then for every `δ > 0` there are at most
`(1 + 2 C / δ) ^ r` points of `A` such that every point of `A` has image at `p`-distance less
than `δ` from the image of one of them. -/
theorem exists_finset_card_le_of_rank_le (p : Seminorm ℝ E) (f : M →+ E) {r : ℕ}
    (hr : Module.rank ℤ M ≤ r) {A : Set M} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hAC : ∀ x ∈ A, p (f x) ≤ C) :
    ∃ B : Finset M, (B : Set M) ⊆ A ∧ (B.card : ℝ) ≤ (1 + 2 * C / δ) ^ r ∧
      ∀ x ∈ A, ∃ b ∈ B, p (f x - f b) < δ := by
  classical
  -- A `δ`-separated finite subset of `A` of maximal cardinality is the required set.
  let P : Finset M → Prop := fun B ↦
    (B : Set M) ⊆ A ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ p (f x - f y)
  have hcard (B : Finset M) (hB : P B) : (B.card : ℝ) ≤ (1 + 2 * C / δ) ^ r :=
    card_le_of_rank_le p f hr hC hδ (fun x hx ↦ hAC x (hB.1 hx)) hB.2
  let n := Nat.findGreatest (fun n ↦ ∃ B, P B ∧ B.card = n) ⌊(1 + 2 * C / δ) ^ r⌋₊
  obtain ⟨B, hB, hBn⟩ : ∃ B, P B ∧ B.card = n :=
    Nat.findGreatest_spec (P := fun n ↦ ∃ B, P B ∧ B.card = n) (m := 0) (Nat.zero_le _)
      ⟨∅, by simp [P], rfl⟩
  refine ⟨B, hB.1, hcard B hB, fun x hx ↦ ?_⟩
  by_contra! hfar
  have hxB : x ∉ B := fun h ↦ hδ.not_ge (by simpa using hfar x h)
  have hP : P (insert x B) := by
    refine ⟨by simpa [Set.insert_subset_iff] using ⟨hx, hB.1⟩, ?_⟩
    simp only [Finset.mem_insert]
    rintro y (rfl | hy) z (rfl | hz) hyz
    · exact absurd rfl hyz
    · exact hfar z hz
    · rw [← map_neg_eq_map, neg_sub]
      exact hfar y hy
    · exact hB.2 y hy z hz hyz
  have hle : (insert x B).card ≤ n :=
    Nat.le_findGreatest (Nat.le_floor (hcard _ hP)) ⟨_, hP, rfl⟩
  rw [Finset.card_insert_of_notMem hxB, hBn] at hle
  omega

end Seminorm
