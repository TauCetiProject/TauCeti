/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.FirstPassage
public import TauCeti.Probability.GaltonWatson.TiltedLaw.Basic
public import TauCeti.Probability.GaltonWatson.VertexCount
public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic
public import TauCeti.Combinatorics.Tree.Plane.Vervaat
public import TauCeti.MeasureTheory.MeasurableSpace.List
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.GaltonWatson.Forest

/-!
# Size-conditioned Bienaymé–Galton–Watson trees

For an offspring law `ν` on `ℕ`, the Bienaymé–Galton–Watson (BGW) tree conditioned to have `n`
vertices gives each plane tree `t` with `n` vertices the mass `∏_v ν{k_v(t)} / Z_n`, where `k_v(t)`
is the number of children of the vertex `v` and `Z_n` is the sum of these products over the trees
with `n` vertices (Janson, (2.3)–(2.6)). This is the simply generated law of the weights
`k ↦ ν {k}`. It is the zero measure when `Z_n` is `0` or `∞`. When `ν` is a probability measure,
`Z_n` is the probability that the BGW tree with offspring law `ν` has `n` vertices (Janson, (2.6));
when it is positive, this law is the law of that tree conditioned on having `n` vertices
(`MeasureTheory.Measure.map_toLocallyFinite_sizeConditionedLaw`).

The depth-first word of the conditioned tree is the discrete Vervaat transform of `n` independent
offspring numbers conditioned on adding up to `n - 1`. Conversely, a uniform rotation of that word
has the law of the conditioned offspring numbers. This turns statements about the conditioned tree
that do not see rotations into statements about independent numbers.

## Main definitions

* `MeasureTheory.Measure.sizeConditionedLaw ν n`: the size-conditioned law on plane trees.

## Main results

* `MeasureTheory.Measure.sizeConditionedLaw_singleton`: its mass at a tree.
* `MeasureTheory.Measure.ae_size_eq_sizeConditionedLaw`: almost every tree has `n` vertices.
* `MeasureTheory.Measure.sizeConditionedLaw_eq_zero_of_not_modEq`: it is zero unless `n ≡ 1` modulo
  the span of the offspring law.
* `MeasureTheory.Measure.map_mirror_sizeConditionedLaw`: invariance under mirroring.
* `MeasureTheory.Measure.map_toLocallyFinite_sizeConditionedLaw`: it is the law of the BGW tree
  conditioned to have `n` vertices (Janson, (2.6)).
* `MeasureTheory.Measure.isProbabilityMeasure_sizeConditionedLaw_iff`: it is a probability measure
  exactly when the BGW tree has `n` vertices with positive probability.
* `MeasureTheory.Measure.sizeConditionedLaw_degrees_mem`: its depth-first word is a prefix of a
  sequence of independent offspring numbers, conditioned on the walk of this sequence first
  equalling `-1` at time `n`.
* `MeasureTheory.Measure.map_degrees_sizeConditionedLaw`: the Vervaat representation of its
  depth-first word.
* `MeasureTheory.Measure.map_degrees_rotate_sizeConditionedLaw_prod`: the converse, by an
  independent uniform rotation.
* `TauCeti.Probability.sizeConditionedLaw_tiltedLaw`: for `t ≠ 0` and `0 < Φ(t) < ∞`, the tilted
  law of a weight sequence `w` is a probability measure whose size-conditioned laws are the simply
  generated laws of `w`, and whose mean is `∑ k w_k t^k / Φ(t)` (Janson, Lemmas 4.1 and 4.2).
* `TauCeti.Probability.sizeConditionedLaw_tiltedLaw_of_offspringMean_ne_zero`: the same
  identification for every tilted law of nonzero mean, in particular for a critical one (Janson,
  Remark 4.3).
* `TauCeti.Probability.sizeConditionedLaw_geometricMeasure`: with geometric offspring of parameter
  `0 < p < 1`, the size-conditioned laws are the simply generated laws of the constant weights `1`.
* `TauCeti.Probability.sizeConditionedLaw_geometricMeasure_singleton`: with geometric offspring of
  parameter `0 < p < 1`, every plane tree with `n` vertices has mass `1 / catalan (n - 1)`; for
  `n ≥ 1` these are the `catalan (n - 1)` plane trees with `n` vertices, and the law is uniform on
  them (Janson, Example 9.1).
* `TauCeti.Probability.sizeConditionedLaw_geometric_eq_uniformOn`: the same statement as an equality
  with the uniform law, including `n = 0`.
* `TauCeti.Probability.sizeConditionedLaw_poissonMeasure`: with Poisson offspring of positive mean,
  the size-conditioned laws are the simply generated laws of the weights `1 / k!`, whatever the mean
  (Janson, Example 9.2).

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), (2.3)–(2.6), p. 6, Lemmas 4.1 and 4.2, p. 10, (4.9),
  p. 11, Remark 4.3, p. 12, Examples 9.1 and 9.2, pp. 26–27, and Corollary 14.4 and Theorem 14.5,
  p. 63.
* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  Exercise 6.1.1, p. 125.
* I. Kortchemski, *random-trees-lean* v1.0.1: an earlier Lean formalization of these results for
  the BGW law on locally finite trees, in the modules `BGW.LocallyFinite.SizeConditioning`,
  `BGW.LocallyFinite.SimplyGenerated`, `BGW.LocallyFinite.Tilting` and
  `BGW.LocallyFinite.Geometric` (theorems `map_simplyGeneratedPMF_toMeasure_eq_cond_sizeEvent`,
  `cond_sizeEvent_eq_of_tilt` and `cond_sizeEvent_geometric_eq_uniform`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace MeasureTheory.Measure

/-- The simply generated law of the weights `k ↦ ν {k}` on the plane trees with `n` vertices. For
an offspring law `ν` under which the BGW tree has `n` vertices with positive probability, it is
the law of that tree conditioned to have `n` vertices (Janson, (2.6)). It is the zero measure when
the normalizer `TauCeti.PlaneTree.partitionFunction (fun k ↦ ν {k}) n` is `0` or `∞`. -/
def sizeConditionedLaw (ν : Measure ℕ) (n : ℕ) : Measure (TauCeti.PlaneTree Unit) :=
  TauCeti.PlaneTree.simplyGeneratedLaw (fun k ↦ ν {k}) n

/-- The defining formula of `sizeConditionedLaw`. -/
theorem sizeConditionedLaw_def (ν : Measure ℕ) (n : ℕ) :
    ν.sizeConditionedLaw n = TauCeti.PlaneTree.simplyGeneratedLaw (fun k ↦ ν {k}) n := (rfl)

/-- The mass of a size-conditioned law at a tree is the normalized product weight when the tree
has the conditioned size, and is zero otherwise. -/
@[simp] theorem sizeConditionedLaw_singleton (ν : Measure ℕ) (n : ℕ)
    (t : TauCeti.PlaneTree Unit) :
    ν.sizeConditionedLaw n {t} = if t.size = n then
      t.weight (fun k ↦ ν {k}) / TauCeti.PlaneTree.partitionFunction (fun k ↦ ν {k}) n else 0 := by
  rw [sizeConditionedLaw_def, TauCeti.PlaneTree.simplyGeneratedLaw_singleton]

/-- Under the size-conditioned law of size `n`, almost every tree has `n` vertices. -/
theorem ae_size_eq_sizeConditionedLaw (ν : Measure ℕ) (n : ℕ) :
    ∀ᵐ t ∂ν.sizeConditionedLaw n, t.size = n := by
  rw [sizeConditionedLaw_def]
  exact TauCeti.PlaneTree.ae_size_eq_simplyGeneratedLaw _ n

/-- Every size-conditioned law is either the zero measure or a probability measure. -/
instance isZeroOrProbabilityMeasure_sizeConditionedLaw (ν : Measure ℕ) (n : ℕ) :
    IsZeroOrProbabilityMeasure (ν.sizeConditionedLaw n) := by
  rw [sizeConditionedLaw_def]
  infer_instance

/-- There are no plane trees with zero vertices, so the size-conditioned law at size zero is
zero. -/
@[simp] theorem sizeConditionedLaw_zero (ν : Measure ℕ) : ν.sizeConditionedLaw 0 = 0 := by
  rw [sizeConditionedLaw_def, TauCeti.PlaneTree.simplyGeneratedLaw_zero]

/-- If `ν {0} = 0`, then every individual has a child, there is no finite tree, and the
size-conditioned laws are zero. -/
theorem sizeConditionedLaw_eq_zero_of_apply_singleton_zero_eq_zero {ν : Measure ℕ}
    (h0 : ν {0} = 0) (n : ℕ) : ν.sizeConditionedLaw n = 0 := by
  rw [sizeConditionedLaw_def, TauCeti.PlaneTree.simplyGeneratedLaw_eq_zero_iff]
  exact .inl (TauCeti.PlaneTree.partitionFunction_eq_zero_of_apply_zero_eq_zero h0 n)

/-- If `n` is not congruent to `1` modulo the span of `ν`, then no tree with `n` vertices has
positive weight, and the size-conditioned law at size `n` is zero. -/
theorem sizeConditionedLaw_eq_zero_of_not_modEq {ν : Measure ℕ} {n : ℕ}
    (h : ¬ n ≡ 1 [MOD ν.offspringSpan]) : ν.sizeConditionedLaw n = 0 := by
  rw [sizeConditionedLaw_def, TauCeti.PlaneTree.simplyGeneratedLaw_eq_zero_iff]
  exact .inl (not_imp_comm.1 (TauCeti.PlaneTree.modEq_one_of_partitionFunction_ne_zero
    fun _ ↦ offspringSpan_dvd) h)

/-- Every size-conditioned law is invariant under mirroring. -/
@[simp] theorem map_mirror_sizeConditionedLaw (ν : Measure ℕ) (n : ℕ) :
    (ν.sizeConditionedLaw n).map TauCeti.PlaneTree.mirror = ν.sizeConditionedLaw n := by
  rw [sizeConditionedLaw_def, TauCeti.PlaneTree.map_mirror_simplyGeneratedLaw]

/-- The size-conditioned law is the law of the BGW tree conditioned to have `n` vertices, when
plane trees are viewed as locally finite trees (Janson, (2.6)). Both sides are zero when the BGW
tree has `n` vertices with probability zero. -/
theorem map_toLocallyFinite_sizeConditionedLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    (ν.sizeConditionedLaw n).map TauCeti.PlaneTree.toLocallyFinite =
      (bgwLaw ν)[|{T : TauCeti.LocallyFiniteTree | T.vertexCount = n}] := by
  have hmeas : Measurable (TauCeti.PlaneTree.toLocallyFinite : TauCeti.PlaneTree Unit → _) :=
    measurable_from_top
  rw [ProbabilityTheory.cond, restrict_vertexCount_bgwLaw, bgwLaw_vertexCount,
    sizeConditionedLaw_def, TauCeti.PlaneTree.simplyGeneratedLaw_def, Measure.map_smul,
    Measure.map_sum hmeas.aemeasurable]
  · simp only [Measure.map_smul _ hmeas.aemeasurable, Measure.map_dirac' hmeas]
  · exact hmeas.aemeasurable

/-- The size-conditioned law is a probability measure exactly when the BGW tree has `n` vertices
with positive probability. Otherwise it is the zero measure. -/
theorem isProbabilityMeasure_sizeConditionedLaw_iff (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {n : ℕ} : IsProbabilityMeasure (ν.sizeConditionedLaw n) ↔
      bgwLaw ν {T : TauCeti.LocallyFiniteTree | T.vertexCount = n} ≠ 0 := by
  have hmeas : Measurable (TauCeti.PlaneTree.toLocallyFinite : TauCeti.PlaneTree Unit → _) :=
    measurable_from_top
  rw [← isProbabilityMeasure_map_iff hmeas.aemeasurable, map_toLocallyFinite_sizeConditionedLaw]
  exact ⟨fun h h0 ↦ IsProbabilityMeasure.ne_zero _ (cond_eq_zero_of_meas_eq_zero h0),
    cond_isProbabilityMeasure⟩

/-- An event that contains all trees with `n` vertices has probability `1` under the
size-conditioned law, when the BGW tree has `n` vertices with positive probability. -/
theorem sizeConditionedLaw_eq_one_of_forall {ν : Measure ℕ} [IsProbabilityMeasure ν] {n : ℕ}
    (hn : bgwLaw ν {T : TauCeti.LocallyFiniteTree | T.vertexCount = n} ≠ 0)
    {s : Set (TauCeti.PlaneTree Unit)} (hs : ∀ t, t.size = n → t ∈ s) :
    ν.sizeConditionedLaw n s = 1 := by
  have := (isProbabilityMeasure_sizeConditionedLaw_iff ν).2 hn
  rw [← measure_univ (μ := ν.sizeConditionedLaw n)]
  exact measure_congr ((ae_size_eq_sizeConditionedLaw ν n).mono fun t ht ↦ by simp [hs t ht])

/-- An integral against `n` independent numbers of law `ν` conditioned on adding up to `n - 1`, as
a normalized weighted sum over the plane trees with `n` vertices and a marked index. -/
private theorem lintegral_cond_sum_add_one_eq (ν : Measure ℕ) [SigmaFinite ν] (n : ℕ)
    (G : List ℕ → ℝ≥0∞) :
    ∫⁻ x, G (List.ofFn x) ∂(Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ i, x i + 1 = n}] =
      (∑' t : {t : TauCeti.PlaneTree Unit // t.size = n},
        (∑ i : Fin n, G (t.val.degrees.rotate i)) * t.val.weight fun k ↦ ν {k}) /
          (n * TauCeti.PlaneTree.partitionFunction (fun k ↦ ν {k}) n) := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, lintegral_countable _ (Set.to_countable _),
    ← natCast_mul_partitionFunction_eq_pi, smul_eq_mul, ENNReal.div_eq_inv_mul]
  congr 1
  have h := TauCeti.PlaneTree.tsum_degrees_rotate_eq_tsum
    (fun l ↦ G l * (l.map fun k ↦ ν {k}).prod) n
  simp only [List.map_rotate, List.prod_rotate, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply, ← TauCeti.PlaneTree.weight_def] at h
  rw [tsum_prod'] at h
  simp only [tsum_fintype, ← Finset.sum_mul] at h
  simp only [pi_singleton]
  -- The two sums range over the set of words and over the corresponding subtype.
  exact h.symm

/-- **The Vervaat representation.** The depth-first word of the tree conditioned to have `n`
vertices is the discrete Vervaat transform of `n` independent offspring numbers conditioned on
adding up to `n - 1` (Pitman, Exercise 6.1.1; Janson, Corollary 14.4 and Theorem 14.5). -/
theorem map_degrees_sizeConditionedLaw (ν : Measure ℕ) [SigmaFinite ν] (n : ℕ) :
    (ν.sizeConditionedLaw n).map TauCeti.PlaneTree.degrees =
      ((Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ i, x i + 1 = n}]).map
        fun x ↦ (List.ofFn x).rotate (List.ofFn x).vervaatIndex := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine Measure.ext_of_lintegral _ fun G hG ↦ ?_
  rw [lintegral_map hG measurable_from_top, lintegral_map hG .of_discrete,
    lintegral_cond_sum_add_one_eq ν n fun l ↦ G (l.rotate l.vervaatIndex),
    sizeConditionedLaw_def, TauCeti.PlaneTree.lintegral_simplyGeneratedLaw]
  have hrot (t : {t : TauCeti.PlaneTree Unit // t.size = n}) (i : Fin n) :
      (t.val.degrees.rotate i).rotate (t.val.degrees.rotate i).vervaatIndex = t.val.degrees := by
    simpa using (TauCeti.PlaneTree.markedTreeEquivRotatedDegrees_symm_apply_degrees
      (TauCeti.PlaneTree.markedTreeEquivRotatedDegrees n (t, i))).symm
  simp only [hrot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
    ENNReal.tsum_mul_left]
  exact (ENNReal.mul_div_mul_left _ _ (by simpa using hn) (ENNReal.natCast_ne_top n)).symm

/-- **The converse of the Vervaat representation.** Rotating the depth-first word of the tree
conditioned to have `n` vertices by an independent uniform index gives `n` independent offspring
numbers conditioned on adding up to `n - 1`. -/
theorem map_degrees_rotate_sizeConditionedLaw_prod (ν : Measure ℕ) [SigmaFinite ν] (n : ℕ) :
    ((ν.sizeConditionedLaw n).prod (uniformOn (Set.univ : Set (Fin n)))).map
        (fun p ↦ p.1.degrees.rotate p.2) =
      ((Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ i, x i + 1 = n}]).map List.ofFn := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmeas : Measurable fun p : TauCeti.PlaneTree Unit × Fin n ↦ p.1.degrees.rotate p.2 :=
    measurable_from_prod_countable_left fun _ ↦ measurable_from_top
  refine Measure.ext_of_lintegral _ fun G hG ↦ ?_
  rw [lintegral_map hG hmeas, lintegral_map hG .of_discrete, lintegral_cond_sum_add_one_eq ν n G,
    lintegral_prod (fun p : TauCeti.PlaneTree Unit × Fin n ↦ G (p.1.degrees.rotate p.2))
      (hG.comp hmeas).aemeasurable, sizeConditionedLaw_def,
    TauCeti.PlaneTree.lintegral_simplyGeneratedLaw]
  have hunif (t : TauCeti.PlaneTree Unit) :
      ∫⁻ i, G (t.degrees.rotate i) ∂uniformOn (Set.univ : Set (Fin n)) =
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, G (t.degrees.rotate i) := by
    simp [lintegral_fintype, uniformOn_univ, Finset.mul_sum, mul_comm]
  simp only [hunif, mul_assoc, ENNReal.tsum_mul_left]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp [hn]) (by simp)]
  ac_rfl

/-- **The depth-first word of the conditioned tree** is the prefix of length `n` of a sequence of
independent offspring numbers conditioned on its walk first equalling `-1` at time `n`. Both sides
are `0` when the BGW tree has `n` vertices with probability `0`. -/
theorem sizeConditionedLaw_degrees_mem (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ)
    (S : Set (List ℕ)) :
    ν.sizeConditionedLaw n {t | t.degrees ∈ S} =
      (infinitePi fun _ : ℕ ↦ ν)[|{x | Function.hittingAfter (TauCeti.forestWalk x) {-1} 0 = n}]
        {x | (List.range n).map x ∈ S} := by
  let : MeasurableSpace (Option (List ℕ)) := ⊤
  -- Both conditioned masses are quotients of masses of events on the word.
  have hinter (S : Set (List ℕ)) :
      bgwLaw ν ({T | T.vertexCount = n} ∩
          {T | T.toPlaneTree?.map TauCeti.PlaneTree.degrees ∈ some '' S}) =
        infinitePi (fun _ : ℕ ↦ ν) ({x | Function.hittingAfter (TauCeti.forestWalk x) {-1} 0 = n} ∩
          {x | (List.range n).map x ∈ S}) := by
    convert bgwLaw_degrees_mem ν {o | ∃ w, o = some w ∧ w.length = n ∧ w ∈ S} using 2
    · ext T
      rcases h : T.toPlaneTree? with _ | t
      · simp [h]
      · obtain rfl := TauCeti.LocallyFiniteTree.toPlaneTree?_eq_some_iff.1 h
        simp
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
        TauCeti.firstPassageWord_eq_some_iff_hittingAfter, Nat.cast_one]
      refine ⟨fun h ↦ ⟨_, ⟨n, h.1, rfl⟩, by simp, h.2⟩, ?_⟩
      rintro ⟨_, ⟨m, hm, rfl⟩, hlen, hS⟩
      obtain rfl : m = n := by simpa using hlen
      exact ⟨hm, hS⟩
  have hsize : bgwLaw ν {T | T.vertexCount = n} =
      infinitePi (fun _ : ℕ ↦ ν) {x | Function.hittingAfter (TauCeti.forestWalk x) {-1} 0 = n} :=
    bgwLaw_vertexCount_eq_hittingAfter ν n
  have hS : MeasurableSet
      {T : TauCeti.LocallyFiniteTree | T.toPlaneTree?.map TauCeti.PlaneTree.degrees ∈ some '' S} :=
    TauCeti.LocallyFiniteTree.measurable_map_degrees_toPlaneTree? (.of_discrete (s := some '' S))
  have hS' : MeasurableSet {x : ℕ → ℕ | (List.range n).map x ∈ S} :=
    TauCeti.measurable_list_map (List.range n) (.of_discrete (s := S))
  calc ν.sizeConditionedLaw n {t | t.degrees ∈ S}
      = (bgwLaw ν)[|{T | T.vertexCount = n}]
          {T | T.toPlaneTree?.map TauCeti.PlaneTree.degrees ∈ some '' S} := by
        rw [← map_toLocallyFinite_sizeConditionedLaw, map_apply measurable_from_top hS]
        simp
    _ = _ := by
        rw [cond_apply' hS, cond_apply' hS', hinter, hsize]

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- For `t ≠ 0` with `0 < Φ(t) < ∞`, where `Φ(t) = ∑ w_k t^k`, the tilted law of `w` at `t` is a
probability measure whose size-conditioned law at every size `n` is the simply generated law of
`w`, and whose mean is the series `∑ k w_k t^k / Φ(t)` in `[0, ∞]` (Janson, Lemmas 4.1 and 4.2).
The value `t = ∞` is allowed: then `Φ(∞) < ∞` forces `w_k = 0` for every `k ≥ 1`, and the tilted
law at `∞` is the one at `1`. -/
theorem sizeConditionedLaw_tiltedLaw (w : ℕ → ℝ≥0∞) {t : ℝ≥0∞} (ht : t ≠ 0)
    (hΦ : ∑' k, w k * t ^ k ≠ 0) (hΦ' : ∑' k, w k * t ^ k ≠ ⊤) (n : ℕ) :
    IsProbabilityMeasure (tiltedLaw w t) ∧
      (tiltedLaw w t).sizeConditionedLaw n = PlaneTree.simplyGeneratedLaw w n ∧
      (tiltedLaw w t).offspringMean = (∑' k, k * w k * t ^ k) / ∑' k, w k * t ^ k := by
  have finite_case (u : ℝ≥0∞) (hu : u ≠ 0) (hu' : u ≠ ⊤)
      (hΦu : ∑' k, w k * u ^ k ≠ 0) (hΦu' : ∑' k, w k * u ^ k ≠ ⊤) :
      (tiltedLaw w u).sizeConditionedLaw n = PlaneTree.simplyGeneratedLaw w n := by
    rw [Measure.sizeConditionedLaw_def]
    have ha : (∑' k, w k * u ^ k)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hΦu'
    have ha' : (∑' k, w k * u ^ k)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hΦu
    have hw : (fun k ↦ (tiltedLaw w u) {k}) =
        fun k ↦ (∑' j, w j * u ^ j)⁻¹ * u ^ k * w k := by
      funext k
      rw [tiltedLaw_singleton, ENNReal.div_eq_inv_mul]
      ac_rfl
    rw [hw]
    exact PlaneTree.simplyGeneratedLaw_tilt w ha ha' hu hu' n
  refine ⟨isProbabilityMeasure_tiltedLaw w hΦ hΦ', ?_, offspringMean_tiltedLaw w t⟩
  by_cases ht' : t = ⊤
  · subst t
    have hterm (k : ℕ) : w k * (⊤ : ℝ≥0∞) ^ k = w k * (1 : ℝ≥0∞) ^ k := by
      by_cases hk : k = 0
      · simp [hk]
      · have hw : w k = 0 := by
          by_contra hw
          exact ne_top_of_tsum_ne_top hΦ' k (by simp [hk, hw])
        simp [hk, hw]
    have hseries : (∑' k, w k * (⊤ : ℝ≥0∞) ^ k) = ∑' k, w k * (1 : ℝ≥0∞) ^ k :=
      tsum_congr hterm
    have htilt : tiltedLaw w ⊤ = tiltedLaw w 1 := by
      apply Measure.ext_of_singleton
      intro k
      rw [tiltedLaw_singleton, tiltedLaw_singleton, hterm k, hseries]
    have hΦ1 : ∑' k, w k * (1 : ℝ≥0∞) ^ k ≠ 0 := hseries ▸ hΦ
    have hΦ1' : ∑' k, w k * (1 : ℝ≥0∞) ^ k ≠ ⊤ := hseries ▸ hΦ'
    rw [htilt]
    exact finite_case 1 one_ne_zero ENNReal.one_ne_top hΦ1 hΦ1'
  · exact finite_case t ht ht' hΦ hΦ'

/-- A tilted law of `w` of nonzero mean, in particular a critical one, is a probability measure, and
its size-conditioned trees are the simply generated trees of `w` (Janson, Remark 4.3). -/
theorem sizeConditionedLaw_tiltedLaw_of_offspringMean_ne_zero {w : ℕ → ℝ≥0∞} {t : ℝ≥0∞}
    (h : (tiltedLaw w t).offspringMean ≠ 0) (n : ℕ) :
    IsProbabilityMeasure (tiltedLaw w t) ∧
      (tiltedLaw w t).sizeConditionedLaw n = PlaneTree.simplyGeneratedLaw w n := by
  obtain ⟨ht, hΦ0, hΦ⟩ := ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero h
  exact ⟨(sizeConditionedLaw_tiltedLaw w ht hΦ0 hΦ n).1,
    (sizeConditionedLaw_tiltedLaw w ht hΦ0 hΦ n).2.1⟩

/-- With geometric offspring of parameter `0 < p < 1`, the size-conditioned law is the simply
generated law of the constant weights `1`, which does not depend on `p` (Janson, Example 9.1). -/
theorem sizeConditionedLaw_geometricMeasure {p : unitInterval} (hp : p ≠ 0) (hp' : p ≠ 1) (n : ℕ) :
    (geometricMeasure p).sizeConditionedLaw n = PlaneTree.simplyGeneratedLaw (fun _ ↦ 1) n := by
  rw [Measure.sizeConditionedLaw_def]
  have hp_pos : 0 < (p : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hq_pos : 0 < 1 - (p : ℝ) :=
    sub_pos.mpr (unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr hp'))
  have ha : ENNReal.ofReal (p : ℝ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hb : ENNReal.ofReal (1 - (p : ℝ)) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq_pos
  have hw : (fun k ↦ geometricMeasure p {k}) =
      fun k ↦ ENNReal.ofReal (p : ℝ) * ENNReal.ofReal (1 - (p : ℝ)) ^ k * 1 := by
    simp only [geometricMeasure_singleton_eq_ofReal_mul_pow hp, mul_one]
  rw [hw, PlaneTree.simplyGeneratedLaw_tilt (fun _ ↦ 1) ha ENNReal.ofReal_ne_top hb
    ENNReal.ofReal_ne_top n]

/-- With geometric offspring of parameter `0 < p < 1`, the size-conditioned law at size `n` gives
every plane tree with `n` vertices the mass `1 / catalan (n - 1)`. For `n ≥ 1` there are
`catalan (n - 1)` such trees, so the law is uniform on them (Janson, Example 9.1); for `n = 0`
there is no tree and the statement is vacuous, so no hypothesis `1 ≤ n` is needed. -/
theorem sizeConditionedLaw_geometricMeasure_singleton {p : unitInterval} (hp : p ≠ 0) (hp' : p ≠ 1)
    {n : ℕ} {t : TauCeti.PlaneTree Unit} (ht : t.size = n) :
    (geometricMeasure p).sizeConditionedLaw n {t} = ((catalan (n - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [sizeConditionedLaw_geometricMeasure hp hp', PlaneTree.simplyGeneratedLaw_one_singleton t ht]

/-- With geometric offspring of parameter `0 < p < 1`, the size-conditioned law at size `n` is the
uniform law on the plane trees with `n` vertices. For `n = 0` there is no such tree and both sides
are the zero measure. -/
theorem sizeConditionedLaw_geometric_eq_uniformOn {p : unitInterval} (hp : p ≠ 0) (hp' : p ≠ 1)
    (n : ℕ) :
    (geometricMeasure p).sizeConditionedLaw n =
      uniformOn {t : TauCeti.PlaneTree Unit | t.size = n} := by
  rw [sizeConditionedLaw_geometricMeasure hp hp', PlaneTree.simplyGeneratedLaw_one_eq_uniformOn]

/-- With Poisson offspring of mean `r ≠ 0`, the size-conditioned law is the simply generated law of
the weights `1 / k!`, which does not depend on `r` (Janson, Example 9.2). For `r = 0` this fails at
every size `n ≥ 2`, where the left side is zero (`sizeConditionedLaw_poissonMeasure_zero`). -/
theorem sizeConditionedLaw_poissonMeasure {r : ℝ≥0} (hr : r ≠ 0) (n : ℕ) :
    (poissonMeasure r).sizeConditionedLaw n =
      PlaneTree.simplyGeneratedLaw (fun k ↦ (k ! : ℝ≥0∞)⁻¹) n := by
  have h : (tiltedLaw (fun k ↦ (k ! : ℝ≥0∞)⁻¹) r).offspringMean ≠ 0 :=
    (offspringMean_tiltedLaw_inv_factorial r).trans_ne (ENNReal.coe_ne_zero.2 hr)
  rw [← tiltedLaw_inv_factorial, (sizeConditionedLaw_tiltedLaw_of_offspringMean_ne_zero h n).2]

/-- The Poisson law of mean `0` is the point mass at `0`: its tree has one vertex, and the law
conditioned on a size `n ≠ 1` is zero. -/
theorem sizeConditionedLaw_poissonMeasure_zero {n : ℕ} (hn : n ≠ 1) :
    (poissonMeasure 0).sizeConditionedLaw n = 0 := by
  rw [Measure.sizeConditionedLaw_def, PlaneTree.simplyGeneratedLaw_eq_zero_iff]
  exact Or.inl (PlaneTree.partitionFunction_eq_zero_of_forall_ne_zero_apply_eq_zero
    (fun k hk ↦ by simp [hk]) hn)

end TauCeti.Probability
