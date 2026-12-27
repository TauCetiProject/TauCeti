/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.WeakConvergence
public import TauCeti.Probability.GaltonWatson.KestenTree.Basic
import TauCeti.Probability.GaltonWatson.SubtreeIndependence

/-!
# Grafting on Kesten's tree

Let `t` be a finite plane tree and `x` a vertex of `t`. The set `𝕋(t, x)`
(`TauCeti.LocallyFiniteTree.graftSet`) consists of the trees that agree with `t` except in the
subtree at `x`. This file computes the probability of `𝕋(t, x)` for Kesten's tree of an offspring
law `ν` of mean `m`, in terms of its probability for the Bienaymé–Galton–Watson (BGW) tree, which
is computed in `TauCeti.Probability.GaltonWatson.SubtreeIndependence`.

Kesten's tree is infinite, so on `𝕋(t, x)` its spine passes through `x`, and size biasing divides
the probability by the factor `m ^ |x|`, where `|x|` is the depth of `x`.

When `0 < m ≤ 1`, Kesten's tree has a single infinite line of descent, so the grafting criterion for
convergence in distribution applies to it: random trees converge to Kesten's tree exactly when the
probability of every given finite tree tends to `0` and, for every finite tree `t` and every leaf
`x` of `t`, the probability of `𝕋(t, x)` tends to `m ^ (-|x|)` times that for the BGW tree.

## Main statements

* `MeasureTheory.Measure.kestenLaw_graftSet`: when `0 < m < ∞`, Kesten's tree lies in `𝕋(t, x)` with
  probability `m ^ (-|x|)` times that of the BGW tree.
* `TauCeti.tendsto_integral_kestenLaw_iff_graftSet`: the grafting criterion for convergence in
  distribution to Kesten's tree.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé-Galton-Watson trees and their local
  limits*, arXiv:1506.05571v3, §3.1.2: Lemma 3.2 and Proposition 3.3, pp. 15–16.
-/

public section

open Filter MeasureTheory TauCeti TauCeti.LocallyFiniteTree
open scoped ENNReal Topology BoundedContinuousFunction

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} {t : PlaneTree Unit} {x : List ℕ}

/-- **The grafting form of size biasing** (Abraham–Delmas, Lemma 3.2). Let `x` be a vertex of the
finite plane tree `t`. Kesten's tree agrees with `t` off the subtree at `x` with probability
`m ^ (-|x|)` times that of the BGW tree, where `|x|` is the depth of `x`. The mean `m` must lie in
`(0, ∞)`: otherwise `kestenLaw ν` is zero, while the right-hand side is `1` for `x = []`. -/
theorem kestenLaw_graftSet (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≠ ∞)
    (hx : x ∈ t.vertices) :
    kestenLaw ν (t.toLocallyFinite.graftSet x) =
      bgwLaw ν (t.toLocallyFinite.graftSet x) / offspringMean ν ^ x.length := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν, kestenLaw_of_not_isProbabilityMeasure hν]
  have hfin := t.isFinite_toLocallyFinite.finite_setOf_isVertex_not_prefix x
  have hS (u : List ℕ) (hu : u ∈ t.vertices.toFinset.filter fun u ↦ ¬x <+: u) : ¬x <+: u :=
    (Finset.mem_filter.1 hu).2
  have hv : ∀ i < x.length, x.take i ∈ t.vertices.toFinset.filter fun u ↦ ¬x <+: u := fun i hi ↦
    Finset.mem_filter.2 ⟨List.mem_toFinset.2 (PlaneTree.take_mem_vertices hx i),
      fun h ↦ h.length_le.not_gt (by simpa using hi)⟩
  have hmeas : Measurable fun y : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ prune (spinalDegrees y.1 y.2) := by
    fun_prop
  rw [bgwLaw_graftSet ν t x, ← spinalLaw_setOf_forall_eq_and_spineAddress_eq hm hm'
    (PlaneTree.isAddress_degreeAt.2 hx) hv hS, kestenLaw_def,
    map_apply hmeas (measurableSet_graftSet _ x)]
  refine measure_congr ?_
  -- on the event, the spine is a ray of a tree with finitely many vertices off the subtree at `x`
  filter_upwards [ae_isVertex_spineAddress_spinalLaw ν] with y hy
  have hiff : prune (spinalDegrees y.1 y.2) ∈ t.toLocallyFinite.graftSet x ↔
      ∀ u ∈ t.vertices.toFinset.filter fun u ↦ ¬x <+: u,
        spinalDegrees y.1 y.2 u = t.degreeAt u := by
    simp [prune_mem_graftSet_iff]
  refine hiff.trans (and_iff_left_of_imp fun h ↦ ?_).symm
  have hmem := mem_graftSet_iff.1 (hiff.2 h)
  refine (isRay_spineAddress_iff.2 hy).apply_length_eq (hfin.subset fun u hu ↦ ?_)
  exact ⟨(isVertex_iff_of_forall_val_eq (fun v _ ↦ hmem v) hu.2).1 hu.1, hu.2⟩

end MeasureTheory.Measure

namespace TauCeti

open Measure

/-- **The grafting criterion for convergence to Kesten's tree.** Let `ν` be an offspring law of mean
`m ∈ (0, 1]`. Probability laws `μ i` on locally finite plane trees converge in distribution to
Kesten's tree of `ν` exactly when the mass of every finite tree tends to `0` and, for every finite
plane tree `t` and every leaf `x` of `t`, the mass of the set `𝕋(t, x)` of the trees obtained by
grafting a tree on `t` at `x` tends to `m ^ (-|x|)` times its probability for the BGW tree. -/
theorem tendsto_integral_kestenLaw_iff_graftSet {ν : Measure ℕ}
    (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≤ 1) {ι : Type*} {l : Filter ι}
    (μ : ι → Measure LocallyFiniteTree)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (∀ g : LocallyFiniteTree →ᵇ ℝ,
        Tendsto (fun i ↦ ∫ T, g T ∂(μ i)) l (𝓝 (∫ T, g T ∂kestenLaw ν))) ↔
      (∀ t : PlaneTree Unit, Tendsto (fun i ↦ μ i {t.toLocallyFinite}) l (𝓝 0)) ∧
      ∀ t : PlaneTree Unit, ∀ x ∈ t.vertices, t.degreeAt x = 0 →
        Tendsto (fun i ↦ μ i (t.toLocallyFinite.graftSet x)) l
          (𝓝 (bgwLaw ν (t.toLocallyFinite.graftSet x) / offspringMean ν ^ x.length)) := by
  have hm'' : offspringMean ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hm'
  have hzero (t : PlaneTree Unit) : kestenLaw ν {t.toLocallyFinite} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.2 (by simp))
      (ae_iff.1 (ae_not_isFinite_kestenLaw ν))
  rw [tendsto_integral_iff_graftSet μ (kestenLaw ν) ((ae_existsUnique_isRay_kestenLaw hm').mono
    fun T hT ↦ subsingleton_setOf_isRay_iff.2 (.inr hT))]
  simp only [hzero]
  refine and_congr_right fun _ ↦ forall₃_congr fun t x hx ↦ ?_
  rw [kestenLaw_graftSet hm hm'' hx]

end TauCeti
