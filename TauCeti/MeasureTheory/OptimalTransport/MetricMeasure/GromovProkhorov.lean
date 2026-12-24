/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.Embedding
public import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.TransportationDistance.Basic
public import TauCeti.Topology.MetricSpace.Thickening

/-!
# The Gromov–Prokhorov distance

Two measures `μ` on an extended pseudometric space `X` and `ν` on another such space `Y` are
compared by the *Gromov–Prokhorov distance*: the least Lévy–Prokhorov distance between isometric
copies of them in a common space. As for Sturm's transportation distance `TauCeti.sturmEDist`, the
common space can be taken to be the disjoint union `X ⊕ Y`, glued by a metric coupling `f`
(`TauCeti.IsMetricCoupling`), so

`d_GP (μ, ν) = ⨅ f, d_LP (inl_# μ, inr_# ν)`,

the Lévy–Prokhorov distance `MeasureTheory.levyProkhorovEDist` being computed for the glued
pseudometric `TauCeti.IsMetricCoupling.pseudoEMetricSpace`. Every other pair of a.e.-measurable
isometric embeddings into a common space with measurable open sets gives an upper bound
(`TauCeti.gromovProkhorovEDist_le_levyProkhorovEDist_map`), so allowing arbitrary common spaces
would not lower the infimum.

Placing the spaces side by side, the Lévy–Prokhorov condition only involves the cross distances:
`d_GP (μ, ν) ≤ δ` as soon as some metric coupling `f` satisfies
`μ A ≤ ν {y | ∃ x ∈ A, f x y < δ} + δ` and `ν C ≤ μ {x | ∃ y ∈ C, f x y < δ} + δ` for all
measurable `A` and `C` (`TauCeti.gromovProkhorovEDist_le_of_isMetricCoupling`), and conversely
`d_GP (μ, ν) < δ` provides such a coupling
(`TauCeti.exists_isMetricCoupling_of_gromovProkhorovEDist_lt`).

For a fixed metric coupling, the glued Lévy–Prokhorov edistance is bounded by the two set
inequalities (`TauCeti.levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling`), and conversely the
set inequalities follow from a strict glued-distance bound
(`TauCeti.measure_le_of_levyProkhorovEDist_map_inl_inr_lt`). Isometric embeddings give a
glued-distance bound by the Lévy–Prokhorov edistance in their common space
(`TauCeti.levyProkhorovEDist_map_inl_inr_le_of_isometry`). When the open sets of the middle space
are measurable, the glued distance for a composite coupling is at most the sum of those for the
two couplings (`TauCeti.IsMetricCoupling.levyProkhorovEDist_map_inl_inr_comp_le`). The distance
coupling of a space with itself makes the glued Lévy–Prokhorov edistance equal to the original one
(`TauCeti.levyProkhorovEDist_map_inl_inr_isMetricCoupling_edist`), so on a single space the
Lévy–Prokhorov edistance is at most the mass that a coupling of the measures gives to the pairs of
distinct points (`TauCeti.IsCoupling.levyProkhorovEDist_le_measure_compl_diagonal`).

* The distance is symmetric (`TauCeti.gromovProkhorovEDist_comm`), at most the Lévy–Prokhorov
  distance on a single space (`TauCeti.gromovProkhorovEDist_le_levyProkhorovEDist`), and at most the
  larger of the two masses (`TauCeti.gromovProkhorovEDist_le_max_measure_univ`).
* It satisfies the triangle inequality whenever the open sets of the middle space are measurable
  (`TauCeti.gromovProkhorovEDist_triangle`): metric couplings glue along the middle space
  (`TauCeti.IsMetricCoupling.comp`), and the two Lévy–Prokhorov conditions compose. Unlike the
  transportation distance, no gluing of couplings of measures is needed, so there is no standard
  Borel hypothesis.
* It only depends on the isomorphism classes of metric-measure spaces: a measure and its image
  under an isometry are at distance `0` (`TauCeti.gromovProkhorovEDist_map_eq_zero`), replacing a
  measure by such an image does not change any distance (`TauCeti.gromovProkhorovEDist_map_left`),
  hence measure-preserving isometries preserve the distance
  (`TauCeti.MeasurePreservingIsometry.gromovProkhorovEDist_left`) and a metric-measure space may be
  replaced by its support (`TauCeti.MetricMeasureSpace.gromovProkhorovEDist_supportSpace`).
* It is controlled by Sturm's transportation distance. If a coupling `π` of the measures gives mass
  at most `δ` to the pairs at cross distance at least `δ`, then `d_GP (μ, ν) ≤ δ`
  (`TauCeti.gromovProkhorovEDist_le_of_isCoupling`), which is the easy half of Strassen's theorem.
  With Markov's inequality this gives `d_GP ≤ D_p ^ (p / (p + 1))` for `0 < p < ∞`
  (`TauCeti.gromovProkhorovEDist_le_sturmEDist_rpow`) and `d_GP ≤ D_∞`
  (`TauCeti.gromovProkhorovEDist_le_sturmEDist_top`). So convergence for `D_p` implies
  Gromov–Prokhorov convergence.

## Main definitions

* `TauCeti.gromovProkhorovEDist μ ν`: the infimum, over the metric couplings `f` of `X` and `Y`, of
  the Lévy–Prokhorov distance between the copies of `μ` and `ν` in `X ⊕ Y` glued by `f`.

## Implementation notes

The measures are raw `MeasureTheory.Measure`s, and the disjoint union carries its own measurable
structure, for which both inclusions are measurable embeddings (`MeasurableEmbedding.inl`). The
glued pseudometric is used only through the Lévy–Prokhorov distance, which needs no topology, so
it never meets the topology of the disjoint union.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper
  no. 14; read in arXiv:1202.5464v1, Lemma 4.2, p. 8, for the set-chaining argument of
  `TauCeti.IsMetricCoupling.measure_le_comp`.
* A. Greven, P. Pfaffelhuber and A. Winter, *Convergence in distribution of random metric measure
  spaces (Λ-coalescent measure trees)*, Probab. Theory Related Fields 145 (2009), 285--322, §5,
  Definition 5.1 and Remark 5.2(ii), for the Gromov–Prokhorov metric as an infimum of Prokhorov
  distances over common isometric embeddings.
* V. Strassen, *The existence of probability measures with given marginals*, Ann. Math. Statist.
  36 (1965), 423--439, for the comparison of the Prokhorov distance with couplings.
* A. L. Gibbs and F. E. Su, *On choosing and bounding probability metrics*, Int. Stat. Rev. 70
  (2002), 419--435, Theorem 2, for the bound of the Prokhorov distance by the Wasserstein distance.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace TauCeti

variable {X X' Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace X'] [PseudoEMetricSpace Y]
  [PseudoEMetricSpace Z] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
  [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {f : X → Y → ℝ≥0∞} {δ : ℝ≥0∞}

/-- The **Gromov–Prokhorov distance** of `μ` and `ν`: the infimum, over the metric couplings `f` of
`X` and `Y`, of the Lévy–Prokhorov distance between the copies of `μ` and `ν` in the disjoint union
`X ⊕ Y` with the pseudometric glued by `f`. This is the Gromov–Prokhorov distance of Greven,
Pfaffelhuber and Winter with the common ambient space taken to be the disjoint union; by
`TauCeti.gromovProkhorovEDist_le_levyProkhorovEDist_map`, a.e.-measurable isometric embeddings into
any other common space with measurable open sets give no smaller value. -/
def gromovProkhorovEDist (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f),
    letI := hf.pseudoEMetricSpace
    levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr)

/-- In the glued space of a metric coupling `f`, the Lévy–Prokhorov edistance between the two
embedded measures is at most `δ` as soon as `f` moves every measurable set `A ⊆ X` into the set of
points of `Y` at cross distance less than `δ` from `A` up to mass `δ`, and symmetrically. -/
theorem levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling (hf : IsMetricCoupling f)
    (h₁ : ∀ A, MeasurableSet A → μ A ≤ ν {y | ∃ x ∈ A, f x y < δ} + δ)
    (h₂ : ∀ C, MeasurableSet C → ν C ≤ μ {x | ∃ y ∈ C, f x y < δ} + δ) :
    letI := hf.pseudoEMetricSpace
    levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) ≤ δ := by
  let := hf.pseudoEMetricSpace
  refine levyProkhorovEDist_le_of_forall _ _ δ fun ε B hδε hε hB ↦ ⟨?_, ?_⟩
  · rw [MeasurableEmbedding.inl.map_apply, MeasurableEmbedding.inr.map_apply]
    refine (h₁ _ (measurable_inl hB)).trans (add_le_add (measure_mono ?_) hδε.le)
    rintro y ⟨x, hx, hxy⟩
    rw [mem_preimage, mem_thickening_iff_exists_edist_lt]
    refine ⟨.inl x, hx, ?_⟩
    rw [hf.pseudoEMetricSpace_edist_inr_inl, ENNReal.ofReal_toReal hε.ne]
    exact hxy.trans hδε
  · rw [MeasurableEmbedding.inl.map_apply, MeasurableEmbedding.inr.map_apply]
    refine (h₂ _ (measurable_inr hB)).trans (add_le_add (measure_mono ?_) hδε.le)
    rintro x ⟨y, hy, hxy⟩
    rw [mem_preimage, mem_thickening_iff_exists_edist_lt]
    refine ⟨.inr y, hy, ?_⟩
    rw [hf.pseudoEMetricSpace_edist_inl_inr, ENNReal.ofReal_toReal hε.ne]
    exact hxy.trans hδε

/-- **Upper bounds.** If some metric coupling `f` moves every measurable set `A ⊆ X` into the set
of points of `Y` at cross distance less than `δ` from `A` up to mass `δ`, and symmetrically, then
the Gromov–Prokhorov distance is at most `δ`. -/
theorem gromovProkhorovEDist_le_of_isMetricCoupling (hf : IsMetricCoupling f)
    (h₁ : ∀ A, MeasurableSet A → μ A ≤ ν {y | ∃ x ∈ A, f x y < δ} + δ)
    (h₂ : ∀ C, MeasurableSet C → ν C ≤ μ {x | ∃ y ∈ C, f x y < δ} + δ) :
    gromovProkhorovEDist μ ν ≤ δ :=
  (iInf₂_le f hf).trans (levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling hf h₁ h₂)

/-- If the Lévy–Prokhorov edistance in the space glued by a metric coupling `f` is less than `δ`,
then `f` moves every measurable set `A ⊆ X` into the set of points of `Y` at cross distance less
than `δ` from `A` up to mass `δ`, and symmetrically. -/
theorem measure_le_of_levyProkhorovEDist_map_inl_inr_lt (hf : IsMetricCoupling f)
    (h : letI := hf.pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < δ) :
    (∀ A, MeasurableSet A → μ A ≤ ν {y | ∃ x ∈ A, f x y < δ} + δ) ∧
      ∀ C, MeasurableSet C → ν C ≤ μ {x | ∃ y ∈ C, f x y < δ} + δ := by
  let := hf.pseudoEMetricSpace
  refine ⟨fun A hA ↦ ?_, fun C hC ↦ ?_⟩
  · have := left_measure_le_of_levyProkhorovEDist_lt h (hA.inl_image (β := Y))
    rw [MeasurableEmbedding.inl.map_apply, MeasurableEmbedding.inr.map_apply,
      Sum.inl_injective.preimage_image] at this
    refine this.trans (add_le_add_left (measure_mono ?_) _)
    intro y hy
    rw [mem_preimage, mem_thickening_iff_exists_edist_lt] at hy
    obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := hy
    rw [hf.pseudoEMetricSpace_edist_inr_inl] at hxy
    exact ⟨x, hx, hxy.trans_le ENNReal.ofReal_toReal_le⟩
  · have := right_measure_le_of_levyProkhorovEDist_lt h (hC.inr_image (α := X))
    rw [MeasurableEmbedding.inl.map_apply, MeasurableEmbedding.inr.map_apply,
      Sum.inr_injective.preimage_image] at this
    refine this.trans (add_le_add_left (measure_mono ?_) _)
    intro x hx
    rw [mem_preimage, mem_thickening_iff_exists_edist_lt] at hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hx
    rw [hf.pseudoEMetricSpace_edist_inl_inr] at hxy
    exact ⟨y, hy, hxy.trans_le ENNReal.ofReal_toReal_le⟩

/-- Exchanging the two spaces does not change the Lévy–Prokhorov edistance between the two
embedded measures in the glued space: the coupling `TauCeti.IsMetricCoupling.swap` glues the
same pseudometric with the two summands exchanged. -/
theorem levyProkhorovEDist_map_inl_inr_swap (hf : IsMetricCoupling f) (μ : Measure X)
    (ν : Measure Y) :
    (letI := hf.swap.pseudoEMetricSpace;
      levyProkhorovEDist (ν.map Sum.inl) (μ.map Sum.inr)) =
      letI := hf.pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_)
    (le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_)
  · obtain ⟨h₁, h₂⟩ := measure_le_of_levyProkhorovEDist_map_inl_inr_lt hf hδ
    exact levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling hf.swap h₂ h₁
  · obtain ⟨h₁, h₂⟩ := measure_le_of_levyProkhorovEDist_map_inl_inr_lt hf.swap hδ
    exact levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling hf h₂ h₁

/-- **Lower bounds.** If the Gromov–Prokhorov distance is less than `δ`, some metric coupling `f`
moves every measurable set `A ⊆ X` into the set of points of `Y` at cross distance less than `δ`
from `A` up to mass `δ`, and symmetrically. -/
theorem exists_isMetricCoupling_of_gromovProkhorovEDist_lt (h : gromovProkhorovEDist μ ν < δ) :
    ∃ f : X → Y → ℝ≥0∞, IsMetricCoupling f ∧
      (∀ A, MeasurableSet A → μ A ≤ ν {y | ∃ x ∈ A, f x y < δ} + δ) ∧
      ∀ C, MeasurableSet C → ν C ≤ μ {x | ∃ y ∈ C, f x y < δ} + δ := by
  simp only [gromovProkhorovEDist, iInf_lt_iff] at h
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨h₁, h₂⟩ := measure_le_of_levyProkhorovEDist_map_inl_inr_lt hf h
  exact ⟨f, hf, h₁, h₂⟩

/-- **Symmetry.** Exchanging the two measures does not change their Gromov–Prokhorov distance. -/
theorem gromovProkhorovEDist_comm (μ : Measure X) (ν : Measure Y) :
    gromovProkhorovEDist μ ν = gromovProkhorovEDist ν μ :=
  le_antisymm
    (le_iInf₂ fun _ hg ↦ (iInf₂_le _ hg.swap).trans_eq (levyProkhorovEDist_map_inl_inr_swap hg ν μ))
    (le_iInf₂ fun _ hf ↦ (iInf₂_le _ hf.swap).trans_eq (levyProkhorovEDist_map_inl_inr_swap hf μ ν))

/-- The Gromov–Prokhorov distance is at most the larger of the two total masses: the two spaces can
always be placed infinitely far apart. -/
theorem gromovProkhorovEDist_le_max_measure_univ (μ : Measure X) (ν : Measure Y) :
    gromovProkhorovEDist μ ν ≤ max (μ univ) (ν univ) :=
  gromovProkhorovEDist_le_of_isMetricCoupling isMetricCoupling_top
    (fun _ _ ↦ (measure_mono (subset_univ _)).trans (le_max_left _ _) |>.trans le_add_self)
    fun _ _ ↦ (measure_mono (subset_univ _)).trans (le_max_right _ _) |>.trans le_add_self

/-- Finite measures are at finite Gromov–Prokhorov distance. -/
theorem gromovProkhorovEDist_ne_top (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : gromovProkhorovEDist μ ν ≠ ∞ :=
  ne_top_of_le_ne_top (max_ne_top (measure_ne_top μ univ) (measure_ne_top ν univ))
    (gromovProkhorovEDist_le_max_measure_univ μ ν)

section Embedding

variable [OpensMeasurableSpace Z]

/-- The Lévy–Prokhorov edistance in the space glued by the metric coupling induced by two
a.e.-measurable isometric embeddings is at most the Lévy–Prokhorov edistance of their pushed
measures in the common space. -/
theorem levyProkhorovEDist_map_inl_inr_le_of_isometry {T : X → Z} {S : Y → Z}
    (hT : Isometry T) (hS : Isometry S) (hTm : AEMeasurable T μ) (hSm : AEMeasurable S ν) :
    letI := (IsMetricCoupling.of_isometry hT hS).pseudoEMetricSpace
    levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) ≤
      levyProkhorovEDist (μ.map T) (ν.map S) := by
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
  refine levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling
    (IsMetricCoupling.of_isometry hT hS)
    (fun A _ ↦ measure_le_of_levyProkhorovEDist_map_lt hTm hSm hδ A) fun C _ ↦ ?_
  rw [levyProkhorovEDist_comm] at hδ
  refine (measure_le_of_levyProkhorovEDist_map_lt hSm hTm hδ C).trans
    (add_le_add_left (measure_mono ?_) _)
  rintro x ⟨y, hy, hxy⟩
  exact ⟨y, hy, edist_comm (S y) (T x) ▸ hxy⟩

/-- **Common isometric embeddings.** The Gromov–Prokhorov distance is at most the Lévy–Prokhorov
distance between the images of `μ` and `ν` under a.e.-measurable isometric embeddings into any
common space whose open sets are measurable. -/
theorem gromovProkhorovEDist_le_levyProkhorovEDist_map {T : X → Z} {S : Y → Z}
    (hT : Isometry T) (hS : Isometry S) (hTm : AEMeasurable T μ) (hSm : AEMeasurable S ν) :
    gromovProkhorovEDist μ ν ≤ levyProkhorovEDist (μ.map T) (ν.map S) :=
  (iInf₂_le _ _).trans (levyProkhorovEDist_map_inl_inr_le_of_isometry hT hS hTm hSm)

end Embedding

/-- For the coupling of a space with itself by its own distance, the Lévy–Prokhorov edistance in
the glued space equals the Lévy–Prokhorov edistance in the original space. -/
theorem levyProkhorovEDist_map_inl_inr_isMetricCoupling_edist (μ ν : Measure X) :
    letI := (isMetricCoupling_edist (X := X)).pseudoEMetricSpace
    levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) = levyProkhorovEDist μ ν := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
    rcases eq_or_ne δ ∞ with rfl | hδtop
    · exact le_top
    have hsub (A : Set X) : thickening δ.toReal A = {y | ∃ x ∈ A, edist y x < δ} :=
      thickening_toReal_eq_setOf_exists_edist_lt hδtop A
    refine levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling isMetricCoupling_edist
      (fun A hA ↦ ?_)
      fun C hC ↦ (right_measure_le_of_levyProkhorovEDist_lt hδ hC).trans
        (add_le_add_left (measure_mono (hsub C).le) _)
    refine (left_measure_le_of_levyProkhorovEDist_lt hδ hA).trans
      (add_le_add_left (measure_mono ?_) _)
    rw [hsub A]
    rintro y ⟨x, hx, hyx⟩
    exact ⟨x, hx, edist_comm x y ▸ hyx⟩
  · refine levyProkhorovEDist_le_of_forall μ ν _ fun ε B hδε hε hB ↦ ?_
    obtain ⟨h₁, h₂⟩ := measure_le_of_levyProkhorovEDist_map_inl_inr_lt
      (isMetricCoupling_edist (X := X)) hδε
    have hsub : thickening ε.toReal B = {y | ∃ x ∈ B, edist y x < ε} :=
      thickening_toReal_eq_setOf_exists_edist_lt hε.ne B
    constructor
    · refine (h₁ B hB).trans (add_le_add_left (measure_mono ?_) _)
      rw [hsub]
      rintro y ⟨x, hx, hxy⟩
      exact ⟨x, hx, edist_comm x y ▸ hxy⟩
    · exact (h₂ B hB).trans (add_le_add_left (measure_mono hsub.ge) _)

/-- On a single space, the Gromov–Prokhorov distance is at most the Lévy–Prokhorov distance. -/
theorem gromovProkhorovEDist_le_levyProkhorovEDist (μ ν : Measure X) :
    gromovProkhorovEDist μ ν ≤ levyProkhorovEDist μ ν :=
  (iInf₂_le _ _).trans (levyProkhorovEDist_map_inl_inr_isMetricCoupling_edist μ ν).le

/-- The Gromov–Prokhorov distance from a measure to itself vanishes. -/
@[simp]
theorem gromovProkhorovEDist_self (μ : Measure X) :
    gromovProkhorovEDist μ μ = 0 :=
  nonpos_iff_eq_zero.mp ((gromovProkhorovEDist_le_levyProkhorovEDist μ μ).trans_eq
    (levyProkhorovEDist_self μ))

/-- **Isometric images are at distance zero.** A measure and its pushforward along an isometry are
at Gromov–Prokhorov distance `0`. -/
theorem gromovProkhorovEDist_map_eq_zero {T : X → Y} (hT : Isometry T) (hTm : AEMeasurable T μ) :
    gromovProkhorovEDist μ (μ.map T) = 0 := by
  refine nonpos_iff_eq_zero.mp <| le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
  refine gromovProkhorovEDist_le_of_isMetricCoupling (IsMetricCoupling.of_isometry hT isometry_id)
    (fun A _ ↦ ?_) fun C hC ↦ ?_
  · refine (Measure.le_map_apply_image hTm A).trans (le_add_right (measure_mono ?_))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (edist_self (T x)).trans_lt hδ⟩
  · refine (Measure.map_apply_of_aemeasurable hTm hC).trans_le (le_add_right (measure_mono ?_))
    exact fun x hx ↦ ⟨T x, hx, (edist_self (T x)).trans_lt hδ⟩

section Triangle

variable [OpensMeasurableSpace Y] {g : Y → Z → ℝ≥0∞}

/-- **Gluing moves sets additively.** When the open sets of the middle space `Y` are measurable, if
`f` moves `μ` to `ν` within `a`, and `g` moves `ν` to `ρ` within `b`, as in
`gromovProkhorovEDist_le_of_isMetricCoupling`, then the glued coupling
`x, z ↦ ⨅ y, f x y + g y z` moves `μ` to `ρ` within `a + b`.

The set-chaining argument is the Prokhorov part of the proof of Abraham–Delmas–Hoscheit,
Lemma 4.2 (arXiv:1202.5464v1, p. 8). -/
theorem IsMetricCoupling.measure_le_comp {ρ : Measure Z} {a b : ℝ≥0∞}
    (hf : IsMetricCoupling f) (hg : IsMetricCoupling g)
    (hf₁ : ∀ A, MeasurableSet A → μ A ≤ ν {y | ∃ x ∈ A, f x y < a} + a)
    (hf₂ : ∀ C, MeasurableSet C → ν C ≤ μ {x | ∃ y ∈ C, f x y < a} + a)
    (hg₁ : ∀ B, MeasurableSet B → ν B ≤ ρ {z | ∃ y ∈ B, g y z < b} + b)
    (hg₂ : ∀ C, MeasurableSet C → ρ C ≤ ν {y | ∃ z ∈ C, g y z < b} + b) :
    (∀ A, MeasurableSet A → μ A ≤ ρ {z | ∃ x ∈ A, ⨅ y, f x y + g y z < a + b} + (a + b)) ∧
      ∀ C, MeasurableSet C → ρ C ≤ μ {x | ∃ z ∈ C, ⨅ y, f x y + g y z < a + b} + (a + b) := by
  refine ⟨fun A hA ↦ ?_, fun C hC ↦ ?_⟩
  · calc μ A ≤ ν {y | ∃ x ∈ A, f x y < a} + a := hf₁ A hA
      _ ≤ ρ {z | ∃ y ∈ {y | ∃ x ∈ A, f x y < a}, g y z < b} + b + a :=
        add_le_add_left (hg₁ _ (hf.isOpen_setOf_exists_lt A a).measurableSet) _
      _ ≤ ρ {z | ∃ x ∈ A, ⨅ y, f x y + g y z < a + b} + (a + b) := by
        rw [add_assoc, add_comm b a]
        refine add_le_add_left (measure_mono ?_) _
        rintro z ⟨y, ⟨x, hx, hxy⟩, hyz⟩
        exact ⟨x, hx, (iInf_le _ y).trans_lt (ENNReal.add_lt_add hxy hyz)⟩
  · calc ρ C ≤ ν {y | ∃ z ∈ C, g y z < b} + b := hg₂ C hC
      _ ≤ μ {x | ∃ y ∈ {y | ∃ z ∈ C, g y z < b}, f x y < a} + a + b :=
        add_le_add_left (hf₂ _ (hg.swap.isOpen_setOf_exists_lt C b).measurableSet) _
      _ ≤ μ {x | ∃ z ∈ C, ⨅ y, f x y + g y z < a + b} + (a + b) := by
        rw [add_assoc]
        refine add_le_add_left (measure_mono ?_) _
        rintro x ⟨y, ⟨z, hz, hyz⟩, hxy⟩
        exact ⟨z, hz, (iInf_le _ y).trans_lt (ENNReal.add_lt_add hxy hyz)⟩

/-- The Lévy–Prokhorov edistance for a composite coupling is at most the sum of those for the
two couplings, when the open sets of the middle space `Y` are measurable. -/
theorem IsMetricCoupling.levyProkhorovEDist_map_inl_inr_comp_le
    (hf : IsMetricCoupling f) (hg : IsMetricCoupling g) (μ : Measure X) (ν : Measure Y)
    (ρ : Measure Z) :
    letI := (hf.comp hg).pseudoEMetricSpace
    levyProkhorovEDist (μ.map Sum.inl) (ρ.map Sum.inr) ≤
      (letI := hf.pseudoEMetricSpace;
        levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr)) +
      (letI := hg.pseudoEMetricSpace;
        levyProkhorovEDist (ν.map Sum.inl) (ρ.map Sum.inr)) := by
  let := (hf.comp hg).pseudoEMetricSpace
  refine (ENNReal.le_iInf₂_add_iInf₂ fun a ha b hb ↦ by
    obtain ⟨hf₁, hf₂⟩ := measure_le_of_levyProkhorovEDist_map_inl_inr_lt hf ha
    obtain ⟨hg₁, hg₂⟩ := measure_le_of_levyProkhorovEDist_map_inl_inr_lt hg hb
    obtain ⟨h₁, h₂⟩ := hf.measure_le_comp hg (μ := μ) (ν := ν) (ρ := ρ)
      (a := a) (b := b) hf₁ hf₂ hg₁ hg₂
    exact levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling (hf.comp hg) h₁ h₂).trans_eq ?_
  simp only [ENNReal.iInf_gt_eq_self]

/-- The quantitative triangle inequality: Gromov–Prokhorov distances less than `a` and `b` give a
distance at most `a + b`. -/
private theorem gromovProkhorovEDist_le_add_of_lt {ρ : Measure Z} {a b : ℝ≥0∞}
    (ha : gromovProkhorovEDist μ ν < a) (hb : gromovProkhorovEDist ν ρ < b) :
    gromovProkhorovEDist μ ρ ≤ a + b := by
  obtain ⟨f, hf, hf₁, hf₂⟩ := exists_isMetricCoupling_of_gromovProkhorovEDist_lt ha
  obtain ⟨g, hg, hg₁, hg₂⟩ := exists_isMetricCoupling_of_gromovProkhorovEDist_lt hb
  obtain ⟨h₁, h₂⟩ := hf.measure_le_comp hg hf₁ hf₂ hg₁ hg₂
  exact gromovProkhorovEDist_le_of_isMetricCoupling (hf.comp hg) h₁ h₂

/-- **The triangle inequality.** It holds whenever the open sets of the middle space are
measurable: the two metric couplings glue along the middle space. -/
theorem gromovProkhorovEDist_triangle (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) :
    gromovProkhorovEDist μ ρ ≤ gromovProkhorovEDist μ ν + gromovProkhorovEDist ν ρ := by
  simpa only [ENNReal.iInf_gt_eq_self] using
    (ENNReal.le_iInf₂_add_iInf₂ (a := gromovProkhorovEDist μ ρ)
      (f := fun a _ ↦ a) (g := fun b _ ↦ b) fun _ ha _ hb ↦
        gromovProkhorovEDist_le_add_of_lt ha hb)

end Triangle

/-- Two Dirac laws are at zero Gromov–Prokhorov distance, irrespective of their ambient spaces. -/
@[simp] theorem gromovProkhorovEDist_dirac_dirac (x : X) (y : Y) :
    gromovProkhorovEDist (Measure.dirac x) (Measure.dirac y) = 0 := by
  have hx := gromovProkhorovEDist_map_eq_zero (μ := Measure.dirac ())
    (T := fun _ : Unit ↦ x) isometry_subsingleton measurable_const.aemeasurable
  have hy := gromovProkhorovEDist_map_eq_zero (μ := Measure.dirac ())
    (T := fun _ : Unit ↦ y) isometry_subsingleton measurable_const.aemeasurable
  simp only [Measure.map_dirac' measurable_const] at hx hy
  apply nonpos_iff_eq_zero.mp
  calc
    _ ≤ _ := gromovProkhorovEDist_triangle (Measure.dirac x) (Measure.dirac ()) (Measure.dirac y)
    _ = 0 := by rw [gromovProkhorovEDist_comm (Measure.dirac x), hx, hy, zero_add]

/-- **Pushing forward along an isometry does not increase the distance.** This holds for the
Gromov–Prokhorov distance to any measure, and no `OpensMeasurableSpace` assumption is needed on
either space. -/
theorem gromovProkhorovEDist_map_le {T : X → X'} (hT : Isometry T) (hTm : AEMeasurable T μ)
    (ν : Measure Y) : gromovProkhorovEDist (μ.map T) ν ≤ gromovProkhorovEDist μ ν := by
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
  obtain ⟨f, hf, h₁, h₂⟩ := exists_isMetricCoupling_of_gromovProkhorovEDist_lt hδ
  refine gromovProkhorovEDist_le_of_isMetricCoupling
    ((IsMetricCoupling.of_isometry isometry_id hT).comp hf) (fun A' hA' ↦ ?_) fun C hC ↦ ?_
  · obtain ⟨M, hMsub, hM, hMeq⟩ := (hTm.nullMeasurable hA').exists_measurable_subset_ae_eq
    rw [Measure.map_apply_of_aemeasurable hTm hA', ← measure_congr hMeq]
    refine (h₁ M hM).trans (add_le_add_left (measure_mono ?_) _)
    rintro y ⟨x, hx, hxy⟩
    exact ⟨T x, hMsub hx, (iInf_le _ x).trans_lt (by simpa using hxy)⟩
  · refine (h₂ C hC).trans (add_le_add_left ((measure_mono ?_).trans
      (Measure.le_map_apply hTm _)) _)
    rintro x ⟨y, hy, hxy⟩
    exact ⟨y, hy, (iInf_le _ x).trans_lt (by simpa using hxy)⟩

/-- **Invariance under isometries.** Replacing a measure by its pushforward along an isometry does
not change its Gromov–Prokhorov distance to any measure. -/
theorem gromovProkhorovEDist_map_left [OpensMeasurableSpace X']
    {T : X → X'} (hT : Isometry T) (hTm : AEMeasurable T μ) (ν : Measure Y) :
    gromovProkhorovEDist (μ.map T) ν = gromovProkhorovEDist μ ν := by
  refine (gromovProkhorovEDist_map_le hT hTm ν).antisymm ?_
  calc gromovProkhorovEDist μ ν
      ≤ gromovProkhorovEDist μ (μ.map T) + gromovProkhorovEDist (μ.map T) ν :=
        gromovProkhorovEDist_triangle _ _ _
    _ = gromovProkhorovEDist (μ.map T) ν := by
        rw [gromovProkhorovEDist_map_eq_zero hT hTm, zero_add]

section Coupling

variable {π : Measure (X × Y)}

/-- If a coupling `π` of `μ` and `ν` gives mass at most `δ` to the pairs at cross distance at
least `δ`, then in the space glued by that cross distance the pushed measures have
Lévy–Prokhorov edistance at most `δ`. This is the form of
`gromovProkhorovEDist_le_of_isCoupling` for one fixed metric coupling `f`, before the infimum over
metric couplings, and is the easy half of Strassen's comparison of Prokhorov distance with
couplings. -/
theorem levyProkhorovEDist_map_inl_inr_le_of_isCoupling
    (hf : IsMetricCoupling f) (hπ : IsCoupling π μ ν)
    (h : π {z | δ ≤ f z.1 z.2} ≤ δ) :
    letI := hf.pseudoEMetricSpace
    levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) ≤ δ :=
  levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling hf
    (fun _ ↦ hπ.measure_le_of_measure_setOf_le h)
    (fun _ ↦ hπ.measure_le_of_measure_setOf_le_right h)

/-- On a single space, the Lévy–Prokhorov edistance of two measures is at most the outer mass that
any coupling of them gives to the pairs of distinct points. -/
theorem IsCoupling.levyProkhorovEDist_le_measure_compl_diagonal {μ ν : Measure X}
    {π : Measure (X × X)} (hπ : IsCoupling π μ ν) : levyProkhorovEDist μ ν ≤ π (diagonal X)ᶜ := by
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
  have hsub : {z : X × X | δ ≤ edist z.1 z.2} ⊆ (diagonal X)ᶜ := fun z hz hzd ↦ by
    rw [mem_ofPred_eq, mem_diagonal_iff.1 hzd, edist_self] at hz
    exact hδ.not_ge (hz.trans zero_le)
  rw [← levyProkhorovEDist_map_inl_inr_isMetricCoupling_edist]
  exact levyProkhorovEDist_map_inl_inr_le_of_isCoupling isMetricCoupling_edist hπ
    ((measure_mono hsub).trans hδ.le)

/-- **Couplings bound the Gromov–Prokhorov distance.** If, for a metric coupling `f`, some coupling
of the measures gives mass at most `δ` to the pairs at cross distance at least `δ`, then the
Gromov–Prokhorov distance is at most `δ`. -/
theorem gromovProkhorovEDist_le_of_isCoupling (hf : IsMetricCoupling f) (hπ : IsCoupling π μ ν)
    (h : π {z | δ ≤ f z.1 z.2} ≤ δ) : gromovProkhorovEDist μ ν ≤ δ :=
  (iInf₂_le f hf).trans (levyProkhorovEDist_map_inl_inr_le_of_isCoupling hf hπ h)

/-- For `0 < p < ∞`, the Gromov–Prokhorov distance is at most `‖f‖_{L^p (π)} ^ (p / (p + 1))` for
every metric coupling `f` and every coupling `π` of the measures, by Markov's inequality. -/
theorem gromovProkhorovEDist_le_eLpNorm_rpow {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (hf : IsMetricCoupling f) (hπ : IsCoupling π μ ν) :
    gromovProkhorovEDist μ ν ≤
      eLpNorm (fun z : X × Y ↦ f z.1 z.2) p π ^ (p.toReal / (p.toReal + 1)) := by
  set r := p.toReal
  have hr : 0 < r := ENNReal.toReal_pos hp₀ hp
  set E := eLpNorm (fun z : X × Y ↦ f z.1 z.2) p π
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
  rcases eq_or_ne ε ∞ with rfl | hεtop
  · exact le_top
  have hε₀ : ε ≠ 0 := (pos_of_gt hε).ne'
  refine gromovProkhorovEDist_le_of_isCoupling hf hπ ?_
  have hεr₀ : ε ^ r ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hε₀) hεtop).ne'
  have hεrtop : ε ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr.le hεtop
  refine (ENNReal.mul_le_mul_iff_right hεr₀ hεrtop).1 ?_
  calc ε ^ r * π {z | ε ≤ f z.1 z.2} ≤ E ^ r := by
        simpa only [eNorm_eq_self] using
          mul_meas_ge_le_pow_eLpNorm' π hp₀ hp ε (f := fun z : X × Y ↦ f z.1 z.2)
    _ = (E ^ (r / (r + 1))) ^ (r + 1) := by
        rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ (by positivity)]
    _ ≤ ε ^ (r + 1) := ENNReal.rpow_le_rpow hε.le (by positivity)
    _ = ε ^ r * ε := by rw [ENNReal.rpow_add _ _ hε₀ hεtop, ENNReal.rpow_one]

/-- The Gromov–Prokhorov distance is at most `‖f‖_{L^∞ (π)}` for every metric coupling `f` and every
coupling `π` of the measures. -/
theorem gromovProkhorovEDist_le_eLpNorm_top (hf : IsMetricCoupling f) (hπ : IsCoupling π μ ν) :
    gromovProkhorovEDist μ ν ≤ eLpNorm (fun z : X × Y ↦ f z.1 z.2) ∞ π := by
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ gromovProkhorovEDist_le_of_isCoupling hf hπ ?_
  replace hε := eLpNormEssSup_le_eLpNorm_top.trans_lt hε
  calc π {z | ε ≤ f z.1 z.2}
      ≤ π {z | eLpNormEssSup (fun z : X × Y ↦ f z.1 z.2) π < ‖f z.1 z.2‖ₑ} :=
        measure_mono fun z (hz : ε ≤ f z.1 z.2) ↦ by
          rw [mem_ofPred_eq, eNorm_eq_self]
          exact hε.trans_le hz
    _ = 0 := meas_eLpNormEssSup_lt
    _ ≤ ε := zero_le

/-- **Comparison with the transportation distance.** For `0 < p < ∞`, the Gromov–Prokhorov
distance is at most `D_p ^ (p / (p + 1))`, where `D_p` is Sturm's transportation distance. -/
theorem gromovProkhorovEDist_le_sturmEDist_rpow {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (μ : Measure X) (ν : Measure Y) :
    gromovProkhorovEDist μ ν ≤ sturmEDist p μ ν ^ (p.toReal / (p.toReal + 1)) := by
  have hq : 0 < p.toReal / (p.toReal + 1) := by
    have := ENNReal.toReal_pos hp₀ hp
    positivity
  rw [← ENNReal.rpow_inv_le_iff hq]
  exact le_sturmEDist fun f hf π hπ ↦ (ENNReal.rpow_inv_le_iff hq).2
    (gromovProkhorovEDist_le_eLpNorm_rpow hp₀ hp hf hπ)

/-- **Comparison with the transportation distance at `p = ∞`.** The Gromov–Prokhorov distance is at
most Sturm's transportation distance `D_∞`. -/
theorem gromovProkhorovEDist_le_sturmEDist_top (μ : Measure X) (ν : Measure Y) :
    gromovProkhorovEDist μ ν ≤ sturmEDist ∞ μ ν :=
  le_sturmEDist fun _ hf _ hπ ↦ gromovProkhorovEDist_le_eLpNorm_top hf hπ

end Coupling

namespace MeasurePreservingIsometry

variable {X Y Z : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y] [PseudoEMetricSpace Z] [MeasurableSpace Z]
  {M : MetricMeasureSpace X} {N : MetricMeasureSpace Y}

/-- Metric-measure spaces related by a measure-preserving isometry are at Gromov–Prokhorov
distance `0`. -/
theorem gromovProkhorovEDist_eq_zero (e : MeasurePreservingIsometry M N) :
    gromovProkhorovEDist M.reference N.reference = 0 := by
  rw [← e.measurePreserving.map_eq]
  exact gromovProkhorovEDist_map_eq_zero e.isometry e.measurePreserving.measurable.aemeasurable

/-- **The Gromov–Prokhorov distance is an isomorphism invariant.** Metric-measure spaces related by
a measure-preserving isometry are at the same Gromov–Prokhorov distance from every measure. -/
theorem gromovProkhorovEDist_left (e : MeasurePreservingIsometry M N) (ρ : Measure Z) :
    gromovProkhorovEDist N.reference ρ = gromovProkhorovEDist M.reference ρ := by
  rw [← e.measurePreserving.map_eq]
  exact gromovProkhorovEDist_map_left e.isometry e.measurePreserving.measurable.aemeasurable ρ

end MeasurePreservingIsometry

/-- A metric-measure space is at the same Gromov–Prokhorov distance as its support from every
measure. -/
theorem MetricMeasureSpace.gromovProkhorovEDist_supportSpace {X Z : Type*} [MetricSpace X]
    [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    [PseudoEMetricSpace Z] [MeasurableSpace Z] (M : MetricMeasureSpace X) (ρ : Measure Z) :
    gromovProkhorovEDist M.supportSpace.reference ρ = gromovProkhorovEDist M.reference ρ :=
  (M.supportInclusion.gromovProkhorovEDist_left ρ).symm

end TauCeti
