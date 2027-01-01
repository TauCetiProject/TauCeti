/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Distance
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Topology.EMetricSpace.Continuity
import TauCeti.Topology.Instances.ENNReal

/-!
# The rooted Gromov–Hausdorff–Prokhorov distance

A rooted measured space is a space `X` with a measure `μ` and a distinguished point `x₀`, its root,
which need not lie in the support of `μ`. The **rooted Gromov–Hausdorff–Prokhorov distance** between
`(X, x₀, μ)` and `(Y, y₀, ν)` is the infimum, over the metric couplings `f` of `X` and `Y`
(`TauCeti.IsMetricCoupling`), of

`f x₀ y₀ + ghpCost hf μ ν`,

the distance of the two roots plus the Hausdorff edistance of the two whole carriers plus the
Lévy–Prokhorov edistance of the two measures, in the disjoint union `X ⊕ Y` glued by `f`
(Abraham–Delmas–Hoscheit, (6), p. 4). The infimum is taken in `[0, ∞]`; the real distance is its
`toReal`.

* Isometric embeddings, a.e.-measurable, into any common space whose open sets are measurable bound
  the distance (`TauCeti.rootedGHPEDist_le_of_isometry`). For compact spaces whose open sets are
  measurable it is approached by embeddings into compact metric spaces
  (`TauCeti.exists_isometry_of_rootedGHPEDist_lt`).
* It is symmetric (`TauCeti.rootedGHPEDist_comm`) and satisfies the triangle inequality when the
  open sets of the middle space are measurable (`TauCeti.rootedGHPEDist_triangle`).
* Forgetting the roots does not increase it (`TauCeti.ghpEDist_le_rootedGHPEDist`). On one carrier
  it is at most the distance of the roots plus the Lévy–Prokhorov edistance of the measures
  (`TauCeti.rootedGHPEDist_le_edist_add_levyProkhorovEDist`), and between spaces carrying measures
  of equal mass it is at most `3 / 2` times the larger diameter
  (`TauCeti.rootedGHPEDist_le_mul_max_ediam`).
* The radius `⨆ x, edist x₀ x` of a space about its root changes by at most the rooted distance
  (`TauCeti.iSup_edist_le_iSup_edist_add_rootedGHPEDist`), so it is continuous for this distance
  (`Filter.Tendsto.iSup_edist_root`). This computes the distance from a space with a unit mass at
  its root to a one-point space with unit mass
  (`TauCeti.rootedGHPEDist_dirac_dirac_of_subsingleton`).
* Moving the roots increases it by at most the sum of the distances by which they move
  (`MeasureTheory.Measure.rootedGHPEDist_le_edist_add_add_edist`), so it is continuous in the two
  roots (`MeasureTheory.Measure.continuous_rootedGHPEDist`).
* For a given root of `X`, the infimum of the rooted distances over the roots of `Y` is at most
  twice the unrooted distance (`MeasureTheory.Measure.iInf_rootedGHPEDist_le_two_mul_ghpEDist`).
  Every larger bound is reached at a root of `Y` in any given dense set
  (`Dense.exists_mem_rootedGHPEDist_lt`), and twice the unrooted distance itself is reached when `Y`
  is compact and nonempty (`MeasureTheory.Measure.exists_rootedGHPEDist_le_two_mul_ghpEDist`).
* Gluing two spaces with unit masses at any two points bounds their rooted distance
  (`TauCeti.rootedGHPEDist_dirac_dirac_le_add`). From a one-point space to a space with a unit mass
  away from its root, the distance is at least `d + min (d / 2) 1`, where `d` is the distance from
  the root to the atom, when the singletons of the second space are measurable
  (`TauCeti.edist_add_min_le_rootedGHPEDist_dirac_dirac_of_subsingleton`).
* On a space with measurable singletons and one root, the point mass at `p` and the measure that
  moves a mass `t ≤ 1 / 2` from `p` to a point at distance at least `2 * t` are at distance exactly
  `t` (`TauCeti.rootedGHPEDist_dirac_smul_dirac_add_smul_dirac`), as without roots.
* It depends only on the classes of the two spaces under measure-preserving isometries of the whole
  carriers that send root to root, when the open sets of the targets of these isometries are
  measurable (`TauCeti.rootedGHPEDist_congr`).

## Main definitions

* `TauCeti.rootedGHPEDist μ ν x₀ y₀`: the rooted Gromov–Hausdorff–Prokhorov distance in `[0, ∞]`.
* `TauCeti.rootedGHPDist μ ν x₀ y₀`: its real version, `(rootedGHPEDist μ ν x₀ y₀).toReal`.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper
  no. 14; read in arXiv:1202.5464v1: (6), p. 4, for the distance, Lemma 4.1, pp. 6–7, for the
  reduction to metrics on the disjoint union, and Lemma 4.2, pp. 7–8, for the triangle inequality.
  All three are stated there for rooted spaces.
* random-trees-lean v1.0.1, `BGW/MetricMeasure/RootedGHP.lean` and `RootedGHPTriangle.lean`
  (`rootedGHPDistance`, `rootedGHPDistance_triangle`), where the same distance is an infimum over
  common ambient metric spaces with real-valued distances.
-/

public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

universe u v w

namespace TauCeti

variable {X : Type u} {Y : Type v} {Z : Type w}

section PseudoEMetric

variable [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y]
  [PseudoEMetricSpace Z] [MeasurableSpace Z]

/-- The **rooted Gromov–Hausdorff–Prokhorov distance** of `(X, x₀, μ)` and `(Y, y₀, ν)`, in
`[0, ∞]`: the infimum, over all metric couplings `f` of `X` and `Y`, of the cross distance
`f x₀ y₀` of the roots plus the unrooted cost `TauCeti.ghpCost`. -/
def rootedGHPEDist (μ : Measure X) (ν : Measure Y) (x₀ : X) (y₀ : Y) : ℝ≥0∞ :=
  ⨅ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f), f x₀ y₀ + ghpCost hf μ ν

/-- The real **rooted Gromov–Hausdorff–Prokhorov distance**, the `toReal` of
`TauCeti.rootedGHPEDist`. It is `0` when the extended distance is infinite. -/
def rootedGHPDist (μ : Measure X) (ν : Measure Y) (x₀ : X) (y₀ : Y) : ℝ :=
  (rootedGHPEDist μ ν x₀ y₀).toReal

/-- The defining formula for `rootedGHPDist`. -/
theorem rootedGHPDist_def (μ : Measure X) (ν : Measure Y) (x₀ : X) (y₀ : Y) :
    rootedGHPDist μ ν x₀ y₀ = (rootedGHPEDist μ ν x₀ y₀).toReal :=
  (rfl)

/-- The real rooted distance recovers the extended one when the latter is finite. -/
theorem ofReal_rootedGHPDist {μ : Measure X} {ν : Measure Y} {x₀ : X} {y₀ : Y}
    (h : rootedGHPEDist μ ν x₀ y₀ ≠ ∞) :
    ENNReal.ofReal (rootedGHPDist μ ν x₀ y₀) = rootedGHPEDist μ ν x₀ y₀ :=
  ENNReal.ofReal_toReal h

/-- Every metric coupling bounds the rooted distance by the cross distance of the roots plus its
cost. -/
theorem rootedGHPEDist_le_add_ghpCost {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f)
    (μ : Measure X) (ν : Measure Y) (x₀ : X) (y₀ : Y) :
    rootedGHPEDist μ ν x₀ y₀ ≤ f x₀ y₀ + ghpCost hf μ ν :=
  iInf₂_le f hf

/-- Lower bounds on the rooted distance are lower bounds on the rooted costs of all metric
couplings. -/
theorem le_rootedGHPEDist_iff {μ : Measure X} {ν : Measure Y} {x₀ : X} {y₀ : Y} {r : ℝ≥0∞} :
    r ≤ rootedGHPEDist μ ν x₀ y₀ ↔
      ∀ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f), r ≤ f x₀ y₀ + ghpCost hf μ ν :=
  le_iInf₂_iff

/-- The rooted distance is less than `r` exactly when some metric coupling has rooted cost less
than `r`. -/
theorem rootedGHPEDist_lt_iff {μ : Measure X} {ν : Measure Y} {x₀ : X} {y₀ : Y} {r : ℝ≥0∞} :
    rootedGHPEDist μ ν x₀ y₀ < r ↔
      ∃ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f), f x₀ y₀ + ghpCost hf μ ν < r := by
  simp only [rootedGHPEDist, iInf_lt_iff]

/-- **Symmetry.** Exchanging the two rooted measured spaces does not change the distance. -/
theorem rootedGHPEDist_comm (μ : Measure X) (ν : Measure Y) (x₀ : X) (y₀ : Y) :
    rootedGHPEDist μ ν x₀ y₀ = rootedGHPEDist ν μ y₀ x₀ :=
  le_antisymm
    (le_rootedGHPEDist_iff.2 fun g hg ↦
      (rootedGHPEDist_le_add_ghpCost hg.swap μ ν x₀ y₀).trans_eq (by rw [ghpCost_swap hg ν μ]))
    (le_rootedGHPEDist_iff.2 fun f hf ↦
      (rootedGHPEDist_le_add_ghpCost hf.swap ν μ y₀ x₀).trans_eq (by rw [ghpCost_swap hf μ ν]))

/-- **Symmetry** of the real rooted distance. -/
theorem rootedGHPDist_comm (μ : Measure X) (ν : Measure Y) (x₀ : X) (y₀ : Y) :
    rootedGHPDist μ ν x₀ y₀ = rootedGHPDist ν μ y₀ x₀ := by
  rw [rootedGHPDist_def, rootedGHPDist_def, rootedGHPEDist_comm]

/-- **Forgetting the roots** does not increase the distance. -/
theorem ghpEDist_le_rootedGHPEDist (μ : Measure X) (ν : Measure Y) (x₀ : X) (y₀ : Y) :
    ghpEDist μ ν ≤ rootedGHPEDist μ ν x₀ y₀ :=
  le_rootedGHPEDist_iff.2 fun _ hf ↦ (ghpEDist_le_ghpCost hf μ ν).trans le_add_self

/-- **Forgetting the roots** does not increase the real distance, when the rooted distance is
finite. -/
theorem ghpDist_le_rootedGHPDist {μ : Measure X} {ν : Measure Y} {x₀ : X} {y₀ : Y}
    (h : rootedGHPEDist μ ν x₀ y₀ ≠ ∞) : ghpDist μ ν ≤ rootedGHPDist μ ν x₀ y₀ := by
  rw [ghpDist_def, rootedGHPDist_def]
  exact ENNReal.toReal_mono h (ghpEDist_le_rootedGHPEDist μ ν x₀ y₀)

/-- **Common isometric embeddings.** Isometric embeddings `T` and `S` into any common space whose
open sets are measurable bound the rooted distance by the distance of the embedded roots, plus the
Hausdorff edistance of the images, plus the Lévy–Prokhorov edistance of the pushed measures, for
a.e.-measurable `T` and `S`. -/
theorem rootedGHPEDist_le_of_isometry [OpensMeasurableSpace Z] {T : X → Z} {S : Y → Z}
    (hT : Isometry T) (hS : Isometry S) {μ : Measure X} {ν : Measure Y}
    (hTm : AEMeasurable T μ) (hSm : AEMeasurable S ν) (x₀ : X) (y₀ : Y) :
    rootedGHPEDist μ ν x₀ y₀ ≤ edist (T x₀) (S y₀) +
      (hausdorffEDist (range T) (range S) + levyProkhorovEDist (μ.map T) (ν.map S)) :=
  (rootedGHPEDist_le_add_ghpCost (.of_isometry hT hS) μ ν x₀ y₀).trans <|
    add_le_add_right (ghpCost_of_isometry hT hS hTm hSm).le _

/-- **One carrier.** On a single space, the rooted distance is at most the distance of the roots
plus the Lévy–Prokhorov edistance of the measures. -/
theorem rootedGHPEDist_le_edist_add_levyProkhorovEDist (μ ν : Measure X) (x₀ y₀ : X) :
    rootedGHPEDist μ ν x₀ y₀ ≤ edist x₀ y₀ + levyProkhorovEDist μ ν :=
  (rootedGHPEDist_le_add_ghpCost isMetricCoupling_edist μ ν x₀ y₀).trans_eq (by
    rw [ghpCost_isMetricCoupling_edist])

/-- The distance from a rooted measured space to itself vanishes. -/
@[simp]
theorem rootedGHPEDist_self (μ : Measure X) (x₀ : X) : rootedGHPEDist μ μ x₀ x₀ = 0 :=
  nonpos_iff_eq_zero.1 <|
    (rootedGHPEDist_le_edist_add_levyProkhorovEDist μ μ x₀ x₀).trans_eq (by simp)

/-- The real distance from a rooted measured space to itself vanishes. -/
@[simp]
theorem rootedGHPDist_self (μ : Measure X) (x₀ : X) : rootedGHPDist μ μ x₀ x₀ = 0 := by
  rw [rootedGHPDist_def, rootedGHPEDist_self, ENNReal.toReal_zero]

/-- **The diameter bound.** Two rooted spaces carrying measures of equal total mass are at distance
at most `3 / 2` times the larger of their extended diameters: place them at the constant distance
half that diameter. -/
theorem rootedGHPEDist_le_mul_max_ediam {μ : Measure X} {ν : Measure Y} (h : μ univ = ν univ)
    (x₀ : X) (y₀ : Y) :
    rootedGHPEDist μ ν x₀ y₀ ≤ 3 / 2 * max (ediam (univ : Set X)) (ediam (univ : Set Y)) := by
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  set D := max (ediam (univ : Set X)) (ediam (univ : Set Y))
  have hc : 2 * (D / 2) = D := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hX := (le_max_left _ _ : ediam (univ : Set X) ≤ D).trans_eq hc.symm
  have hY := (le_max_right _ _ : ediam (univ : Set Y) ≤ D).trans_eq hc.symm
  calc rootedGHPEDist μ ν x₀ y₀ ≤ D / 2 + 2 * (D / 2) :=
        (rootedGHPEDist_le_add_ghpCost (isMetricCoupling_const hX hY) μ ν x₀ y₀).trans <|
          add_le_add_right (ghpCost_isMetricCoupling_const_le hX hY h) _
    _ = 3 / 2 * D := by simp only [div_eq_mul_inv]; ring

/-- **The triangle inequality.** It holds whenever the open sets of the middle space are
measurable: two metric couplings glue along the middle space, the cross distance of the outer roots
is at most the length of the path through the middle root, and the costs add. -/
theorem rootedGHPEDist_triangle [OpensMeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (ρ : Measure Z) (x₀ : X) (y₀ : Y) (z₀ : Z) :
    rootedGHPEDist μ ρ x₀ z₀ ≤ rootedGHPEDist μ ν x₀ y₀ + rootedGHPEDist ν ρ y₀ z₀ :=
  ENNReal.le_iInf₂_add_iInf₂ fun _ hf _ hg ↦
    (rootedGHPEDist_le_add_ghpCost (hf.comp hg) μ ρ x₀ z₀).trans <|
      (add_le_add (iInf_le _ y₀) (ghpCost_comp_le hf hg μ ν ρ)).trans_eq (add_add_add_comm _ _ _ _)

/-- **The triangle inequality** for the real rooted distance, when the two distances on the right
are finite. -/
theorem rootedGHPDist_triangle [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {x₀ : X} {y₀ : Y} {z₀ : Z} (hμν : rootedGHPEDist μ ν x₀ y₀ ≠ ∞)
    (hνρ : rootedGHPEDist ν ρ y₀ z₀ ≠ ∞) :
    rootedGHPDist μ ρ x₀ z₀ ≤ rootedGHPDist μ ν x₀ y₀ + rootedGHPDist ν ρ y₀ z₀ :=
  ENNReal.toReal_le_add (rootedGHPEDist_triangle μ ν ρ x₀ y₀ z₀) hμν hνρ

/-- **Moving the roots.** Moving the two roots increases the rooted distance by at most the sum of
the distances by which they move. -/
theorem _root_.MeasureTheory.Measure.rootedGHPEDist_le_edist_add_add_edist (μ : Measure X)
    (ν : Measure Y) (x₀ x₁ : X) (y₀ y₁ : Y) :
    rootedGHPEDist μ ν x₀ y₀ ≤ edist x₀ x₁ + rootedGHPEDist μ ν x₁ y₁ + edist y₁ y₀ := by
  simp only [rootedGHPEDist, ENNReal.add_iInf, ENNReal.iInf_add]
  refine le_iInf₂ fun f hf ↦ (rootedGHPEDist_le_add_ghpCost hf μ ν x₀ y₀).trans ?_
  calc f x₀ y₀ + ghpCost hf μ ν
      ≤ edist x₀ x₁ + f x₁ y₁ + edist y₁ y₀ + ghpCost hf μ ν := by
        gcongr
        exact hf.le_edist_add_add_edist x₀ x₁ y₀ y₁
    _ = edist x₀ x₁ + (f x₁ y₁ + ghpCost hf μ ν) + edist y₁ y₀ := by ring

/-- For two fixed measured spaces, the rooted distance depends continuously on the two roots. -/
theorem _root_.MeasureTheory.Measure.continuous_rootedGHPEDist (μ : Measure X) (ν : Measure Y) :
    Continuous fun z : X × Y ↦ rootedGHPEDist μ ν z.1 z.2 :=
  continuous_of_le_edist_add_add_edist (μ.rootedGHPEDist_le_edist_add_add_edist ν)

/-- **Choosing a root.** Whatever the root `x₀` of `X`, the infimum of the rooted distances over the
roots of `Y` is at most twice the unrooted distance; it is at least the unrooted distance by
`TauCeti.ghpEDist_le_rootedGHPEDist`. If `Y` is empty, both sides are `∞`. -/
theorem _root_.MeasureTheory.Measure.iInf_rootedGHPEDist_le_two_mul_ghpEDist (μ : Measure X)
    (ν : Measure Y) (x₀ : X) : ⨅ y₀, rootedGHPEDist μ ν x₀ y₀ ≤ 2 * ghpEDist μ ν := by
  rw [← ENNReal.div_le_iff' two_ne_zero ENNReal.ofNat_ne_top, le_ghpEDist_iff]
  intro f hf
  rw [ENNReal.div_le_iff' two_ne_zero ENNReal.ofNat_ne_top]
  calc ⨅ y₀, rootedGHPEDist μ ν x₀ y₀
      ≤ ⨅ y₀, (f x₀ y₀ + ghpCost hf μ ν) :=
        iInf_mono fun y₀ ↦ rootedGHPEDist_le_add_ghpCost hf μ ν x₀ y₀
    _ = (⨅ y₀, f x₀ y₀) + ghpCost hf μ ν := ENNReal.iInf_add.symm
    _ ≤ 2 * ghpCost hf μ ν := by
        rw [two_mul]
        gcongr
        exact hf.iInf_right_le_ghpCost μ ν x₀

/-- **Choosing a root in a dense set.** If twice the unrooted distance is less than `r`, then, given
the root `x₀` of `X`, the root of `Y` can be chosen in any dense set so that the rooted distance is
less than `r`. For instance, in a separable space `Y`, countably many roots suffice for all `X`,
`x₀` and `r`. -/
theorem _root_.Dense.exists_mem_rootedGHPEDist_lt {s : Set Y} (hs : Dense s) {μ : Measure X}
    {ν : Measure Y} {r : ℝ≥0∞} (h : 2 * ghpEDist μ ν < r) (x₀ : X) :
    ∃ y₀ ∈ s, rootedGHPEDist μ ν x₀ y₀ < r :=
  hs.exists_mem_open
    (isOpen_lt ((μ.continuous_rootedGHPEDist ν).comp (.prodMk_right x₀)) continuous_const)
    (iInf_lt_iff.1 ((μ.iInf_rootedGHPEDist_le_two_mul_ghpEDist ν x₀).trans_lt h))

/-- **Choosing a root in a compact space.** If `Y` is compact and nonempty then, whatever the root
`x₀` of `X`, some root of `Y` gives a rooted distance at most twice the unrooted one. -/
theorem _root_.MeasureTheory.Measure.exists_rootedGHPEDist_le_two_mul_ghpEDist [CompactSpace Y]
    [Nonempty Y] (μ : Measure X) (ν : Measure Y) (x₀ : X) :
    ∃ y₀, rootedGHPEDist μ ν x₀ y₀ ≤ 2 * ghpEDist μ ν := by
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((μ.continuous_rootedGHPEDist ν).comp (.prodMk_right x₀)).continuousOn
  exact ⟨y₀, (le_iInf fun y ↦ hy₀ (mem_univ y)).trans
    (μ.iInf_rootedGHPEDist_le_two_mul_ghpEDist ν x₀)⟩

/-- **The radius about the root is `1`-Lipschitz.** The radius of `Y` about its root exceeds that of
`X` by at most the rooted distance, whatever the measures. -/
theorem iSup_edist_le_iSup_edist_add_rootedGHPEDist (μ : Measure X) (ν : Measure Y) (x₀ : X)
    (y₀ : Y) :
    ⨆ y, edist y₀ y ≤ (⨆ x, edist x₀ x) + rootedGHPEDist μ ν x₀ y₀ := by
  simp only [rootedGHPEDist, ENNReal.add_iInf]
  refine le_iInf₂ fun f hf ↦ iSup_le fun y ↦ ?_
  refine le_trans ?_ (add_le_add_right (add_le_add_right (hf.iInf_left_le_ghpCost μ ν y) _) _)
  simp only [ENNReal.add_iInf]
  refine le_iInf fun x ↦ (hf.edist_right_le x₀ y₀ y).trans ?_
  rw [add_left_comm]
  gcongr
  exact (hf.le_edist_add_left x₀ x y).trans (add_le_add_left (le_iSup (edist x₀) x) _)

/-- **Convergence of the radii.** If rooted measured spaces converge to a rooted measured space `Y`
for the rooted distance, their radii about their roots converge to that of `Y`, whatever the
measures. The radii may be infinite. -/
theorem _root_.Filter.Tendsto.iSup_edist_root {ι : Type*} {l : Filter ι} {X : ι → Type*}
    [∀ i, PseudoEMetricSpace (X i)] [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    {ν : Measure Y} {x : ∀ i, X i} {y : Y}
    (h : Tendsto (fun i ↦ rootedGHPEDist (μ i) ν (x i) y) l (𝓝 0)) :
    Tendsto (fun i ↦ ⨆ z, edist (x i) z) l (𝓝 (⨆ z, edist y z)) := by
  refine tendsto_of_le_add_of_le_add h (.of_forall fun i ↦ ?_) (.of_forall fun i ↦
    iSup_edist_le_iSup_edist_add_rootedGHPEDist (μ i) ν (x i) y)
  rw [rootedGHPEDist_comm]
  exact iSup_edist_le_iSup_edist_add_rootedGHPEDist ν (μ i) y (x i)

/-- **Gluing two spaces with unit masses.** Two rooted spaces with unit masses at `x` and `y` are at
rooted distance at most the cost of gluing them at any points `a : X` and `b : Y`: the length of the
path between the roots through the glued point, plus the larger of the radii about `a` and `b`, plus
the smaller of `1` and the length of the path between the atoms through the glued point. -/
theorem rootedGHPEDist_dirac_dirac_le_add (x x₀ a : X) (y y₀ b : Y) :
    rootedGHPEDist (.dirac x) (.dirac y) x₀ y₀ ≤ edist a x₀ + edist b y₀ +
      (max (⨆ w, edist a w) (⨆ w, edist b w) + min (edist a x + edist b y) 1) := by
  refine (rootedGHPEDist_le_add_ghpCost (isMetricCoupling_edist_add_edist a b) _ _ x₀ y₀).trans ?_
  grw [ghpCost_dirac_dirac_le, IsMetricCoupling.hausdorffEDist_range_inl_inr]
  gcongr with w w
  · exact iInf_le_of_le b (by simp)
  · exact iInf_le_of_le a (by simp)

/-- **Unit masses at the roots.** Two spaces carrying unit masses at their roots are at rooted
distance at most the larger of their radii about the roots: glue them at the roots. -/
theorem rootedGHPEDist_dirac_dirac_le (x₀ : X) (y₀ : Y) :
    rootedGHPEDist (.dirac x₀) (.dirac y₀) x₀ y₀ ≤ max (⨆ x, edist x₀ x) (⨆ y, edist y₀ y) := by
  simpa using rootedGHPEDist_dirac_dirac_le_add x₀ x₀ x₀ y₀ y₀ y₀

/-- **The distance from a rooted point.** The rooted distance from a one-point probability space to
a space `Y` with a unit mass at its root is the radius of `Y` about the root. -/
theorem rootedGHPEDist_dirac_dirac_of_subsingleton [Subsingleton X] (x₀ : X) (y₀ : Y) :
    rootedGHPEDist (.dirac x₀) (.dirac y₀) x₀ y₀ = ⨆ y, edist y₀ y := by
  have hX : ⨆ x, edist x₀ x = 0 := by simp [Subsingleton.elim _ x₀]
  refine le_antisymm ?_ ?_
  · simpa [hX] using rootedGHPEDist_dirac_dirac_le x₀ y₀
  · simpa [hX] using
      iSup_edist_le_iSup_edist_add_rootedGHPEDist (Measure.dirac x₀) (.dirac y₀) x₀ y₀

/-- **A root away from the atom.** The rooted distance from a one-point space with a unit mass to a
space rooted at `y₀` with a unit mass at `y` is at least `d + min (d / 2) 1`, where `d` is the
distance from `y₀` to `y`. Singletons of `Y` are assumed measurable: for the trivial σ-algebra on
two points at distance `1`, the two unit masses agree and the rooted distance is `1`. -/
theorem edist_add_min_le_rootedGHPEDist_dirac_dirac_of_subsingleton [Subsingleton X]
    [MeasurableSingletonClass Y] (x x₀ : X) (y y₀ : Y) :
    edist y₀ y + min (edist y₀ y / 2) 1 ≤ rootedGHPEDist (.dirac x) (.dirac y) x₀ y₀ := by
  refine le_rootedGHPEDist_iff.2 fun f hf ↦ ?_
  obtain rfl := Subsingleton.elim x x₀
  rw [ghpCost_dirac_dirac, hf.hausdorffEDist_range_inl_inr]
  have hsup (w : Y) : f x w ≤ max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) := by
    simp only [ciInf_subsingleton x]
    exact (le_iSup (f x) w).trans (le_max_right _ _)
  set H := max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y)
  have hd : edist y₀ y ≤ f x y₀ + f x y := hf.edist_right_le x y₀ y
  rcases le_total 1 (f x y) with h | h
  · rw [min_eq_right h, ← add_assoc]
    exact add_le_add (hd.trans (by gcongr; exact hsup y)) (min_le_right _ _)
  · have hH : edist y₀ y / 2 ≤ H :=
      ENNReal.div_le_of_le_mul ((hd.trans (add_le_add (hsup y₀) (hsup y))).trans_eq
        (mul_two H).symm)
    rw [min_eq_left h, add_comm H, ← add_assoc]
    exact add_le_add hd ((min_le_left _ _).trans hH)

/-- **Moving a small mass far away.** On a space with measurable singletons, if `s + t = 1` with
`t ≤ s`, and `q` is at distance at least `2 * t` from `p`, then the point mass at `p` and the
measure with masses `s` at `p` and `t` at `q`, with the same root `x₀`, are at rooted distance
exactly `t`. The value depends neither on the root nor on the distance of `p` and `q`. -/
theorem rootedGHPEDist_dirac_smul_dirac_add_smul_dirac [MeasurableSingletonClass X] {p q : X}
    {s t : ℝ≥0∞} (hst : s + t = 1) (hts : t ≤ s) (hpq : 2 * t ≤ edist p q) (x₀ : X) :
    rootedGHPEDist (Measure.dirac p) (s • Measure.dirac p + t • Measure.dirac q) x₀ x₀ = t := by
  refine le_antisymm ((rootedGHPEDist_le_edist_add_levyProkhorovEDist _ _ _ _).trans ?_)
    ((ghpEDist_dirac_smul_dirac_add_smul_dirac hst hts hpq).symm.trans_le
      (ghpEDist_le_rootedGHPEDist _ _ _ _))
  rw [edist_self, zero_add, levyProkhorovEDist_comm]
  exact Measure.levyProkhorovEDist_smul_add_smul_le (by simp) (by simp) hst

end PseudoEMetric

section PseudoMetric

variable [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- Bounded rooted spaces carrying measures of equal total mass, such as rooted compact metric
probability spaces, are at finite distance. -/
theorem rootedGHPEDist_ne_top [BoundedSpace X] [BoundedSpace Y] {μ : Measure X} {ν : Measure Y}
    (h : μ univ = ν univ) (x₀ : X) (y₀ : Y) : rootedGHPEDist μ ν x₀ y₀ ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness)
    (max_ne_top BoundedSpace.bounded_univ.ediam_ne_top BoundedSpace.bounded_univ.ediam_ne_top))
    (rootedGHPEDist_le_mul_max_ediam h x₀ y₀)

/-- **One carrier.** On a single space, the real rooted distance is at most the distance of the
roots plus the real Lévy–Prokhorov distance of the measures, when the Lévy–Prokhorov edistance is
finite, for instance for finite measures. -/
theorem rootedGHPDist_le_dist_add_levyProkhorovDist {μ ν : Measure X}
    (h : levyProkhorovEDist μ ν ≠ ∞) (x₀ y₀ : X) :
    rootedGHPDist μ ν x₀ y₀ ≤ dist x₀ y₀ + levyProkhorovDist μ ν := by
  rw [rootedGHPDist_def, dist_edist, levyProkhorovDist]
  exact ENNReal.toReal_le_add (rootedGHPEDist_le_edist_add_levyProkhorovEDist μ ν x₀ y₀)
    (edist_ne_top x₀ y₀) h

/-- **Compact common spaces approach the rooted distance.** For compact spaces whose open sets are
measurable, every bound `r` above the rooted distance is beaten by isometric embeddings into some
compact metric space with its Borel σ-algebra, in the universe of the two carriers. -/
theorem exists_isometry_of_rootedGHPEDist_lt [CompactSpace X] [OpensMeasurableSpace X]
    [CompactSpace Y] [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {x₀ : X} {y₀ : Y}
    {r : ℝ≥0∞} (h : rootedGHPEDist μ ν x₀ y₀ < r) :
    ∃ (W : Type (max u v)) (_ : MetricSpace W) (_ : CompactSpace W) (_ : MeasurableSpace W)
      (_ : BorelSpace W) (T : X → W) (S : Y → W), Isometry T ∧ Isometry S ∧
      edist (T x₀) (S y₀) +
        (hausdorffEDist (range T) (range S) + levyProkhorovEDist (μ.map T) (ν.map S)) < r := by
  obtain ⟨f, hf, hlt⟩ := rootedGHPEDist_lt_iff.1 h
  have hcost : ghpCost hf μ ν ≠ ∞ := (le_add_self.trans_lt hlt).ne_top
  obtain ⟨W, _, _, _, _, T, S, hT, hS, hTS, hle⟩ :=
    exists_compact_realization hf (hf.ne_top_of_ghpCost_ne_top hcost) μ ν
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, T, S, hT, hS,
    (add_le_add (hTS x₀ y₀).le hle.le).trans_lt hlt⟩

end PseudoMetric

section Invariance

variable {X' Y' : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace X']
  [MeasurableSpace X'] [PseudoEMetricSpace Y] [MeasurableSpace Y] [PseudoEMetricSpace Y']
  [MeasurableSpace Y']

/-- **Isometric rooted spaces are at distance zero.** An isometry `e` of the whole carriers pushing
`μ` to `ν` puts the space rooted at `x₀` at rooted distance `0` from the space rooted at `e x₀`. -/
theorem _root_.IsometryEquiv.rootedGHPEDist_eq_zero (e : X ≃ᵢ Y) {μ : Measure X} {ν : Measure Y}
    (he : MeasurePreserving e μ ν) (x₀ : X) : rootedGHPEDist μ ν x₀ (e x₀) = 0 :=
  nonpos_iff_eq_zero.1 <| (rootedGHPEDist_le_add_ghpCost
    (.of_isometry e.isometry isometry_id) μ ν x₀ (e x₀)).trans_eq (by simp [e.ghpCost_eq_zero he])

/-- **Invariance in the first space.** The rooted distance to any rooted measured space does not
change along a measure-preserving isometry of the whole carriers sending root to root, when the open
sets of its target are measurable. -/
theorem rootedGHPEDist_congr_left [OpensMeasurableSpace X'] {μ : Measure X} {μ' : Measure X'}
    {x₀ : X} {x₀' : X'} (h : ∃ e : X ≃ᵢ X', MeasurePreserving e μ μ' ∧ e x₀ = x₀')
    (ρ : Measure Y) (y₀ : Y) :
    rootedGHPEDist μ ρ x₀ y₀ = rootedGHPEDist μ' ρ x₀' y₀ := by
  obtain ⟨e, he, rfl⟩ := h
  have : OpensMeasurableSpace X :=
    e.isometry.isUniformInducing.isInducing.opensMeasurableSpace he.measurable
  have h0 := e.rootedGHPEDist_eq_zero he x₀
  refine le_antisymm ?_ ?_
  · calc rootedGHPEDist μ ρ x₀ y₀
        ≤ rootedGHPEDist μ μ' x₀ (e x₀) + rootedGHPEDist μ' ρ (e x₀) y₀ :=
          rootedGHPEDist_triangle _ _ _ _ _ _
      _ = rootedGHPEDist μ' ρ (e x₀) y₀ := by rw [h0, zero_add]
  · calc rootedGHPEDist μ' ρ (e x₀) y₀
        ≤ rootedGHPEDist μ' μ (e x₀) x₀ + rootedGHPEDist μ ρ x₀ y₀ :=
          rootedGHPEDist_triangle _ _ _ _ _ _
      _ = rootedGHPEDist μ ρ x₀ y₀ := by rw [rootedGHPEDist_comm, h0, zero_add]

/-- **Invariance in the second space.** The rooted distance from any rooted measured space does not
change along a measure-preserving isometry of the whole carriers sending root to root, when the open
sets of its target are measurable. -/
theorem rootedGHPEDist_congr_right [OpensMeasurableSpace Y'] {ν : Measure Y} {ν' : Measure Y'}
    {y₀ : Y} {y₀' : Y'} (h : ∃ e : Y ≃ᵢ Y', MeasurePreserving e ν ν' ∧ e y₀ = y₀')
    (ρ : Measure X) (x₀ : X) :
    rootedGHPEDist ρ ν x₀ y₀ = rootedGHPEDist ρ ν' x₀ y₀' := by
  rw [rootedGHPEDist_comm, rootedGHPEDist_congr_left h, rootedGHPEDist_comm]

/-- **Invariance.** The rooted distance only depends on the classes of the two rooted spaces under
measure-preserving isometries of the whole carriers sending root to root, when the open sets of the
targets of these isometries are measurable. The spaces of a class may lie in different universes. -/
theorem rootedGHPEDist_congr [OpensMeasurableSpace X'] [OpensMeasurableSpace Y'] {μ : Measure X}
    {μ' : Measure X'} {ν : Measure Y} {ν' : Measure Y'} {x₀ : X} {x₀' : X'} {y₀ : Y} {y₀' : Y'}
    (hX : ∃ e : X ≃ᵢ X', MeasurePreserving e μ μ' ∧ e x₀ = x₀')
    (hY : ∃ e : Y ≃ᵢ Y', MeasurePreserving e ν ν' ∧ e y₀ = y₀') :
    rootedGHPEDist μ ν x₀ y₀ = rootedGHPEDist μ' ν' x₀' y₀' :=
  (rootedGHPEDist_congr_left hX ν y₀).trans (rootedGHPEDist_congr_right hY μ' x₀')

/-- **Invariance** of the real rooted distance, when the open sets of the targets of the two
isometries are measurable. -/
theorem rootedGHPDist_congr [OpensMeasurableSpace X'] [OpensMeasurableSpace Y'] {μ : Measure X}
    {μ' : Measure X'} {ν : Measure Y} {ν' : Measure Y'} {x₀ : X} {x₀' : X'} {y₀ : Y} {y₀' : Y'}
    (hX : ∃ e : X ≃ᵢ X', MeasurePreserving e μ μ' ∧ e x₀ = x₀')
    (hY : ∃ e : Y ≃ᵢ Y', MeasurePreserving e ν ν' ∧ e y₀ = y₀') :
    rootedGHPDist μ ν x₀ y₀ = rootedGHPDist μ' ν' x₀' y₀' := by
  rw [rootedGHPDist_def, rootedGHPDist_def, rootedGHPEDist_congr hX hY]

end Invariance

end TauCeti
