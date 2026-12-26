/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Separation
public import TauCeti.Topology.MetricSpace.Kuratowski

import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric.Coupling

/-!
# The Gromov–Hausdorff–Prokhorov space

A compact metric probability space is a nonempty compact metric space with a Borel probability
measure. This file defines the metric space `TauCeti.GHPSpace` of their classes, two spaces being
identified when a measure-preserving isometry maps one whole carrier onto the other
(`TauCeti.AreMeasuredIsometric`). The measure need not have full support, and the points outside
its support belong to the space.

As in Mathlib's `GromovHausdorff.GHSpace`, a class is represented by a nonempty compact subset of
`ℓ^∞(ℕ, ℝ)`, here with a probability measure on it. So `TauCeti.GHPSpace` lives in `Type`, and a
compact metric probability space in any universe has a class, `TauCeti.toGHPSpace X μ`, through the
Kuratowski embedding. Every class `p` is the class of a chosen space `p.Rep` with the probability
measure `p.measure` (`TauCeti.GHPSpace.toGHPSpace_rep`). A quantity defined on this chosen space
is computed on any other presentation `toGHPSpace X μ` by
`MeasureTheory.ProbabilityMeasure.areMeasuredIsometric_measure_toGHPSpace`, once it is known to be
invariant under measured isometries.

## Main definitions

* `TauCeti.GHPSpace`: the space of classes, with its `MetricSpace` instance and its Borel
  σ-algebra.
* `TauCeti.toGHPSpace X μ`: the class of a compact metric probability space.
* `TauCeti.GHPSpace.Rep`, `TauCeti.GHPSpace.measure`: a compact metric probability space in a
  given class.
* `TauCeti.GHPSpace.toGHSpace`: the map to Mathlib's Gromov–Hausdorff space that forgets the
  measure.

## Main results

* `TauCeti.toGHPSpace_eq_toGHPSpace_iff`: two spaces have the same class exactly when they are
  measured-isometric.
* `MeasureTheory.ProbabilityMeasure.dist_toGHPSpace`,
  `MeasureTheory.ProbabilityMeasure.edist_toGHPSpace`: the distance of two classes is the
  Gromov–Hausdorff–Prokhorov distance of any two spaces in them.
* `TauCeti.tendsto_toGHPSpace_iff_tendsto_ghpEDist`: convergence of classes is convergence to `0` of
  the Gromov–Hausdorff–Prokhorov distances of the spaces.
* `MeasureTheory.ProbabilityMeasure.toGHSpace_toGHPSpace`: the class of `(X, μ)` is sent to the
  Gromov–Hausdorff class of `X`.
* `MeasureTheory.ProbabilityMeasure.tendsto_toGHPSpace_convexComb`: mixing a measure with a
  vanishing proportion of other measures on the same space gives classes converging to its class.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Theorem 2.3 (i), p. 4.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781; read in arXiv:0712.3688v2, Theorem 6, p. 39.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Set
open scoped ENNReal Topology lp

universe u v

namespace TauCeti

/-- A representative of a class of compact metric probability spaces: a nonempty compact subset of
`ℓ^∞(ℕ, ℝ)` with a probability measure on its Borel σ-algebra. -/
structure GHPRep : Type where
  /-- The underlying nonempty compact subset of `ℓ^∞(ℕ, ℝ)`. -/
  carrier : NonemptyCompacts ℓ^∞(ℕ, ℝ)
  /-- The probability measure, for the Borel σ-algebra of the carrier. -/
  measure : @ProbabilityMeasure carrier (borel carrier)

namespace GHPRep

/-- The carrier of a representative has its Borel σ-algebra. -/
instance (r : GHPRep) : MeasurableSpace r.carrier :=
  borel r.carrier

instance (r : GHPRep) : BorelSpace r.carrier :=
  ⟨rfl⟩

/-- Two representatives are identified when they are measured-isometric. -/
instance setoid : Setoid GHPRep where
  r a b := AreMeasuredIsometric (a.measure : Measure a.carrier) (b.measure : Measure b.carrier)
  iseqv := ⟨fun _ ↦ .refl _, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

end GHPRep

/-- The **Gromov–Hausdorff–Prokhorov space**: the classes of compact metric probability spaces
under measure-preserving isometries of one whole carrier onto the other. -/
def GHPSpace : Type :=
  Quotient GHPRep.setoid

/-- The class of the compact metric probability space `(X, μ)`, that is, of the image of `μ` on the
Kuratowski copy of `X` in `ℓ^∞(ℕ, ℝ)`. The σ-algebra of `X` is the Borel one, so that the Kuratowski
map is measurable and identifies `μ` with its image. -/
def toGHPSpace (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] (μ : ProbabilityMeasure X) : GHPSpace :=
  letI := borel ↥(NonemptyCompacts.kuratowskiEmbedding X)
  haveI : BorelSpace ↥(NonemptyCompacts.kuratowskiEmbedding X) := ⟨rfl⟩
  -- The pair is `μ.map (kuratowskiMap X)`, with a proof that uses `[BorelSpace X]`. That hypothesis
  -- makes the map measurable; without it `Measure.map` may return an arbitrary Dirac mass.
  Quotient.mk _ ⟨NonemptyCompacts.kuratowskiEmbedding X, (μ : Measure X).map (kuratowskiMap X),
    ((kuratowskiMap X).areMeasuredIsometric_map (μ : Measure X)).isProbabilityMeasure⟩

section Class

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
  [BorelSpace X] {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- A representative is in the class of `(X, μ)` exactly when it is measured-isometric to
`(X, μ)`. -/
private theorem mk_eq_toGHPSpace_iff {r : GHPRep} {μ : ProbabilityMeasure X} :
    (Quotient.mk _ r : GHPSpace) = toGHPSpace X μ ↔
      AreMeasuredIsometric (r.measure : Measure r.carrier) (μ : Measure X) := by
  borelize ↥(NonemptyCompacts.kuratowskiEmbedding X)
  have h := (kuratowskiMap X).areMeasuredIsometric_map (μ : Measure X)
  exact Quotient.eq.trans ⟨fun h' ↦ AreMeasuredIsometric.trans h' h.symm, fun h' ↦ h'.trans h⟩

/-- Two compact metric probability spaces, possibly in different universes, have the same class
exactly when they are measured-isometric. -/
@[simp]
theorem toGHPSpace_eq_toGHPSpace_iff {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} :
    toGHPSpace X μ = toGHPSpace Y ν ↔ AreMeasuredIsometric (μ : Measure X) (ν : Measure Y) := by
  obtain ⟨r, hr⟩ := Quotient.exists_rep (toGHPSpace X μ)
  have h := mk_eq_toGHPSpace_iff.1 hr
  rw [← hr]
  exact mk_eq_toGHPSpace_iff.trans ⟨fun h' ↦ h.symm.trans h', fun h' ↦ h.trans h'⟩

end Class

namespace GHPSpace

/-- The carrier of a compact metric probability space in the class `p`. Its measure is
`TauCeti.GHPSpace.measure p`. -/
def Rep (p : GHPSpace) : Type :=
  (Quotient.out p).carrier

variable (p q : GHPSpace)

@[no_expose] instance : MetricSpace p.Rep :=
  inferInstanceAs (MetricSpace (Quotient.out p).carrier)

instance : CompactSpace p.Rep :=
  inferInstanceAs (CompactSpace (Quotient.out p).carrier)

instance : Nonempty p.Rep :=
  inferInstanceAs (Nonempty (Quotient.out p).carrier)

@[no_expose] instance : MeasurableSpace p.Rep :=
  inferInstanceAs (MeasurableSpace (Quotient.out p).carrier)

instance : BorelSpace p.Rep :=
  inferInstanceAs (BorelSpace (Quotient.out p).carrier)

/-- The probability measure of the chosen compact metric probability space in the class `p`. -/
def measure : ProbabilityMeasure p.Rep :=
  (Quotient.out p).measure

/-- Every class is the class of its chosen compact metric probability space. In particular every
class is the class of a space in `Type`. -/
@[simp]
theorem toGHPSpace_rep : toGHPSpace p.Rep p.measure = p :=
  (mk_eq_toGHPSpace_iff.2 (.refl _)).symm.trans (Quotient.out_eq p)

end GHPSpace

section Presentation

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
  [BorelSpace X] {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- The chosen space in the class of `(X, μ)` is measured-isometric to `(X, μ)`. -/
theorem _root_.MeasureTheory.ProbabilityMeasure.areMeasuredIsometric_measure_toGHPSpace
    (μ : ProbabilityMeasure X) :
    AreMeasuredIsometric ((toGHPSpace X μ).measure : Measure (toGHPSpace X μ).Rep)
      (μ : Measure X) :=
  toGHPSpace_eq_toGHPSpace_iff.1 (toGHPSpace X μ).toGHPSpace_rep

/-- The measure of the chosen space in the class of `(X, μ)` has full support exactly when `μ`
has. -/
@[simp]
theorem _root_.MeasureTheory.ProbabilityMeasure.isOpenPosMeasure_measure_toGHPSpace_iff
    (μ : ProbabilityMeasure X) :
    ((toGHPSpace X μ).measure : Measure (toGHPSpace X μ).Rep).IsOpenPosMeasure ↔
      (μ : Measure X).IsOpenPosMeasure :=
  ⟨fun _ ↦ μ.areMeasuredIsometric_measure_toGHPSpace.isOpenPosMeasure,
    fun _ ↦ μ.areMeasuredIsometric_measure_toGHPSpace.symm.isOpenPosMeasure⟩

/-- The Gromov–Hausdorff–Prokhorov metric on classes: the distance of the chosen spaces, which is
the distance of any two spaces in the classes
(`MeasureTheory.ProbabilityMeasure.dist_toGHPSpace`). -/
@[no_expose] instance : MetricSpace GHPSpace where
  dist p q := ghpDist (p.measure : Measure p.Rep) (q.measure : Measure q.Rep)
  dist_self _ := ghpDist_self _
  dist_comm _ _ := ghpDist_comm _ _
  dist_triangle _ _ _ := ghpDist_triangle (ghpEDist_ne_top (by simp)) (ghpEDist_ne_top (by simp))
  eq_of_dist_eq_zero {p q} h := by
    rw [ghpDist_def, ENNReal.toReal_eq_zero_iff, or_iff_left (ghpEDist_ne_top (by simp)),
      ghpEDist_eq_zero_iff] at h
    simpa only [GHPSpace.toGHPSpace_rep] using toGHPSpace_eq_toGHPSpace_iff.2 h

/-- The distance of two classes is the real Gromov–Hausdorff–Prokhorov distance of their chosen
spaces. -/
theorem GHPSpace.dist_def (p q : GHPSpace) :
    dist p q = ghpDist (p.measure : Measure p.Rep) (q.measure : Measure q.Rep) :=
  (rfl)

/-- The distance of the classes of two compact metric probability spaces is their real
Gromov–Hausdorff–Prokhorov distance. -/
@[simp]
theorem _root_.MeasureTheory.ProbabilityMeasure.dist_toGHPSpace (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) :
    dist (toGHPSpace X μ) (toGHPSpace Y ν) = ghpDist (μ : Measure X) (ν : Measure Y) :=
  (GHPSpace.dist_def _ _).trans <| ghpDist_congr μ.areMeasuredIsometric_measure_toGHPSpace
    ν.areMeasuredIsometric_measure_toGHPSpace

/-- The extended distance of the classes of two compact metric probability spaces is their
Gromov–Hausdorff–Prokhorov distance in `[0, ∞]`. -/
@[simp]
theorem _root_.MeasureTheory.ProbabilityMeasure.edist_toGHPSpace (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) :
    edist (toGHPSpace X μ) (toGHPSpace Y ν) = ghpEDist (μ : Measure X) (ν : Measure Y) := by
  rw [edist_dist, μ.dist_toGHPSpace, ofReal_ghpDist (ghpEDist_ne_top (by simp))]

/-- Classes `toGHPSpace (X i) (μ i)` converge to the class of `(Y, ν)` exactly when the
Gromov–Hausdorff–Prokhorov distance of `μ i` and `ν` tends to `0`. -/
theorem tendsto_toGHPSpace_iff_tendsto_ghpEDist {ι : Type*} {l : Filter ι} {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {μ : ∀ i, ProbabilityMeasure (X i)}
    {ν : ProbabilityMeasure Y} :
    Tendsto (fun i ↦ toGHPSpace (X i) (μ i)) l (𝓝 (toGHPSpace Y ν)) ↔
      Tendsto (fun i ↦ ghpEDist (μ i : Measure (X i)) (ν : Measure Y)) l (𝓝 0) := by
  simp only [tendsto_iff_edist_tendsto_0, ProbabilityMeasure.edist_toGHPSpace]

/-- On a compact metric space, the classes of the mixtures `a i • μ + b i • ρ i` converge to the
class of `μ` when the weights `b i` tend to `0`, whatever the probability measures `ρ i`. -/
theorem _root_.MeasureTheory.ProbabilityMeasure.tendsto_toGHPSpace_convexComb {ι : Type*}
    {l : Filter ι} (μ : ProbabilityMeasure X) (ρ : ι → ProbabilityMeasure X) {a b : ι → ℝ≥0∞}
    (hab : ∀ i, a i + b i = 1) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun i ↦ toGHPSpace X (.convexComb (hab i) μ (ρ i))) l (𝓝 (toGHPSpace X μ)) := by
  refine tendsto_iff_edist_tendsto_0.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hb (fun _ ↦ zero_le) fun i ↦ ?_
  -- Couple the common part `a i • μ` with itself along the diagonal, and the rest arbitrarily.
  have hπ := (Measure.isCoupling_diagonalCoupling (μ : Measure X)).smul_add_smul_left
    (isCoupling_prod (ρ i : Measure X) (μ : Measure X)) (hab i)
  rw [ProbabilityMeasure.edist_toGHPSpace, ProbabilityMeasure.toMeasure_convexComb]
  refine (ghpEDist_le_levyProkhorovEDist _ _).trans
    (hπ.levyProkhorovEDist_le_measure_compl_diagonal.trans ?_)
  rw [add_apply, smul_apply, smul_apply,
    Measure.diagonalCoupling_apply _ measurableSet_diagonal.compl]
  simpa using mul_le_of_le_one_right' prob_le_one

/-- The extended distance of two classes is the Gromov–Hausdorff–Prokhorov distance in `[0, ∞]` of
their chosen spaces. -/
theorem GHPSpace.edist_def (p q : GHPSpace) :
    edist p q = ghpEDist (p.measure : Measure p.Rep) (q.measure : Measure q.Rep) := by
  rw [edist_dist, dist_def, ofReal_ghpDist (ghpEDist_ne_top (by simp))]

end Presentation

namespace GHPSpace

/-- The Gromov–Hausdorff–Prokhorov space has its Borel σ-algebra. So a random compact metric
probability space is a measurable map to it, whose law is a probability measure on it. -/
instance : MeasurableSpace GHPSpace :=
  borel GHPSpace

instance : BorelSpace GHPSpace :=
  ⟨rfl⟩

/-- The Gromov–Hausdorff class of the carrier of a class of compact metric probability spaces,
which forgets the measure. -/
def toGHSpace (p : GHPSpace) : GromovHausdorff.GHSpace :=
  GromovHausdorff.toGHSpace p.Rep

/-- Forgetting the measure of a class gives the Gromov–Hausdorff class of its chosen space. -/
theorem toGHSpace_def (p : GHPSpace) : p.toGHSpace = GromovHausdorff.toGHSpace p.Rep :=
  (rfl)

/-- Forgetting the measure sends the class of `(X, μ)` to the Gromov–Hausdorff class of `X`. -/
@[simp]
theorem _root_.MeasureTheory.ProbabilityMeasure.toGHSpace_toGHPSpace {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    (toGHPSpace X μ).toGHSpace = GromovHausdorff.toGHSpace X :=
  μ.areMeasuredIsometric_measure_toGHPSpace.toGHSpace_eq

end GHPSpace

end TauCeti
