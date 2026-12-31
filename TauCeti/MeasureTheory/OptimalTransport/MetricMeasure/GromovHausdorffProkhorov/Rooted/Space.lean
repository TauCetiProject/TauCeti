/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Distance
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Separation

/-!
# The rooted Gromov–Hausdorff–Prokhorov space

A rooted compact metric probability space is a compact metric space with a Borel probability measure
and a distinguished point, its root. This file defines the metric space `TauCeti.RootedGHPSpace` of
their classes, two rooted spaces being identified when a measure-preserving isometry maps one whole
carrier onto the other and sends root to root. The root need not lie in the support of the measure,
and the measure need not have full support.

As for the unrooted space `TauCeti.GHPSpace`, a class is represented by a nonempty compact subset of
`ℓ^∞(ℕ, ℝ)`, here with a probability measure and a point. So `TauCeti.RootedGHPSpace` lives in
`Type`, and a rooted compact metric probability space in any universe has a class,
`TauCeti.toRootedGHPSpace X x₀ μ`, through the Kuratowski embedding. Every class `p` is the class of
a chosen space `p.Rep` with the root `p.root` and the probability measure `p.measure`
(`TauCeti.RootedGHPSpace.toRootedGHPSpace_rep`). A quantity defined on this chosen space is computed
on any other presentation `toRootedGHPSpace X x₀ μ` by
`TauCeti.exists_isometryEquiv_rep_toRootedGHPSpace`, once it is known to be invariant under
measure-preserving isometries that send root to root.

## Main definitions

* `TauCeti.RootedGHPSpace`: the space of rooted classes, with its `MetricSpace` instance and its
  Borel σ-algebra.
* `TauCeti.toRootedGHPSpace X x₀ μ`: the class of a rooted compact metric probability space.
* `TauCeti.RootedGHPSpace.Rep`, `TauCeti.RootedGHPSpace.root`, `TauCeti.RootedGHPSpace.measure`: a
  rooted compact metric probability space in a given class.
* `TauCeti.RootedGHPSpace.forgetRoot`: the map to `TauCeti.GHPSpace` that forgets the root.

## Main results

* `TauCeti.toRootedGHPSpace_eq_toRootedGHPSpace_iff`: two rooted spaces have the same class exactly
  when a measure-preserving isometry of one whole carrier onto the other sends root to root.
* `TauCeti.toRootedGHPSpace_eq_of_subsingleton`: all rooted one-point probability spaces have the
  same class.
* `TauCeti.dist_toRootedGHPSpace`: the distance of two classes is the rooted
  Gromov–Hausdorff–Prokhorov distance of the spaces.
* `TauCeti.tendsto_toRootedGHPSpace_iff_tendsto_rootedGHPEDist`: convergence of classes is
  convergence to `0` of the rooted Gromov–Hausdorff–Prokhorov distances of the spaces.
* `TauCeti.RootedGHPSpace.forgetRoot_toRootedGHPSpace`: the class of `(X, x₀, μ)` is sent to the
  unrooted class of `(X, μ)`.
* `TauCeti.isOpenPosMeasure_measure_toRootedGHPSpace_iff`: the measure of the chosen space in the
  class of `(X, x₀, μ)` has full support exactly when `μ` has. Forgetting the root does not change
  this property (`TauCeti.RootedGHPSpace.isOpenPosMeasure_measure_forgetRoot_iff`).
* `TauCeti.RootedGHPSpace.toGHSpace_forgetRoot_eq_iff`: the rooted classes with carrier isometric to
  `X` are the classes of `X` with all its roots and all its probability measures.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Theorem 2.3 (i), p. 4, which is stated there for rooted spaces.
* random-trees-lean v1.0.1, `BGW/MetricMeasure/RootedMeasuredGHSpace.lean`, for the same space in
  its representation.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Topology

universe u v

namespace TauCeti

/-- A representative of a class of rooted compact metric probability spaces: a nonempty compact
subset of `ℓ^∞(ℕ, ℝ)` with a probability measure on its Borel σ-algebra and a distinguished
point. -/
structure RootedGHPRep : Type extends GHPRep where
  /-- The root, a point of the underlying compact set. -/
  root : carrier

/-- Two rooted representatives are identified when a measure-preserving isometry of one whole
carrier onto the other sends root to root. -/
instance RootedGHPRep.setoid : Setoid RootedGHPRep where
  r a b := ∃ e : a.carrier ≃ᵢ b.carrier,
    MeasurePreserving e (a.measure : Measure a.carrier) (b.measure : Measure b.carrier) ∧
      e a.root = b.root
  iseqv := by
    -- Being identified means being at rooted distance zero.
    simp only [← rootedGHPEDist_eq_zero_iff]
    refine ⟨fun _ ↦ rootedGHPEDist_self _ _, fun h ↦ (rootedGHPEDist_comm _ _ _ _).trans h,
      fun {a b c} hab hbc ↦ nonpos_iff_eq_zero.1 ?_⟩
    exact (rootedGHPEDist_triangle _ (b.measure : Measure b.carrier) _ _ b.root _).trans_eq
      (by rw [hab, hbc, add_zero])

/-- Two rooted representatives are equivalent exactly when a measure-preserving isometry of one
whole carrier onto the other sends root to root. -/
theorem RootedGHPRep.equiv_iff {a b : RootedGHPRep} :
    a ≈ b ↔ ∃ e : a.carrier ≃ᵢ b.carrier,
      MeasurePreserving e (a.measure : Measure a.carrier) (b.measure : Measure b.carrier) ∧
        e a.root = b.root :=
  Iff.rfl

/-- The **rooted Gromov–Hausdorff–Prokhorov space**: the classes of rooted compact metric
probability spaces under measure-preserving isometries of one whole carrier onto the other that send
root to root. -/
def RootedGHPSpace : Type :=
  Quotient RootedGHPRep.setoid

/-- The class of the compact metric probability space `(X, μ)` rooted at `x₀`, that is, of the image
of `μ` on the Kuratowski copy of `X` in `ℓ^∞(ℕ, ℝ)`, rooted at the image of `x₀`. The σ-algebra of
`X` is the Borel one, so that the Kuratowski map is measurable and identifies `μ` with its image.
The space `X` is nonempty since it contains `x₀`. -/
def toRootedGHPSpace (X : Type u) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (x₀ : X) (μ : ProbabilityMeasure X) : RootedGHPSpace :=
  haveI : Nonempty X := ⟨x₀⟩
  letI := borel ↥(NonemptyCompacts.kuratowskiEmbedding X)
  haveI : BorelSpace ↥(NonemptyCompacts.kuratowskiEmbedding X) := ⟨rfl⟩
  -- As in `toGHPSpace`, the proof that the image is a probability measure uses `[BorelSpace X]`.
  Quotient.mk _
    { carrier := NonemptyCompacts.kuratowskiEmbedding X
      measure := ⟨(μ : Measure X).map (kuratowskiMap X),
        ((kuratowskiMap X).areMeasuredIsometric_map (μ : Measure X)).isProbabilityMeasure⟩
      root := kuratowskiMap X x₀ }

section Class

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {Y : Type v} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A rooted representative is in the class of `(X, x₀, μ)` exactly when it is at rooted distance
zero from `(X, x₀, μ)`. -/
private theorem mk_eq_toRootedGHPSpace_iff {r : RootedGHPRep} {x₀ : X} {μ : ProbabilityMeasure X} :
    (Quotient.mk _ r : RootedGHPSpace) = toRootedGHPSpace X x₀ μ ↔
      rootedGHPEDist (r.measure : Measure r.carrier) (μ : Measure X) r.root x₀ = 0 := by
  have : Nonempty X := ⟨x₀⟩
  borelize ↥(NonemptyCompacts.kuratowskiEmbedding X)
  have h : ∃ e : X ≃ᵢ NonemptyCompacts.kuratowskiEmbedding X,
      MeasurePreserving e (μ : Measure X) ((μ : Measure X).map (kuratowskiMap X)) ∧
        e x₀ = kuratowskiMap X x₀ :=
    ⟨kuratowskiMap X, (kuratowskiMap X).continuous.measurable.measurePreserving _, rfl⟩
  rw [rootedGHPEDist_congr_right h]
  exact Quotient.eq.trans (RootedGHPRep.equiv_iff.trans rootedGHPEDist_eq_zero_iff.symm)

/-- Two rooted compact metric probability spaces, possibly in different universes, have the same
class exactly when a measure-preserving isometry of one whole carrier onto the other sends root to
root. -/
@[simp]
theorem toRootedGHPSpace_eq_toRootedGHPSpace_iff {x₀ : X} {μ : ProbabilityMeasure X} {y₀ : Y}
    {ν : ProbabilityMeasure Y} :
    toRootedGHPSpace X x₀ μ = toRootedGHPSpace Y y₀ ν ↔
      ∃ e : X ≃ᵢ Y, MeasurePreserving e (μ : Measure X) (ν : Measure Y) ∧ e x₀ = y₀ := by
  obtain ⟨r, hr⟩ := Quotient.exists_rep (toRootedGHPSpace X x₀ μ)
  have h := rootedGHPEDist_eq_zero_iff.1 (mk_eq_toRootedGHPSpace_iff.1 hr)
  rw [← hr]
  exact mk_eq_toRootedGHPSpace_iff.trans (by
    rw [rootedGHPEDist_congr_left h, rootedGHPEDist_eq_zero_iff])

end Class

/-- Any two rooted one-point probability spaces have the same class. -/
theorem toRootedGHPSpace_eq_of_subsingleton {X : Type u} [MetricSpace X] [Subsingleton X]
    [MeasurableSpace X] {Y : Type v} [MetricSpace Y] [Subsingleton Y] [MeasurableSpace Y] (x₀ : X)
    (μ : ProbabilityMeasure X) (y₀ : Y) (ν : ProbabilityMeasure Y) :
    toRootedGHPSpace X x₀ μ = toRootedGHPSpace Y y₀ ν := by
  let _ := uniqueOfSubsingleton x₀
  let _ := uniqueOfSubsingleton y₀
  let e : X ≃ᵢ Y := ⟨.ofUnique X Y, isometry_subsingleton⟩
  exact toRootedGHPSpace_eq_toRootedGHPSpace_iff.2 ⟨e, ⟨e.continuous.measurable,
    (Measure.eq_dirac_of_subsingleton _ y₀).trans (Measure.eq_dirac_of_subsingleton _ y₀).symm⟩,
    Subsingleton.elim _ _⟩

namespace RootedGHPSpace

/-- The carrier of a rooted compact metric probability space in the class `p`. Its root is
`TauCeti.RootedGHPSpace.root p` and its measure is `TauCeti.RootedGHPSpace.measure p`. -/
def Rep (p : RootedGHPSpace) : Type :=
  (Quotient.out p).carrier

variable (p : RootedGHPSpace)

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

/-- The root of the chosen rooted compact metric probability space in the class `p`. -/
def root : p.Rep :=
  (Quotient.out p).root

/-- The probability measure of the chosen rooted compact metric probability space in the class
`p`. -/
def measure : ProbabilityMeasure p.Rep :=
  (Quotient.out p).measure

/-- Every rooted class is the class of its chosen rooted compact metric probability space. In
particular every rooted class is the class of a space in `Type`. -/
@[simp]
theorem toRootedGHPSpace_rep : toRootedGHPSpace p.Rep p.root p.measure = p :=
  (mk_eq_toRootedGHPSpace_iff.2 (rootedGHPEDist_self _ _)).symm.trans (Quotient.out_eq p)

end RootedGHPSpace

section Presentation

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {Y : Type v} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The chosen rooted space in the class of `(X, x₀, μ)` is mapped onto `X` by a measure-preserving
isometry that sends its root to `x₀`. -/
theorem exists_isometryEquiv_rep_toRootedGHPSpace (x₀ : X) (μ : ProbabilityMeasure X) :
    ∃ e : (toRootedGHPSpace X x₀ μ).Rep ≃ᵢ X,
      MeasurePreserving e
          ((toRootedGHPSpace X x₀ μ).measure : Measure (toRootedGHPSpace X x₀ μ).Rep)
          (μ : Measure X) ∧
        e (toRootedGHPSpace X x₀ μ).root = x₀ :=
  toRootedGHPSpace_eq_toRootedGHPSpace_iff.1 (toRootedGHPSpace X x₀ μ).toRootedGHPSpace_rep

/-- The measure of the chosen space in the class of `(X, x₀, μ)` has full support exactly when `μ`
has. -/
@[simp]
theorem isOpenPosMeasure_measure_toRootedGHPSpace_iff (x₀ : X) (μ : ProbabilityMeasure X) :
    ((toRootedGHPSpace X x₀ μ).measure : Measure (toRootedGHPSpace X x₀ μ).Rep).IsOpenPosMeasure ↔
      (μ : Measure X).IsOpenPosMeasure := by
  obtain ⟨e, he, -⟩ := exists_isometryEquiv_rep_toRootedGHPSpace x₀ μ
  have h := areMeasuredIsometric_iff.2 ⟨e, he⟩
  exact ⟨fun _ ↦ h.isOpenPosMeasure, fun _ ↦ h.symm.isOpenPosMeasure⟩

/-- The rooted Gromov–Hausdorff–Prokhorov metric on rooted classes: the rooted distance of the
chosen spaces, which is the rooted distance of any two spaces in the classes
(`TauCeti.dist_toRootedGHPSpace`). -/
@[no_expose] instance : MetricSpace RootedGHPSpace where
  dist p q := rootedGHPDist (p.measure : Measure p.Rep) (q.measure : Measure q.Rep) p.root q.root
  dist_self _ := rootedGHPDist_self _ _
  dist_comm _ _ := rootedGHPDist_comm _ _ _ _
  dist_triangle _ _ _ := rootedGHPDist_triangle (rootedGHPEDist_ne_top (by simp) _ _)
    (rootedGHPEDist_ne_top (by simp) _ _)
  eq_of_dist_eq_zero {p q} h := by
    rw [rootedGHPDist_def, ENNReal.toReal_eq_zero_iff,
      or_iff_left (rootedGHPEDist_ne_top (by simp) _ _), rootedGHPEDist_eq_zero_iff] at h
    simpa only [RootedGHPSpace.toRootedGHPSpace_rep] using
      toRootedGHPSpace_eq_toRootedGHPSpace_iff.2 h

/-- The distance of two rooted classes is the real rooted Gromov–Hausdorff–Prokhorov distance of
their chosen spaces. -/
theorem RootedGHPSpace.dist_def (p q : RootedGHPSpace) :
    dist p q =
      rootedGHPDist (p.measure : Measure p.Rep) (q.measure : Measure q.Rep) p.root q.root :=
  (rfl)

/-- The distance of the classes of two rooted compact metric probability spaces is their real rooted
Gromov–Hausdorff–Prokhorov distance. -/
@[simp]
theorem dist_toRootedGHPSpace (x₀ : X) (μ : ProbabilityMeasure X) (y₀ : Y)
    (ν : ProbabilityMeasure Y) :
    dist (toRootedGHPSpace X x₀ μ) (toRootedGHPSpace Y y₀ ν) =
      rootedGHPDist (μ : Measure X) (ν : Measure Y) x₀ y₀ :=
  (RootedGHPSpace.dist_def _ _).trans <|
    rootedGHPDist_congr (exists_isometryEquiv_rep_toRootedGHPSpace x₀ μ)
      (exists_isometryEquiv_rep_toRootedGHPSpace y₀ ν)

/-- The extended distance of the classes of two rooted compact metric probability spaces is their
rooted Gromov–Hausdorff–Prokhorov distance in `[0, ∞]`. -/
@[simp]
theorem edist_toRootedGHPSpace (x₀ : X) (μ : ProbabilityMeasure X) (y₀ : Y)
    (ν : ProbabilityMeasure Y) :
    edist (toRootedGHPSpace X x₀ μ) (toRootedGHPSpace Y y₀ ν) =
      rootedGHPEDist (μ : Measure X) (ν : Measure Y) x₀ y₀ := by
  rw [edist_dist, dist_toRootedGHPSpace,
    ofReal_rootedGHPDist (rootedGHPEDist_ne_top (by simp) _ _)]

/-- Classes `toRootedGHPSpace (X i) (x i) (μ i)` converge to the class of `(Y, y, ν)` exactly when
the rooted Gromov–Hausdorff–Prokhorov distance of `(X i, x i, μ i)` and `(Y, y, ν)` tends to
`0`. -/
theorem tendsto_toRootedGHPSpace_iff_tendsto_rootedGHPEDist {ι : Type*} {l : Filter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {x : ∀ i, X i}
    {μ : ∀ i, ProbabilityMeasure (X i)} {y : Y} {ν : ProbabilityMeasure Y} :
    Tendsto (fun i ↦ toRootedGHPSpace (X i) (x i) (μ i)) l (𝓝 (toRootedGHPSpace Y y ν)) ↔
      Tendsto (fun i ↦ rootedGHPEDist (μ i : Measure (X i)) (ν : Measure Y) (x i) y) l (𝓝 0) := by
  simp only [tendsto_iff_edist_tendsto_0, edist_toRootedGHPSpace]

end Presentation

namespace RootedGHPSpace

/-- The rooted Gromov–Hausdorff–Prokhorov space has its Borel σ-algebra. So a random rooted compact
metric probability space is a measurable map to it, whose law is a probability measure on it. -/
instance : MeasurableSpace RootedGHPSpace :=
  borel RootedGHPSpace

instance : BorelSpace RootedGHPSpace :=
  ⟨rfl⟩

/-- The unrooted class of the chosen space of a rooted class, which forgets the root. -/
def forgetRoot (p : RootedGHPSpace) : GHPSpace :=
  toGHPSpace p.Rep p.measure

/-- Forgetting the root of a rooted class gives the unrooted class of its chosen space. -/
theorem forgetRoot_def (p : RootedGHPSpace) : p.forgetRoot = toGHPSpace p.Rep p.measure :=
  (rfl)

/-- Forgetting the root of a class does not change whether its measure has full support. -/
@[simp]
theorem isOpenPosMeasure_measure_forgetRoot_iff (p : RootedGHPSpace) :
    (p.forgetRoot.measure : Measure p.forgetRoot.Rep).IsOpenPosMeasure ↔
      (p.measure : Measure p.Rep).IsOpenPosMeasure := by
  rw [forgetRoot_def, ProbabilityMeasure.isOpenPosMeasure_measure_toGHPSpace_iff]

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
  [BorelSpace X]

/-- Forgetting the root sends the class of `(X, x₀, μ)` to the unrooted class of `(X, μ)`. -/
@[simp]
theorem forgetRoot_toRootedGHPSpace (x₀ : X) (μ : ProbabilityMeasure X) :
    (toRootedGHPSpace X x₀ μ).forgetRoot = toGHPSpace X μ := by
  obtain ⟨e, he, -⟩ := exists_isometryEquiv_rep_toRootedGHPSpace x₀ μ
  exact toGHPSpace_eq_toGHPSpace_iff.2 (areMeasuredIsometric_iff.2 ⟨e, he⟩)

/-- A rooted class has a carrier isometric to `X`, that is, the Gromov–Hausdorff class of `X` once
the root and the measure are forgotten, exactly when it is the class of `X` with some root and some
probability measure. -/
theorem toGHSpace_forgetRoot_eq_iff {p : RootedGHPSpace} :
    p.forgetRoot.toGHSpace = GromovHausdorff.toGHSpace X ↔
      ∃ (x₀ : X) (μ : ProbabilityMeasure X), toRootedGHPSpace X x₀ μ = p := by
  constructor
  · rw [forgetRoot_def, ProbabilityMeasure.toGHSpace_toGHPSpace,
      GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv]
    rintro ⟨e⟩
    have h : toRootedGHPSpace p.Rep p.root p.measure =
        toRootedGHPSpace X (e p.root) (p.measure.map e) := by
      rw [toRootedGHPSpace_eq_toRootedGHPSpace_iff, ProbabilityMeasure.toMeasure_map]
      exact ⟨e, e.continuous.measurable.measurePreserving _, rfl⟩
    exact ⟨e p.root, p.measure.map e, h.symm.trans p.toRootedGHPSpace_rep⟩
  · rintro ⟨x₀, μ, rfl⟩
    simp

end RootedGHPSpace

end TauCeti
