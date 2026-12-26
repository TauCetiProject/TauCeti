/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Finite-distance Wasserstein spaces

The Wasserstein distance can be infinite, even between probability measures. This file isolates
the parts on which it is finite and hence defines an ordinary pseudometric:

* `TauCeti.WassersteinComponent p μ₀` consists of the probability measures at finite
  `p`-Wasserstein distance from the anchor `μ₀`;
* `TauCeti.WassersteinSpace p X` consists of the probability measures on `X` with finite
  `p`-moment.

Every pseudoemetric and pseudometric structure below needs `1 ≤ p`, since that is the range in
which the Wasserstein triangle inequality holds; the abstract constructors take it as an explicit
hypothesis and the instances read it off `Fact (1 ≤ p)`. For such `p`, on a standard Borel extended
pseudometric space with measurable ground distance, every anchored component carries the
Wasserstein pseudoemetric, and hence the real-valued Wasserstein pseudometric, because distances
inside a single component are finite. On an ordinary pseudometric space, finite moment about one
point is equivalent to finite Wasserstein distance from the Dirac mass at any point.
Consequently `WassersteinSpace p X` is canonically equivalent, after choosing a point `x₀`, to
the component anchored at `δ_[x₀]`, and it carries the same Wasserstein pseudometric without a
basepoint appearing in its definition. More generally, every finite-moment probability measure
anchors exactly the same carrier; this identification is measurable in both directions and is an
isometry for the Wasserstein pseudometrics.

When moreover the ground space is Polish and its distance separates points, both pseudometrics
are metrics. The measurable structures are the subtype structures inherited from
`ProbabilityMeasure`; no second measurable-space instance is introduced. Identifying these
measurable structures with the Borel sigma algebras of the Wasserstein metrics is a separate
topological result.

Neither carrier exposes its subtype body: elements are built with `TauCeti.WassersteinComponent.mk`
and `TauCeti.WassersteinSpace.mk`, and taken apart with `toProbabilityMeasure` together with
`TauCeti.WassersteinComponent.wassersteinEDist_anchor_ne_top` and
`TauCeti.WassersteinSpace.hasFiniteMoment`. The identification `equivComponent` leaves the
underlying probability measure unchanged, hence is an isometry for the two Wasserstein
pseudometrics and is measurable in both directions.

## Main definitions

* `TauCeti.WassersteinComponent p μ₀` — the finite-distance component of an anchor law;
* `TauCeti.WassersteinSpace p X` — probability laws with finite `p`-moment;
* `TauCeti.WassersteinSpace.equivComponent` — identification with a Dirac-anchored component.
* `TauCeti.WassersteinSpace.isometryEquivComponent` — the isometric form of that identification.
* `TauCeti.WassersteinSpace.measurableEquivComponentOfFiniteMoment` — identification with the
  component of an arbitrary finite-moment anchor;
* `TauCeti.WassersteinSpace.isometryEquivComponentOfFiniteMoment` — its isometric form.

## Main results

* `TauCeti.WassersteinSpace.exists_coe_eq_smul_add_smul` — convexity of `P_p(X)`;
* `TauCeti.WassersteinSpace.sum_mul_wassersteinEDist_rpow_ne_top` — finiteness of weighted
  `p`-Wasserstein costs against finitely many laws of `P_p(X)`;
* `TauCeti.transportCost_norm_sub_sq_div_two_ne_top` — finite quadratic transport cost between
  laws of `P₂(E)`;
* `TauCeti.WassersteinSpace.dist_sq_le_integral` and `TauCeti.WassersteinSpace.dist_sq_eq_integral`
  — the squared distance is the minimal quadratic cost of a coupling, attained by optimal couplings;
* `TauCeti.WassersteinSpace.isOptimalCoupling_of_integral_le_dist_sq` — the converse: a coupling
  of at most that cost is optimal;
* `TauCeti.WassersteinSpace.norm_toLp_sub_eq_dist` — the `L²` norm of the displacement of an
  optimal coupling is the distance.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Chapter 6.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace TauCeti

universe u

variable {X : Type u} {p : ℝ≥0∞}

/-- Probability measures at finite `p`-Wasserstein distance from the anchor `μ₀`.

This is a type synonym for a subtype, so it can carry the Wasserstein topology independently of
the weak topology already present on `ProbabilityMeasure`. Its measurable structure is still the
canonical subtype structure. The subtype body is not exposed: use
`TauCeti.WassersteinComponent.mk` and `TauCeti.WassersteinComponent.toProbabilityMeasure`. -/
def WassersteinComponent [MeasurableSpace X] [PseudoEMetricSpace X]
    (p : ℝ≥0∞) (μ₀ : ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X //
    wassersteinEDist p (μ₀ : Measure X) (μ : Measure X) ≠ ∞}

/-- Probability measures on `X` with finite `p`-moment.

As for `TauCeti.WassersteinComponent`, the subtype body is not exposed: use
`TauCeti.WassersteinSpace.mk` and `TauCeti.WassersteinSpace.toProbabilityMeasure`. -/
def WassersteinSpace (p : ℝ≥0∞) (X : Type u) [MeasurableSpace X] [PseudoEMetricSpace X] :=
  {μ : ProbabilityMeasure X // HasFiniteMoment p (μ : Measure X)}

namespace WassersteinComponent

section Basic

variable [MeasurableSpace X] [PseudoEMetricSpace X] {μ₀ : ProbabilityMeasure X}

/-- The element of the component anchored at `μ₀` given by a probability measure at finite
`p`-Wasserstein distance from `μ₀`. -/
def mk (μ : ProbabilityMeasure X)
    (hμ : wassersteinEDist p (μ₀ : Measure X) (μ : Measure X) ≠ ∞) :
    WassersteinComponent p μ₀ :=
  ⟨μ, hμ⟩

/-- The probability measure underlying an element of a Wasserstein component. -/
@[coe]
def toProbabilityMeasure (μ : WassersteinComponent p μ₀) : ProbabilityMeasure X := μ.val

instance : CoeOut (WassersteinComponent p μ₀) (ProbabilityMeasure X) :=
  ⟨toProbabilityMeasure⟩

/-- The inclusion of a Wasserstein component into probability measures is injective. -/
theorem toProbabilityMeasure_injective :
    Function.Injective (toProbabilityMeasure : WassersteinComponent p μ₀ → ProbabilityMeasure X) :=
  fun _ _ h ↦ Subtype.ext h

/-- Two elements of a Wasserstein component are equal when their probability measures are equal. -/
@[ext]
theorem ext {μ ν : WassersteinComponent p μ₀}
    (h : (μ : ProbabilityMeasure X) = (ν : ProbabilityMeasure X)) : μ = ν :=
  toProbabilityMeasure_injective h

/-- A Wasserstein component inherits the Giry measurable structure from probability measures. -/
instance instMeasurableSpace : MeasurableSpace (WassersteinComponent p μ₀) :=
  inferInstanceAs (MeasurableSpace
    {μ : ProbabilityMeasure X //
      wassersteinEDist p (μ₀ : Measure X) (μ : Measure X) ≠ ∞})

/-- The inclusion of a Wasserstein component into probability measures is measurable. -/
theorem measurable_toProbabilityMeasure :
    Measurable (toProbabilityMeasure : WassersteinComponent p μ₀ → ProbabilityMeasure X) :=
  measurable_subtypeVal

/-- The probability measure underlying `TauCeti.WassersteinComponent.mk μ hμ` is `μ`. -/
@[simp]
theorem coe_mk (μ : ProbabilityMeasure X) (hμ) :
    toProbabilityMeasure (mk (p := p) (μ₀ := μ₀) μ hμ) = μ :=
  (rfl)

/-- A measurably varying family of probability measures in an anchored component gives a
measurable map into that component. -/
theorem measurable_mk {Y : Type*} [MeasurableSpace Y] {f : Y → ProbabilityMeasure X}
    (hf : Measurable f)
    (hmem : ∀ y, wassersteinEDist p (μ₀ : Measure X) (f y : Measure X) ≠ ∞) :
    Measurable fun y ↦ mk (f y) (hmem y) :=
  hf.subtype_mk

/-- Every element of the component anchored at `μ₀` is at finite Wasserstein distance from `μ₀`;
together with `TauCeti.WassersteinComponent.mk` this characterises the elements of the
component. -/
theorem wassersteinEDist_anchor_ne_top (μ : WassersteinComponent p μ₀) :
    wassersteinEDist p (μ₀ : Measure X) ((μ : ProbabilityMeasure X) : Measure X) ≠ ∞ :=
  μ.property

/-- Rebuilding an element of a component from its underlying probability measure and the proof
that it lies at finite distance from the anchor returns the element. -/
@[simp]
theorem mk_coe (μ : WassersteinComponent p μ₀) :
    mk (μ : ProbabilityMeasure X) (wassersteinEDist_anchor_ne_top μ) = μ :=
  (rfl)

end Basic

section PseudoEMetric

variable [MeasurableSpace X] [PseudoEMetricSpace X] [StandardBorelSpace X]
  {μ₀ : ProbabilityMeasure X}

/-- The Wasserstein extended distance equips every anchored finite-distance component with a
pseudoemetric space structure whenever the ground extended distance is measurable and `1 ≤ p`. -/
@[instance_reducible]
def pseudoEMetricSpace
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (hp : 1 ≤ p) :
    PseudoEMetricSpace (WassersteinComponent p μ₀) :=
  PseudoEMetricSpace.ofEDist
    (fun μ ν ↦ wassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X))
    (fun μ ↦ wassersteinEDist_self p ((μ : ProbabilityMeasure X) : Measure X))
    (fun μ ν ↦ wassersteinEDist_comm hd p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X))
    (fun μ ν ρ ↦ wassersteinEDist_triangle hd hp
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X)
      ((ρ : ProbabilityMeasure X) : Measure X))

variable [BorelSpace X] [SecondCountableTopology X] [Fact (1 ≤ p)]

/-- The canonical Wasserstein pseudoemetric on an anchored component when the ground extended
distance is Borel measurable. -/
instance instPseudoEMetricSpace :
    PseudoEMetricSpace (WassersteinComponent p μ₀) :=
  pseudoEMetricSpace measurable_edist Fact.out

/-- The extended distance on a Wasserstein component is the Wasserstein distance of the
underlying probability measures. -/
@[simp]
theorem edist_def (μ ν : WassersteinComponent p μ₀) :
    edist μ ν = wassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) :=
  (rfl)

/-- Any two laws in one anchored Wasserstein component are at finite distance from one another. -/
theorem edist_ne_top (μ ν : WassersteinComponent p μ₀) : edist μ ν ≠ ∞ := by
  rw [edist_def]
  have hμ : wassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) (μ₀ : Measure X) ≠ ∞ := by
    rw [wassersteinEDist_comm measurable_edist]
    exact wassersteinEDist_anchor_ne_top μ
  apply ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hμ, wassersteinEDist_anchor_ne_top ν⟩)
  exact wassersteinEDist_triangle measurable_edist Fact.out
    ((μ : ProbabilityMeasure X) : Measure X) (μ₀ : Measure X)
    ((ν : ProbabilityMeasure X) : Measure X)

/-- Every anchored finite-distance component carries the real-valued Wasserstein
pseudometric. -/
instance instPseudoMetricSpace :
    PseudoMetricSpace (WassersteinComponent p μ₀) :=
  PseudoEMetricSpace.toPseudoMetricSpace edist_ne_top

/-- The distance on a Wasserstein component is the real value of the Wasserstein extended
distance. -/
@[simp]
theorem dist_def (μ ν : WassersteinComponent p μ₀) :
    dist μ ν = (wassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X)).toReal :=
  (rfl)

end PseudoEMetric

section Metric

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [CompleteSpace X] [Fact (1 ≤ p)] {μ₀ : ProbabilityMeasure X}

/-- On a Polish metric ground space, Wasserstein distance separates laws, so every anchored
finite-distance component is a metric space. -/
instance instMetricSpace : MetricSpace (WassersteinComponent p μ₀) where
  toPseudoMetricSpace := inferInstance
  eq_of_dist_eq_zero {μ ν} h := by
    have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
    apply ext
    apply ProbabilityMeasure.toMeasure_injective
    refine eq_of_wassersteinEDist_eq_zero (ne_of_gt (zero_lt_one.trans_le hp)) _ _ ?_
    rw [← edist_def, edist_dist, h]
    simp

end Metric

end WassersteinComponent

namespace WassersteinSpace

section Basic

variable [MeasurableSpace X] [PseudoEMetricSpace X]

/-- The element of `WassersteinSpace p X` given by a probability measure of finite `p`-moment. -/
def mk (μ : ProbabilityMeasure X) (hμ : HasFiniteMoment p (μ : Measure X)) :
    WassersteinSpace p X :=
  ⟨μ, hμ⟩

/-- The probability measure underlying an element of `WassersteinSpace p X`. -/
@[coe]
def toProbabilityMeasure (μ : WassersteinSpace p X) : ProbabilityMeasure X := μ.val

instance : CoeOut (WassersteinSpace p X) (ProbabilityMeasure X) :=
  ⟨toProbabilityMeasure⟩

/-- The inclusion of finite-moment laws into probability measures is injective. -/
theorem toProbabilityMeasure_injective :
    Function.Injective (toProbabilityMeasure : WassersteinSpace p X → ProbabilityMeasure X) :=
  fun _ _ h ↦ Subtype.ext h

/-- Two finite-moment laws are equal when their probability measures are equal. -/
@[ext]
theorem ext {μ ν : WassersteinSpace p X}
    (h : (μ : ProbabilityMeasure X) = (ν : ProbabilityMeasure X)) : μ = ν :=
  toProbabilityMeasure_injective h

/-- `WassersteinSpace p X` inherits the Giry measurable structure from probability measures. -/
instance instMeasurableSpace : MeasurableSpace (WassersteinSpace p X) :=
  inferInstanceAs (MeasurableSpace
    {μ : ProbabilityMeasure X // HasFiniteMoment p (μ : Measure X)})

/-- The inclusion of finite-moment laws into probability measures is measurable. -/
theorem measurable_toProbabilityMeasure :
    Measurable (toProbabilityMeasure : WassersteinSpace p X → ProbabilityMeasure X) :=
  measurable_subtypeVal

/-- The probability measure underlying `TauCeti.WassersteinSpace.mk μ hμ` is `μ`. -/
@[simp]
theorem coe_mk (μ : ProbabilityMeasure X) (hμ) :
    toProbabilityMeasure (mk (p := p) μ hμ) = μ :=
  (rfl)

/-- A measurably varying family of finite-moment probability measures gives a measurable map into
the Wasserstein space. -/
theorem measurable_mk {Y : Type*} [MeasurableSpace Y] {f : Y → ProbabilityMeasure X}
    (hf : Measurable f) (hmem : ∀ y, HasFiniteMoment p (f y : Measure X)) :
    Measurable fun y ↦ mk (f y) (hmem y) :=
  hf.subtype_mk

/-- Every law in `WassersteinSpace p X` has finite `p`-moment; together with
`TauCeti.WassersteinSpace.mk` this characterises its elements. -/
theorem hasFiniteMoment (μ : WassersteinSpace p X) :
    HasFiniteMoment p ((μ : ProbabilityMeasure X) : Measure X) :=
  μ.property

/-- Rebuilding an element of `WassersteinSpace p X` from its underlying probability measure and
its finite `p`-moment returns the element. -/
@[simp]
theorem mk_coe (μ : WassersteinSpace p X) :
    mk (μ : ProbabilityMeasure X) (hasFiniteMoment μ) = μ :=
  (rfl)

/-- The Wasserstein space over an empty ground space is empty: there is no probability measure. -/
theorem isEmpty_of_isEmpty [IsEmpty X] : IsEmpty (WassersteinSpace p X) :=
  ⟨fun μ ↦ (nonempty_of_isProbabilityMeasure ((μ : ProbabilityMeasure X) : Measure X)).elim
    isEmptyElim⟩

end Basic

section MetricGround

variable [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Choosing a basepoint identifies the finite-moment Wasserstein space with the finite-distance
component anchored at its Dirac law. The underlying probability measure is unchanged. -/
def equivComponent (x₀ : X) : WassersteinSpace p X ≃ WassersteinComponent p (diracProba x₀) where
  toFun μ := WassersteinComponent.mk (μ : ProbabilityMeasure X)
    ((hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ _).1
      (hasFiniteMoment μ))
  invFun μ := mk (WassersteinComponent.toProbabilityMeasure μ)
    ((hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ _).2
      (WassersteinComponent.wassersteinEDist_anchor_ne_top μ))
  left_inv _ := ext (rfl)
  right_inv _ := WassersteinComponent.ext (rfl)

/-- The identification `equivComponent` leaves the underlying probability measure unchanged. -/
@[simp]
theorem coe_equivComponent (x₀ : X) (μ : WassersteinSpace p X) :
    WassersteinComponent.toProbabilityMeasure (equivComponent x₀ μ) =
      (μ : ProbabilityMeasure X) :=
  (rfl)

/-- The inverse of `equivComponent` leaves the underlying probability measure unchanged. -/
@[simp]
theorem coe_equivComponent_symm (x₀ : X) (μ : WassersteinComponent p (diracProba x₀)) :
    toProbabilityMeasure ((equivComponent x₀).symm μ) =
      WassersteinComponent.toProbabilityMeasure μ :=
  (rfl)

/-- The identification with a Dirac-anchored component is measurable: it does not change the
underlying probability measure, and both sides carry the subtype measurable structure. -/
theorem measurable_equivComponent (x₀ : X) :
    Measurable (equivComponent (p := p) x₀) :=
  measurable_toProbabilityMeasure.subtype_mk

/-- The inverse of the identification with a Dirac-anchored component is measurable. -/
theorem measurable_equivComponent_symm (x₀ : X) :
    Measurable (equivComponent (p := p) x₀).symm :=
  WassersteinComponent.measurable_toProbabilityMeasure.subtype_mk

end MetricGround

section GeneralAnchor

variable [MeasurableSpace X] [PseudoMetricSpace X] {μ₀ : ProbabilityMeasure X}

/-- A finite-moment anchor identifies the usual finite-moment Wasserstein space with its
finite-distance component. The equivalence leaves the underlying probability measure unchanged,
hence is measurable in both directions: both carriers inherit the measurable structure of
`ProbabilityMeasure`. -/
def measurableEquivComponentOfFiniteMoment
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (hμ₀ : HasFiniteMoment p (μ₀ : Measure X)) :
    WassersteinSpace p X ≃ᵐ WassersteinComponent p μ₀ where
  toFun μ := WassersteinComponent.mk (μ : ProbabilityMeasure X)
    ((hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd hμ₀).mp
      μ.hasFiniteMoment)
  invFun μ := mk (μ : ProbabilityMeasure X)
    ((hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd hμ₀).mpr
      μ.wassersteinEDist_anchor_ne_top)
  left_inv μ := ext <| by
    rw [coe_mk]
    exact WassersteinComponent.coe_mk _ _
  right_inv μ := WassersteinComponent.ext <| by
    rw [WassersteinComponent.coe_mk]
    exact coe_mk _ _
  measurable_toFun := WassersteinComponent.measurable_mk measurable_toProbabilityMeasure _
  measurable_invFun := measurable_mk WassersteinComponent.measurable_toProbabilityMeasure _

/-- The identification with the component of a finite-moment anchor leaves the underlying
probability measure unchanged. -/
@[simp]
theorem coe_measurableEquivComponentOfFiniteMoment
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hμ₀ : HasFiniteMoment p (μ₀ : Measure X)) (μ : WassersteinSpace p X) :
    WassersteinComponent.toProbabilityMeasure
        (measurableEquivComponentOfFiniteMoment hd hμ₀ μ) =
      (μ : ProbabilityMeasure X) :=
  WassersteinComponent.coe_mk _ _

/-- The inverse of the identification with the component of a finite-moment anchor leaves the
underlying probability measure unchanged. -/
@[simp]
theorem coe_measurableEquivComponentOfFiniteMoment_symm
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hμ₀ : HasFiniteMoment p (μ₀ : Measure X)) (μ : WassersteinComponent p μ₀) :
    toProbabilityMeasure ((measurableEquivComponentOfFiniteMoment hd hμ₀).symm μ) =
      WassersteinComponent.toProbabilityMeasure μ :=
  coe_mk _ _

end GeneralAnchor

section PseudoMetric

variable [MeasurableSpace X] [PseudoMetricSpace X]

/-- Two finite-moment laws are at finite Wasserstein distance: this is the general finite-moment
anchor criterion with the source law as the anchor. -/
theorem wassersteinEDist_ne_top
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ ν : WassersteinSpace p X) :
    wassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) ≠ ∞ :=
  (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd
    (hasFiniteMoment μ)).1 (hasFiniteMoment ν)

/-- **`P_p(X)` is convex.** For weights with `a + b = 1`, the mixture `a • μ + b • ν` of two laws
of `P_p(X)` is again a law of `P_p(X)`. -/
theorem exists_coe_eq_smul_add_smul [OpensMeasurableSpace X] {a b : ℝ≥0∞} (hab : a + b = 1)
    (μ ν : WassersteinSpace p X) :
    ∃ ρ : WassersteinSpace p X, ((ρ : ProbabilityMeasure X) : Measure X) =
      a • ((μ : ProbabilityMeasure X) : Measure X) +
        b • ((ν : ProbabilityMeasure X) : Measure X) := by
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.1 (hab ▸ ENNReal.one_ne_top)
  have := Measure.smul_finite ((μ : ProbabilityMeasure X) : Measure X) ha
  have := Measure.smul_finite ((ν : ProbabilityMeasure X) : Measure X) hb
  have hmom :=
    ((hasFiniteMoment μ).smul_measure ha).add_measure ((hasFiniteMoment ν).smul_measure hb)
  exact ⟨mk ((μ : ProbabilityMeasure X).convexComb hab ν)
    (by rwa [ProbabilityMeasure.toMeasure_convexComb]), by simp⟩

open ProbabilityTheory in
/-- **Uniform laws on bounded sets lie in `P_p(X)`.** The normalised restriction `m[|s]` of a
measure `m` to a bounded measurable set `s` of positive, finite measure is a law of `P_p(X)`. It
is carried by `s`, so it has bounded support and is absolutely continuous with respect to `m`. -/
theorem exists_coe_eq_cond [OpensMeasurableSpace X] {m : Measure X} {s : Set X}
    (hs : MeasurableSet s) (hb : Bornology.IsBounded s) (h₀ : m s ≠ 0) (hfin : m s ≠ ∞) :
    ∃ μ : WassersteinSpace p X, ((μ : ProbabilityMeasure X) : Measure X) = m[|s] ∧
      Bornology.IsBounded ((μ : ProbabilityMeasure X) : Measure X).support ∧
      ((μ : ProbabilityMeasure X) : Measure X) ≪ m := by
  obtain ⟨x, -⟩ := nonempty_of_measure_ne_zero h₀
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall x).1 hb
  have hprob : IsProbabilityMeasure m[|s] := cond_isProbabilityMeasure_of_finite h₀ hfin
  have hae : ∀ᵐ y ∂m[|s], y ∈ Metric.closedBall x r :=
    (ae_cond_mem hs).mono fun _ hy ↦ hr hy
  -- The law is carried by `Metric.closedBall x r`, so its distance from `x` is bounded by `r`.
  have hmom : HasFiniteMoment p m[|s] :=
    hasFiniteMoment_def.2 ⟨x, MemLp.of_eNorm_bound (C := ENNReal.ofReal r)
      measurable_edist_right.aestronglyMeasurable ENNReal.ofReal_ne_top
      (hae.mono fun y hy ↦ by
        rw [eNorm_eq_self, edist_comm, edist_dist]
        exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.1 hy))⟩
  have hcoe : ((mk (p := p) ⟨_, hprob⟩ hmom : ProbabilityMeasure X) : Measure X) = m[|s] :=
    (congrArg ProbabilityMeasure.toMeasure (coe_mk _ _)).trans (ProbabilityMeasure.coe_mk _ _)
  refine ⟨mk ⟨_, hprob⟩ hmom, hcoe, ?_, ?_⟩ <;> rw [hcoe]
  exacts [Metric.isBounded_closedBall.subset
    (Measure.support_subset_of_isClosed Metric.isClosed_closedBall hae), cond_absolutelyContinuous]

/-- The weighted `p`-Wasserstein cost against finitely many points of `P_p(X)` is finite at every
point of `P_p(X)`. -/
theorem sum_mul_wassersteinEDist_rpow_ne_top [BorelSpace X] [SecondCountableTopology X]
    {J : Type*} [Fintype J] {w : J → ℝ≥0} (μ : J → WassersteinSpace p X)
    (z : WassersteinSpace p X) :
    ∑ j, (w j : ℝ≥0∞) * wassersteinEDist p ((z : ProbabilityMeasure X) : Measure X)
      ((μ j : ProbabilityMeasure X) : Measure X) ^ p.toReal ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (wassersteinEDist_ne_top measurable_edist _ _))

variable [StandardBorelSpace X]

/-- The Wasserstein extended distance equips finite-moment laws with a pseudoemetric space
structure whenever the ground distance is measurable and `1 ≤ p`. -/
@[instance_reducible]
def pseudoEMetricSpace
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (hp : 1 ≤ p) :
    PseudoEMetricSpace (WassersteinSpace p X) :=
  PseudoEMetricSpace.ofEDist
    (fun μ ν ↦ wassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X))
    (fun μ ↦ wassersteinEDist_self p ((μ : ProbabilityMeasure X) : Measure X))
    (fun μ ν ↦ wassersteinEDist_comm hd p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X))
    (fun μ ν ρ ↦ wassersteinEDist_triangle hd hp
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X)
      ((ρ : ProbabilityMeasure X) : Measure X))

variable [BorelSpace X] [SecondCountableTopology X] [Fact (1 ≤ p)]

/-- The canonical Wasserstein pseudoemetric on finite-moment laws when the ground distance is
Borel measurable. -/
instance instPseudoEMetricSpace : PseudoEMetricSpace (WassersteinSpace p X) :=
  pseudoEMetricSpace measurable_edist Fact.out

/-- The extended distance on finite-moment laws is their Wasserstein distance. -/
@[simp]
theorem edist_def (μ ν : WassersteinSpace p X) :
    edist μ ν = wassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) :=
  (rfl)

/-- Finite-moment laws carry the real-valued Wasserstein pseudometric. -/
instance instPseudoMetricSpace : PseudoMetricSpace (WassersteinSpace p X) :=
  PseudoEMetricSpace.toPseudoMetricSpace fun μ ν ↦ by
    rw [edist_def]
    exact wassersteinEDist_ne_top measurable_edist μ ν

/-- The distance on finite-moment laws is the real value of the Wasserstein extended distance. -/
@[simp]
theorem dist_def (μ ν : WassersteinSpace p X) :
    dist μ ν = (wassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X)).toReal :=
  (rfl)

end PseudoMetric

section EquivMetric

variable [MeasurableSpace X] [PseudoMetricSpace X] [StandardBorelSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fact (1 ≤ p)]

/-- The identification with a Dirac-anchored component preserves the Wasserstein extended
distance, since it does not change the underlying probability measure. -/
theorem edist_equivComponent (x₀ : X) (μ ν : WassersteinSpace p X) :
    edist (equivComponent x₀ μ) (equivComponent x₀ ν) = edist μ ν := by
  rw [WassersteinComponent.edist_def, edist_def, coe_equivComponent, coe_equivComponent]

/-- Choosing a basepoint identifies `WassersteinSpace p X` isometrically with the finite-distance
component anchored at the Dirac law of that basepoint. -/
theorem isometry_equivComponent (x₀ : X) : Isometry (equivComponent (p := p) x₀) :=
  edist_equivComponent x₀

/-- Choosing a basepoint gives an isometric equivalence from `WassersteinSpace p X` to the
finite-distance component anchored at the Dirac law of that basepoint. -/
def isometryEquivComponent (x₀ : X) :
    WassersteinSpace p X ≃ᵢ WassersteinComponent p (diracProba x₀) :=
  ⟨equivComponent x₀, isometry_equivComponent x₀⟩

/-- The identification with a Dirac-anchored component preserves the real-valued Wasserstein
distance. -/
theorem dist_equivComponent (x₀ : X) (μ ν : WassersteinSpace p X) :
    dist (equivComponent x₀ μ) (equivComponent x₀ ν) = dist μ ν :=
  (isometry_equivComponent x₀).dist_eq μ ν

/-- The identification with a finite-moment anchored component preserves the Wasserstein extended
distance. -/
theorem edist_measurableEquivComponentOfFiniteMoment {μ₀ : ProbabilityMeasure X}
    (hμ₀ : HasFiniteMoment p (μ₀ : Measure X)) (μ ν : WassersteinSpace p X) :
    edist (measurableEquivComponentOfFiniteMoment measurable_edist hμ₀ μ)
        (measurableEquivComponentOfFiniteMoment measurable_edist hμ₀ ν) =
      edist μ ν := by
  rw [WassersteinComponent.edist_def, edist_def,
    coe_measurableEquivComponentOfFiniteMoment, coe_measurableEquivComponentOfFiniteMoment]

/-- The identification with a finite-moment anchored component is an isometry. -/
theorem isometry_measurableEquivComponentOfFiniteMoment {μ₀ : ProbabilityMeasure X}
    (hμ₀ : HasFiniteMoment p (μ₀ : Measure X)) :
    Isometry (measurableEquivComponentOfFiniteMoment measurable_edist hμ₀) :=
  edist_measurableEquivComponentOfFiniteMoment hμ₀

/-- A finite-moment anchor gives an isometric equivalence from `P_p(X)` to its finite-distance
component. -/
def isometryEquivComponentOfFiniteMoment {μ₀ : ProbabilityMeasure X}
    (hμ₀ : HasFiniteMoment p (μ₀ : Measure X)) :
    WassersteinSpace p X ≃ᵢ WassersteinComponent p μ₀ :=
  ⟨(measurableEquivComponentOfFiniteMoment measurable_edist hμ₀).toEquiv,
    isometry_measurableEquivComponentOfFiniteMoment hμ₀⟩

/-- The isometric identification with the component of a finite-moment anchor leaves the
underlying probability measure unchanged. -/
@[simp]
theorem coe_isometryEquivComponentOfFiniteMoment {μ₀ : ProbabilityMeasure X}
    (hμ₀ : HasFiniteMoment p (μ₀ : Measure X)) (μ : WassersteinSpace p X) :
    WassersteinComponent.toProbabilityMeasure (isometryEquivComponentOfFiniteMoment hμ₀ μ) =
      (μ : ProbabilityMeasure X) :=
  WassersteinComponent.coe_mk _ _

/-- The inverse of the isometric identification with the component of a finite-moment anchor
leaves the underlying probability measure unchanged. -/
@[simp]
theorem coe_isometryEquivComponentOfFiniteMoment_symm {μ₀ : ProbabilityMeasure X}
    (hμ₀ : HasFiniteMoment p (μ₀ : Measure X)) (μ : WassersteinComponent p μ₀) :
    toProbabilityMeasure ((isometryEquivComponentOfFiniteMoment hμ₀).symm μ) =
      WassersteinComponent.toProbabilityMeasure μ :=
  coe_mk _ _

/-- The finite-moment-anchor identification preserves the real-valued Wasserstein distance. -/
theorem dist_measurableEquivComponentOfFiniteMoment {μ₀ : ProbabilityMeasure X}
    (hμ₀ : HasFiniteMoment p (μ₀ : Measure X)) (μ ν : WassersteinSpace p X) :
    dist (measurableEquivComponentOfFiniteMoment measurable_edist hμ₀ μ)
        (measurableEquivComponentOfFiniteMoment measurable_edist hμ₀ ν) =
      dist μ ν :=
  (isometry_measurableEquivComponentOfFiniteMoment hμ₀).dist_eq μ ν

end EquivMetric

section Metric

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [CompleteSpace X] [Fact (1 ≤ p)]

/-- On a Polish metric ground space, the Wasserstein pseudometric on finite-moment laws is a
metric. -/
instance instMetricSpace : MetricSpace (WassersteinSpace p X) where
  toPseudoMetricSpace := inferInstance
  eq_of_dist_eq_zero {μ ν} h := by
    have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
    apply ext
    apply ProbabilityMeasure.toMeasure_injective
    refine eq_of_wassersteinEDist_eq_zero (ne_of_gt (zero_lt_one.trans_le hp)) _ _ ?_
    rw [← edist_def, edist_dist, h]
    simp

end Metric

end WassersteinSpace

section SecondMoment

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Laws with finite second moment have finite transport cost for `‖x - y‖ ^ 2 / 2`: the cost is
at most `‖x - y‖ ^ 2`, whose transport cost is the square of their finite `2`-Wasserstein
distance. -/
theorem HasFiniteMoment.transportCost_norm_sub_sq_div_two_ne_top
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν) :
    transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (transportCost_mono (c' := fun z : E × E ↦ edist z.1 z.2 ^
    (2 : ℝ≥0∞).toReal) fun z => ?_)
  · rw [← wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      ((hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hμ).1 hν)
  · beta_reduce
    rw [ENNReal.toReal_ofNat, edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (half_le_self (by positivity))

/-- The quadratic transport cost is finite between any two points of Wasserstein space
of order two. -/
theorem transportCost_norm_sub_sq_div_two_ne_top (μ ν : WassersteinSpace 2 E) :
    transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) ≠ ∞ :=
  μ.hasFiniteMoment.transportCost_norm_sub_sq_div_two_ne_top ν.hasFiniteMoment

/-- Probability measures carried almost everywhere by bounded sets have finite transport cost for
`‖x - y‖ ^ 2 / 2`. -/
theorem transportCost_norm_sub_sq_div_two_ne_top_of_ae_mem_of_isBounded
    {μ ν : Measure E} {X Y : Set E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXb : Bornology.IsBounded X) (hYb : Bornology.IsBounded Y)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (hν : ∀ᵐ y ∂ν, y ∈ Y) :
    transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ := by
  exact HasFiniteMoment.transportCost_norm_sub_sq_div_two_ne_top
    (hasFiniteMoment_of_ae_mem_of_isBounded 0 hXb hμ)
    (hasFiniteMoment_of_ae_mem_of_isBounded 0 hYb hν)

/-- Probability measures given by densities on bounded sets have finite transport cost for
`‖x - y‖ ^ 2 / 2`. Neither set need be measurable. -/
theorem transportCost_norm_sub_sq_div_two_ne_top_of_withDensity_isBounded
    {ρ₁ ρ₂ : Measure E} {X Y : Set E} {f g : E → ℝ≥0∞}
    (hXb : Bornology.IsBounded X) (hYb : Bornology.IsBounded Y)
    [IsProbabilityMeasure ((ρ₁.restrict X).withDensity f)]
    [IsProbabilityMeasure ((ρ₂.restrict Y).withDensity g)] :
    transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((ρ₁.restrict X).withDensity f) ((ρ₂.restrict Y).withDensity g) ≠ ∞ :=
  have hae (ρ : Measure E) (S : Set E) (h : E → ℝ≥0∞) :
      ∀ᵐ z ∂(ρ.restrict S).withDensity h, z ∈ closure S :=
    (withDensity_absolutelyContinuous (ρ.restrict S) h).ae_le
      (ae_restrict_of_ae_restrict_of_subset subset_closure
        (ae_restrict_mem isClosed_closure.measurableSet))
  transportCost_norm_sub_sq_div_two_ne_top_of_ae_mem_of_isBounded
    hXb.closure hYb.closure (hae ρ₁ X f) (hae ρ₂ Y g)

variable [CompleteSpace E]

/-- The squared quadratic Wasserstein distance between two laws of `P₂(E)` is at most the
quadratic cost `∫ ‖x - y‖² dπ` of any of their couplings `π`. -/
theorem WassersteinSpace.dist_sq_le_integral {ν₀ ν₁ : WassersteinSpace 2 E}
    {π : Measure (E × E)}
    (hπ : IsCoupling π ((ν₀ : ProbabilityMeasure E) : Measure E)
      ((ν₁ : ProbabilityMeasure E) : Measure E)) :
    dist ν₀ ν₁ ^ 2 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hi := integrable_norm_sub_sq_of_hasFiniteMoment (hπ.fst_eq ▸ ν₀.hasFiniteMoment)
    (hπ.snd_eq ▸ ν₁.hasFiniteMoment)
  have hW := wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero ENNReal.ofNat_ne_top hπ
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hW
  rw [lintegral_edist_sq_eq_ofReal_integral hi, ← WassersteinSpace.edist_def, edist_dist,
    ← ENNReal.ofReal_pow dist_nonneg] at hW
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)).1 hW

/-- An optimal coupling `π` of two laws of `P₂(E)` for the quadratic cost realizes their squared
quadratic Wasserstein distance as its quadratic cost: `dist ν₀ ν₁ ^ 2 = ∫ ‖x - y‖² dπ`. -/
theorem WassersteinSpace.dist_sq_eq_integral {ν₀ ν₁ : WassersteinSpace 2 E}
    {π : Measure (E × E)}
    (hπ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
      ((ν₀ : ProbabilityMeasure E) : Measure E) ((ν₁ : ProbabilityMeasure E) : Measure E)) :
    dist ν₀ ν₁ ^ 2 = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hi := integrable_norm_sub_sq_of_hasFiniteMoment (hπ.fst_eq ▸ ν₀.hasFiniteMoment)
    (hπ.snd_eq ▸ ν₁.hasFiniteMoment)
  have hW := hπ.lintegral_eq
  have hc := wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top ((ν₀ : ProbabilityMeasure E) : Measure E)
    ((ν₁ : ProbabilityMeasure E) : Measure E)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hW hc
  rw [← hc, lintegral_edist_sq_eq_ofReal_integral hi, ← WassersteinSpace.edist_def, edist_dist,
    ← ENNReal.ofReal_pow dist_nonneg] at hW
  exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity)
    (sq_nonneg _)).1 hW).symm

/-- A coupling `π` of two laws of `P₂(E)` whose quadratic cost `∫ ‖x - y‖² dπ` is at most their
squared quadratic Wasserstein distance is an optimal coupling for the quadratic cost. This is the
converse of `TauCeti.WassersteinSpace.dist_sq_eq_integral`. -/
theorem WassersteinSpace.isOptimalCoupling_of_integral_le_dist_sq {ν₀ ν₁ : WassersteinSpace 2 E}
    {π : Measure (E × E)}
    (hπ : IsCoupling π ((ν₀ : ProbabilityMeasure E) : Measure E)
      ((ν₁ : ProbabilityMeasure E) : Measure E))
    (h : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π ≤ dist ν₀ ν₁ ^ 2) :
    IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
      ((ν₀ : ProbabilityMeasure E) : Measure E) ((ν₁ : ProbabilityMeasure E) : Measure E) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hi := integrable_norm_sub_sq_of_hasFiniteMoment (hπ.fst_eq ▸ ν₀.hasFiniteMoment)
    (hπ.snd_eq ▸ ν₁.hasFiniteMoment)
  refine isOptimalCoupling_iff.2 ⟨hπ, fun σ hσ ↦ ?_⟩
  have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  have hiσ := integrable_norm_sub_sq_of_hasFiniteMoment (hσ.fst_eq ▸ ν₀.hasFiniteMoment)
    (hσ.snd_eq ▸ ν₁.hasFiniteMoment)
  simp only [ENNReal.rpow_two]
  rw [lintegral_edist_sq_eq_ofReal_integral hi, lintegral_edist_sq_eq_ofReal_integral hiσ]
  exact ENNReal.ofReal_le_ofReal (h.trans (WassersteinSpace.dist_sq_le_integral hσ))

/-- The `L²(π)` norm of the displacement `(x, y) ↦ y - x` of an optimal coupling `π` of two laws of
`P₂(E)` for the quadratic cost is their quadratic Wasserstein distance. -/
theorem WassersteinSpace.norm_toLp_sub_eq_dist {ν₀ ν₁ : WassersteinSpace 2 E}
    {π : Measure (E × E)}
    (hπ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
      ((ν₀ : ProbabilityMeasure E) : Measure E) ((ν₁ : ProbabilityMeasure E) : Measure E))
    (hd : MemLp (fun z : E × E ↦ z.2 - z.1) 2 π) :
    ‖hd.toLp _‖ = dist ν₀ ν₁ := by
  rw [Lp.norm_toLp, hd.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_sub_rev _ (Prod.fst _),
    ← WassersteinSpace.dist_sq_eq_integral hπ]
  exact Real.pow_rpow_inv_natCast dist_nonneg two_ne_zero

end SecondMoment

end TauCeti
