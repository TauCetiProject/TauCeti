/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Convex.SupportFunction
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Probability.RandomClosedSet.Selection.Basic

/-!
# Integrable selections and the selection expectation

Let `X : Ω → Set E` be a set-valued map on a measure space `(Ω, P)` with values in a real normed
space `E`. An *integrable selection* of `X` is an integrable map `ξ : Ω → E` with `ξ ω ∈ X ω` for
`P`-almost every `ω` (`MeasureTheory.Measure.integrableSelections`). The map is *integrably
bounded* when the lower integral of `ω ↦ sup_{x ∈ X ω} ‖x‖` is finite
(`MeasureTheory.Measure.IsIntegrablyBounded`). The *selection expectation* (or Aumann
expectation) of `X` is the closure of the set of means of its integrable selections
(`MeasureTheory.Measure.selectionExpectation`). For a random closed set this is the standard
notion of expectation of a random set.

The first part of the file needs no measurability of `X`:

* the integrable selections are monotone in `X`, depend only on the almost-everywhere class of
  `X`, are *decomposable* (gluing two selections along a measurable set gives a selection), and
  form a convex set when `X` is almost surely convex;
* for an integrably bounded map, the integrable selections are exactly the almost-everywhere
  strongly measurable almost-sure selections, and the selection expectation lies in the closed
  ball whose radius is the integral of the bound, so it is compact in a proper space;
* the selection expectation is convex when `X` is almost surely convex; for a probability
  measure on a complete space, it lies in the closed convex hull of any set containing `X`
  almost surely and contains the closure of any set contained in `X` almost surely, and a
  deterministic convex set has the closure of that set as its selection expectation;
* in a real Hilbert space, when the selection expectation is nonempty, the support function of
  the selection expectation in a direction `u` is bounded above by the mean support function of
  `X` in direction `u`, provided `x ↦ ⟪x, u⟫` is almost surely bounded above on `X ω` and
  `ω ↦ h_{X ω}(u)` is integrable.

The second part is about a random closed set `Z : Ω → Closeds E`, a map measurable for the Fell
σ-algebra `TauCeti.fellMeasurableSpace` (used here as a local instance), and rests on the
measurable selections of `TauCeti.Probability.RandomClosedSet.Selection.Basic`.

In a locally compact, second-countable normed group, the **fundamental selection theorem** holds:
an almost surely nonempty, integrably bounded random closed set has a measurable integrable
selection (`MeasureTheory.Measure.exists_measurable_mem_integrableSelections`), so its selection
expectation is nonempty.

In a proper real inner product space, the support function `h_{Z ω}(u)` of a random closed set is
measurable in `ω`, and integrable when `Z` is integrably bounded. Choosing from a Castaing
representation, measurably in `ω`, a point of `Z ω` whose inner product with `u` comes close to
`h_{Z ω}(u)` gives integrable selections whose means approach the mean support function in
direction `u`. Together with the inequality
`MeasureTheory.Measure.realSupportFunction_selectionExpectation_le`, this shows that the support
function of the selection expectation is the mean support function,
`h_{E Z}(u) = E h_Z(u)`.

## Main declarations

* `MeasureTheory.Measure.integrableSelections P X`, `MeasureTheory.Measure.IsIntegrablyBounded P X`
  and `MeasureTheory.Measure.selectionExpectation P X`.
* `MeasureTheory.Measure.piecewise_mem_integrableSelections`: decomposability.
* `MeasureTheory.Measure.IsIntegrablyBounded.mem_integrableSelections_iff`.
* `MeasureTheory.Measure.isCompact_selectionExpectation`.
* `MeasureTheory.Measure.convex_selectionExpectation_of_ae_convex`.
* `MeasureTheory.Measure.selectionExpectation_const`: `E K = closure K` for convex `K`.
* `MeasureTheory.Measure.realSupportFunction_selectionExpectation_le`: `h_{E X} ≤ E h_X`.
* `MeasureTheory.Measure.exists_measurable_mem_integrableSelections`: the fundamental selection
  theorem.
* `TauCeti.RandomClosedSet.measurable_realSupportFunction` and
  `TauCeti.RandomClosedSet.integrable_realSupportFunction`: the support function in a fixed
  direction is measurable, and integrable for an integrably bounded random closed set.
* `MeasureTheory.Measure.realSupportFunction_selectionExpectation`: `h_{E Z}(u) = E h_Z(u)`.
* `MeasureTheory.Measure.selectionExpectation_spec`: the selection expectation of an almost surely
  nonempty, integrably bounded random closed set is nonempty and compact, and its support function
  is the integrable mean support function.

## References

* I. Molchanov, *Theory of Random Sets*, 2nd ed., Springer, Probability Theory and Stochastic
  Modelling 87, 2017, Theorem 1.4.1, p. 77, and §2.1.2: Definition 2.1.21, Proposition 2.1.25 and
  Theorem 2.1.35, p. 247.
-/

public section

noncomputable section

open Set Filter Metric
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E] {X Y : Ω → Set E} {ξ η : Ω → E}

/-! ### Integrable selections -/

/-- The **integrable selections** of a set-valued map `X`: the `P`-integrable maps `ξ` with
`ξ ω ∈ X ω` for `P`-almost every `ω`. -/
def integrableSelections (P : Measure Ω) (X : Ω → Set E) : Set (Ω → E) :=
  {ξ | Integrable ξ P ∧ ∀ᵐ ω ∂P, ξ ω ∈ X ω}

@[simp] theorem mem_integrableSelections_iff :
    ξ ∈ P.integrableSelections X ↔ Integrable ξ P ∧ ∀ᵐ ω ∂P, ξ ω ∈ X ω :=
  Iff.rfl

/-- Integrable selections are monotone in the set-valued map, up to null sets. -/
theorem integrableSelections_mono (h : ∀ᵐ ω ∂P, X ω ⊆ Y ω) :
    P.integrableSelections X ⊆ P.integrableSelections Y :=
  fun _ hξ ↦ ⟨hξ.1, (hξ.2.and h).mono fun _ hω ↦ hω.2 hω.1⟩

/-- Integrable selections only depend on the almost-everywhere class of the set-valued map. -/
theorem integrableSelections_congr (h : X =ᵐ[P] Y) :
    P.integrableSelections X = P.integrableSelections Y :=
  (integrableSelections_mono (h.mono fun _ hω ↦ hω.subset)).antisymm
    (integrableSelections_mono (h.mono fun _ hω ↦ hω.symm.subset))

/-- For a finite measure, a point lying almost surely in `X` gives a constant integrable
selection. -/
theorem const_mem_integrableSelections [IsFiniteMeasure P] {x : E} (h : ∀ᵐ ω ∂P, x ∈ X ω) :
    (fun _ ↦ x) ∈ P.integrableSelections X :=
  ⟨integrable_const x, h⟩

/-- A set-valued map with an integrable selection is almost surely nonempty. -/
theorem ae_nonempty_of_mem_integrableSelections (hξ : ξ ∈ P.integrableSelections X) :
    ∀ᵐ ω ∂P, (X ω).Nonempty :=
  hξ.2.mono fun _ hω ↦ ⟨_, hω⟩

/-- **Decomposability**: two integrable selections glued along a null measurable set form an
integrable selection. -/
theorem piecewise_mem_integrableSelections {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : NullMeasurableSet A P) (hξ : ξ ∈ P.integrableSelections X)
    (hη : η ∈ P.integrableSelections X) : A.piecewise ξ η ∈ P.integrableSelections X := by
  refine ⟨Integrable.piecewise hA hξ.1.integrableOn hη.1.integrableOn, ?_⟩
  filter_upwards [hξ.2, hη.2] with ω hξω hηω
  by_cases hω : ω ∈ A
  · rwa [A.piecewise_eq_of_mem _ _ hω]
  · rwa [A.piecewise_eq_of_notMem _ _ hω]

/-- The integrable selections of an almost surely convex set-valued map form a convex set. -/
theorem convex_integrableSelections [NormedSpace ℝ E] (h : ∀ᵐ ω ∂P, Convex ℝ (X ω)) :
    Convex ℝ (P.integrableSelections X) := by
  intro ξ hξ η hη a b ha hb hab
  refine ⟨(hξ.1.smul a).add (hη.1.smul b), ?_⟩
  filter_upwards [h, hξ.2, hη.2] with ω hω hξω hηω
  simpa only [Pi.add_apply, Pi.smul_apply] using hω hξω hηω ha hb hab

/-! ### Integrably bounded set-valued maps -/

/-- A set-valued map is **integrably bounded** when the lower integral of
`ω ↦ sup_{x ∈ X ω} ‖x‖` is finite. -/
def IsIntegrablyBounded (P : Measure Ω) (X : Ω → Set E) : Prop :=
  ∫⁻ ω, ⨆ x ∈ X ω, ‖x‖ₑ ∂P < ∞

theorem isIntegrablyBounded_iff :
    P.IsIntegrablyBounded X ↔ ∫⁻ ω, ⨆ x ∈ X ω, ‖x‖ₑ ∂P < ∞ :=
  Iff.rfl

/-- An almost-sure selection has lower integral of its norm at most that of the pointwise
supremum of the norms. -/
private theorem lintegral_enorm_le_of_ae_mem (hξ : ∀ᵐ ω ∂P, ξ ω ∈ X ω) :
    ∫⁻ ω, ‖ξ ω‖ₑ ∂P ≤ ∫⁻ ω, ⨆ x ∈ X ω, ‖x‖ₑ ∂P :=
  lintegral_mono_ae (hξ.mono fun _ hω ↦ le_biSup (fun x : E ↦ ‖x‖ₑ) hω)

/-- A set-valued map almost surely contained in an integrably bounded one is integrably
bounded. -/
theorem IsIntegrablyBounded.mono (hY : P.IsIntegrablyBounded Y) (h : ∀ᵐ ω ∂P, X ω ⊆ Y ω) :
    P.IsIntegrablyBounded X :=
  (lintegral_mono_ae (h.mono fun _ hω ↦ biSup_mono hω)).trans_lt hY

/-- For a finite measure, a set-valued map almost surely contained in a fixed bounded set is
integrably bounded. -/
theorem isIntegrablyBounded_of_ae_subset [IsFiniteMeasure P] {K : Set E}
    (hK : Bornology.IsBounded K) (h : ∀ᵐ ω ∂P, X ω ⊆ K) : P.IsIntegrablyBounded X := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal R) (h.mono fun ω hω ↦ ?_)).trans_lt ?_
  · refine iSup₂_le fun x hx ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.mp (hR (hω hx)))
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)

/-- An almost-everywhere strongly measurable almost-sure selection of an integrably bounded
set-valued map is integrable. -/
theorem IsIntegrablyBounded.integrable (hX : P.IsIntegrablyBounded X)
    (hξm : AEStronglyMeasurable ξ P) (hξ : ∀ᵐ ω ∂P, ξ ω ∈ X ω) : Integrable ξ P :=
  ⟨hξm, (lintegral_enorm_le_of_ae_mem hξ).trans_lt hX⟩

/-- The integrable selections of an integrably bounded set-valued map are exactly its
almost-everywhere strongly measurable almost-sure selections. -/
theorem IsIntegrablyBounded.mem_integrableSelections_iff (hX : P.IsIntegrablyBounded X) :
    ξ ∈ P.integrableSelections X ↔ AEStronglyMeasurable ξ P ∧ ∀ᵐ ω ∂P, ξ ω ∈ X ω :=
  ⟨fun hξ ↦ ⟨hξ.1.aestronglyMeasurable, hξ.2⟩, fun hξ ↦ ⟨hX.integrable hξ.1 hξ.2, hξ.2⟩⟩

/-! ### The selection expectation -/

variable [NormedSpace ℝ E]

/-- The **selection expectation** of a set-valued map: the closure of the set of means of its
integrable selections. -/
def selectionExpectation (P : Measure Ω) (X : Ω → Set E) : Set E :=
  closure ((fun ξ : Ω → E ↦ ∫ ω, ξ ω ∂P) '' P.integrableSelections X)

theorem selectionExpectation_def :
    P.selectionExpectation X =
      closure ((fun ξ : Ω → E ↦ ∫ ω, ξ ω ∂P) '' P.integrableSelections X) :=
  (rfl)

/-- The mean of an integrable selection lies in the selection expectation. -/
theorem integral_mem_selectionExpectation (hξ : ξ ∈ P.integrableSelections X) :
    ∫ ω, ξ ω ∂P ∈ P.selectionExpectation X :=
  subset_closure (mem_image_of_mem _ hξ)

/-- The selection expectation is closed. -/
theorem isClosed_selectionExpectation : IsClosed (P.selectionExpectation X) :=
  isClosed_closure

/-- The selection expectation lies in a closed set exactly when the means of all integrable
selections do. -/
theorem selectionExpectation_subset_iff {K : Set E} (hK : IsClosed K) :
    P.selectionExpectation X ⊆ K ↔ ∀ ξ ∈ P.integrableSelections X, ∫ ω, ξ ω ∂P ∈ K := by
  rw [selectionExpectation_def, hK.closure_subset_iff, image_subset_iff]
  exact Iff.rfl

/-- The selection expectation is nonempty exactly when there is an integrable selection. -/
@[simp] theorem selectionExpectation_nonempty_iff :
    (P.selectionExpectation X).Nonempty ↔ (P.integrableSelections X).Nonempty := by
  rw [selectionExpectation_def, closure_nonempty_iff, image_nonempty]

/-- The selection expectation is monotone in the set-valued map, up to null sets. -/
theorem selectionExpectation_mono (h : ∀ᵐ ω ∂P, X ω ⊆ Y ω) :
    P.selectionExpectation X ⊆ P.selectionExpectation Y :=
  closure_mono (image_mono (integrableSelections_mono h))

/-- The selection expectation only depends on the almost-everywhere class of the set-valued
map. -/
theorem selectionExpectation_congr (h : X =ᵐ[P] Y) :
    P.selectionExpectation X = P.selectionExpectation Y := by
  rw [selectionExpectation_def, selectionExpectation_def, integrableSelections_congr h]

/-- The selection expectation of an integrably bounded set-valued map lies in the closed ball
about `0` whose radius is the integral of `ω ↦ sup_{x ∈ X ω} ‖x‖`. -/
theorem selectionExpectation_subset_closedBall (hX : P.IsIntegrablyBounded X) :
    P.selectionExpectation X ⊆ closedBall 0 (∫⁻ ω, ⨆ x ∈ X ω, ‖x‖ₑ ∂P).toReal := by
  refine (selectionExpectation_subset_iff isClosed_closedBall).2 fun ξ hξ ↦ ?_
  rw [mem_closedBall_zero_iff, ← toReal_eNorm]
  exact ENNReal.toReal_mono hX.ne
    ((eNorm_integral_le_lintegral_eNorm ξ).trans (lintegral_enorm_le_of_ae_mem hξ.2))

/-- The selection expectation of an integrably bounded set-valued map is bounded. -/
theorem isBounded_selectionExpectation (hX : P.IsIntegrablyBounded X) :
    Bornology.IsBounded (P.selectionExpectation X) :=
  isBounded_closedBall.subset (selectionExpectation_subset_closedBall hX)

/-- In a proper space, the selection expectation of an integrably bounded set-valued map is
compact. -/
theorem isCompact_selectionExpectation [ProperSpace E] (hX : P.IsIntegrablyBounded X) :
    IsCompact (P.selectionExpectation X) :=
  isCompact_of_isClosed_isBounded isClosed_selectionExpectation
    (isBounded_selectionExpectation hX)

/-- The selection expectation of an almost surely convex set-valued map is convex. -/
theorem convex_selectionExpectation_of_ae_convex (h : ∀ᵐ ω ∂P, Convex ℝ (X ω)) :
    Convex ℝ (P.selectionExpectation X) := by
  refine Convex.closure ?_
  rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩ a b ha hb hab
  refine ⟨a • ξ + b • η, convex_integrableSelections h hξ hη ha hb hab, ?_⟩
  simp only [integral_add' (hξ.1.smul a) (hη.1.smul b), Pi.smul_apply, integral_smul]

/-- For a probability measure, the selection expectation of a set-valued map almost surely
contained in `K` lies in the closed convex hull of `K`. -/
theorem selectionExpectation_subset_closedConvexHull [CompleteSpace E] [IsProbabilityMeasure P]
    {K : Set E}
    (h : ∀ᵐ ω ∂P, X ω ⊆ K) : P.selectionExpectation X ⊆ closedConvexHull ℝ K :=
  (selectionExpectation_subset_iff isClosed_closedConvexHull).2 fun _ hξ ↦
    convex_closedConvexHull.integral_mem isClosed_closedConvexHull
      ((hξ.2.and h).mono fun _ hω ↦ subset_closedConvexHull (hω.2 hω.1)) hξ.1

/-- For a probability measure, the selection expectation of a set-valued map almost surely
containing `K` contains the closure of `K`. -/
theorem closure_subset_selectionExpectation [CompleteSpace E] [IsProbabilityMeasure P]
    {K : Set E}
    (h : ∀ᵐ ω ∂P, K ⊆ X ω) : closure K ⊆ P.selectionExpectation X := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_selectionExpectation
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mem_selectionExpectation (const_mem_integrableSelections (h.mono fun _ hω ↦ hω hx))

/-- For a probability measure, the selection expectation of a deterministic convex set is its
closure. -/
theorem selectionExpectation_const [CompleteSpace E] [IsProbabilityMeasure P] {K : Set E}
    (hK : Convex ℝ K) :
    P.selectionExpectation (fun _ ↦ K) = closure K := by
  refine (selectionExpectation_subset_closedConvexHull (Eventually.of_forall fun _ ↦
    subset_rfl)).trans ?_ |>.antisymm (closure_subset_selectionExpectation
      (Eventually.of_forall fun _ ↦ subset_rfl))
  rw [closedConvexHull_eq_closure_convexHull, hK.convexHull_eq]

end NormedAddCommGroup

/-! ### Support functions -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : Ω → Set E} {ξ : Ω → E}

/-- The mean of an integrable selection is bounded in each direction `u` by the mean support
function of the set-valued map, when the latter is integrable and the inner products in
direction `u` are almost surely bounded above on `X ω`. -/
theorem inner_integral_le_integral_realSupportFunction (hξ : ξ ∈ P.integrableSelections X)
    {u : E} (hb : ∀ᵐ ω ∂P, BddAbove ((fun x ↦ ⟪x, u⟫) '' X ω))
    (hi : Integrable (fun ω ↦ (X ω).realSupportFunction u) P) :
    ⟪∫ ω, ξ ω ∂P, u⟫ ≤ ∫ ω, (X ω).realSupportFunction u ∂P := by
  rw [real_inner_comm, ← integral_inner hξ.1]
  refine integral_mono_ae (hξ.1.const_inner u) hi ?_
  filter_upwards [hξ.2, hb] with ω hξω hbω
  rw [real_inner_comm]
  exact Set.le_realSupportFunction hξω hbω

/-- The support function of a nonempty selection expectation is bounded above by the mean
support function of the set-valued map, when the latter is integrable and the inner products in
direction `u` are almost surely bounded above on `X ω`. -/
theorem realSupportFunction_selectionExpectation_le (hne : (P.selectionExpectation X).Nonempty)
    {u : E} (hb : ∀ᵐ ω ∂P, BddAbove ((fun x ↦ ⟪x, u⟫) '' X ω))
    (hi : Integrable (fun ω ↦ (X ω).realSupportFunction u) P) :
    (P.selectionExpectation X).realSupportFunction u ≤
      ∫ ω, (X ω).realSupportFunction u ∂P := by
  have hmeans : ∀ y ∈ (fun ξ : Ω → E ↦ ∫ ω, ξ ω ∂P) '' P.integrableSelections X,
      ⟪y, u⟫ ≤ ∫ ω, (X ω).realSupportFunction u ∂P :=
    forall_mem_image.2 fun _ hξ ↦ inner_integral_le_integral_realSupportFunction hξ hb hi
  rw [selectionExpectation_def, Set.realSupportFunction_closure]
  rw [selectionExpectation_def, closure_nonempty_iff] at hne
  exact (Set.realSupportFunction_le_iff hne ⟨_, forall_mem_image.2 hmeans⟩).2 hmeans

end InnerProductSpace

end MeasureTheory.Measure

/-! ### Random closed sets -/

open MeasureTheory TopologicalSpace
open scoped Topology

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti.RandomClosedSet

variable {Ω : Type*} [MeasurableSpace Ω]

section Normed

variable {E : Type*} [NormedAddCommGroup E] [LocallyCompactSpace E] [SecondCountableTopology E]
  {P : Measure Ω} {Z : Ω → Closeds E}

/-- In a locally compact, second-countable normed group, the supremum of the norms of the points of
a random closed set is a measurable function. -/
theorem measurable_biSup_eNorm (hZ : Measurable Z) :
    Measurable fun ω ↦ ⨆ x ∈ (Z ω : Set E), ‖x‖ₑ :=
  (measurable_fell_biSup continuous_eNorm.lowerSemicontinuous).comp hZ

/-- An integrably bounded random closed set lies almost surely in the closed ball about `0` whose
radius is the supremum of the norms of its points, converted to a real number by
`ENNReal.toReal`. -/
theorem ae_subset_closedBall_of_isIntegrablyBounded (hZ : Measurable Z)
    (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E)) :
    ∀ᵐ ω ∂P, (Z ω : Set E) ⊆ closedBall 0 (⨆ x ∈ (Z ω : Set E), ‖x‖ₑ).toReal := by
  filter_upwards [ae_lt_top' (measurable_biSup_eNorm hZ).aemeasurable
    (Measure.isIntegrablyBounded_iff.1 hb).ne] with ω hω x hx
  rw [mem_closedBall_zero_iff, ← toReal_eNorm]
  exact ENNReal.toReal_mono hω.ne (le_biSup (fun y : E ↦ ‖y‖ₑ) hx)

end Normed

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {P : Measure Ω} {Z : Ω → Closeds E}

/-- In a proper real inner product space, the support function `h_{Z ω}(u)` of a random closed
set in a fixed direction `u` is a measurable function of `ω`. -/
theorem measurable_realSupportFunction (hZ : Measurable Z) (u : E) :
    Measurable fun ω ↦ (Z ω : Set E).realSupportFunction u := by
  simp only [Set.realSupportFunction_def, supportFunction_apply, innerₗ_apply_apply]
  have hc : Continuous fun x : E ↦ ((⟪x, u⟫ : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp (continuous_id.inner continuous_const)
  exact measurable_ereal_toReal.comp ((measurable_fell_biSup hc.lowerSemicontinuous).comp hZ)

/-- In a proper real inner product space, the support function `h_{Z ω}(u)` of an integrably
bounded random closed set in a fixed direction `u` is integrable in `ω`. -/
theorem integrable_realSupportFunction (hZ : Measurable Z)
    (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E)) (u : E) :
    Integrable (fun ω ↦ (Z ω : Set E).realSupportFunction u) P := by
  refine Integrable.mono' ((integrable_toReal_of_lintegral_ne_top
    (measurable_biSup_eNorm hZ).aemeasurable
    (Measure.isIntegrablyBounded_iff.1 hb).ne).mul_const ‖u‖)
    (measurable_realSupportFunction hZ u).aestronglyMeasurable ?_
  filter_upwards [ae_subset_closedBall_of_isIntegrablyBounded hZ hb] with ω hω
  simpa only [Set.realSupportFunction_zero_right, sub_zero, Real.norm_eq_abs] using
    Set.abs_realSupportFunction_sub_le_of_subset_closedBall hω ENNReal.toReal_nonneg u 0

end InnerProductSpace

end TauCeti.RandomClosedSet

namespace MeasureTheory.Measure

open TauCeti.RandomClosedSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Normed

variable {E : Type*} [NormedAddCommGroup E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {Z : Ω → Closeds E}

/-- **The fundamental selection theorem.** In a locally compact, second-countable normed group,
an almost surely nonempty, integrably bounded random closed set has a measurable integrable
selection. -/
theorem exists_measurable_mem_integrableSelections (hZ : Measurable Z)
    (hne : ∀ᵐ ω ∂P, (Z ω : Set E).Nonempty) (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E)) :
    ∃ ξ : Ω → E, Measurable ξ ∧ ξ ∈ P.integrableSelections fun ω ↦ (Z ω : Set E) := by
  obtain ⟨ξ, hξm, hξ⟩ := exists_measurable_mem_of_nonempty hZ
  exact ⟨ξ, hξm, mem_integrableSelections_iff.2
    ⟨hb.integrable hξm.aestronglyMeasurable (hne.mono hξ), hne.mono hξ⟩⟩

/-- In a locally compact, second-countable real normed space, the selection expectation of an
almost surely nonempty, integrably bounded random closed set is nonempty. -/
theorem selectionExpectation_nonempty [NormedSpace ℝ E] (hZ : Measurable Z)
    (hne : ∀ᵐ ω ∂P, (Z ω : Set E).Nonempty) (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E)) :
    (P.selectionExpectation fun ω ↦ (Z ω : Set E)).Nonempty := by
  obtain ⟨ξ, -, hξ⟩ := exists_measurable_mem_integrableSelections hZ hne hb
  exact selectionExpectation_nonempty_iff.2 ⟨ξ, hξ⟩

end Normed

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {Z : Ω → Closeds E}

/-- Given an integrable selection `ξ₀` of an almost surely nonempty, integrably bounded random
closed set `Z`, a direction `u` and `δ > 0`, there is an integrable selection `η` with
`h_{Z ω}(u) - δ (h_{Z ω}(u) - ⟪ξ₀ ω, u⟫) ≤ ⟪η ω, u⟫` almost surely. -/
private theorem exists_mem_integrableSelections_ae_le_inner (hZ : Measurable Z)
    (hne : ∀ᵐ ω ∂P, (Z ω : Set E).Nonempty) (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E))
    {ξ₀ : Ω → E} (hξ₀m : Measurable ξ₀) (hξ₀ : ξ₀ ∈ P.integrableSelections fun ω ↦ (Z ω : Set E))
    (u : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η ∈ P.integrableSelections (fun ω ↦ (Z ω : Set E)), ∀ᵐ ω ∂P,
      (Z ω : Set E).realSupportFunction u -
        δ * ((Z ω : Set E).realSupportFunction u - ⟪ξ₀ ω, u⟫) ≤ ⟪η ω, u⟫ := by
  classical
  obtain ⟨ξ, hξm, hξ⟩ := exists_measurable_closure_range_eq hZ
  -- `η ω` will be the first of the candidates `ξ₀ ω, ξ 0 ω, ξ 1 ω, …` that meets the bound
  set ζ : ℕ → Ω → E := fun n ↦ if n = 0 then ξ₀ else ξ (n - 1)
  have hζm (n : ℕ) : Measurable (ζ n) := by
    by_cases hn : n = 0
    · simpa only [ζ, hn, ↓reduceIte] using hξ₀m
    · simpa only [ζ, hn, ↓reduceIte] using hξm (n - 1)
  set t : Ω → ℝ := fun ω ↦ (Z ω : Set E).realSupportFunction u -
    δ * ((Z ω : Set E).realSupportFunction u - ⟪ξ₀ ω, u⟫)
  have htm : Measurable t := (measurable_realSupportFunction hZ u).sub
    (((measurable_realSupportFunction hZ u).sub hξ₀m.inner_const).const_mul δ)
  -- the first candidate meeting the bound, or the first one if none does
  set p : ℕ → Ω → Prop := fun n ω ↦ t ω ≤ ⟪ζ n ω, u⟫ ∨ ∀ m, ¬ t ω ≤ ⟪ζ m ω, u⟫
  have hpm (n : ℕ) : MeasurableSet {ω | p n ω} := by
    simp only [p, ofPred_or, ofPred_forall, not_le]
    exact (measurableSet_le htm (hζm n).inner_const).union
      (.iInter fun m ↦ measurableSet_lt (hζm m).inner_const htm)
  have hpe (ω : Ω) : ∃ n, p n ω := by
    by_cases h : ∃ m, t ω ≤ ⟪ζ m ω, u⟫
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, .inl hm⟩
    · exact ⟨0, .inr fun m hm ↦ h ⟨m, hm⟩⟩
  -- almost surely, every candidate lies in `Z ω` and one of them meets the bound
  have hgood : ∀ᵐ ω ∂P, (∀ n, ζ n ω ∈ (Z ω : Set E)) ∧ ∃ n, t ω ≤ ⟪ζ n ω, u⟫ := by
    filter_upwards [hne, (mem_integrableSelections_iff.1 hξ₀).2,
      ae_subset_closedBall_of_isIntegrablyBounded hZ hb]
      with ω hω hξ₀ω hωb
    have hmem (n : ℕ) : ξ n ω ∈ (Z ω : Set E) := hξ ω hω ▸ subset_closure (mem_range_self n)
    refine ⟨fun n ↦ ?_, ?_⟩
    · by_cases hn : n = 0
      · simpa only [ζ, hn, ↓reduceIte] using hξ₀ω
      · simpa only [ζ, hn, ↓reduceIte] using hmem (n - 1)
    have hbdd : BddAbove ((fun x ↦ ⟪x, u⟫) '' (Z ω : Set E)) :=
      (isCompact_closedBall _ _).bddAbove_image (by fun_prop) |>.mono (image_mono hωb)
    rcases (Set.le_realSupportFunction hξ₀ω hbdd).eq_or_lt with heq | hlt
    · exact ⟨0, by simp only [t, ζ, ↓reduceIte, ← heq, sub_self, mul_zero, sub_zero, le_rfl]⟩
    · have htlt : t ω < (Z ω : Set E).realSupportFunction u := by
        simp only [t]
        nlinarith
      rw [← hξ ω hω, Set.realSupportFunction_closure, Set.realSupportFunction_eq_sSup] at htlt
      obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hn⟩ := exists_lt_of_lt_csSup ((range_nonempty _).image _) htlt
      exact ⟨n + 1, by simpa only [ζ, n.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hn.le⟩
  have hηm : Measurable fun ω ↦ ζ (Nat.find (hpe ω)) ω := Measurable.find hζm hpm hpe
  refine ⟨fun ω ↦ ζ (Nat.find (hpe ω)) ω, mem_integrableSelections_iff.2
    ⟨hb.integrable hηm.aestronglyMeasurable ?_, ?_⟩, ?_⟩ <;> filter_upwards [hgood] with ω hω
  · exact hω.1 _
  · exact hω.1 _
  · obtain ⟨n, hn⟩ := hω.2
    exact (Nat.find_spec (hpe ω)).resolve_right fun h ↦ h n hn

/-- **The support function of the selection expectation.** In a proper real inner product space,
the support function of the selection expectation of an almost surely nonempty, integrably bounded
random closed set `Z` is the mean support function: `h_{E Z}(u) = E h_Z(u)`. -/
theorem realSupportFunction_selectionExpectation (hZ : Measurable Z)
    (hne : ∀ᵐ ω ∂P, (Z ω : Set E).Nonempty) (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E))
    (u : E) :
    (P.selectionExpectation fun ω ↦ (Z ω : Set E)).realSupportFunction u =
      ∫ ω, (Z ω : Set E).realSupportFunction u ∂P := by
  have hi := integrable_realSupportFunction hZ hb u
  have hbdd : ∀ᵐ ω ∂P, BddAbove ((fun x ↦ ⟪x, u⟫) '' (Z ω : Set E)) := by
    filter_upwards [ae_subset_closedBall_of_isIntegrablyBounded hZ hb] with ω hω
    exact (isCompact_closedBall _ _).bddAbove_image (by fun_prop) |>.mono (image_mono hω)
  refine le_antisymm
    (realSupportFunction_selectionExpectation_le (selectionExpectation_nonempty hZ hne hb) hbdd hi)
    ?_
  obtain ⟨ξ₀, hξ₀m, hξ₀⟩ := exists_measurable_mem_integrableSelections hZ hne hb
  have hi₀ : Integrable (fun ω ↦ ⟪ξ₀ ω, u⟫) P := by
    simpa only [real_inner_comm] using (mem_integrableSelections_iff.1 hξ₀).1.const_inner u
  -- the mean support function is at most `h_{E Z}(u) + δ c` for every `δ > 0`
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ ω, (Z ω : Set E).realSupportFunction u ∂P - ∫ ω, ⟪ξ₀ ω, u⟫ ∂P :=
    ⟨_, rfl⟩
  have hle (δ : ℝ) (hδ : 0 < δ) :
      ∫ ω, (Z ω : Set E).realSupportFunction u ∂P - δ * c ≤
        (P.selectionExpectation fun ω ↦ (Z ω : Set E)).realSupportFunction u := by
    obtain ⟨η, hη, hηu⟩ :=
      exists_mem_integrableSelections_ae_le_inner hZ hne hb hξ₀m hξ₀ u hδ
    have hηi := (mem_integrableSelections_iff.1 hη).1
    have hi' : Integrable
        (fun ω ↦ δ * ((Z ω : Set E).realSupportFunction u - ⟪ξ₀ ω, u⟫)) P :=
      (hi.sub hi₀).const_mul δ
    have hint : ∫ ω, (Z ω : Set E).realSupportFunction u ∂P - δ * c ≤ ⟪∫ ω, η ω ∂P, u⟫ := by
      rw [real_inner_comm, ← integral_inner hηi, hc, ← integral_sub hi hi₀, ← integral_const_mul,
        ← integral_sub hi hi']
      refine integral_mono_ae (hi.sub hi') (hηi.const_inner u) ?_
      filter_upwards [hηu] with ω hω
      simpa only [real_inner_comm u] using hω
    exact hint.trans (Set.le_realSupportFunction (integral_mem_selectionExpectation hη)
      ((isCompact_selectionExpectation hb).bddAbove_image (by fun_prop)))
  have hlim : Tendsto (fun n : ℕ ↦
      ∫ ω, (Z ω : Set E).realSupportFunction u ∂P - (1 / ((n : ℝ) + 1)) * c) atTop
      (𝓝 (∫ ω, (Z ω : Set E).realSupportFunction u ∂P)) := by
    simpa only [zero_mul, sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const c)
  exact le_of_tendsto' hlim fun n ↦ hle _ Nat.one_div_pos_of_nat

/-- **The selection expectation of a random closed set.** In a proper real inner product space,
the selection expectation of an almost surely nonempty, integrably bounded random closed set `Z`
is nonempty and compact, and in every direction `u` the support function `h_{Z ω}(u)` is
integrable and its mean is the support function of the selection expectation. -/
theorem selectionExpectation_spec (hZ : Measurable Z) (hne : ∀ᵐ ω ∂P, (Z ω : Set E).Nonempty)
    (hb : P.IsIntegrablyBounded fun ω ↦ (Z ω : Set E)) :
    (P.selectionExpectation fun ω ↦ (Z ω : Set E)).Nonempty ∧
      IsCompact (P.selectionExpectation fun ω ↦ (Z ω : Set E)) ∧
      ∀ u, Integrable (fun ω ↦ (Z ω : Set E).realSupportFunction u) P ∧
        (P.selectionExpectation fun ω ↦ (Z ω : Set E)).realSupportFunction u =
          ∫ ω, (Z ω : Set E).realSupportFunction u ∂P :=
  ⟨selectionExpectation_nonempty hZ hne hb, isCompact_selectionExpectation hb,
    fun u ↦ ⟨integrable_realSupportFunction hZ hb u,
      realSupportFunction_selectionExpectation hZ hne hb u⟩⟩

end InnerProductSpace

end MeasureTheory.Measure
