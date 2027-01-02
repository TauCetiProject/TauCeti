/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Measure.Atom
public import TauCeti.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Conditioning laws, source atoms, connected sources and almost-sure limits

Conditioning a map on the preimage of a measurable event conditions its law on that event.
This allows conditional distribution identities proved on a canonical law to be used for
arbitrary random variables with that law, including null conditioning events. Likewise,
almost everywhere measurability for a law pulls back along a random variable with that law.

A finite-mass measurable atom of a source measure is an obstruction to a prescribed law: every
almost-everywhere measurable map sends its whole mass to a single point of a standard Borel target.
For singleton atoms this needs no condition on the target measurable space, since their image is
already explicit. This file records both forms of the constraint and their consequences for
transporting Dirac measures and for laws that are null on singletons. In the other direction, an
almost everywhere measurable map whose level set at a point has mass one, under a measure that is
zero or a probability measure, has the Dirac law at that point.

Connectedness of the source is a second obstruction, this time to continuous maps. A map that is
continuous on a set `s` carrying `μ`, with every point of `s` in the support of `μ`, sends all of
`s` into the support of its law. If `s` is moreover preconnected and the open sets of the target are
measurable, the law cannot charge both of two disjoint closed sets that together carry it. So if the
source has connected support carrying all its mass and the open sets of the target are measurable,
no transport map onto a law split into two separated pieces is continuous on that support, which is
the topological reason why optimal transport maps onto disconnected targets are discontinuous.

Adjoining a coordinate with an s-finite measure to a random variable gives the pair the product
measure. Completing the source measure preserves every random variable's law, finite-dimensional
marginals determine the path-space law of an a.e.-measurable process on a finite measure space, and
passing to an almost-sure limit along a countably generated nontrivial filter on a finite measure
space preserves a common law when the target Borel space has outer closed approximation.
Nonnegative random variables whose real coercions have a common law are identically distributed.

Finite product laws are characterized by coordinate independence and marginal laws, and the
common factor of a product law of a random vector under a probability measure is itself a
probability measure. A random vector with a finite product law lies in a measurable box with
probability the product of the masses of its sides. Measurable equivalences let these
characterizations pass to other representations.

## Main results

* `TauCeti.Probability.hasLaw_pi_iff` — a finite product law is equivalent to independence
  and the prescribed marginal laws;
* `ProbabilityTheory.HasLaw.isProbabilityMeasure_of_pi` — if a random vector has the product law
  `μ ^ ι` of a σ-finite `μ` under a probability measure and `ι` is nonempty, then `μ` is a
  probability measure;
* `ProbabilityTheory.HasLaw.measure_forall_mem_of_pi` — a random vector with a finite product
  law lies in a measurable box with probability the product of the masses of its sides;
* `MeasurableEquiv.hasLaw_map_iff` — laws transport in both directions along a measurable
  equivalence;
* `TauCeti.Probability.identDistrib_prodMk_iff_hasLaw_fin_two` — a pair `(X, Y)` has the joint law
  of the two coordinates under a law on `Fin 2 → α` exactly when the vector `![X, Y]` has that law;
* `ProbabilityTheory.HasLaw.ae` — almost-everywhere properties of a law transfer to any random
  variable with that law, without requiring the property to be measurable;
* `ProbabilityTheory.HasLaw.integral_eq'` — the integral of a random
  variable is the integral of the identity against its law, with no second countability assumed;
* `ProbabilityTheory.HasLaw.integrable_comp_iff` — integrability of a measurable observable is
  equivalent under a random variable and its law;
* `ProbabilityTheory.HasLaw.eLpNorm_eq_enorm_mul_of_map_mul` — a random variable whose law is
  `μ` scaled by `c` has `Lᵖ` norm `‖c‖ₑ` times that of `μ`;
* `ProbabilityTheory.HasLaw.measureReal_le_eq_cdf` — the threshold probability of a real random
  variable is the cdf of its law;
* `ProbabilityTheory.HasLaw.cond` — conditioning transports a prescribed law;
* `ProbabilityTheory.HasLaw.cond_of_restrict`,
  `ProbabilityTheory.HasLaw.of_restrict_inter_of_ae_mem`, and
  `ProbabilityTheory.HasLaw.of_restrict_of_ae_mem` — normalizing a scalar-multiple restricted law
  under conditional probability and removing almost-surely holding events from the restriction;
* `ProbabilityTheory.HasLaw.aemeasurable_of_ae_eq_comp` — a map almost everywhere equal to an
  a.e. measurable map composed with a random variable of the right law is a.e. measurable;
* `ProbabilityTheory.HasLaw.aestronglyMeasurable_smul_const` — the multiples `a • x` of a fixed
  vector by a scalar random variable with a prescribed law are a.e. strongly measurable;
* `ProbabilityTheory.HasLaw.measure_singleton_le` — the law of `T` gives `{T x}` at least the
  mass the source gives `{x}`, with `ProbabilityTheory.HasLaw.measure_singleton_eq_zero` and
  `TauCeti.Probability.not_hasLaw_of_measure_singleton_ne_zero` its reading for a law that is
  null on singletons;
* `ProbabilityTheory.HasLaw.prod_extension` — adjoining a coordinate with an s-finite measure to
  a random variable gives the pair the product measure;
* `ProbabilityTheory.HasLaw.natFloor_of_map_natCast`,
  `ProbabilityTheory.HasLaw.ae_exists_nat_eq_of_map_natCast` — real random variables whose law is
  pushed forward from `ℕ` along `Nat.cast` recover that `ℕ`-law under `Nat.floor` and are almost
  surely natural-valued;
* `ProbabilityTheory.HasLaw.ae_one_le_of_apply_zero` — a random variable whose law is a measure on
  `ℕ` not charging `0` is almost surely at least `1`;
* `ProbabilityTheory.IndepFun.hasLaw_apply_bind` — applying an indexed family to an independent
  selector and noise variable gives a measure bind;
* `ProbabilityTheory.HasLaw.eval_bind` — evaluating a countable family at an independent selector
  gives the bind of its component laws, when the points of the index space are measurable;
* `AEMeasurable.exists_map_restrict_eq_smul_dirac_of_atom` — the image of a finite positive
  measurable atom under an a.e.-measurable map to a standard Borel space is a point mass;
* `ProbabilityTheory.HasLaw.exists_measure_atom_le_measure_singleton` — a law receiving such an
  atom has a singleton of at least the atom's mass;
* `TauCeti.Probability.hasLaw_dirac_source_iff` — an a.e. measurable map has law `ν` under
  `Measure.dirac x` exactly when `ν` is the Dirac measure at its value at `x`;
* `TauCeti.Probability.not_hasLaw_dirac_source_of_forall_ne_dirac` — no map at all has a
  non-Dirac law under a Dirac measure;
* `TauCeti.Probability.hasLaw_dirac_of_prob_eq_one` — an a.e. measurable map whose level set
  `{T = y}` has mass one, under a measure that is zero or a probability measure, has law
  `Measure.dirac y`;
* `ProbabilityTheory.HasLaw.exists_mem_of_measure_univ_lt_add` finds a point of the source set
  mapped into the target event when their masses sum to more than the total mass.
* `ProbabilityTheory.HasLaw.mapsTo_support_of_continuousOn` — a map continuous on a carrier of
  `μ` inside its support sends that carrier into the support of its law;
* `ProbabilityTheory.HasLaw.measure_eq_zero_or_measure_eq_zero_of_continuousOn` — a map
  continuous on a preconnected such carrier, into a space whose open sets are measurable, has a law
  that does not charge both of two disjoint closed sets carrying it;
* `ProbabilityTheory.hasLaw_pi_iff_forall_finset_restrict` — finite-dimensional marginal
  characterization of path-space laws on finite measure spaces;
* `ProbabilityTheory.HasLaw.of_sub_of_ae_eq_zero` — a random variable whose difference with
  an almost surely vanishing one has a given law has this law itself;
* `ProbabilityTheory.HasLaw.of_ae_tendsto` and
  `ProbabilityTheory.HasLaw.of_ae_tendsto_metrizable` — almost-sure limits along countably
  generated nontrivial filters preserve a common law on a finite measure space.

Mathlib's `ProbabilityTheory.hasLaw_dirac_iff` and `ProbabilityTheory.hasLaw_dirac_of_ae_eq` are
statements for a Dirac *target*, and so is `TauCeti.Probability.hasLaw_dirac_of_prob_eq_one`.
`TauCeti.Probability.hasLaw_dirac_source_iff` and
`TauCeti.Probability.not_hasLaw_dirac_source_of_forall_ne_dirac` are about a Dirac *source*, which
is what `dirac_source` records in their names.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti

namespace Probability

variable {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : X → Y}
variable {μ : Measure X} {ν : Measure Y}

/-- A random finite family has product law exactly when its coordinates are independent
and have the prescribed probability laws. No prior source probability assumption is needed. -/
theorem hasLaw_pi_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {P : Measure Ω} {X : Ω → ∀ i, α i} :
    HasLaw X (Measure.pi μ) P ↔
      iIndepFun (fun i ω ↦ X ω i) P ∧ ∀ i, HasLaw (fun ω ↦ X ω i) (μ i) P := by
  constructor
  · intro hX
    have hentry := fun i ↦ (measurePreserving_eval μ i).hasLaw.comp hX
    have : IsProbabilityMeasure P := hX.isProbabilityMeasure
    exact ⟨(iIndepFun_iff_hasLaw_pi_pi hentry).2 hX, hentry⟩
  · rintro ⟨hind, hentry⟩
    exact hind.hasLaw_pi hentry

/-- If a random vector has the product law `μ ^ ι` of a σ-finite law `μ` under a probability
measure and `ι` is nonempty, then `μ` is a probability measure. -/
theorem _root_.ProbabilityTheory.HasLaw.isProbabilityMeasure_of_pi {Ω ι E : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] [MeasurableSpace E] {μ : Measure E}
    [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ι → E}
    (hZ : HasLaw Z (Measure.pi fun _ : ι ↦ μ) P) : IsProbabilityMeasure μ := by
  -- `μ univ ^ #ι = 1` forces `μ univ = 1`.
  have h := (hZ.isProbabilityMeasure_iff.1 ‹_›).measure_univ
  rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ] at h
  exact ⟨by rw [← ENNReal.pow_rpow_inv_natCast (Fintype.card_ne_zero (α := ι)) (μ Set.univ), h,
    ENNReal.one_rpow]⟩

/-- A random vector with a finite product law lies in a box of measurable sides with
probability the product of the masses of the sides. -/
theorem _root_.ProbabilityTheory.HasLaw.measure_forall_mem_of_pi {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] {P : Measure Ω} {X : Ω → ∀ i, α i}
    (hX : HasLaw X (Measure.pi μ) P) {s : ∀ i, Set (α i)} (hs : ∀ i, MeasurableSet (s i)) :
    P {ω | ∀ i, X ω i ∈ s i} = ∏ i, μ i (s i) := by
  have hset : {ω | ∀ i, X ω i ∈ s i} = X ⁻¹' Set.univ.pi s := by
    ext ω
    simp
  rw [hset]
  exact (hX.measure_eq (MeasurableSet.univ_pi hs)).trans (Measure.pi_pi μ s)

/-- Transport by a measurable equivalence can be undone when identifying a law. -/
theorem _root_.MeasurableEquiv.hasLaw_map_iff {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) {μ : Measure α} {P : Measure Ω} {X : Ω → β} :
    HasLaw X (μ.map e) P ↔ HasLaw (fun ω ↦ e.symm (X ω)) μ P := by
  constructor
  · intro hX
    have h := (hasLaw_map e.symm.measurable.aemeasurable).comp hX
    simpa only [Measure.map_map e.symm.measurable e.measurable,
      e.symm_comp_self, Measure.map_id, Function.comp_def] using h
  · intro hX
    have h := (hasLaw_map e.measurable.aemeasurable).comp hX
    simpa only [Function.comp_def, e.apply_symm_apply] using h

/-- A pair `(X, Y)` has the joint law of the two coordinates under a law `ρ` on `Fin 2 → α` exactly
when the vector `![X, Y]` has law `ρ`. -/
theorem identDistrib_prodMk_iff_hasLaw_fin_two {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {ρ : Measure (Fin 2 → α)} {X Y : Ω → α} :
    IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun z ↦ (z 0, z 1)) P ρ ↔
      HasLaw (fun ω ↦ ![X ω, Y ω]) ρ P := by
  let e : (Fin 2 → α) ≃ᵐ α × α := MeasurableEquiv.finTwoArrow
  have he : ⇑e = fun z ↦ (z 0, z 1) := MeasurableEquiv.finTwoArrow_apply
  have hsymm (ω : Ω) : e.symm (X ω, Y ω) = ![X ω, Y ω] :=
    e.injective (by simp [he])
  have hρ : HasLaw e (ρ.map e) ρ := hasLaw_map e.measurable.aemeasurable
  rw [← he]
  simp_rw [← hsymm]
  rw [← e.hasLaw_map_iff]
  exact ⟨fun h ↦ h.symm.hasLaw hρ, fun h ↦ h.identDistrib hρ⟩

/-- A property holding almost everywhere under a law holds almost surely for any random
variable with that law, without a measurability assumption on the property. -/
protected theorem _root_.ProbabilityTheory.HasLaw.ae (hT : HasLaw T ν μ) {p : Y → Prop}
    (hp : ∀ᵐ y ∂ν, p y) : ∀ᵐ x ∂μ, p (T x) :=
  ae_of_ae_map hT.aemeasurable (hT.map_eq ▸ hp)

/-- If the mass of `A` and the mass of `B` under the law of `T` sum to more than the total
mass, some point of `A` maps into `B`. The source set need not be measurable. -/
theorem _root_.ProbabilityTheory.HasLaw.exists_mem_of_measure_univ_lt_add
    (hT : HasLaw T ν μ) {A : Set X} {B : Set Y} (hB : MeasurableSet B)
    (h : μ Set.univ < μ A + ν B) : ∃ x ∈ A, T x ∈ B := by
  by_contra! hAB
  have hd : Disjoint A (T ⁻¹' B) := Set.disjoint_left.2 fun x hx ↦ hAB x hx
  have hpre : μ (T ⁻¹' B) = ν B := hT.measure_eq (p := fun y ↦ y ∈ B) hB
  rw [← hpre, ← measure_union₀ (hT.aemeasurable.nullMeasurable hB) hd.aedisjoint] at h
  exact h.not_ge (measure_mono (Set.subset_univ _))

/-- The probability that a real random variable is at most `x` is the cdf of its law at `x`. -/
theorem _root_.ProbabilityTheory.HasLaw.measureReal_le_eq_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hX : HasLaw X ν P) (x : ℝ) :
    P.real {ω | X ω ≤ x} = cdf ν x := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ x) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real]

/-- The integral of a random variable is the integral of the identity against its law. Unlike
`ProbabilityTheory.HasLaw.integral_eq`, this needs no second countability of the codomain. If the
random variable is not integrable, both sides are `0`. -/
theorem _root_.ProbabilityTheory.HasLaw.integral_eq' {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} {μ : Measure E} {X : Ω → E} (hX : HasLaw X μ P) :
    ∫ ω, X ω ∂P = ∫ x, x ∂μ :=
  @IdentDistrib.integral_eq Ω E E _ _ (borel E) P μ X id _ _ (@BorelSpace.mk E _ (borel E) rfl)
    (@IdentDistrib.comp Ω E E E _ _ _ (borel E) P μ X id id
      (hX.identDistrib HasLaw.id) (measurable_id'' OpensMeasurableSpace.borel_le))

/-- Integrability of a measurable observable under a random variable is equivalent to its
integrability under the variable's law. -/
theorem _root_.ProbabilityTheory.HasLaw.integrable_comp_iff
    {Ω 𝒳 E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [TopologicalSpace E] [ContinuousENorm E] {P : Measure Ω} {ν : Measure 𝒳}
    {X : Ω → 𝒳} {f : 𝒳 → E} (hX : HasLaw X ν P) (hf : AEStronglyMeasurable f ν) :
    Integrable (f ∘ X) P ↔ Integrable f ν := by
  rw [← hX.map_eq] at hf ⊢
  exact (integrable_map_measure hf hX.aemeasurable).symm

open scoped ENNReal in
/-- If `X` has the law of `μ` scaled by `c`, then the `Lᵖ` norm of `X` is `‖c‖ₑ` times the `Lᵖ`
norm of `μ`. -/
theorem _root_.ProbabilityTheory.HasLaw.eLpNorm_eq_enorm_mul_of_map_mul
    {Ω 𝕜 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedDivisionRing 𝕜]
    [SecondCountableTopology 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {X : Ω → 𝕜} {μ : Measure 𝕜}
    {c : 𝕜} (h : HasLaw X (μ.map (c * ·)) P) (p : ℝ≥0∞) :
    eLpNorm X p P = ‖c‖ₑ * eLpNorm id p μ := by
  rw [← Function.id_comp X, ← eLpNorm_map_measure aestronglyMeasurable_id h.aemeasurable,
    h.map_eq, eLpNorm_map_measure aestronglyMeasurable_id (by fun_prop), Function.id_comp]
  -- The scaling map `(c * ·)` is the function `c • id`.
  exact eLpNorm_const_smul c id p μ

/-- Conditioning a random variable on the preimage of a measurable event gives its law
conditioned on that event. The statement includes events of zero or infinite mass, when both
conditional measures vanish. -/
theorem _root_.ProbabilityTheory.HasLaw.cond (hT : HasLaw T ν μ) {s : Set Y}
    (hs : MeasurableSet s) :
    HasLaw T (ProbabilityTheory.cond ν s) (ProbabilityTheory.cond μ (T ⁻¹' s)) := by
  refine ⟨hT.aemeasurable.mono_ac cond_absolutelyContinuous, ?_⟩
  rw [ProbabilityTheory.cond, Measure.map_smul _ hT.aemeasurable.restrict,
    ← Measure.restrict_map_of_aemeasurable hT.aemeasurable hs,
    ← Measure.map_apply_of_aemeasurable hT.aemeasurable hs, hT.map_eq,
    ProbabilityTheory.cond]

section Restrict

open Set
open scoped ENNReal

/-- A scalar-multiple law `P S • ν` under `P.restrict S` normalizes to law `ν` under the
conditional probability measure `ProbabilityTheory.cond P S` whenever `S` has positive finite
measure. -/
theorem _root_.ProbabilityTheory.HasLaw.cond_of_restrict {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {ν : Measure β} {Z : Ω → β} {S : Set Ω}
    (h : HasLaw Z (P S • ν) (P.restrict S)) (hS₀ : P S ≠ 0) (hSₜ : P S ≠ ∞) :
    HasLaw Z ν (ProbabilityTheory.cond P S) := by
  rw [ProbabilityTheory.cond]
  refine ⟨h.aemeasurable.smul_measure _, ?_⟩
  rw [Measure.map_smul _ h.aemeasurable, h.map_eq, smul_smul, ENNReal.inv_mul_cancel hS₀ hSₜ,
    one_smul]

/-- Intersecting the restriction set with an almost-surely holding event does not alter a
restricted scalar-multiple law. -/
theorem _root_.ProbabilityTheory.HasLaw.of_restrict_inter_of_ae_mem {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} {ν : Measure β} {Z : Ω → β}
    {A F : Set Ω} (h : HasLaw Z (P (A ∩ F) • ν) (P.restrict (A ∩ F))) (hF : ∀ᵐ ω ∂P, ω ∈ F) :
    HasLaw Z (P A • ν) (P.restrict A) := by
  have heq : (A ∩ F : Set Ω) =ᵐ[P] A := by
    filter_upwards [hF] with ω hω
    exact and_iff_left hω
  simpa only [Measure.restrict_congr_set heq, measure_congr heq] using h

/-- Under a probability measure, a restricted scalar-multiple law on an almost-surely holding
event gives the unconditional law. -/
theorem _root_.ProbabilityTheory.HasLaw.of_restrict_of_ae_mem {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure β} {Z : Ω → β}
    {F : Set Ω} (h : HasLaw Z (P F • ν) (P.restrict F)) (hF : ∀ᵐ ω ∂P, ω ∈ F) :
    HasLaw Z ν P := by
  have huniv : HasLaw Z (P (univ ∩ F) • ν) (P.restrict (univ ∩ F)) := by simpa using h
  simpa using huniv.of_restrict_inter_of_ae_mem hF

end Restrict

/-- Nonnegative random variables whose real coercions have the same law are identically
distributed, even when defined on different measure spaces. -/
theorem _root_.ProbabilityTheory.HasLaw.identDistrib_nnreal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ≥0} {Y : Ω' → ℝ≥0} {μ : Measure ℝ}
    (hX : HasLaw (fun ω ↦ (X ω : ℝ)) μ P)
    (hY : HasLaw (fun ω ↦ (Y ω : ℝ)) μ Q) : IdentDistrib X Y P Q := by
  simpa only [Function.comp_def, Real.toNNReal_coe] using
    (hX.identDistrib hY).comp measurable_real_toNNReal

/-- Taking the natural floor of a real random variable whose law is the pushforward of a measure `μ`
on `ℕ` along `Nat.cast` recovers the law `μ` on `ℕ`. -/
theorem _root_.ProbabilityTheory.HasLaw.natFloor_of_map_natCast
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {μ : Measure ℕ}
    (hX : HasLaw X (μ.map (Nat.cast : ℕ → ℝ)) P) :
    HasLaw (fun ω ↦ ⌊X ω⌋₊) μ P := by
  have hc : Measurable (Nat.cast : ℕ → ℝ) := continuous_of_discreteTopology.measurable
  have hmap : (μ.map (Nat.cast : ℕ → ℝ)).map Nat.floor = μ := by
    rw [Measure.map_map Nat.measurable_floor hc]
    simp [Function.comp_def]
  simpa only [Function.comp_def, hmap] using
    (hasLaw_map Nat.measurable_floor.aemeasurable).comp hX

/-- A real random variable whose law is the pushforward of a measure on `ℕ` along `Nat.cast` almost
surely takes natural-number values. -/
theorem _root_.ProbabilityTheory.HasLaw.ae_exists_nat_eq_of_map_natCast
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {μ : Measure ℕ}
    (hX : HasLaw X (μ.map (Nat.cast : ℕ → ℝ)) P) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, X ω = n := by
  have hc : Measurable (Nat.cast : ℕ → ℝ) := continuous_of_discreteTopology.measurable
  have hmem : ∀ᵐ x ∂P.map X, x ∈ Set.range (Nat.cast : ℕ → ℝ) := by
    rw [hX.map_eq]
    exact ae_map_mem_range (Set.countable_range _).measurableSet hc.aemeasurable
  filter_upwards [ae_of_ae_map hX.aemeasurable hmem] with ω ⟨n, hn⟩
  exact ⟨n, hn.symm⟩

/-- If a measure `μ` on `ℕ` does not charge `0`, then a random variable with law `μ` is almost
surely at least `1`. -/
theorem _root_.ProbabilityTheory.HasLaw.ae_one_le_of_apply_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {μ : Measure ℕ} (hX : HasLaw X μ P) (h0 : μ {0} = 0) :
    ∀ᵐ ω ∂P, 1 ≤ X ω :=
  (hX.ae_iff .of_discrete).2 (by simpa [ae_iff] using h0)

/-- Completing the source measure does not change a random variable's law. -/
theorem _root_.ProbabilityTheory.HasLaw.completion (hT : HasLaw T ν μ) :
    HasLaw (fun x : NullMeasurableSpace X μ => T x) ν μ.completion := by
  have hmeas : AEMeasurable (fun x : NullMeasurableSpace X μ => T x) μ.completion :=
    ⟨hT.aemeasurable.mk T,
      hT.aemeasurable.measurable_mk.mono le_eventuallyMeasurableSpace le_rfl,
      hT.aemeasurable.ae_eq_mk⟩
  refine ⟨hmeas, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hmeas hA]
  -- The type tag on the preimage only records the completed source sigma-algebra.
  exact (Measure.completion_apply μ (T ⁻¹' A)).trans
    ((Measure.map_apply_of_aemeasurable hT.aemeasurable hA).symm.trans
      (congrArg (fun ρ : Measure Y => ρ A) hT.map_eq))

section Atom

variable [StandardBorelSpace Y]

/-- **A source atom constrains the law.** If `A` is a positive finite-mass measurable atom of
`μ`, then every law of a map from `μ` to a standard Borel space has a singleton of mass at least
`μ A`. -/
theorem _root_.ProbabilityTheory.HasLaw.exists_measure_atom_le_measure_singleton
    (h : HasLaw T ν μ) {A : Set X} (hAfin : μ A ≠ ⊤) (hAatom : μ.IsAtom A) :
    ∃ y : Y, μ A ≤ ν {y} := by
  obtain ⟨y, hy⟩ :=
    h.aemeasurable.restrict.exists_map_restrict_eq_smul_dirac_of_atom hAfin hAatom
  refine ⟨y, ?_⟩
  calc
    μ A = Measure.map T (μ.restrict A) {y} := by simp [hy]
    _ ≤ Measure.map T μ {y} :=
      Measure.map_mono_of_aemeasurable Measure.restrict_le_self h.aemeasurable {y}
    _ = ν {y} := by rw [h.map_eq]

/-- A measure with a positive finite-mass measurable atom has no map onto a standard Borel law
that is null on singletons. -/
theorem not_hasLaw_of_measure_atom [NullSingletonClass ν] {A : Set X} (hAfin : μ A ≠ ⊤)
    (hAatom : μ.IsAtom A) (T : X → Y) : ¬HasLaw T ν μ := by
  intro hT
  obtain ⟨y, hy⟩ := hT.exists_measure_atom_le_measure_singleton hAfin hAatom
  exact not_le_of_gt hAatom.pos (hy.trans_eq (measure_singleton y))

end Atom

/-- **A source point mass constrains the law.** A map moves all the mass of `{x}` to the single
point `T x`, so its law weighs `{T x}` at least as much as the source weighs `{x}`. No
measurability of the singletons is needed: the bound comes from
`MeasureTheory.Measure.le_map_apply_image`, which only uses a.e. measurability of the map. -/
theorem _root_.ProbabilityTheory.HasLaw.measure_singleton_le (h : HasLaw T ν μ) (x : X) :
    μ {x} ≤ ν {T x} := by
  simpa only [Set.image_singleton, h.map_eq] using Measure.le_map_apply_image h.aemeasurable {x}

/-- A map whose law is null on singletons has a source that is null on singletons. -/
theorem _root_.ProbabilityTheory.HasLaw.measure_singleton_eq_zero [NullSingletonClass ν]
    (h : HasLaw T ν μ) (x : X) : μ {x} = 0 :=
  nonpos_iff_eq_zero.1 ((h.measure_singleton_le x).trans_eq (measure_singleton _))

/-- Adjoining a coordinate with an s-finite measure `ν` to a random variable with law `μ` gives
the pair the product measure. -/
theorem _root_.ProbabilityTheory.HasLaw.prod_extension {Ω α E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace E] {X : Ω → α}
    {μ : Measure α} {P : Measure Ω} {ν : Measure E} [SFinite ν]
    (hX : HasLaw X μ P) :
    HasLaw (fun z : Ω × E => (X z.1, z.2)) (μ.prod ν) (P.prod ν) := by
  refine ⟨hX.aemeasurable.prodMap measurable_id.aemeasurable, ?_⟩
  -- The product-map measure identity is stated for `Prod.map`.
  have hpair : (fun z : Ω × E => (X z.1, z.2)) = Prod.map X id := by
    funext z
    rfl
  rw [hpair, ← Measure.map_prod_map_of_aemeasurable P ν hX.aemeasurable
    measurable_id.aemeasurable]
  rw [hX.map_eq, Measure.map_id]

/-- Applying an indexed family to an independent selector and noise variable gives the bind of the
component pushforwards. -/
theorem _root_.ProbabilityTheory.IndepFun.hasLaw_apply_bind_map
    {Ω I A B : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} {Z : Ω → I} {U : Ω → A} {μ : Measure I}
    {ρ : Measure A} {f : I → A → B} [IsFiniteMeasure μ] (hZU : IndepFun Z U P)
    (hZ : HasLaw Z μ P) (hU : HasLaw U ρ P)
    (hf : AEMeasurable (Function.uncurry f) (μ.prod ρ)) :
    HasLaw (fun ω ↦ f (Z ω) (U ω)) (μ.bind fun i ↦ ρ.map (f i)) P := by
  let _ : IsFiniteMeasure P := hZ.isFiniteMeasure
  let _ : IsFiniteMeasure ρ := hU.isFiniteMeasure_iff.mp inferInstance
  exact (HasLaw.mk hf (Measure.map_uncurry_prod_eq_bind_map μ ρ hf)).fun_comp
    (hZU.hasLaw_prod hZ hU)

/-- Applying an indexed family to an independent selector and noise variable gives the bind of any
component kernel that agrees almost everywhere with the component pushforwards. -/
theorem _root_.ProbabilityTheory.IndepFun.hasLaw_apply_bind
    {Ω I A B : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} {Z : Ω → I} {U : Ω → A} {μ : Measure I}
    {ρ : Measure A} {K : I → Measure B} {f : I → A → B} [IsFiniteMeasure μ]
    (hZU : IndepFun Z U P) (hZ : HasLaw Z μ P) (hU : HasLaw U ρ P)
    (hf : AEMeasurable (Function.uncurry f) (μ.prod ρ))
    (hK : (fun i ↦ ρ.map (f i)) =ᵐ[μ] K) :
    HasLaw (fun ω ↦ f (Z ω) (U ω)) (μ.bind K) P := by
  have h := hZU.hasLaw_apply_bind_map hZ hU hf
  rw [Measure.bind_congr_right hK] at h
  exact h

/-- Evaluating a countable family of potential random variables at a selector gives the bind of
their laws when the selector is independent of almost every component and the points of the index
space are measurable. Dependence between the potential variables themselves is allowed. -/
theorem _root_.ProbabilityTheory.HasLaw.eval_bind
    {Ω I B : Type*} [MeasurableSpace Ω] [Countable I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace B] {P : Measure Ω} {Z : Ω → I}
    {μ : Measure I} {K : I → Measure B} {Y : I → Ω → B} (hZ : HasLaw Z μ P)
    (hZY : ∀ᵐ i ∂μ, IndepFun Z (Y i) P) (hY : ∀ᵐ i ∂μ, HasLaw (Y i) (K i) P) :
    HasLaw (fun ω ↦ Y (Z ω) ω) (μ.bind K) P := by
  have hZi (i : I) : P (Z ⁻¹' {i}) = μ {i} := hZ.measure_eq (measurableSet_singleton i)
  have hZY' := ae_iff_of_countable.1 hZY
  have hY' := ae_iff_of_countable.1 hY
  have hsel : AEMeasurable (fun ω ↦ Y (Z ω) ω) P :=
    hZ.aemeasurable.eval_selector_of_countable fun i hi ↦
      (hY' i (hZi i ▸ hi)).aemeasurable
  refine ⟨hsel, ?_⟩
  have hK : Measurable K := Measurable.of_discrete
  have hbind : μ.bind K = Measure.sum (fun i ↦ μ {i} • K i) := by
    calc
      μ.bind K = (Measure.sum fun i ↦ μ {i} • Measure.dirac i).bind K := by
        rw [Measure.sum_smul_dirac]
      _ = Measure.sum (fun i ↦ (μ {i} • Measure.dirac i).bind K) :=
        Measure.bind_sum _ _ hK.aemeasurable
      _ = Measure.sum (fun i ↦ μ {i} • K i) := by
        congr 1
        funext i
        rw [Measure.bind_smul _ _ hK.aemeasurable, Measure.dirac_bind hK]
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hsel hs, hbind, Measure.sum_apply _ hs]
  have hpre : (fun ω ↦ Y (Z ω) ω) ⁻¹' s = ⋃ i, Z ⁻¹' {i} ∩ Y i ⁻¹' s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨Z ω, rfl, h⟩, fun ⟨_i, hi, h⟩ ↦ hi ▸ h⟩
  rw [hpre, measure_iUnion₀]
  · simp only [smul_apply, smul_eq_mul]
    apply tsum_congr
    intro i
    by_cases hi : μ {i} = 0
    · rw [measure_mono_null Set.inter_subset_left (hZi i |>.trans hi), hi, zero_mul]
    · have hYi : P (Y i ⁻¹' s) = K i s := (hY' i hi).measure_eq hs
      rw [(hZY' i hi).measure_inter_preimage_eq_mul {i} s (measurableSet_singleton i) hs,
        hZi i, hYi]
  · intro i j hij
    exact Disjoint.aedisjoint
      (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        ((Set.disjoint_singleton.2 hij).preimage Z))
  · intro i
    by_cases hi : μ {i} = 0
    · exact NullMeasurableSet.of_null
        (measure_mono_null Set.inter_subset_left (hZi i |>.trans hi))
    · exact (hZ.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton i)).inter
        ((hY' i hi).aemeasurable.nullMeasurableSet_preimage hs)

/-- **A nonzero source singleton has no transport onto a law that is null on singletons.** This
is the basic infeasibility of the Monge problem: no map can push such a source measure onto such
a target measure. -/
theorem not_hasLaw_of_measure_singleton_ne_zero [NullSingletonClass ν] {x : X}
    (hx : μ {x} ≠ 0) (T : X → Y) : ¬HasLaw T ν μ :=
  fun h ↦ hx (h.measure_singleton_eq_zero x)

/-- A map almost everywhere equal to `T ∘ s`, where `s` has law `μ` and `T` is `μ`-almost
everywhere measurable, is almost everywhere measurable. -/
theorem _root_.ProbabilityTheory.HasLaw.aemeasurable_of_ae_eq_comp {Ω : Type*}
    [MeasurableSpace Ω] {m : Measure Ω} {s : Ω → X} {U : Ω → Y} (hs : HasLaw s μ m)
    (hT : AEMeasurable T μ) (h : U =ᵐ[m] T ∘ s) : AEMeasurable U m :=
  ((hasLaw_map hT).comp hs).aemeasurable.congr h.symm

/-- Multiplying a fixed vector by a scalar random variable `a` with a prescribed law gives an almost
everywhere strongly measurable function `a • x`. The vector space need not be separable. -/
theorem _root_.ProbabilityTheory.HasLaw.aestronglyMeasurable_smul_const {Ω 𝕜 E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝕜] [TopologicalSpace 𝕜]
    [TopologicalSpace.PseudoMetrizableSpace 𝕜] [SecondCountableTopology 𝕜]
    [OpensMeasurableSpace 𝕜] [TopologicalSpace E] [SMul 𝕜 E] [ContinuousSMul 𝕜 E]
    {P : Measure Ω} {ν : Measure 𝕜} {a : Ω → 𝕜} (ha : HasLaw a ν P) (x : E) :
    AEStronglyMeasurable (fun ω ↦ a ω • x) P :=
  ha.aemeasurable.aestronglyMeasurable.smul_const x

/-- An a.e. measurable map transports a Dirac measure exactly onto the Dirac measure at its
value. The a.e. measurability is exactly what `ProbabilityTheory.HasLaw` already asks for. -/
theorem hasLaw_dirac_source_iff {x : X} (hT : AEMeasurable T (Measure.dirac x)) :
    HasLaw T ν (Measure.dirac x) ↔ ν = Measure.dirac (T x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hT, ?_⟩⟩
  · rw [← h.map_eq, Measure.map_dirac₀ hT]
  · rw [Measure.map_dirac₀ hT, h]

/-- **A Dirac source admits no non-Dirac law.** No map at all pushes a Dirac measure onto a
measure that is not itself a Dirac measure: a map carries its own a.e. measurability along with
the law it is claimed to have. -/
theorem not_hasLaw_dirac_source_of_forall_ne_dirac (hν : ∀ y : Y, ν ≠ Measure.dirac y) (x : X) :
    ¬HasLaw T ν (Measure.dirac x) :=
  fun h ↦ hν (T x) ((hasLaw_dirac_source_iff h.aemeasurable).1 h)

/-- An a.e. measurable map whose level set `{T = y}` has mass one has the Dirac measure at `y` as
its law. This is the analogue of `ProbabilityTheory.hasLaw_dirac_of_ae_eq` with the almost sure
equality `T =ᵐ[μ] fun _ ↦ y` replaced by `μ {T = y} = 1`. Singletons of `Y` need not be
measurable, so `{T = y}` need not be a measurable event and `μ` is evaluated on it as an outer
measure. The measure is only assumed to be zero or a probability measure; the hypothesis `h` rules
out the zero measure. -/
theorem hasLaw_dirac_of_prob_eq_one [IsZeroOrProbabilityMeasure μ] {y : Y}
    (hT : AEMeasurable T μ) (h : μ {x | T x = y} = 1) : HasLaw T (Measure.dirac y) μ :=
  ⟨hT, Measure.eq_dirac_of_measure_singleton_eq_one <|
    one_le_prob_iff.1 (h.ge.trans (Measure.le_map_apply hT {y}))⟩

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y] {s : Set X}

/-- **A continuous transport map sends its domain into the support of its law.** Let `T` be
continuous on a set `s` carrying `μ` and contained in the support of `μ`. Then `T` maps all of
`s`, not merely almost all of it, into the support of the law `ν` of `T`. -/
theorem _root_.ProbabilityTheory.HasLaw.mapsTo_support_of_continuousOn (h : HasLaw T ν μ)
    (hμs : ∀ᵐ x ∂μ, x ∈ s) (hsμ : s ⊆ μ.support) (hT : ContinuousOn T s) :
    Set.MapsTo T s ν.support := by
  intro x hx
  rw [Measure.support_eq_forall_isOpen]
  intro U hxU hU
  obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hT x hx (hU.mem_nhds hxU))
  calc 0 < μ V := (Measure.mem_support_iff_forall x).1 (hsμ hx) V hV
    _ = μ (V ∩ s) := (measure_inter_conull (ae_iff.1 hμs)).symm
    _ ≤ μ (T ⁻¹' U) := measure_mono hVs
    _ ≤ ν U := h.map_eq ▸ Measure.le_map_apply h.aemeasurable U

variable [OpensMeasurableSpace Y]

/-- **A continuous map from a connected source cannot split its law.** Let `T` be continuous on
a preconnected set `s` carrying `μ` and contained in the support of `μ`, into a space whose open
sets are measurable. If the law `ν` of `T` is carried by the union of two disjoint closed sets, then
it does not charge one of them. -/
theorem _root_.ProbabilityTheory.HasLaw.measure_eq_zero_or_measure_eq_zero_of_continuousOn
    (h : HasLaw T ν μ) (hs : IsPreconnected s) (hμs : ∀ᵐ x ∂μ, x ∈ s) (hsμ : s ⊆ μ.support)
    (hT : ContinuousOn T s) {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hνAB : ν (A ∪ B)ᶜ = 0) : ν A = 0 ∨ ν B = 0 := by
  -- If `T` maps `s` into one closed set, the other one has a null preimage, contained in `sᶜ`.
  have hnull : ∀ {C D : Set Y}, IsClosed D → Set.MapsTo T s C → Disjoint C D → ν D = 0 :=
    fun {C D} hD hTC hCD => by
      rw [← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable hD.measurableSet]
      refine measure_mono_null ?_ (ae_iff.1 hμs)
      exact fun x hx hxs => hCD.notMem_of_mem_left (hTC hxs) hx
  have hsub := isPreconnected_iff_subset_of_disjoint_closed.1 (hs.image T hT) A B hA hB
    ((h.mapsTo_support_of_continuousOn hμs hsμ hT).mono_right
      (Measure.support_subset_of_isClosed (hA.union hB) (mem_ae_iff.2 hνAB))).image_subset
    (by rw [hAB.inter_eq, Set.inter_empty])
  rcases hsub with hsA | hsB
  · exact Or.inr (hnull hB (Set.mapsTo_iff_image_subset.2 hsA) hAB)
  · exact Or.inl (hnull hA (Set.mapsTo_iff_image_subset.2 hsB) hAB.symm)

end Topology

section Projective

/-- For an almost-everywhere measurable sample-path map on a finite measure space, having path law
`ρ` is equivalent to every finite-dimensional restriction `I.restrict (X · ω)` having law
`ρ.map I.restrict`. Finiteness of `ρ` need not be assumed separately. -/
theorem _root_.ProbabilityTheory.hasLaw_pi_iff_forall_finset_restrict
    {T Ω : Type*} {𝓧 : T → Type*} [MeasurableSpace Ω] [∀ t, MeasurableSpace (𝓧 t)]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ρ : Measure (∀ t, 𝓧 t)} {X : (t : T) → Ω → 𝓧 t}
    (hX : AEMeasurable (fun ω t ↦ X t ω) μ) :
    HasLaw (fun ω t ↦ X t ω) ρ μ ↔
      ∀ I : Finset T, HasLaw (fun ω ↦ I.restrict (X · ω)) (ρ.map I.restrict) μ := by
  refine ⟨fun h I ↦ (hasLaw_map (Finset.measurable_restrict I).aemeasurable).comp h, fun h ↦ ?_⟩
  have (I : Finset T) : IsFiniteMeasure (ρ.map I.restrict) := (h I).map_eq ▸ inferInstance
  have hlim : IsProjectiveLimit (μ.map (fun ω t ↦ X t ω)) (fun I ↦ ρ.map I.restrict) :=
    fun I ↦ (isProjectiveLimit_map hX I).trans (h I).map_eq
  exact ⟨hX, hlim.unique fun _ ↦ rfl⟩

end Projective

/-- A random variable whose difference with an almost surely vanishing one has the law `ν` has the
law `ν` itself. For example, the increment of a process from a start at zero has the law of its
value. -/
theorem _root_.ProbabilityTheory.HasLaw.of_sub_of_ae_eq_zero {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [SubNegZeroMonoid E] {P : Measure Ω} {ν : Measure E} {U V : Ω → E}
    (h : HasLaw (U - V) ν P) (hV : V =ᵐ[P] 0) : HasLaw U ν P :=
  h.congr (hV.mono fun ω hω ↦ by simp [hω])

section Limit

open Filter
open scoped Topology

/-- An almost-sure limit along a countably generated nontrivial filter preserves a common law
into a Borel space with outer closed approximation. Only finiteness of the source measure is
required; no moment bound on the random variables is needed. -/
theorem _root_.ProbabilityTheory.HasLaw.of_ae_tendsto {ι Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : Measure E} {X : ι → Ω → E} {Y : Ω → E}
    (hX : ∀ᶠ i in l, HasLaw (X i) ν μ) (hY : AEMeasurable Y μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (Y ω))) :
    HasLaw Y ν μ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hX.exists
  by_cases hμ0 : μ Set.univ = 0
  · have hμ : μ = 0 := Measure.measure_univ_eq_zero.1 hμ0
    subst hμ
    have hν : ν = 0 := by simpa using hi₀.map_eq.symm
    exact hν ▸ ⟨hY, by simp⟩
  · let P : Measure Ω := (μ Set.univ)⁻¹ • μ
    have : IsProbabilityMeasure P :=
      ⟨by simp [P, ENNReal.inv_mul_cancel hμ0 (measure_ne_top μ Set.univ)]⟩
    let X' : ι → Ω → E := fun i ↦ if HasLaw (X i) ν μ then X i else X i₀
    have hX' (i : ι) : HasLaw (X' i) ν μ := by
      dsimp only [X']
      split_ifs with hi
      · exact hi
      · exact hi₀
    have hX'P (i : ι) : HasLaw (X' i) ((μ Set.univ)⁻¹ • ν) P :=
      ⟨(hX' i).aemeasurable.smul_measure _, by
        rw [Measure.map_smul _ (hX' i).aemeasurable, (hX' i).map_eq]⟩
    have hYP : AEMeasurable Y P := hY.smul_measure _
    have hlim' : ∀ᵐ ω ∂P, Tendsto (fun i ↦ X' i ω) l (𝓝 (Y ω)) := by
      filter_upwards [Measure.ae_smul_measure hlim _] with ω hω
      exact hω.congr' (hX.mono fun i hi ↦ by simp [X', hi])
    have h1 : TendstoInDistribution X' l Y (fun _ ↦ P) P :=
      tendstoInDistribution_of_ae_tendsto (fun i ↦ (hX'P i).aemeasurable) hYP hlim'
    have h2 : TendstoInDistribution X' l (X' i₀) (fun _ ↦ P) P :=
      tendstoInDistribution_of_identDistrib i₀
        (fun j ↦ ⟨(hX'P i₀).aemeasurable, (hX'P j).aemeasurable,
          (hX'P i₀).map_eq.trans (hX'P j).map_eq.symm⟩)
        (IdentDistrib.refl (hX'P i₀).aemeasurable)
    have hmap : P.map Y = P.map (X' i₀) := tendstoInDistribution_unique X' h1 h2
    refine ⟨hY, ?_⟩
    have hsmul : (μ Set.univ)⁻¹ • μ.map Y = (μ Set.univ)⁻¹ • ν := by
      rw [Measure.map_smul _ hY, Measure.map_smul _ (hX' i₀).aemeasurable,
        (hX' i₀).map_eq] at hmap
      exact hmap
    have h := congrArg (μ Set.univ • ·) hsmul
    simpa [smul_smul, ENNReal.mul_inv_cancel hμ0 (measure_ne_top μ Set.univ)] using h

/-- In a pseudo-metrizable Borel space, almost-everywhere measurability of the limit is automatic,
so an almost-sure limit of random variables eventually sharing a law retains that law. -/
theorem _root_.ProbabilityTheory.HasLaw.of_ae_tendsto_metrizable {ι Ω E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure E} {X : ι → Ω → E} {Y : Ω → E}
    (hX : ∀ᶠ i in l, HasLaw (X i) ν μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (Y ω))) :
    HasLaw Y ν μ := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hu.eventually hX)
  have hY : AEMeasurable Y μ := aemeasurable_of_tendsto_metrizable_ae'
    (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).aemeasurable)
    (hlim.mono fun ω hω ↦ (hω.comp hu).comp (tendsto_add_atTop_nat N))
  exact HasLaw.of_ae_tendsto hX hY hlim

end Limit

end Probability

end TauCeti
