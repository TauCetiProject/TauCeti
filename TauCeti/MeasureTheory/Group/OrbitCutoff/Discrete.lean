/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
public import TauCeti.MeasureTheory.Measure.Count.Topology
public import TauCeti.MeasureTheory.Measure.Haar.Unimodular
public import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Orbit cutoffs of proper actions and of discrete subgroups

A proper action of a group `H` on a σ-compact Hausdorff space has an orbit cutoff for every nonzero
right invariant measure on `H` that is finite on compact sets
(`MeasureTheory.hasOrbitCutoff_of_properSMul`). This applies to a closed subgroup of a σ-compact,
second countable Hausdorff topological group acting by left multiplication
(`MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed`), where left invariance is enough if the
subgroup is commutative (`MeasureTheory.Subgroup.hasOrbitCutoff_of_isMulCommutative`), and to a
subgroup of a countable group with counting measure (`MeasureTheory.Subgroup.hasOrbitCutoff_count`).
In particular a discrete subgroup `Γ` of a σ-compact Hausdorff topological group `G`, with counting
measure, acting on `G` by left multiplication has one, and `Γ.cutoffMeasure μ` computes integrals
over `Γ \ G` for a left Haar measure `μ`: `∫_{Γ\G} ∑_{γ ∈ Γ} f (γ g) dg = ∫_G f dμ`
(`Subgroup.integral_cutoffMeasure_tsum`), with right-translation invariance for bi-invariant `μ`
(`Subgroup.integrable_cutoffMeasure_mul_right_iff` and `Subgroup.integral_cutoffMeasure_mul_right`).

The total mass of `Γ.cutoffMeasure μ` is the covolume `vol(Γ \ G)`: for any fundamental domain `s`
of the action of `Γ`, the integral over `Γ \ G` of an invariant function is its integral over `s`
(`MeasureTheory.IsOrbitCutoff.lintegral_withDensity_eq_setLIntegral`), so the cutoff measure has the
mass `MeasureTheory.covolume Γ G μ` (`MeasureTheory.cutoffMeasure_univ_eq_covolume`), and a
measurable invariant function has the same distribution under the cutoff measure as over `s`
(`MeasureTheory.identDistrib_cutoffMeasure_restrict`). If the
covolume is finite, `μ` is also right invariant
(`Subgroup.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure`), and the covolume is finite when
some compact set meets every orbit (`Subgroup.isFiniteMeasure_cutoffMeasure_of_isCompact`) or when
the quotient `G ⧸ Γ` is compact (`Subgroup.instIsFiniteMeasureCutoffMeasure`); then
continuous left `Γ`-invariant functions are integrable over `Γ \ G`
(`Subgroup.integrable_cutoffMeasure_of_isCompact`), with integrals that depend continuously on
parameters (`Subgroup.continuous_integral_cutoffMeasure_of_isCompact`), and closed subgroups
containing `Γ` are unimodular (`Subgroup.isMulRightInvariant_of_le_of_isCompact`).

Finally, the integral over a quotient by a countable group acting diagonally on a product of a
subgroup `R ⊂ G` and `G` may be taken over either factor
(`MeasureTheory.integral_cutoff_swap`), and unfolding a `tsum` over a discrete subgroup `Γ` of a
σ-compact Hausdorff topological group `G` against a measure-preserving map `ψ : G → Z` with an
s-finite parameter space `(Y, m)` integrates to `∫ q, f q ∂(m.prod ζ)`
(`MeasureTheory.Subgroup.integral_cutoffMeasure_tsum_param`).

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.

The statements and proofs are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/QuotientMeasure/Basic.lean`
(`New.hasCutoff_of_proper`, `New.integral_quotMeasure_tsum`,
`New.isMulRightInvariant_of_finite_covolume`, `New.isFiniteMeasure_quotMeasure_of_cocompact`),
`src/Lib/Adelic/QuotientMeasure/MovingTheQuotient.lean` (`New.integral_cutoff_swap`), and
`src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` (`New.Exchange.integral_ideleClass_tsum`,
generalized here to arbitrary σ-compact Hausdorff topological groups `G`, arbitrary
measure-preserving maps `ψ : G → Z`, arbitrary s-finite parameter spaces `(Y, m)`, and arbitrary
integrable `f : Y × Z → E`). The comparison with fundamental domains is new.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set

open scoped ENNReal Pointwise Topology

namespace MeasureTheory

/-! ### Existence of cutoffs for proper actions -/

section Proper

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X] [Group H] [MulAction H X]
  [MeasurableMul H] [MeasurableSMul₂ H X] [TopologicalSpace H] [TopologicalSpace X]

/-- A proper action of `H` on a σ-compact Hausdorff space has an orbit cutoff for every nonzero
s-finite right invariant measure `ν` on `H` that is finite on compact sets. -/
@[to_additive hasAddOrbitCutoff_of_properVAdd /-- A proper additive action of `H` on a σ-compact
Hausdorff space has an additive orbit cutoff for every nonzero s-finite right invariant measure
`ν` on `H` that is finite on compact sets. -/]
instance hasOrbitCutoff_of_properSMul {ν : Measure H} [SFinite ν] [ν.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] [SigmaCompactSpace X] [T2Space X]
    [OpensMeasurableSpace X] [ProperSMul H X] : HasOrbitCutoff ν X := by
  classical
  -- Exhaust `X` by compact sets `K n` and let `t n x = ν {h | h • x ∈ K n}`: it is finite by
  -- properness and constant on orbits. The cutoff is `(t n x)⁻¹` on `K n`, for the least `n` with
  -- `t n x > 0`, and `0` off `K n`.
  let K : ℕ → Set X := compactCovering X
  let t (n : ℕ) (x : X) : ℝ≥0∞ := ν {h : H | h • x ∈ K n}
  have h_pos (x : X) : ∃ n, 0 < t n x := by
    by_contra! h_null
    have h_union : ⋃ n, {h : H | h • x ∈ K n} = univ := by
      ext h; simpa using exists_mem_compactCovering (h • x)
    have : ν univ = 0 := by
      rw [← h_union]; exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (h_null n)
    exact NeZero.ne ν (measure_univ_eq_zero.1 this)
  have h_fin (n : ℕ) (x : X) : t n x ≠ ∞ := by
    have : IsCompact {h : H | h • x ∈ K n} := by
      simpa using ProperSMul.isCompact_setOfPred_inter_nonempty (G := H)
        (isCompact_singleton (x := x)) (isCompact_compactCovering X n)
    exact this.measure_ne_top
  have h_inv (n : ℕ) (x : X) (g : H) : t n (g • x) = t n x := by
    simpa [t, mul_smul] using measure_preimage_mul_right ν g {h | h • x ∈ K n}
  have h_meas (n : ℕ) : Measurable (t n) :=
    measurable_measure_prodMk_right
      (measurable_smul (isCompact_compactCovering X n).measurableSet)
  let β (x : X) : ℝ≥0∞ := (K (Nat.find (h_pos x))).indicator (t (Nat.find (h_pos x)))⁻¹ x
  have hβ_meas : Measurable β :=
    .find (fun n ↦ (h_meas n).inv.indicator (isCompact_compactCovering X n).measurableSet)
      (fun n ↦ h_meas n measurableSet_Ioi) h_pos
  refine ⟨β, hβ_meas, fun x ↦ ?_⟩
  set n := Nat.find (h_pos x) with hn
  have hβ (h : H) :
      β (h • x) = ((fun g : H ↦ g • x) ⁻¹' K n).indicator (fun _ ↦ (t n x)⁻¹) h := by
    simp [β, indicator, h_inv, hn]
  simp only [hβ]
  rw [lintegral_indicator_const (measurable_smul_const x
    (isCompact_compactCovering X n).measurableSet)]
  exact ENNReal.inv_mul_cancel (Nat.find_spec (h_pos x)).ne' (h_fin n x)

end Proper

/-! ### Comparison with fundamental domains -/

section FundamentalDomain

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X] [Group H] [MulAction H X]
  [Countable H] [MeasurableSingletonClass H] [MeasurableConstSMul H X] {μ : Measure X}
  [SMulInvariantMeasure H X μ] {β : X → ℝ≥0∞} {s : Set X}

/-- For a countable group with counting measure, the integral over `H \ X` of an invariant
function `F ≥ 0` against an orbit cutoff is its integral over any fundamental domain. -/
@[to_additive /-- For a countable additive group with counting measure, the integral over `H \ X`
of an invariant function `F ≥ 0` against an additive orbit cutoff is its integral over any additive
fundamental domain. -/]
theorem IsOrbitCutoff.lintegral_withDensity_eq_setLIntegral
    (hβ : IsOrbitCutoff (count : Measure H) β) (hs : IsFundamentalDomain H s μ) {F : X → ℝ≥0∞}
    (hF : Measurable F) (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    ∫⁻ x, F x ∂μ.withDensity β = ∫⁻ x in s, F x ∂μ := by
  -- Split `X` into the translates of `s`; on `s` the weights `β (h • x)` sum to one.
  have h_sum (x : X) : ∑' h : H, β (h • x) = 1 := (isOrbitCutoff_count_iff.1 hβ).2 x
  have hβm := hβ.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hβm hF, hs.lintegral_eq_tsum'',
    ← lintegral_tsum fun h ↦ by fun_prop]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply, hF_inv, ENNReal.tsum_mul_right, h_sum, one_mul]

/-- The total mass of the measure computing integrals over `H \ X`, for a countable group with
counting measure, is the covolume of the action. -/
@[to_additive addCutoffMeasure_univ_eq_addCovolume /-- The total mass of the measure computing
integrals over `H \ X`, for a countable additive group with counting measure, is the additive
covolume of the action. -/]
theorem cutoffMeasure_univ_eq_covolume [HasOrbitCutoff (count : Measure H) X]
    [HasFundamentalDomain H X μ] :
    (count : Measure H).cutoffMeasure μ univ = covolume H X μ := by
  obtain ⟨s, hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := H) (α := X) (ν := μ)
  have := (isOrbitCutoff_orbitCutoff (count : Measure H)).lintegral_withDensity_eq_setLIntegral
    (μ := μ) hs measurable_const (F := fun _ ↦ 1) fun _ _ ↦ rfl
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at this
  rw [cutoffMeasure_def, this, hs.covolume_eq_volume]

/-- **The cutoff measure and a fundamental domain give invariant functions the same distribution.**
For a countable group with counting measure and a fundamental domain `s`, a measurable invariant
function has the same distribution under the cutoff measure of `μ` as under `μ` restricted
to `s`. -/
@[to_additive identDistrib_addCutoffMeasure_restrict
/-- For a countable additive group with counting measure and an additive fundamental
domain `s`, a measurable invariant function has the same distribution under the cutoff measure of
`μ` as under `μ` restricted to `s`. -/]
theorem identDistrib_cutoffMeasure_restrict [HasOrbitCutoff (count : Measure H) X]
    (hs : IsFundamentalDomain H s μ) {Y : Type*} [MeasurableSpace Y] {F : X → Y}
    (hF : Measurable F) (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F F ((count : Measure H).cutoffMeasure μ) (μ.restrict s) := by
  refine ⟨hF.aemeasurable, hF.aemeasurable, Measure.ext fun A hA ↦ ?_⟩
  -- Compare the integrals of the indicator function of `F ⁻¹' A`.
  have h := (isOrbitCutoff_orbitCutoff (count : Measure H)).lintegral_withDensity_eq_setLIntegral
    (μ := μ) hs (F := (F ⁻¹' A).indicator 1) (measurable_one.indicator (hF hA))
    fun h x ↦ by by_cases hx : F x ∈ A <;> simp [indicator, hF_inv, hx]
  rwa [lintegral_indicator_one (hF hA), lintegral_indicator_one (hF hA), ← cutoffMeasure_def,
    ← map_apply hF hA, ← map_apply hF hA] at h

end FundamentalDomain

namespace Subgroup

/-- **Closed subgroups act with orbit cutoffs.** Let `H` be a closed subgroup of a σ-compact,
second countable Hausdorff topological group `G` and `ν` a nonzero s-finite right invariant
measure on `H`, finite on compact sets. Then the action of `H` on `G` by left multiplication has
an orbit cutoff for `ν`: a measurable `β : G → ℝ≥0∞` with `∫⁻ h, β (h • g) ∂ν = 1` for every `g`.
The action is proper, as `H` is closed. -/
@[to_additive _root_.MeasureTheory.AddSubgroup.hasAddOrbitCutoff_of_isClosed /-- **Closed additive
subgroups act with additive orbit cutoffs.** Let `H` be a closed additive subgroup of a σ-compact,
second countable Hausdorff topological additive group `G` and `ν` a nonzero s-finite right invariant
measure on `H`, finite on compact sets. Then the additive action of `H` on `G` by left addition has
an additive orbit cutoff for `ν`: a measurable `β : G → ℝ≥0∞` with `∫⁻ h, β (h +ᵥ g) ∂ν = 1` for
every `g`. The additive action is proper, as `H` is closed. -/]
theorem hasOrbitCutoff_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SigmaCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [OpensMeasurableSpace G] {H : Subgroup G} [IsClosed (H : Set G)]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [SFinite ν] [ν.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] : HasOrbitCutoff ν G := by
  -- a cutoff for the Borel σ-algebra of `G` is measurable for any finer σ-algebra
  have hb : @HasOrbitCutoff _ _ ν _ (borel G) _ := by
    let _ : MeasurableSpace G := borel G
    have : BorelSpace G := ⟨rfl⟩
    exact hasOrbitCutoff_of_properSMul
  obtain ⟨β, hβ, hβ_one⟩ := hb.exists_isOrbitCutoff
  exact ⟨β, hβ.mono OpensMeasurableSpace.borel_le le_rfl, hβ_one⟩

/-- **Closed commutative subgroups act with orbit cutoffs** for every nonzero invariant measure that
is finite on compact sets, such as a Haar measure. -/
theorem hasOrbitCutoff_of_isMulCommutative {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SigmaCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [OpensMeasurableSpace G] {H : Subgroup G} [IsMulCommutative H]
    (hH : IsClosed (H : Set G)) [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
    [ν.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ν] [NeZero ν] : HasOrbitCutoff ν G := by
  have : SigmaCompactSpace H := hH.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  have : ν.IsMulRightInvariant := by open scoped IsMulCommutative in infer_instance
  exact hasOrbitCutoff_of_isClosed ν

/-- **Subgroups of a countable group act with orbit cutoffs.** The action of a subgroup of a
countable group by left multiplication has an orbit cutoff for counting measure. No topology on the
group is needed. -/
@[to_additive _root_.MeasureTheory.AddSubgroup.hasAddOrbitCutoff_count /-- **Subgroups of a
countable additive group act with orbit cutoffs.** The additive action of a subgroup of a countable
additive group by left addition has an additive orbit cutoff for counting measure. No topology on
the group is needed. -/]
instance hasOrbitCutoff_count {G : Type*} [Group G] [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (H : Subgroup G) : HasOrbitCutoff (count : Measure H) G := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : IsClosed (H : Set G) := isClosed_discrete _
  exact hasOrbitCutoff_of_isClosed _

end Subgroup

/-! ### Discrete subgroups -/

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] {μ : Measure G} [μ.IsHaarMeasure]

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- **Unfolding over a discrete subgroup** (Weil's formula): for `f` integrable for a left Haar
measure `μ`, `g ↦ ∑ γ, f (γ g)` is integrable over `Γ \ G` and its integral is `∫ f dμ`. -/
@[to_additive _root_.MeasureTheory.AddSubgroup.integral_cutoffMeasure_tsum /-- **Unfolding over a
discrete additive subgroup** (Weil's formula): for `f` integrable for a left additive Haar measure
`μ`, `g ↦ ∑ γ, f (γ + g)` is integrable over `Γ \ G` and its integral is `∫ f dμ`. -/]
theorem integral_cutoffMeasure_tsum [SigmaCompactSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : G → E} (hf : Integrable f μ) :
    Integrable (fun g ↦ ∑' γ : Γ, f (γ * g)) (Γ.cutoffMeasure μ) ∧
      ∫ g, ∑' γ : Γ, f (γ * g) ∂Γ.cutoffMeasure μ = ∫ g, f g ∂μ := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  exact (measurePreserving_cutoffMeasure (ν := (count : Measure Γ))).integral_tsum hf

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- **Parameterized unfolding over a discrete subgroup.** For a discrete subgroup `Γ` of a
σ-compact Hausdorff topological group `G`, a left Haar measure `μ` on `G`, a measure-preserving
map `ψ : G → Z` into a measure `ζ`, an s-finite parameter space `(Y, m)`, and an integrable
function `f : Y × Z → E`, the `Γ`-sum `(g, y) ↦ ∑' γ : Γ, f (y, ψ (γ * g))` is integrable on
`(G × Y, (Γ.cutoffMeasure μ).prod m)` and integrates to `∫ q, f q ∂(m.prod ζ)`. -/
theorem integral_cutoffMeasure_tsum_param [SigmaCompactSpace G]
    {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ζ : Measure Z} {ψ : G → Z} (hψ : MeasurePreserving ψ μ ζ)
    (m : Measure Y) [SFinite m] {f : Y × Z → E} (hf : Integrable f (m.prod ζ)) :
    Integrable (fun p : G × Y ↦ ∑' γ : Γ, f (p.2, ψ (γ * p.1))) ((Γ.cutoffMeasure μ).prod m) ∧
      ∫ p : G × Y, ∑' γ : Γ, f (p.2, ψ (γ * p.1)) ∂((Γ.cutoffMeasure μ).prod m) =
        ∫ q : Y × Z, f q ∂(m.prod ζ) := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  exact (hψ.comp
    (measurePreserving_cutoffMeasure (ν := (count : Measure Γ)))).integral_tsum_param m hf

omit [LocallyCompactSpace G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- **Right-translation invariance of integrability over `Γ \ G`.** For a discrete subgroup `Γ` of
a σ-compact Hausdorff topological group `G` and a bi-invariant s-finite measure `μ`, right
translation by `c : G` preserves integrability of a measurable left `Γ`-invariant function against
`Γ.cutoffMeasure μ`. -/
theorem integrable_cutoffMeasure_mul_right_iff [SigmaCompactSpace G]
    [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (c : G) {F : G → E} (hF : Measurable F) (hF_inv : ∀ γ : Γ, ∀ g : G, F (γ * g) = F g) :
    Integrable (fun g ↦ F (g * c)) (Γ.cutoffMeasure μ) ↔ Integrable F (Γ.cutoffMeasure μ) := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  exact (identDistrib_cutoffMeasure_mul_right (ν := (count : Measure Γ)) (μ := μ) c hF
    hF_inv).integrable_iff

omit [LocallyCompactSpace G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- **Right-translation invariance of integrals over `Γ \ G`.** For a discrete subgroup `Γ` of a
σ-compact Hausdorff topological group `G` and a bi-invariant s-finite measure `μ`, right translation
by `c : G` preserves the integral of a measurable left `Γ`-invariant function against
`Γ.cutoffMeasure μ`. -/
theorem integral_cutoffMeasure_mul_right [SigmaCompactSpace G]
    [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : G) {F : G → E} (hF : Measurable F) (hF_inv : ∀ γ : Γ, ∀ g : G, F (γ * g) = F g) :
    ∫ g, F (g * c) ∂Γ.cutoffMeasure μ = ∫ g, F g ∂Γ.cutoffMeasure μ := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  exact (identDistrib_cutoffMeasure_mul_right (ν := (count : Measure Γ)) (μ := μ) c hF
    hF_inv).integral_eq

/-- The measure computing integrals over `Γ \ G` is not zero. -/
@[to_additive _root_.MeasureTheory.AddSubgroup.instNeZeroCutoffMeasure /-- The measure computing
integrals over `Γ \ G` is not zero. -/]
instance instNeZeroCutoffMeasure : NeZero (Γ.cutoffMeasure μ) :=
  ⟨fun h_zero ↦ by
    have : Countable Γ := Γ.countable_of_discreteTopology
    have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
    have h_map : ((Γ.cutoffMeasure μ).prod count).map (fun p : G × Γ ↦ p.2 • p.1) = μ :=
      measurePreserving_cutoffMeasure.map_eq
    simp only [h_zero, zero_prod, Measure.map_zero] at h_map
    exact NeZero.ne μ h_map.symm⟩

/-- **A group with a lattice is unimodular**: if `Γ` is discrete and `Γ \ G` has finite volume for
the left Haar measure `μ`, then `μ` is also right invariant. -/
theorem isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure
    [IsFiniteMeasure (Γ.cutoffMeasure μ)] : μ.IsMulRightInvariant := by
  -- Right translation by `g` scales `μ` by the modular character and commutes with the action of
  -- `Γ`, so `Γ \ G` has the same volume for `μ` and for the scaled measure.
  refine ⟨fun g ↦ ?_⟩
  have h_mod : μ.map (· * g) = modularCharacterFun g • μ :=
    map_right_mul_eq_modularCharacterFun_smul μ g
  have h_vol : ∫⁻ _, 1 ∂Γ.cutoffMeasure (modularCharacterFun g • μ) =
      ∫⁻ _, 1 ∂Γ.cutoffMeasure μ :=
    (identDistrib_cutoffMeasure_comp (.id (count : Measure Γ)) ⟨measurable_mul_const g, h_mod⟩
      (fun γ x ↦ smul_mul_assoc γ x g) measurable_const fun _ _ ↦ rfl).symm.lintegral_eq
  have h_scale : (modularCharacterFun g : ℝ≥0∞) * Γ.cutoffMeasure μ univ =
      Γ.cutoffMeasure μ univ := by
    rw [lintegral_one, lintegral_one, Subgroup.cutoffMeasure, Subgroup.cutoffMeasure,
      cutoffMeasure_def, cutoffMeasure_def, ← coe_nnreal_smul, withDensity_smul_measure,
      smul_apply, smul_eq_mul] at h_vol
    rwa [Subgroup.cutoffMeasure, cutoffMeasure_def]
  have h_one : modularCharacterFun g = 1 := by
    rw [← ENNReal.coe_eq_one]
    exact (ENNReal.mul_eq_right (measure_univ_ne_zero.2 (NeZero.ne _)) (measure_ne_top _ _)).1
      h_scale
  rw [h_mod, h_one, one_smul]

/-- **A cocompact discrete subgroup has finite covolume**: if `Γ C = G` for a compact set `C`, the
measure computing integrals over `Γ \ G` is finite. -/
@[to_additive _root_.MeasureTheory.AddSubgroup.isFiniteMeasure_cutoffMeasure_of_isCompact /-- **A
cocompact discrete additive subgroup has finite covolume**: if `Γ + C = G` for a compact set `C`,
the measure computing integrals over `Γ \ G` is finite. -/]
theorem isFiniteMeasure_cutoffMeasure_of_isCompact {C : Set G} (hC : IsCompact C)
    (hΓC : (Γ : Set G) * C = univ) : IsFiniteMeasure (Γ.cutoffMeasure μ) := by
  -- The number of `γ` with `γ x ∈ C` is at least one; by unfolding its integral over `Γ \ G` is
  -- `μ C < ∞`.
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  set σ : Measure G := Γ.cutoffMeasure μ
  let E : Set (G × Γ) := (fun p : G × Γ ↦ p.2 • p.1) ⁻¹' C
  have h_one_le (x : G) : 1 ≤ count (Prod.mk x ⁻¹' E) := by
    obtain ⟨γ, hγ, c, hc, rfl⟩ : x ∈ (Γ : Set G) * C := hΓC ▸ mem_univ _
    have h_mem : (⟨γ⁻¹, Γ.inv_mem hγ⟩ : Γ) ∈ Prod.mk (γ * c) ⁻¹' E := by
      simpa [E, Subgroup.smul_def] using hc
    exact (le_tsum (fun _ ↦ 1) (⟨_, h_mem⟩ : Prod.mk (γ * c) ⁻¹' E)).trans le_count_apply
  constructor
  calc σ univ = ∫⁻ _, 1 ∂σ := lintegral_one.symm
    _ ≤ ∫⁻ x, count (Prod.mk x ⁻¹' E) ∂σ := lintegral_mono h_one_le
    _ = σ.prod count E := (prod_apply (hC.measurableSet.preimage (by fun_prop))).symm
    _ ≤ μ C := measurePreserving_cutoffMeasure.measure_preimage_le C
    _ < ∞ := hC.measure_lt_top

/-- **A discrete subgroup with compact quotient has finite cutoff measure.** -/
@[to_additive _root_.MeasureTheory.AddSubgroup.instIsFiniteMeasureCutoffMeasure /--
**A discrete additive subgroup with compact quotient has finite cutoff measure.** -/]
instance instIsFiniteMeasureCutoffMeasure [CompactSpace (G ⧸ Γ)] :
    IsFiniteMeasure (Γ.cutoffMeasure μ) := by
  obtain ⟨K, hK, hΓK⟩ :=
    (QuotientGroup.compactSpace_iff_exists_isCompact_coe_mul_eq_univ (Γ := Γ)).mp inferInstance
  exact Γ.isFiniteMeasure_cutoffMeasure_of_isCompact hK hΓK

/-- **Continuous invariant functions are integrable over a cocompact quotient**: if `Γ C = G` for a
compact set `C`, every continuous left `Γ`-invariant function `f` is integrable over `Γ \ G`. -/
@[to_additive _root_.MeasureTheory.AddSubgroup.integrable_cutoffMeasure_of_isCompact /--
**Continuous invariant functions are integrable over a cocompact quotient**: if `Γ + C = G` for a
compact set `C`, every continuous left `Γ`-invariant function `f` is integrable over `Γ \ G`. -/]
theorem integrable_cutoffMeasure_of_isCompact {F : Type*} [NormedAddCommGroup F] {C : Set G}
    (hC : IsCompact C) (hΓC : (Γ : Set G) * C = univ) {f : G → F} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) : Integrable f (Γ.cutoffMeasure μ) := by
  have := Γ.isFiniteMeasure_cutoffMeasure_of_isCompact (μ := μ) hC hΓC
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
  refine .of_bound hf.aestronglyMeasurable B (.of_forall fun x ↦ ?_)
  -- Every value of `f` is a value on `C`.
  obtain ⟨γ, hγ, y, hy, rfl⟩ : x ∈ (Γ : Set G) * C := hΓC.ge (mem_univ x)
  rw [hinv γ hγ y]
  exact hB y hy

/-- **Integrals over a cocompact quotient depend continuously on a parameter**: if `Γ C = G` for a
compact set `C`, and `f (z, x)` is jointly continuous and left `Γ`-invariant in `x`, then the
integral of `f (z, x)` over `x ∈ Γ \ G` is continuous in `z`. -/
@[to_additive _root_.MeasureTheory.AddSubgroup.continuous_integral_cutoffMeasure_of_isCompact /--
**Integrals over a cocompact quotient depend continuously on a parameter**: if `Γ + C = G` for a
compact set `C`, and `f (z, x)` is jointly continuous and left `Γ`-invariant in `x`, then the
integral of `f (z, x)` over `x ∈ Γ \ G` is continuous in `z`. -/]
theorem continuous_integral_cutoffMeasure_of_isCompact {Z F : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set G} (hC : IsCompact C)
    (hΓC : (Γ : Set G) * C = univ) {f : Z → G → F} (hf : Continuous f.uncurry)
    (hinv : ∀ z, ∀ γ ∈ Γ, ∀ x, f z (γ * x) = f z x) :
    Continuous fun z ↦ ∫ x, f z x ∂Γ.cutoffMeasure μ := by
  have := Γ.isFiniteMeasure_cutoffMeasure_of_isCompact (μ := μ) hC hΓC
  have hint (z : Z) : Integrable (f z) (Γ.cutoffMeasure μ) :=
    Γ.integrable_cutoffMeasure_of_isCompact hC hΓC (hf.comp (.prodMk_right z)) (hinv z)
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  -- Near `z₀`, the functions `f z` and `f z₀` are uniformly close on `C`, so on all of `G`.
  have hunif : TendstoUniformlyOn f (f z₀) (𝓝 z₀) univ := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    have hnear : ∀ᶠ z in 𝓝 z₀, ∀ x ∈ C, dist (f z₀ x) (f z x) < ε :=
      hC.eventually_forall_of_forall_eventually fun x _ ↦
        ((hf.comp (.prodMk continuous_const continuous_snd)).dist hf).continuousAt.eventually_lt
          continuousAt_const (by simpa using hε)
    filter_upwards [hnear] with z hz x _
    obtain ⟨γ, hγ, y, hy, rfl⟩ : x ∈ (Γ : Set G) * C := hΓC.ge (mem_univ x)
    simpa only [hinv _ γ hγ] using hz y hy
  exact tendsto_integral_of_L1 (f z₀) (hint z₀).aestronglyMeasurable (.of_forall hint)
    (by simpa using hunif.tendsto_setLIntegral_enorm_sub (measure_ne_top _ univ))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ] in
/-- **Cocompactness passes to closed subgroups**: if `Γ C = G` for a compact set `C` and `H ⊇ Γ`
is a closed subgroup, then `(Γ ∩ H) C' = H` for a compact set `C' ⊆ H`. -/
theorem exists_isCompact_subgroupOf_mul_eq_univ {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hΓH : Γ ≤ H) {C : Set G} (hC : IsCompact C) (hΓC : (Γ : Set G) * C = univ) :
    ∃ C' : Set H, IsCompact C' ∧ (Γ.subgroupOf H : Set H) * C' = univ := by
  refine ⟨Subtype.val ⁻¹' C, hH.isClosedEmbedding_subtypeVal.isCompact_preimage hC,
    eq_univ_of_forall fun h ↦ ?_⟩
  obtain ⟨γ, hγ, c, hc, hγc⟩ := hΓC.ge (mem_univ (h : G))
  replace hγc : γ * c = h := hγc
  -- `c = γ⁻¹ h` lies in `H`, as `γ` and `h` do.
  have hc' : c ∈ H := by
    rw [← inv_mul_cancel_left γ c, hγc]
    exact H.mul_mem (H.inv_mem (hΓH hγ)) h.property
  exact ⟨⟨γ, hΓH hγ⟩, hγ, ⟨c, hc'⟩, hc, Subtype.ext hγc⟩

/-- **Closed subgroups containing a cocompact discrete subgroup are unimodular**: if `Γ C = G` for
a compact set `C` and `H ⊇ Γ` is a closed subgroup, every left Haar measure on `H` is right
invariant. -/
theorem isMulRightInvariant_of_le_of_isCompact {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hΓH : Γ ≤ H) {C : Set G} (hC : IsCompact C) (hΓC : (Γ : Set G) * C = univ) (ν : Measure H)
    [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨C', hC', hΓC'⟩ := Γ.exists_isCompact_subgroupOf_mul_eq_univ hH hΓH hC hΓC
  have := (Γ.subgroupOf H).isFiniteMeasure_cutoffMeasure_of_isCompact (μ := ν) hC' hΓC'
  exact (Γ.subgroupOf H).isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure

end Subgroup

/-! ### Moving the quotient from one factor to the other -/

/-- **Moving the quotient.** Let `R` be a subgroup of `G` with left invariant measures `ν` on `R`
and `μ` on `G`, and let `i` be a homomorphism from a countable group `Λ` to `R`. Let `β` be a
measurable weight on `G` whose `Λ`-translates sum to one. If `F` from `R × G` to a real normed
space is measurable, invariant under the diagonal action of `Λ`, and `β(s) F(s, x)` is
`ν × μ`-integrable, then
`∫_G β(x) ∫_R F(s, x) dν(s) dμ(x) = ∫_R β(s) ∫_G F(s, x) dμ(x) dν(s)`. -/
theorem integral_cutoff_swap {G Λ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [Group Λ]
    [Countable Λ] {R : Subgroup G} [MeasurableMul R] (μ : Measure G) [SFinite μ]
    [μ.IsMulLeftInvariant]
    (ν : Measure R) [SFinite ν] [ν.IsMulLeftInvariant] (i : Λ →* R) {β : G → ℝ≥0∞}
    (hβ : Measurable β) (hβ_one : ∀ x : G, ∑' l : Λ, β (i l * x) = 1) {F : R × G → E}
    (hF : Measurable F) (hF_inv : ∀ (l : Λ) (s : R) (x : G), F (i l * s, i l * x) = F (s, x))
    (h_int : Integrable (fun p : R × G ↦ (β p.1).toReal • F p) (ν.prod μ)) :
    ∫ x, (β x).toReal • ∫ s, F (s, x) ∂ν ∂μ = ∫ s, (β s).toReal • ∫ x, F (s, x) ∂μ ∂ν := by
  -- Both `β s` and `β x` are cutoffs for the diagonal action of `Λ` on `R × G`, and the integral of
  -- an invariant function does not depend on the cutoff.
  let : MeasurableSpace Λ := ⊤
  let : MulAction Λ (R × G) := .compHom (R × G) i
  have h_smul (l : Λ) (p : R × G) : l • p = (i l * p.1, i l * p.2) := rfl
  have : MeasurableSMul₂ Λ (R × G) :=
    ⟨measurable_from_prod_countable_right fun l ↦
      (measurable_fst.const_mul (i l)).prodMk (measurable_snd.const_mul (i l : G))⟩
  have : SMulInvariantMeasure Λ (R × G) (ν.prod μ) :=
    ⟨fun l T hT ↦ ((measurePreserving_mul_left ν (i l)).prod
      (measurePreserving_mul_left μ (i l : G))).measure_preimage hT.nullMeasurableSet⟩
  have h_fst : IsOrbitCutoff (count : Measure Λ) fun p : R × G ↦ β p.1 :=
    isOrbitCutoff_count_iff.2 ⟨by fun_prop, fun p ↦ by simpa [h_smul] using hβ_one p.1⟩
  have h_snd : IsOrbitCutoff (count : Measure Λ) fun p : R × G ↦ β p.2 :=
    isOrbitCutoff_count_iff.2 ⟨by fun_prop, fun p ↦ by simpa [h_smul] using hβ_one p.2⟩
  have h_inv (l : Λ) (p : R × G) : F (l • p) = F p := hF_inv l p.1 p.2
  have h_int_snd : Integrable (fun p : R × G ↦ (β p.2).toReal • F p) (ν.prod μ) := by
    rwa [← h_snd.integrable_cutoffMeasure_iff hF h_inv, h_fst.integrable_cutoffMeasure_iff hF h_inv]
  calc ∫ x, (β x).toReal • ∫ s, F (s, x) ∂ν ∂μ
      = ∫ p : R × G, (β p.2).toReal • F p ∂ν.prod μ := by
        simp only [integral_prod_symm _ h_int_snd, integral_smul]
    _ = ∫ p : R × G, (β p.1).toReal • F p ∂ν.prod μ := by
        rw [← h_snd.integral_cutoffMeasure hF h_inv, h_fst.integral_cutoffMeasure hF h_inv]
    _ = ∫ s, (β s).toReal • ∫ x, F (s, x) ∂μ ∂ν := by
        simp only [integral_prod _ h_int, integral_smul]

end MeasureTheory
