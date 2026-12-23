/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.PartialHomeomorph.Defs
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Local `Lᵖ` classes

`TauCeti.MemLpLoc p U f μ` says that `f` lies in `Lᵖ(μ)` on every compact subset of `U`. It is the
order-zero local class underlying local Sobolev classes: no integrability at infinity or near the
boundary of `U` is asserted, only on compact sets inside `U`. When `U` is not open, those compact
sets may reach its boundary, as for half-discs in the plane. The measure is an auto-parameter
defaulting to `volume`, as for `MeasureTheory.MemLp`. Strong measurability is part of membership,
since `MeasureTheory.MemLp` includes it, so for a Banach-valued `f` the class is the Bochner one.

This file supplies the basic API for every source with a measure: restriction to smaller sets,
a.e. strong measurability on locally closed sets, almost-everywhere and setwise
congruence, linearity, coordinate testing for finite products (`TauCeti.memLpLoc_pi_iff`) and for
finite bases (`Module.Basis.memLpLoc_iff`),
continuous-linear composition, multiplication by continuous
factors (with extension by zero for factors supported in `U`, and global `Lᵖ` membership for
compactly supported ones), composition of local `Lᵖ` operator families with continuous ones,
Hölder's inequality on compact sets (`TauCeti.MemLpLoc.clm_apply`), decreasing the integrability
exponent, natural powers of the norm (`TauCeti.MemLpLoc.norm_pow`), and comparison with local
integrability. A locally `Lᵖ` function vanishing off a compact
subset of `U` is globally `Lᵖ`. Continuous functions, open half-space indicators
(`StrongDual.memLpLoc_indicator_pos`), and more generally a.e.-strongly measurable functions
bounded near every point of `U`, are locally `Lᵖ` for every exponent, as is the extension by zero
of a function bounded near every point of `U` on a measurable subset
(`TauCeti.memLpLoc_indicator_of_forall_eventually_norm_le`). On a regular space
the class is local and satisfies the sheaf condition on open covers (`TauCeti.memLpLoc_iff_locally`,
`TauCeti.memLpLoc_iff_forall_inter`, `TauCeti.memLpLoc_iSup_iff`). On an open set,
membership is detected on the open subsets with compact closure inside it, and on a ball of a proper
metric space on the smaller concentric balls (`TauCeti.memLpLoc_ball_iff`); with `1 ≤ p` a locally
`Lᵖ` function agrees almost everywhere with its precise representative.

Membership for `μ` passes to every measure bounded by a finite multiple of `μ`
(`TauCeti.MemLpLoc.of_measure_le_smul`, `TauCeti.memLpLoc_smul_measure_iff`), and it does not
change when `μ` is restricted to `U` (`TauCeti.memLpLoc_restrict_iff`) or reweighted by a density
continuous and positive on `U` (`TauCeti.memLpLoc_withDensity_iff`): such a density is bounded
above and below by positive constants on each compact subset of `U`. Two additive Haar
measures on a locally compact group
are proportional on every compact set, so the class does not depend on the choice of Haar
measure (`TauCeti.memLpLoc_iff_of_isAddHaarMeasure`). Compact sets correspond under a
homeomorphism, which carries the class for `μ` to the class for the image measure
(`Homeomorph.memLpLoc_comp_iff`). More generally, a partial homeomorphism `e` carries the class of
its source for `μ` to the class of its target for the image measure `(μ.restrict e.source).map e`
(`PartialHomeomorph.memLpLoc_source_iff`); its target need not be open, as for charts of
manifolds with boundary. Almost everywhere measurability on the source transports in the same
way when the source and target are measurable
(`PartialHomeomorph.aemeasurable_restrict_source_iff`). Since the image of an additive Haar
measure under a continuous linear equivalence is an additive Haar measure, a continuous linear
equivalence `E ≃L[ℝ] E₁` onto a finite-dimensional space carries the class of `E₁` to that of
`E` for any choice of Haar measures (`ContinuousLinearEquiv.memLpLoc_comp_right_iff`). Thus the
class on a finite-dimensional space needs no inner product or preferred basis.

Local `Lᵖ` membership on `V` pulls back along the first projection to `V × Y` for a product with
a measure finite on compact sets (`TauCeti.MemLpLoc.comp_fst`); the case `p = 1` is
`MeasureTheory.LocallyIntegrableOn.comp_fst`.
-/

public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

section Basic

variable {X F G : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedAddCommGroup G]
  {μ ν : Measure X} {p q : ℝ≥0∞} {U V : Set X} {f g : X → F}

/-- A function is locally `Lᵖ` on `U` when it belongs to `Lᵖ` on every compact subset of `U`.
When `U` is not open, those compact subsets may reach its boundary. -/
def MemLpLoc (p : ℝ≥0∞) (U : Set X) (f : X → F) (μ : Measure X := by volume_tac) : Prop :=
  ∀ K : Set X, K ⊆ U → IsCompact K → MemLp f p (μ.restrict K)

/-- Local `Lᵖ` membership is characterized by `Lᵖ` membership on every compact subset. -/
theorem memLpLoc_iff : MemLpLoc p U f μ ↔
    ∀ K : Set X, K ⊆ U → IsCompact K → MemLp f p (μ.restrict K) := Iff.rfl

/-- Local `Lᵖ` membership restricts to any smaller set. -/
theorem MemLpLoc.mono_set (hf : MemLpLoc p U f μ) (hVU : V ⊆ U) : MemLpLoc p V f μ :=
  fun K hK hc => hf K (hK.trans hVU) hc

/-- On a locally closed subset of a locally compact second-countable space (in particular on every
open or closed subset), local `Lᵖ` membership implies almost-everywhere strong measurability on the
subset, for every exponent `p : ℝ≥0∞`. -/
theorem MemLpLoc.aestronglyMeasurable_restrict [LocallyCompactSpace X] [SecondCountableTopology X]
    (hf : MemLpLoc p U f μ) (hU : IsLocallyClosed U) :
    AEStronglyMeasurable f (μ.restrict U) := by
  rcases hU with ⟨O, Z, hO, hZ, rfl⟩
  have hK : ∀ x : ↥(O ∩ Z), ∃ K : Set X, IsCompact K ∧ x.val ∈ interior K ∧ K ⊆ O :=
    fun x => exists_compact_subset hO x.property.1
  choose K hKc hxK hKO using hK
  obtain ⟨T, hTc, hT⟩ := isOpen_iUnion_countable (fun x => interior (K x)) fun _ => isOpen_interior
  have hcov : O ∩ Z = ⋃ x : T, interior (K x.val) ∩ (O ∩ Z) := by
    refine Set.Subset.antisymm (fun y hy => ?_) (Set.iUnion_subset fun _ => Set.inter_subset_right)
    have hyU : y ∈ ⋃ x, interior (K x) := Set.mem_iUnion.2 ⟨⟨y, hy⟩, hxK ⟨y, hy⟩⟩
    obtain ⟨x, hxT, hyx⟩ := Set.mem_iUnion₂.1 (hT ▸ hyU)
    exact Set.mem_iUnion.2 ⟨⟨x, hxT⟩, hyx, hy⟩
  have : Countable T := hTc
  rw [hcov]
  refine AEStronglyMeasurable.iUnion fun x => ?_
  have hsub : interior (K x.val) ∩ (O ∩ Z) ⊆ K x.val ∩ Z :=
    fun _ hy => ⟨interior_subset hy.1, hy.2.2⟩
  exact (hf (K x.val ∩ Z) (Set.inter_subset_inter_left Z (hKO x.val))
    ((hKc x.val).inter_right hZ)).aestronglyMeasurable.mono_measure
    (Measure.restrict_mono hsub le_rfl)

/-- Local `Lᵖ` membership on `U` gives `Lᵖ` membership on every set whose closure is compact and
contained in `U`. -/
theorem MemLpLoc.memLp_restrict_of_isCompact_closure (hf : MemLpLoc p U f μ) {W : Set X}
    (hWc : IsCompact (closure W)) (hWU : closure W ⊆ U) : MemLp f p (μ.restrict W) :=
  (hf _ hWU hWc).mono_measure (Measure.restrict_mono subset_closure le_rfl)

/-- A function that is `Lᵖ` on `U` is locally `Lᵖ` there. -/
theorem _root_.MeasureTheory.MemLp.memLpLoc (hf : MemLp f p (μ.restrict U)) :
    MemLpLoc p U f μ :=
  fun _ hK _ => hf.mono_measure (Measure.restrict_mono hK le_rfl)

/-- A function that is `Lᵖ` on a set `W` is locally `Lᵖ` on every set `U` contained in `W` up to a
null set, including on compact subsets of `U` that leave `W`. -/
theorem _root_.MeasureTheory.MemLp.memLpLoc_of_ae_le {W : Set X}
    (hf : MemLp f p (μ.restrict W)) (hUW : U ≤ᵐ[μ] W) : MemLpLoc p U f μ :=
  memLpLoc_iff.2 fun _ hK _ => hf.mono_measure
    (Measure.restrict_mono_ae ((Filter.EventuallySubset.of_subset hK).trans hUW))

/-- Domination almost everywhere on `U` by a locally `Lᵖ` function preserves local `Lᵖ`
membership, for a function almost everywhere strongly measurable on `U`. -/
theorem MemLpLoc.of_le (hg : MemLpLoc p U g μ) {h : X → G}
    (hh : AEStronglyMeasurable h (μ.restrict U)) (hhg : ∀ᵐ x ∂μ.restrict U, ‖h x‖ ≤ ‖g x‖) :
    MemLpLoc p U h μ := fun K hK hc =>
  (hg K hK hc).of_le (hh.mono_measure (Measure.restrict_mono hK le_rfl))
    (ae_mono (Measure.restrict_mono hK le_rfl) hhg)

/-- Almost-everywhere equality on `U` preserves local `Lᵖ` membership. -/
theorem MemLpLoc.congr_ae (hf : MemLpLoc p U f μ)
    (hfg : f =ᵐ[μ.restrict U] g) : MemLpLoc p U g μ := by
  intro K hK hc
  exact (hf K hK hc).ae_eq (ae_mono (Measure.restrict_mono_set μ hK) hfg)

/-- Local `Lᵖ` membership for `μ` gives it for every measure `ν ≤ c • μ` with `c` finite. -/
theorem MemLpLoc.of_measure_le_smul {c : ℝ≥0∞} (hc : c ≠ ∞) (hνμ : ν ≤ c • μ)
    (hf : MemLpLoc p U f μ) : MemLpLoc p U f ν := fun K hK hKc =>
  (hf K hK hKc).of_measure_le_smul hc <| by
    simpa only [Measure.restrict_smul] using Measure.restrict_mono subset_rfl hνμ

/-- Local `Lᵖ` membership passes to a smaller measure. -/
theorem MemLpLoc.mono_measure (hνμ : ν ≤ μ) (hf : MemLpLoc p U f μ) : MemLpLoc p U f ν :=
  hf.of_measure_le_smul ENNReal.one_ne_top (by rwa [one_smul])

/-- Multiplying the measure by a finite nonzero constant preserves and reflects `MemLpLoc`. -/
theorem memLpLoc_smul_measure_iff {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) :
    MemLpLoc p U f (c • μ) ↔ MemLpLoc p U f μ :=
  ⟨MemLpLoc.of_measure_le_smul (ENNReal.inv_ne_top.2 hc₀) <| by
      rw [smul_smul, ENNReal.inv_mul_cancel hc₀ hc, one_smul],
    MemLpLoc.of_measure_le_smul hc le_rfl⟩

/-- Restricting the measure to `U` does not change the local `Lᵖ` class of `U`. -/
@[simp]
theorem memLpLoc_restrict_iff : MemLpLoc p U f (μ.restrict U) ↔ MemLpLoc p U f μ := by
  simp only [memLpLoc_iff]
  exact forall₂_congr fun _ hKU ↦ by rw [Measure.restrict_restrict_of_subset hKU]

/-- The zero function belongs to every local `Lᵖ` class. -/
@[simp]
theorem memLpLoc_zero : MemLpLoc p U (0 : X → F) μ := fun _ _ _ => MemLp.zero

/-- Local `Lᵖ` membership is closed under addition. -/
theorem MemLpLoc.add (hf : MemLpLoc p U f μ) (hg : MemLpLoc p U g μ) :
    MemLpLoc p U (f + g) μ := fun K hK hc => (hf K hK hc).add (hg K hK hc)

/-- Local `Lᵖ` membership is closed under negation. -/
theorem MemLpLoc.neg (hf : MemLpLoc p U f μ) : MemLpLoc p U (-f) μ :=
  fun K hK hc => (hf K hK hc).neg

/-- Local `Lᵖ` membership is closed under subtraction. -/
theorem MemLpLoc.sub (hf : MemLpLoc p U f μ) (hg : MemLpLoc p U g μ) :
    MemLpLoc p U (f - g) μ := fun K hK hc => (hf K hK hc).sub (hg K hK hc)

/-- A finite sum of locally `Lᵖ` functions is locally `Lᵖ`, without a completeness assumption. -/
theorem MemLpLoc.sum {ι : Type*} (s : Finset ι) {f : ι → X → F}
    (hf : ∀ i ∈ s, MemLpLoc p U (f i) μ) : MemLpLoc p U (fun z => ∑ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using (memLpLoc_zero (p := p) (U := U))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Pi.add_def] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Compact subsets have finite measure, so decreasing the exponent preserves local membership.
In particular this passes from the infinity endpoint to every finite exponent. -/
theorem MemLpLoc.mono_exponent [IsFiniteMeasureOnCompacts μ] (hf : MemLpLoc p U f μ)
    (hqp : q ≤ p) : MemLpLoc q U f μ := by
  intro K hK hc
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hc.measure_lt_top⟩
  exact (hf K hK hc).mono_exponent hqp

/-- On a locally compact regular space, local `Lᵖ` membership on an open set `Ω` is detected on
the open subsets `W` whose closure is compact and contained in `Ω`: an `Lᵖ` function on `W`
agreeing with `f` there suffices. -/
theorem memLpLoc_of_forall_opens [LocallyCompactSpace X] [RegularSpace X] {Ω : Opens X}
    (h : ∀ W : Opens X, IsCompact (closure (W : Set X)) → closure (W : Set X) ⊆ Ω →
      ∃ g : X → F, MemLp g p (μ.restrict (W : Set X)) ∧ g =ᵐ[μ.restrict W] f) :
    MemLpLoc p Ω f μ := by
  refine fun K hKΩ hK => ?_
  obtain ⟨W, hWo, hKW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  obtain ⟨g, hg, hgf⟩ := h ⟨W, hWo⟩ hWc hWΩ
  exact (hg.ae_eq hgf).mono_measure (Measure.restrict_mono hKW le_rfl)

section Measurable

variable [OpensMeasurableSpace X] [T2Space X]

/-- Restricting to a subset preserves local `Lᵖ` membership of any function agreeing with the
original one on that subset. -/
theorem MemLpLoc.congr_mono (hf : MemLpLoc p U f μ) (hgf : Set.EqOn g f V) (hVU : V ⊆ U) :
    MemLpLoc p V g μ := fun K hK hc => (hf K (hK.trans hVU) hc).ae_eq <| by
  filter_upwards [ae_restrict_mem hc.measurableSet] with z hz using (hgf (hK hz)).symm

/-- Local `Lᵖ` membership on `U` depends only on the values of the function on `U`. -/
theorem MemLpLoc.congr (hf : MemLpLoc p U f μ) (hgf : Set.EqOn g f U) :
    MemLpLoc p U g μ :=
  hf.congr_mono hgf subset_rfl

/-- A locally `Lᵖ` function on `U` that vanishes off a compact set `T ⊆ U` is `Lᵖ` on the whole
space. -/
theorem MemLpLoc.memLp_of_forall_notMem_eq_zero (hf : MemLpLoc p U f μ) {T : Set X}
    (hT : IsCompact T) (hTU : T ⊆ U) (h0 : ∀ z ∉ T, f z = 0) : MemLp f p μ := by
  have : T.indicator f = f :=
    Set.indicator_eq_self.2 fun z hz => by_contra fun h' => hz (h0 z h')
  rw [← this, memLp_indicator_iff_restrict hT.measurableSet.nullMeasurableSet]
  exact hf T hTU hT

/-- A function continuous on `U` is locally `Lᵖ` there, with no global bound required. -/
theorem _root_.ContinuousOn.memLpLoc [IsFiniteMeasureOnCompacts μ] (hf : ContinuousOn f U) :
    MemLpLoc p U f μ :=
  fun _K hK hc => (hf.mono hK).memLp_restrict_of_subset_isCompact
    hc hc.measurableSet subset_rfl p

/-- A continuous function is locally `Lᵖ` on every subset, with no global bound required. -/
theorem _root_.Continuous.memLpLoc [IsFiniteMeasureOnCompacts μ] (hf : Continuous f) :
    MemLpLoc p U f μ :=
  hf.continuousOn.memLpLoc

/-- Every constant function is locally `Lᵖ` for all exponents, including infinity. -/
@[simp]
theorem memLpLoc_const [IsFiniteMeasureOnCompacts μ] (c : F) :
    MemLpLoc p U (fun _ => c) μ :=
  continuousOn_const.memLpLoc

open scoped Topology in
/-- An a.e.-strongly measurable function on `U` that is bounded near every point of `U` is locally
`Lᵖ` on `U` for every exponent, including infinity: it is bounded on each compact subset. -/
theorem memLpLoc_of_forall_eventually_norm_le [IsFiniteMeasureOnCompacts μ]
    (hf : AEStronglyMeasurable f (μ.restrict U)) (hb : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖f w‖ ≤ M) :
    MemLpLoc p U f μ := by
  intro K hKU hK
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  -- a bound on `K`, glued from the local bounds by compactness
  obtain ⟨M, hM⟩ : ∃ M, ∀ w ∈ K, ‖f w‖ ≤ M := by
    refine hK.induction_on (p := fun t ↦ ∃ M, ∀ w ∈ t, ‖f w‖ ≤ M) ⟨0, by simp⟩
      (fun _ _ hst ⟨M, hM⟩ ↦ ⟨M, fun w hw ↦ hM w (hst hw)⟩)
      (fun _ _ ⟨M, hM⟩ ⟨N, hN⟩ ↦ ⟨max M N, fun w hw ↦ hw.elim
        (fun h ↦ (hM w h).trans (le_max_left M N)) fun h ↦ (hN w h).trans (le_max_right M N)⟩)
      fun z hz ↦ ?_
    obtain ⟨M, hM⟩ := hb z (hKU hz)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hM, M, fun _ hw ↦ hw⟩
  exact MemLp.of_bound (hf.mono_measure (Measure.restrict_mono hKU le_rfl)) M
    (ae_restrict_of_forall_mem hK.measurableSet hM)

open scoped Topology in
/-- A function a.e.-strongly measurable on a measurable subset `V` of `U`, and bounded on `V` near
every point of `U`, is locally `Lᵖ` on `U` for every exponent once extended by zero off `V`. -/
theorem memLpLoc_indicator_of_forall_eventually_norm_le [IsFiniteMeasureOnCompacts μ]
    (hV : MeasurableSet V) (hVU : V ⊆ U) (hf : AEStronglyMeasurable f (μ.restrict V))
    (hb : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝[U] z, w ∈ V → ‖f w‖ ≤ M) :
    MemLpLoc p U (V.indicator f) μ := by
  refine memLpLoc_of_forall_eventually_norm_le
    (((aestronglyMeasurable_indicator_iff hV).2 hf).mono_measure Measure.restrict_le_self)
    fun z hz ↦ ?_
  obtain ⟨M, hM⟩ := hb z hz
  refine ⟨max M 0, (eventually_nhdsWithin_iff.1 hM).mono fun w hw ↦ ?_⟩
  by_cases hwV : w ∈ V
  · rw [Set.indicator_of_mem hwV]
    exact (hw (hVU hwV) hwV).trans (le_max_left _ _)
  · simp [Set.indicator_of_notMem hwV]

/-- **Positive continuous densities.** Reweighting `μ` by a density that is continuous and
positive on `U` does not change the local `Lᵖ` class of `U`. No bound on the density, or on its
inverse, is needed on the whole of `U`. -/
theorem memLpLoc_withDensity_iff {w : X → ℝ} (hw : ContinuousOn w U)
    (hpos : ∀ x ∈ U, 0 < w x) :
    MemLpLoc p U f (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) ↔ MemLpLoc p U f μ := by
  simp only [memLpLoc_iff]
  refine forall₂_congr fun K hKU ↦ forall_congr' fun hK ↦ ?_
  rw [restrict_withDensity hK.measurableSet]
  -- On the compact set `K` the density lies between `c⁻¹` and `C` for positive constants.
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.mono hKU)
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn
    ((hw.mono hKU).inv₀ fun x hx ↦ (hpos x (hKU hx)).ne')
  constructor
  · refine MemLp.of_measure_le_smul (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top ?_
    calc μ.restrict K = (μ.restrict K).withDensity 1 := withDensity_one.symm
      _ ≤ (μ.restrict K).withDensity (ENNReal.ofReal c • fun x ↦ ENNReal.ofReal (w x)) := by
        refine withDensity_mono (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_)
        have hwx := hpos x (hKU hx)
        have hcx : (w x)⁻¹ ≤ c := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hc x hx)
        have h1 : 1 ≤ c * w x := by rwa [inv_le_iff_one_le_mul₀' hwx, mul_comm] at hcx
        simpa [← ENNReal.ofReal_mul ((inv_nonneg.2 hwx.le).trans hcx)] using
          ENNReal.ofReal_le_ofReal h1
      _ = _ := withDensity_smul' _ _ ENNReal.ofReal_ne_top
  · refine MemLp.of_measure_le_smul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
    rw [← withDensity_const]
    exact withDensity_mono (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hC x hx)))

end Measurable

/-- A locally `Lᵖ` function on a locally closed set is locally integrable when `1 ≤ p`.
This supplies the local integrability hypothesis used by the weak-derivative API. -/
theorem MemLpLoc.locallyIntegrableOn [LocallyCompactSpace X] [IsFiniteMeasureOnCompacts μ]
    (hf : MemLpLoc p U f μ) (hp : 1 ≤ p) (hU : IsLocallyClosed U) :
    LocallyIntegrableOn f U μ :=
  (locallyIntegrableOn_iff hU).2 fun K hK hc =>
    memLp_one_iff_integrable.1 ((hf.mono_exponent hp) K hK hc)

/-- On a locally closed set, local `L¹` membership is exactly local integrability. -/
theorem memLpLoc_one_iff_locallyIntegrableOn [LocallyCompactSpace X]
    [IsFiniteMeasureOnCompacts μ] (hU : IsLocallyClosed U) :
    MemLpLoc 1 U f μ ↔ LocallyIntegrableOn f U μ :=
  ⟨fun hf => hf.locallyIntegrableOn le_rfl hU,
    fun hf _K hK hc => memLp_one_iff_integrable.2 (hf.integrableOn_compact_subset hK hc)⟩

/-- On a locally closed set, a strongly measurable function is locally `Lⁿ`, for a natural number
`n`, exactly when the `n`-th power of its norm is locally integrable. -/
theorem memLpLoc_natCast_iff_locallyIntegrableOn_norm_pow [LocallyCompactSpace X]
    [IsFiniteMeasureOnCompacts μ] (hU : IsLocallyClosed U)
    (hf : AEStronglyMeasurable f (μ.restrict U)) (n : ℕ) :
    MemLpLoc n U f μ ↔ LocallyIntegrableOn (fun x ↦ ‖f x‖ ^ n) U μ := by
  rw [memLpLoc_iff, locallyIntegrableOn_iff hU]
  refine forall₃_congr fun K hK hc ↦ ?_
  have hfK : AEStronglyMeasurable f (μ.restrict K) :=
    hf.mono_measure (Measure.restrict_mono hK le_rfl)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, pow_zero]
    exact iff_of_true (memLp_zero_iff.2
      ⟨hfK, (measure_mono (Set.subset_univ _)).trans_lt (by simpa using hc.measure_lt_top)⟩)
      (integrableOn_const hc.measure_lt_top.ne)
  · rw [← integrable_norm_rpow_iff hfK (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n),
      IntegrableOn]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]

/-- If `f` is locally `Lᵖⁿ`, for a natural number `n`, then the `n`-th power of its norm is locally
`Lᵖ`. -/
theorem MemLpLoc.norm_pow [IsFiniteMeasureOnCompacts μ] {n : ℕ} (hf : MemLpLoc (p * n) U f μ) :
    MemLpLoc p U (fun x ↦ ‖f x‖ ^ n) μ := by
  intro K hK hKc
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_ne_top
    simpa only [pow_zero] using memLp_const (1 : ℝ)
  · have hn' : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
    have h := (hf K hK hKc).norm_rpow_div (.inr hn') (ENNReal.natCast_ne_top n)
    simpa only [ENNReal.mul_div_cancel_right hn' (ENNReal.natCast_ne_top n),
      ENNReal.toReal_natCast, Real.rpow_natCast] using h

variable [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- Real scalar multiplication preserves local `Lᵖ` membership. -/
theorem MemLpLoc.const_smul (hf : MemLpLoc p U f μ) (c : ℝ) : MemLpLoc p U (c • f) μ :=
  fun K hK hc => (hf K hK hc).const_smul c

/-- A continuous linear map on the codomain preserves local `Lᵖ` membership. -/
theorem MemLpLoc.clm_comp (hf : MemLpLoc p U f μ) (A : F →L[ℝ] G) :
    MemLpLoc p U (fun z => A (f z)) μ :=
  fun K hK hc => A.comp_memLp' (hf K hK hc)

/-- A continuous linear change of codomain preserves and reflects local `Lᵖ` membership. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.comp_memLpLoc_iff (e : F ≃L[ℝ] G) :
    MemLpLoc p U (fun z => e (f z)) μ ↔ MemLpLoc p U f μ := by
  constructor
  · intro h
    simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
      h.clm_comp e.symm.toContinuousLinearMap
  · exact fun h => h.clm_comp e.toContinuousLinearMap

/-- Pairing two locally `Lᵖ` fields of continuous linear maps into their product map preserves
local `Lᵖ` membership. -/
theorem MemLpLoc.clm_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : X → E →L[ℝ] F} {B : X → E →L[ℝ] G} (hA : MemLpLoc p U A μ) (hB : MemLpLoc p U B μ) :
    MemLpLoc p U (fun z => (A z).prod (B z)) μ := by
  convert (hA.clm_comp (ContinuousLinearMap.compL ℝ E F (F × G)
    (ContinuousLinearMap.inl ℝ F G))).add
      (hB.clm_comp (ContinuousLinearMap.compL ℝ E G (F × G) (ContinuousLinearMap.inr ℝ F G)))
    using 1
  funext z
  ext v <;> simp

/-- A map into a finite product is locally `Lᵖ` exactly when each of its components is. -/
theorem memLpLoc_pi_iff {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {f : X → ∀ i, E i} : MemLpLoc p U f μ ↔ ∀ i, MemLpLoc p U (fun x => f x i) μ := by
  simp only [memLpLoc_iff, memLp_pi_iff]
  exact ⟨fun h i K hKU hK => h K hKU hK i, fun h K hKU hK i => h i K hKU hK⟩

/-- **Hölder's inequality on compact subsets**, for a Hölder triple `1/r = 1/p + 1/q`: a locally
`Lᵖ` field of continuous linear maps applied to a locally `L^q` field is locally `Lʳ`. With `p = ∞`
this covers locally bounded coefficient fields. -/
theorem MemLpLoc.clm_apply {A : X → F →L[ℝ] G} {w : X → F} {r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (hA : MemLpLoc p U A μ) (hw : MemLpLoc q U w μ) :
    MemLpLoc r U (fun z => A z (w z)) μ :=
  fun K hK hc => (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).memLp_of_bilin r (hA K hK hc) (hw K hK hc)

/-- **Hölder's inequality on compact subsets** with exponent one: a locally `Lᵖ` field of
continuous linear maps applied to a locally `L^q` field is locally `L¹` when `1/p + 1/q ≤ 1`. -/
theorem MemLpLoc.memLpLoc_one_clm_apply [IsFiniteMeasureOnCompacts μ] {A : X → F →L[ℝ] G}
    {w : X → F} (hA : MemLpLoc p U A μ) (hw : MemLpLoc q U w μ) (hpq : p⁻¹ + q⁻¹ ≤ 1) :
    MemLpLoc 1 U (fun z => A z (w z)) μ := by
  have : ENNReal.HolderTriple p q (p⁻¹ + q⁻¹)⁻¹ := ⟨(inv_inv _).symm⟩
  exact (hA.clm_apply hw).mono_exponent (ENNReal.one_le_inv.2 hpq)

/-- **Hölder's inequality on compact subsets**: a locally `Lᵖ` field of continuous linear maps
applied to a locally `L^q` field is locally integrable on a locally closed set when
`1/p + 1/q ≤ 1`. -/
theorem MemLpLoc.locallyIntegrableOn_clm_apply [LocallyCompactSpace X]
    [IsFiniteMeasureOnCompacts μ] {A : X → F →L[ℝ] G} {w : X → F}
    (hA : MemLpLoc p U A μ) (hw : MemLpLoc q U w μ) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    (hU : IsLocallyClosed U) : LocallyIntegrableOn (fun z => A z (w z)) U μ :=
  (hA.memLpLoc_one_clm_apply hw hpq).locallyIntegrableOn le_rfl hU

section Continuous

variable [OpensMeasurableSpace X] [T2Space X]

/-- Composing a locally `Lᵖ` operator family on the left with one continuous on `U` preserves
local `Lᵖ` membership, since the continuous factor is bounded on every compact subset of `U`. -/
theorem MemLpLoc.continuousOn_clm_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : X → G →L[ℝ] H} {B : X → F →L[ℝ] G} (hB : MemLpLoc p U B μ) (hA : ContinuousOn A U) :
    MemLpLoc p U (fun z => A z ∘L B z) μ :=
  memLpLoc_iff.2 fun K hKU hK => (memLpLoc_iff.1 hB K hKU hK).clm_comp_of_continuousOn
    (hA.mono hKU) hK hK.measurableSet subset_rfl

/-- Composing a locally `Lᵖ` operator family on the right with one continuous on `U` preserves
local `Lᵖ` membership, since the continuous factor is bounded on every compact subset of `U`. -/
theorem MemLpLoc.clm_comp_continuousOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {B : X → G →L[ℝ] H} {E : X → F →L[ℝ] G} (hB : MemLpLoc p U B μ) (hE : ContinuousOn E U) :
    MemLpLoc p U (fun z => B z ∘L E z) μ :=
  memLpLoc_iff.2 fun K hKU hK => (ContinuousLinearMap.compL ℝ F G H).memLp_of_bilin p
    (memLpLoc_iff.1 hB K hKU hK)
    ((hE.mono hKU).memLp_top_restrict_of_subset_isCompact hK hK.measurableSet subset_rfl)

/-- A continuous compactly supported factor whose support meets the closed set `T` inside `S`
makes a function in `MemLpLoc 1 S` integrable on `T`, even though `T` may be unbounded or leave
`S`. -/
theorem MemLpLoc.integrableOn_smul {S T : Set X} {h : X → F} (hh : MemLpLoc 1 S h μ)
    {χ : X → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hT : IsClosed T)
    (hχS : tsupport χ ∩ T ⊆ S) : IntegrableOn (fun z => χ z • h z) T μ := by
  have hK : IsCompact (tsupport χ ∩ T) := hχc.isCompact.inter_right hT
  have hhK : IntegrableOn h (tsupport χ ∩ T) μ :=
    memLp_one_iff_integrable.1 (hh _ hχS hK)
  refine (hhK.continuousOn_smul hχ.continuousOn hK).of_forall_sdiff_eq_zero hT.measurableSet
    fun z hz => ?_
  simp [image_eq_zero_of_notMem_tsupport fun h => hz.2 ⟨h, hz.1⟩]

variable [IsFiniteMeasureOnCompacts μ]

/-- A factor continuous on `U` preserves local `Lᵖ` membership on `U`, since it is bounded on
every compact subset of `U`. -/
theorem MemLpLoc.continuousOn_smul {χ : X → ℝ} (hf : MemLpLoc p U f μ)
    (hχ : ContinuousOn χ U) : MemLpLoc p U (fun z => χ z • f z) μ :=
  memLpLoc_iff.2 fun K hK hc =>
    (memLpLoc_iff.1 (hχ.memLpLoc (p := ⊤) (μ := μ)) K hK hc).smul (memLpLoc_iff.1 hf K hK hc)

/-- A locally `Lᵖ` field of continuous linear maps applied to a map continuous on `U` is locally
`Lᵖ` on `U`, since the map is bounded on every compact subset of `U`. -/
theorem MemLpLoc.clm_apply_continuousOn {A : X → F →L[ℝ] G} (hA : MemLpLoc p U A μ)
    (hf : ContinuousOn f U) : MemLpLoc p U (fun z => A z (f z)) μ :=
  memLpLoc_iff.2 fun K hK hc =>
    (memLpLoc_iff.1 hA K hK hc).of_bilin (fun B x => B x) 1
      (memLpLoc_iff.1 (hf.memLpLoc (p := ⊤) (μ := μ)) K hK hc)
      isBoundedBilinearMap_apply.continuous
      (.of_forall fun z => by simpa using (A z).le_opNNNorm (f z))

/-- A continuous factor supported in `U` extends a local `Lᵖ` function on `U` by zero to a local
`Lᵖ` function on the whole space: on a compact set `K` the product only sees
`K ∩ tsupport χ`, a compact subset of `U`. -/
theorem MemLpLoc.continuous_smul_of_tsupport_subset {χ : X → ℝ} (hf : MemLpLoc p U f μ)
    (hχ : Continuous χ) (hsupp : tsupport χ ⊆ U) :
    MemLpLoc p Set.univ (fun z => χ z • f z) μ := by
  have hT := hf.continuousOn_smul hχ.continuousOn
  have hcl : IsClosed (tsupport χ) := isClosed_tsupport χ
  refine memLpLoc_iff.2 fun K _ hK => ?_
  have heq : (fun z => χ z • f z) = (tsupport χ).indicator (fun z => χ z • f z) := by
    refine (Set.indicator_eq_self.2 ?_).symm
    exact (Function.support_smul_subset_left χ f).trans (subset_tsupport χ)
  rw [heq, memLp_indicator_iff_restrict hcl.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict hcl.measurableSet]
  exact memLpLoc_iff.1 hT _ (Set.inter_subset_left.trans hsupp) (hK.inter_left hcl)

/-- A continuous compactly supported factor supported in `U` turns a locally `Lᵖ` function on `U`
into a function in `Lᵖ` of the whole space. -/
theorem MemLpLoc.memLp_smul_of_hasCompactSupport {χ : X → ℝ} (hf : MemLpLoc p U f μ)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ U) :
    MemLp (fun z => χ z • f z) p μ := by
  have hcl : IsClosed (tsupport χ) := isClosed_tsupport χ
  have heq : (fun z => χ z • f z) = (tsupport χ).indicator (fun z => χ z • f z) := by
    refine (Set.indicator_eq_self.2 ?_).symm
    exact (Function.support_smul_subset_left χ f).trans (subset_tsupport χ)
  rw [heq, memLp_indicator_iff_restrict hcl.measurableSet.nullMeasurableSet]
  exact memLpLoc_iff.1 (hf.continuousOn_smul hχ.continuousOn) _ hsupp hχc

end Continuous

end Basic

section PreciseRepresentative

open TauCeti.MeasureTheory

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [LocallyCompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure X} [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ]
  {p : ℝ≥0∞} {f : X → F}

/-- A locally `Lᵖ` function on an open set `Ω`, with `1 ≤ p`, agrees almost everywhere on `Ω` with
its precise representative. -/
theorem MemLpLoc.ae_eq_preciseRepresentative {Ω : Opens X} (hp : 1 ≤ p)
    (hu : MemLpLoc p Ω f μ) : f =ᵐ[μ.restrict Ω] preciseRepresentative μ f :=
  ae_eq_restrict_preciseRepresentative Ω.isOpen
    (hu.locallyIntegrableOn hp Ω.isOpen.isLocallyClosed)

end PreciseRepresentative

section Ball

variable {X F : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] {μ : Measure X} {p : ℝ≥0∞} {f : X → F}

/-- On a proper metric space, local `Lᵖ` membership on a ball `ball c r` is `Lᵖ` membership on
every smaller concentric ball `ball c R`, `R < r`. -/
theorem memLpLoc_ball_iff {c : X} {r : ℝ} :
    MemLpLoc p (Metric.ball c r) f μ ↔ ∀ R < r, MemLp f p (μ.restrict (Metric.ball c R)) := by
  refine ⟨fun hf R hR => hf.memLp_restrict_of_isCompact_closure Metric.isCompact_closure_ball
    (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hR)),
    fun hf K hK hKc => ?_⟩
  obtain ⟨R, hR, hKR⟩ := exists_lt_subset_ball hKc.isClosed hK
  exact (hf R hR).mono_measure (Measure.restrict_mono hKR le_rfl)

end Ball

section Haar

variable {G F : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] {p : ℝ≥0∞} {U : Set G} {f : G → F}

/-- **Independence of the Haar measure.** Two additive Haar measures on a locally compact group
are proportional on every compact set, so they define the same local `Lᵖ` classes. -/
theorem memLpLoc_iff_of_isAddHaarMeasure (μ ν : Measure G) [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] : MemLpLoc p U f μ ↔ MemLpLoc p U f ν := by
  have key : ∀ (μ ν : Measure G) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure],
      MemLpLoc p U f μ → MemLpLoc p U f ν := fun μ ν _ _ h K hKU hK =>
    (h K hKU hK).of_measure_le_smul ENNReal.coe_ne_top <| le_of_eq <| Measure.ext fun s hs => by
      rw [smul_apply, Measure.restrict_apply hs, Measure.restrict_apply hs]
      exact Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure ν μ
        (hK.closure_of_subset Set.inter_subset_right)
  exact ⟨key μ ν, key ν μ⟩

end Haar

section Locality

open scoped Topology

variable {X F : Type*} [TopologicalSpace X] [RegularSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] {μ : Measure X} {p : ℝ≥0∞} {U : Set X} {f : X → F}

/-- Local `Lᵖ` membership is a local property: it holds on `U` exactly when every point of `U`
has a neighbourhood within `U` on which it holds. -/
theorem memLpLoc_iff_locally :
    MemLpLoc p U f μ ↔ ∀ x ∈ U, ∃ V ∈ 𝓝[U] x, MemLpLoc p V f μ := by
  refine ⟨fun hf _ _ => ⟨U, self_mem_nhdsWithin, hf⟩,
    fun h => memLpLoc_iff.2 fun K hKU hK => ?_⟩
  refine hK.memLp_restrict_of_forall_nhdsWithin fun x hx => ?_
  obtain ⟨V, hV, hfV⟩ := h x (hKU hx)
  obtain ⟨O, hO, hOV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
  obtain ⟨C, hC, hCc, hCO⟩ := exists_mem_nhds_isClosed_subset hO
  exact ⟨K ∩ C, inter_mem_nhdsWithin K hC,
    memLpLoc_iff.1 hfV _ (fun z hz => hOV ⟨hCO hz.2, hKU hz.1⟩)
      (hK.inter_right hCc)⟩

/-- Local `Lᵖ` membership on `U` can be checked on the traces `U ∩ O i` of an open cover. -/
theorem memLpLoc_iff_forall_inter {ι : Type*} (O : ι → Opens X) (hU : U ⊆ ⋃ i, (O i : Set X)) :
    MemLpLoc p U f μ ↔ ∀ i, MemLpLoc p (U ∩ O i) f μ := by
  refine ⟨fun hf i => hf.mono_set Set.inter_subset_left, fun h => memLpLoc_iff_locally.2 ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU hx)
  exact ⟨U ∩ O i, inter_mem_nhdsWithin U ((O i).isOpen.mem_nhds hi), h i⟩

/-- Local `Lᵖ` membership on the union of open sets is membership on each of them. -/
theorem memLpLoc_iSup_iff {ι : Type*} (V : ι → Opens X) :
    MemLpLoc p (⨆ i, V i : Opens X) f μ ↔ ∀ i, MemLpLoc p (V i) f μ := by
  rw [memLpLoc_iff_forall_inter V (by simp)]
  simp only [Opens.coe_iSup, Set.inter_eq_right.2 (Set.subset_iUnion (fun i => (V i : Set X)) _)]

end Locality

section Prod

open Set

variable {X Y G : Type*} [MeasurableSpace X] [TopologicalSpace X] [MeasurableSpace Y]
  [TopologicalSpace Y] [NormedAddCommGroup G]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [IsFiniteMeasureOnCompacts ν]

/-- Local `Lᵖ` membership on `V` pulls back along the first projection to `V × Y`. -/
theorem MemLpLoc.comp_fst {p : ℝ≥0∞} {f : X → G} {V : Set X} (hf : MemLpLoc p V f μ) :
    MemLpLoc p (Prod.fst ⁻¹' V) (fun x : X × Y ↦ f x.1) (μ.prod ν) := by
  refine memLpLoc_iff.2 fun k hkV hk ↦ ?_
  -- `k` lies in the product of its two projections, which are compact.
  have hk₁ : IsCompact (Prod.fst '' k) := hk.image continuous_fst
  have hk₂ : IsCompact (Prod.snd '' k) := hk.image continuous_snd
  have : IsFiniteMeasure (ν.restrict (Prod.snd '' k)) :=
    isFiniteMeasure_restrict.2 hk₂.measure_lt_top.ne
  have h := (memLpLoc_iff.1 hf (Prod.fst '' k) (by rintro _ ⟨x, hx, rfl⟩; exact hkV hx)
    hk₁).comp_fst (ν.restrict (Prod.snd '' k))
  rw [Measure.prod_restrict] at h
  have hsub : k ⊆ (Prod.fst '' k) ×ˢ (Prod.snd '' k) := fun x hx ↦
    ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  exact h.mono_measure (Measure.restrict_mono hsub le_rfl)

end Prod

end TauCeti

section Transport

open TauCeti

variable {X Y F : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup F]
  {μ : Measure X} {p : ℝ≥0∞}

section PartialHomeomorph

open Set

variable {s : Set X}

/-- The image of `μ` restricted to a measurable subset `s` of the source of a partial homeomorphism
`e`, with measurable image, is concentrated on `e '' s`, where `e.symm` is continuous; so `e.symm`
is almost everywhere measurable for it. -/
theorem PartialHomeomorph.aemeasurable_symm_map_restrict (e : PartialHomeomorph X Y)
    (hs : MeasurableSet s) (hse : s ⊆ e.source) (hes : MeasurableSet (e '' s)) :
    AEMeasurable e.symm ((μ.restrict s).map e) := by
  have he : AEMeasurable e (μ.restrict s) := (e.continuousOn.mono hse).aemeasurable hs
  have hconc : ∀ᵐ y ∂(μ.restrict s).map e, y ∈ e '' s :=
    (ae_map_iff he hes).2 <| ae_restrict_of_forall_mem hs fun x hx ↦ mem_image_of_mem e hx
  have := (e.continuousOn_symm.mono (e.image_source_eq_target ▸ image_mono hse)).aemeasurable
    hes (μ := (μ.restrict s).map e)
  rwa [Measure.restrict_eq_self_of_ae_mem hconc] at this

/-- Pushing `μ` restricted to a measurable subset `s` of the source of a partial homeomorphism `e`,
with measurable image, forward by `e` and back by `e.symm` recovers `μ.restrict s`. -/
theorem PartialHomeomorph.map_symm_map_restrict (e : PartialHomeomorph X Y)
    (hs : MeasurableSet s) (hse : s ⊆ e.source) (hes : MeasurableSet (e '' s)) :
    ((μ.restrict s).map e).map e.symm = μ.restrict s := by
  have hleft : e.symm ∘ e =ᵐ[μ.restrict s] id :=
    ae_restrict_of_forall_mem hs fun x hx ↦ e.left_inv (hse hx)
  rw [AEMeasurable.map_map_of_aemeasurable (e.aemeasurable_symm_map_restrict hs hse hes)
    ((e.continuousOn.mono hse).aemeasurable hs), Measure.map_congr hleft, Measure.map_id]

/-- **Transport by a partial homeomorphism.** A partial homeomorphism `e` with measurable source and
target carries almost everywhere measurability on its source for `μ` to almost everywhere
measurability of `f ∘ e.symm` for the image measure `(μ.restrict e.source).map e`. -/
theorem PartialHomeomorph.aemeasurable_restrict_source_iff {β : Type*} [MeasurableSpace β]
    {f : X → β} (e : PartialHomeomorph X Y) (hs : MeasurableSet e.source)
    (ht : MeasurableSet e.target) :
    AEMeasurable f (μ.restrict e.source) ↔
      AEMeasurable (f ∘ e.symm) ((μ.restrict e.source).map e) := by
  have hes : MeasurableSet (e '' e.source) := e.image_source_eq_target ▸ ht
  have he : AEMeasurable e (μ.restrict e.source) := e.continuousOn.aemeasurable hs
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_aemeasurable he).congr ?_⟩
  · rw [← e.map_symm_map_restrict hs subset_rfl hes] at h
    exact h.comp_aemeasurable (e.aemeasurable_symm_map_restrict hs subset_rfl hes)
  · filter_upwards [ae_restrict_mem hs] with x hx
    simp only [Function.comp_apply, e.left_inv hx]

variable [T2Space X] [T2Space Y] {f : X → F}

/-- On a compact subset `K` of the source of a partial homeomorphism `e`, `f` is `Lᵖ` exactly when
`f ∘ e.symm` is `Lᵖ` for the image of `μ` restricted to `K`. -/
theorem PartialHomeomorph.memLp_restrict_iff_map (e : PartialHomeomorph X Y) {K : Set X}
    (hK : IsCompact K) (hKs : K ⊆ e.source) :
    MemLp f p (μ.restrict K) ↔ MemLp (f ∘ e.symm) p ((μ.restrict K).map e) := by
  have hKm := hK.measurableSet
  have he : AEMeasurable e (μ.restrict K) := (e.continuousOn.mono hKs).aemeasurable hKm
  have hLm : MeasurableSet (e '' K) :=
    (hK.image_of_continuousOn (e.continuousOn.mono hKs)).measurableSet
  constructor
  · intro h
    rw [← e.map_symm_map_restrict hKm hKs hLm] at h
    exact (memLp_map_measure_iff h.aestronglyMeasurable
      (e.aemeasurable_symm_map_restrict hKm hKs hLm)).1 h
  · intro h
    refine ((memLp_map_measure_iff h.aestronglyMeasurable he).1 h).ae_eq ?_
    filter_upwards [ae_restrict_mem hKm] with x hx
    simp only [Function.comp_apply, e.left_inv (hKs hx)]

/-- **Transport by a partial homeomorphism.** A partial homeomorphism `e` with measurable source
carries the local `Lᵖ` class of its source for `μ` to the local `Lᵖ` class of its target for the
image measure `(μ.restrict e.source).map e`. -/
theorem PartialHomeomorph.memLpLoc_source_iff (e : PartialHomeomorph X Y)
    (hs : MeasurableSet e.source) :
    MemLpLoc p e.source f μ ↔
      MemLpLoc p e.target (f ∘ e.symm) ((μ.restrict e.source).map e) := by
  have he : AEMeasurable e (μ.restrict e.source) := e.continuousOn.aemeasurable hs
  -- On a compact subset `L` of the target, the image measure is the image of `μ` restricted to
  -- the compact set `e.symm '' L`.
  have hrestr {L : Set Y} (hL : IsCompact L) (hLt : L ⊆ e.target) :
      ((μ.restrict e.source).map e).restrict L = (μ.restrict (e.symm '' L)).map e := by
    rw [Measure.restrict_map_of_aemeasurable he hL.measurableSet, Measure.restrict_restrict' hs,
      e.symm_image_eq_source_inter_preimage hLt, inter_comm]
  have hsymmL {L : Set Y} (hL : IsCompact L) (hLt : L ⊆ e.target) : IsCompact (e.symm '' L) :=
    hL.image_of_continuousOn (e.continuousOn_symm.mono hLt)
  simp only [memLpLoc_iff]
  constructor
  · intro h L hLt hL
    rw [hrestr hL hLt, ← e.memLp_restrict_iff_map (hsymmL hL hLt)
      (e.symm_image_target_eq_source ▸ image_mono hLt)]
    exact h _ (e.symm_image_target_eq_source ▸ image_mono hLt) (hsymmL hL hLt)
  · intro h K hKs hK
    have hLt : e '' K ⊆ e.target := e.image_source_eq_target ▸ image_mono hKs
    have hL : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
    have := h _ hLt hL
    have hKe : e.symm '' (e '' K) = K := e.toPartialEquiv.symm_image_image_of_subset_source hKs
    rwa [hrestr hL hLt, hKe,
      ← e.memLp_restrict_iff_map hK hKs] at this

end PartialHomeomorph

variable {U : Set Y} {f : Y → F}

/-- **Transport by a homeomorphism.** Precomposing with a homeomorphism `e` carries the local
`Lᵖ` class of the image measure `μ.map e` on `U` to the local `Lᵖ` class of `μ` on `e ⁻¹' U`:
compact sets correspond under `e`, and `Lᵖ` membership transfers along the measurable
equivalence `e`. -/
theorem Homeomorph.memLpLoc_comp_iff (e : X ≃ₜ Y) :
    MemLpLoc p (e ⁻¹' U) (f ∘ e) μ ↔ MemLpLoc p U f (μ.map e) := by
  have hmem (K : Set Y) :
      MemLp f p ((μ.map e).restrict K) ↔ MemLp (f ∘ e) p (μ.restrict (e ⁻¹' K)) := by
    rw [← e.toMeasurableEquiv_coe, MeasurableEquiv.restrict_map,
      MeasurableEquiv.memLp_map_measure_iff]
  constructor
  · intro h K hKU hK
    exact (hmem K).2 (h _ (Set.preimage_mono hKU) (e.isCompact_preimage.2 hK))
  · intro h K hKU hK
    have hKe : e ⁻¹' (e '' K) = K := e.preimage_image K
    simpa only [hKe] using (hmem (e '' K)).1
      (h _ (Set.image_subset_iff.2 hKU) (hK.image e.continuous))

variable {E E₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {U : Set E₁} {f : E₁ → F}

/-- **Linear changes of variables.** A continuous linear equivalence `e : E ≃L[ℝ] E₁` onto a
finite-dimensional real normed space carries the local `Lᵖ` class of `U` in `E₁` to that of
`e ⁻¹' U` in `E`, for any additive Haar measures on the two spaces. -/
theorem ContinuousLinearEquiv.memLpLoc_comp_right_iff (e : E ≃L[ℝ] E₁) (μ : Measure E)
    [μ.IsAddHaarMeasure] (ν : Measure E₁) [ν.IsAddHaarMeasure] :
    MemLpLoc p (e ⁻¹' U) (f ∘ e) μ ↔ MemLpLoc p U f ν := by
  rw [← memLpLoc_iff_of_isAddHaarMeasure (μ.map e) ν]
  exact e.toHomeomorph.memLpLoc_comp_iff

end Transport

section Coordinates

open TauCeti

/-- Local `Lᵖ` membership on any measured topological space can be tested in any finite basis of
the codomain. No completeness of the codomain is needed. -/
theorem Module.Basis.memLpLoc_iff {X F ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι] {μ : Measure X} {p : ℝ≥0∞} {U : Set X}
    {f : X → F} (b : Module.Basis ι ℝ F) :
    MemLpLoc p U f μ ↔ ∀ i, MemLpLoc p U (fun x => b.repr (f x) i) μ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  constructor
  · intro h i
    exact h.clm_comp ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap)
  · intro h
    have hs : MemLpLoc p U (fun x => ∑ i, b.repr (f x) i • b i) μ := by
      apply MemLpLoc.sum
      intro i _
      exact (h i).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))
    simpa only [b.sum_repr] using hs

end Coordinates

section HalfSpace

open TauCeti

/-- The indicator of an open half-space `{x : E | 0 < ℓ x}` belongs to `MemLpLoc p U` on every
subset `U` and for every exponent `p : ℝ≥0∞`. -/
theorem StrongDual.memLpLoc_indicator_pos {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (ℓ : StrongDual ℝ E) (p : ℝ≥0∞) (U : Set E) :
    MemLpLoc p U ({x : E | 0 < ℓ x}.indicator fun _ => (1 : ℝ)) μ := by
  refine memLpLoc_iff.2 fun K _ hK => ?_
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact memLp_indicator_const p
    (isOpen_lt continuous_const ℓ.continuous).measurableSet.nullMeasurableSet 1
    (Or.inr (measure_ne_top _ _))

end HalfSpace
