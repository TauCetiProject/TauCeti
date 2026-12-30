/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SupClosed
public import TauCeti.Probability.Process.Predictable.L2
public import TauCeti.Probability.Process.SimpleProcess.Basic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Density of simple processes among predictable processes

For a filtration `𝓕` indexed by a linear order `ι` with a least element and a countable cofinal
sequence, and a finite measure `ν` on `ι × Ω`, every strongly predictable process in `Lᵖ(ν)`,
`1 ≤ p < ∞`, is approximated in `Lᵖ(ν)` by simple processes. For `p = 2` this says that simple
processes are dense in the space `L2Predictable E 𝓕 ν` of square-integrable predictable processes.
An operator on simple processes which is bounded for the `L²(ν)` norm, such as the elementary
integral against a square-integrable martingale when `ν` is the Doléans measure of its predictable
quadratic variation, therefore extends uniquely to `L2Predictable E 𝓕 ν`.

The values lie in an arbitrary real normed space `E`, with no completeness or separability, so
operator-valued integrands are covered. The measure `ν` need not be a product and may charge the
initial slice `{⊥} × Ω`.

## Main definitions

* `TauCeti.SimpleProcess.toL2Predictable E 𝓕 ν`: the linear map sending a simple process to its
  class in `L2Predictable E 𝓕 ν`.

## Main statements

* `TauCeti.SimpleProcess.exists_eq_indicator_sUnion`: the indicator of a finite union of elementary
  predictable sets, times a constant, is the process of a simple process. In particular
  (`MeasureTheory.Filtration.exists_simpleProcess_eq_indicator_Iic_prod_univ`) a process which is
  constant up to a time `T` and vanishes after `T` is the process of a simple process.
* `MeasureTheory.Filtration.exists_simpleProcess_forall_norm_le`: one simple process dominates every
  process which is bounded by a given constant and vanishes after a given time.
* `TauCeti.SimpleProcess.exists_forall_norm_le_norm`: every simple process is dominated in norm by a
  simple process with values in any given nontrivial space.
* `TauCeti.SimpleProcess.exists_eLpNorm_sub_lt`: simple processes approximate strongly predictable
  processes in `Lᵖ(ν)`.
* `TauCeti.SimpleProcess.denseRange_toL2Predictable`: simple processes are dense in
  `L2Predictable E 𝓕 ν`.
* `TauCeti.L2Predictable.eq_comp_ofMeasureLE_of_simpleProcess`: comparing continuous maps for
  two ordered measures reduces to comparing them on simple processes.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §20.

## Provenance

The definition of `toL2Predictable` and the statements about it, about `memLp` and about
indicators are adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/SquareIntegrable/Density.lean` by Rémy Degenne. The proofs of
`exists_eq_indicator_sUnion` (by inclusion-exclusion) and of the density (by the density of
indicators of a generating π-system in `Lᵖ`) are different.
-/

public section

open MeasureTheory Filter Function Set
open scoped ENNReal

namespace TauCeti.SimpleProcess

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ}

/-! ### Indicators of elementary predictable sets -/

/-- The linear map sending a simple process to its process, as a function on `ι × Ω`. -/
private noncomputable def uncurryₗ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝓕 : Filtration ι mΩ) : SimpleProcess E 𝓕 →ₗ[ℝ] ι × Ω → E where
  toFun W := uncurry ⇑W
  map_add' V W := by ext; simp [uncurry]
  map_smul' c V := by ext; simp [uncurry]

/-- The indicator of an elementary predictable set, times a constant, is the process of a simple
process. -/
theorem exists_eq_indicator_of_mem_elementarySets {R : Set (ι × Ω)} (hR : R ∈ 𝓕.elementarySets)
    (c : E) : ∃ W : SimpleProcess E 𝓕, uncurry ⇑W = R.indicator fun _ ↦ c := by
  have hbound (A : Set Ω) (ω : Ω) : ‖A.indicator (fun _ ↦ c) ω‖ ≤ ‖c‖ :=
    norm_indicator_le_norm_self _ _
  rcases 𝓕.mem_elementarySets_iff.1 hR with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
  · refine ⟨{ (0 : SimpleProcess E 𝓕) with
      valueBot := A.indicator fun _ ↦ c
      stronglyMeasurable_valueBot := stronglyMeasurable_const.indicator hA
      bounded_valueBot := ⟨‖c‖, hbound A⟩ }, ?_⟩
    ext ⟨u, ω⟩
    by_cases hu : u = ⊥ <;> by_cases hω : ω ∈ A <;> simp [coe_apply, hu, hω]
  · rcases le_or_gt s t with hst | hts
    swap
    · exact ⟨0, by ext; simp [uncurry, Ioc_eq_empty hts.not_gt]⟩
    classical
    refine ⟨{ (0 : SimpleProcess E 𝓕) with
      value := Finsupp.single (s, t) (A.indicator fun _ ↦ c)
      le_of_mem_support_value := fun p hp ↦ by
        rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
      stronglyMeasurable_value' := fun p hp ↦ by
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp), Finsupp.single_eq_same]
        exact stronglyMeasurable_const.indicator hA
      bounded_value := ⟨‖c‖, fun p hp ↦ by
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp), Finsupp.single_eq_same]
        exact hbound A⟩ }, ?_⟩
    ext ⟨u, ω⟩
    rw [uncurry_apply_pair, coe_apply, Finset.sum_subset Finsupp.support_single_subset
      fun p _ hp ↦ by simp [Finsupp.notMem_support_iff.1 hp], Finset.sum_singleton]
    by_cases hu : u ∈ Ioc s t <;> by_cases hω : ω ∈ A <;>
      simp [hu, hω, -mem_Ioc, indicator_apply]

/-- The indicator of a finite union of elementary predictable sets, times a constant, is the
process of a simple process. The sets need not be disjoint. -/
theorem exists_eq_indicator_sUnion {S : Set (Set (ι × Ω))} (hS_fin : S.Finite)
    (hS : S ⊆ 𝓕.elementarySets) (c : E) :
    ∃ W : SimpleProcess E 𝓕, uncurry ⇑W = (⋃₀ S).indicator fun _ ↦ c := by
  lift S to Finset (Set (ι × Ω)) using hS_fin
  -- the processes of simple processes form a submodule, the range of `uncurryₗ`
  suffices h : (⋃₀ (S : Set (Set (ι × Ω)))).indicator (fun _ ↦ c) ∈ LinearMap.range (uncurryₗ E 𝓕)
    from LinearMap.mem_range.1 h
  have hsum : (⋃₀ (S : Set (Set (ι × Ω)))).indicator (fun _ ↦ c) =
      ∑ t ∈ S.powerset with t.Nonempty, (-1 : ℤ) ^ (t.card + 1) •
        (⋂ R ∈ t, R).indicator fun _ ↦ c := by
    ext p
    rw [sUnion_eq_biUnion]
    simpa using Finset.indicator_biUnion_eq_sum_powerset S id (fun _ ↦ c) p
  rw [hsum]
  refine Submodule.sum_mem _ fun t ht ↦ zsmul_mem ?_ _
  obtain ⟨htS, ht⟩ := Finset.mem_filter.1 ht
  rcases (⋂ R ∈ t, R).eq_empty_or_nonempty with h | h
  · rw [h, indicator_empty]
    exact zero_mem _
  · exact exists_eq_indicator_of_mem_elementarySets (𝓕.isPiSystem_elementarySets.biInter_mem ht
      (fun R hR ↦ hS (Finset.mem_powerset.1 htS hR)) h) c

/-- The indicator of a member of the closure of the elementary predictable sets under finite
unions, times a constant, is the process of a simple process. -/
theorem exists_eq_indicator_of_mem_supClosure {R : Set (ι × Ω)}
    (hR : R ∈ supClosure 𝓕.elementarySets) (c : E) :
    ∃ W : SimpleProcess E 𝓕, uncurry ⇑W = R.indicator fun _ ↦ c := by
  obtain ⟨S, hS, hS_sub, rfl⟩ := hR
  rw [Finset.sup'_eq_sup, Finset.sup_id_set_eq_sUnion]
  exact exists_eq_indicator_sUnion S.finite_toSet hS_sub c

/-- The process equal to a constant `c` on the times `t ≤ T`, and to `0` at later times, is the
process of a simple process. -/
theorem _root_.MeasureTheory.Filtration.exists_simpleProcess_eq_indicator_Iic_prod_univ
    (𝓕 : Filtration ι mΩ) (T : ι) (c : E) :
    ∃ W : SimpleProcess E 𝓕, uncurry ⇑W = (Iic T ×ˢ (univ : Set Ω)).indicator fun _ ↦ c := by
  obtain ⟨W, hW⟩ := exists_eq_indicator_sUnion (𝓕 := 𝓕)
    (S := {{⊥} ×ˢ univ, Ioc ⊥ T ×ˢ univ}) (toFinite _) (pair_subset
      (𝓕.singleton_bot_prod_mem_elementarySets .univ)
      (𝓕.Ioc_prod_mem_elementarySets ⊥ T .univ)) c
  exact ⟨W, by
    rw [hW, sUnion_pair, ← union_prod, ← insert_eq, insert_left_Ioc bot_le, Icc_bot]⟩

/-- For every time `T` and every constant `C`, some simple process dominates in norm all the
processes which are bounded by `C` and vanish after `T`. -/
theorem _root_.MeasureTheory.Filtration.exists_simpleProcess_forall_norm_le
    (𝓕 : Filtration ι mΩ) (T : ι) (C : ℝ) :
    ∃ W : SimpleProcess E 𝓕, ∀ V : ι → Ω → E, (∀ t ω, ‖V t ω‖ ≤ C) →
      (∀ t ω, T < t → V t ω = 0) → ∀ t ω, ‖V t ω‖ ≤ ‖W t ω‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, fun V _ _ t ω ↦ by simp [Subsingleton.elim (V t ω) 0]⟩
  obtain ⟨e, he⟩ := exists_norm_eq E (le_max_left 0 C)
  obtain ⟨W, hW⟩ := 𝓕.exists_simpleProcess_eq_indicator_Iic_prod_univ T e
  refine ⟨W, fun V hV hT t ω ↦ ?_⟩
  rw [← uncurry_apply_pair ⇑W, hW]
  rcases le_or_gt t T with ht | ht
  · simpa [ht, he] using Or.inr (hV t ω)
  · simp [hT t ω ht]

/-- Every simple process is dominated in norm by a simple process with values in any given
nontrivial space. -/
theorem exists_forall_norm_le_norm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [Nontrivial E'] (V : SimpleProcess E 𝓕) :
    ∃ W : SimpleProcess E' 𝓕, ∀ t ω, ‖V t ω‖ ≤ ‖W t ω‖ := by
  obtain ⟨C, hC⟩ := V.exists_norm_coe_le
  obtain ⟨T, hT⟩ := V.exists_forall_lt_apply_eq_zero
  obtain ⟨e, he⟩ := exists_norm_eq E' zero_le_one
  obtain ⟨W, hW⟩ := 𝓕.exists_simpleProcess_forall_norm_le (E := E') T C
  refine ⟨W, fun t ω ↦ ?_⟩
  simpa [norm_smul, he] using hW (fun t ω ↦ ‖V t ω‖ • e)
    (fun t ω ↦ by simpa [norm_smul, he] using hC t ω) (fun t ω ht ↦ by simp [hT t ω ht]) t ω

/-! ### Approximation in `Lᵖ` of the predictable σ-algebra -/

/-- A simple process is in every `Lᵖ` space of a finite measure on the predictable σ-algebra. -/
theorem memLp_predictable (W : SimpleProcess E 𝓕) (p : ℝ≥0∞)
    (μ : @Measure (ι × Ω) 𝓕.predictable) [IsFiniteMeasure μ] : MemLp (uncurry ⇑W) p μ := by
  obtain ⟨C, hC⟩ := W.exists_norm_coe_le
  exact MemLp.of_bound W.isStronglyPredictable.stronglyMeasurable_uncurry.aestronglyMeasurable C
    (ae_of_all _ fun q ↦ hC _ _)

/-- **Density of simple processes**: when `ι` has a countable cofinal sequence, for a finite measure
`μ` on the predictable σ-algebra and `1 ≤ p < ∞`, every function in `Lᵖ(μ)` is approximated in
`Lᵖ(μ)` by simple processes. -/
theorem exists_eLpNorm_sub_lt_of_memLp_predictable [(atTop : Filter ι).IsCountablyGenerated]
    {μ : @Measure (ι × Ω) 𝓕.predictable} [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    (hp : p ≠ ∞) {f : ι × Ω → E} (hf : MemLp f p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ W : SimpleProcess E 𝓕, eLpNorm (f - uncurry ⇑W) p μ < ε := by
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  have : Fact (1 ≤ p) := ⟨hp_one⟩
  -- the processes of simple processes form a submodule, which contains `1_R c` for `R` in the
  -- generating π-system of elementary predictable sets
  obtain ⟨v, hv, hcover⟩ := 𝓕.isCountablySpanning_elementarySets
  obtain ⟨_, ⟨W, rfl⟩, hW⟩ := hf.exists_mem_eLpNorm_sub_lt_of_isPiSystem
    𝓕.isPiSystem_elementarySets 𝓕.predictable_eq_generateFrom_elementarySets
    ⟨v, hv, fun _ ↦ measure_lt_top μ _, hcover⟩ hp (𝕜 := ℝ) (D := univ)
    (by rw [Submodule.span_univ]; exact top_unique (Submodule.le_topologicalClosure _))
    (V := LinearMap.range (uncurryₗ E 𝓕)) (fun R hR _ c _ ↦ by
      obtain ⟨W, hW⟩ := exists_eq_indicator_of_mem_elementarySets hR c
      exact ⟨_, ⟨W, rfl⟩, .of_eq hW⟩) hε.bot_lt
  exact ⟨W, by rwa [eLpNorm_sub_comm]⟩

/-! ### Density for a measure on `ι × Ω` -/

variable [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι]
  [OpensMeasurableSpace ι] {ν : Measure (ι × Ω)} [IsFiniteMeasure ν]

/-- A simple process is in every `Lᵖ` space of a finite measure on `ι × Ω`. -/
theorem memLp (W : SimpleProcess E 𝓕) (p : ℝ≥0∞) (ν : Measure (ι × Ω)) [IsFiniteMeasure ν] :
    MemLp (uncurry ⇑W) p ν :=
  memLp_of_memLp_trim 𝓕.predictable_le_prod (W.memLp_predictable p _)

variable (E 𝓕 ν) in
/-- The linear map sending a simple process to its class in `L2Predictable E 𝓕 ν`, for a finite
measure `ν`. It is not injective in general: a simple process is a presentation of a process. -/
noncomputable def toL2Predictable : SimpleProcess E 𝓕 →ₗ[ℝ] L2Predictable E 𝓕 ν where
  toFun W := W.isStronglyPredictable.toL2Predictable (W.memLp 2 ν)
  map_add' V W := by
    rw [← IsStronglyPredictable.toL2Predictable_add]
    simp only [coe_add]
  map_smul' c V := by
    rw [RingHom.id_apply, ← IsStronglyPredictable.toL2Predictable_const_smul]
    simp only [coe_smul]

/-- The class of a simple process is the class of its process. -/
theorem toL2Predictable_apply (W : SimpleProcess E 𝓕) :
    toL2Predictable E 𝓕 ν W = W.isStronglyPredictable.toL2Predictable (W.memLp 2 ν) :=
  (rfl)

/-- The class of a simple process is represented by its process. -/
theorem coeFn_toL2Predictable (W : SimpleProcess E 𝓕) :
    toL2Predictable E 𝓕 ν W =ᵐ[ν.trim 𝓕.predictable_le_prod] uncurry ⇑W :=
  W.isStronglyPredictable.coeFn_toL2Predictable (W.memLp 2 ν)

/-- The extended norm of the class of a simple process is the `L²(ν)` seminorm of its process. -/
@[simp]
theorem eNorm_toL2Predictable (W : SimpleProcess E 𝓕) :
    ‖toL2Predictable E 𝓕 ν W‖ₑ = eLpNorm (uncurry ⇑W) 2 ν :=
  W.isStronglyPredictable.eNorm_toL2Predictable (W.memLp 2 ν)

/-- The norm of the class of a simple process is the `L²(ν)` norm of its process. -/
@[simp]
theorem norm_toL2Predictable (W : SimpleProcess E 𝓕) :
    ‖toL2Predictable E 𝓕 ν W‖ = (eLpNorm (uncurry ⇑W) 2 ν).toReal :=
  W.isStronglyPredictable.norm_toL2Predictable (W.memLp 2 ν)

variable [(atTop : Filter ι).IsCountablyGenerated]

/-- When `ι` has a countable cofinal sequence, for a finite measure `ν` on `ι × Ω` and
`1 ≤ p < ∞`, every strongly predictable process in `Lᵖ(ν)` is approximated in `Lᵖ(ν)` by simple
processes. -/
theorem exists_eLpNorm_sub_lt {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp : p ≠ ∞) {V : ι → Ω → E}
    (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) p ν) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ W : SimpleProcess E 𝓕, eLpNorm (uncurry V - uncurry ⇑W) p ν < ε := by
  obtain ⟨W, hW⟩ :=
    exists_eLpNorm_sub_lt_of_memLp_predictable hp_one hp (hV.memLp_trim hV_mem) hε
  refine ⟨W, ?_⟩
  rwa [eLpNorm_trim 𝓕.predictable_le_prod (hV.stronglyMeasurable_uncurry.sub
    W.isStronglyPredictable.stronglyMeasurable_uncurry)] at hW

/-- When `ι` has a countable cofinal sequence, for a finite measure `ν` on `ι × Ω`, every strongly
predictable process `V` with `∫ ‖V‖² dν < ∞` is approximated by simple processes `W` in the sense
that `∫ ‖W - V‖² dν` is arbitrarily small. -/
theorem exists_lintegral_sub_lt {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V)
    (hV_lt : ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂ν < ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ W : SimpleProcess E 𝓕, ∫⁻ q, ‖W q.1 q.2 - V q.1 q.2‖ₑ ^ 2 ∂ν < ε := by
  have hVm : AEStronglyMeasurable (uncurry V) ν :=
    (hV.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).aestronglyMeasurable
  have hV_mem : MemLp (uncurry V) 2 ν := hVm.memLp_two_iff_lintegral_enorm_sq_lt_top.2 hV_lt
  obtain ⟨W, hW⟩ := exists_eLpNorm_sub_lt (ε := ε ^ (2⁻¹ : ℝ)) one_le_two ENNReal.ofNat_ne_top hV
    hV_mem (by simp [hε])
  refine ⟨W, ?_⟩
  rw [eLpNorm_sub_comm, ENNReal.lt_rpow_inv_iff two_pos, ENNReal.rpow_two,
    eLpNorm_two_sq_eq_lintegral ((W.memLp 2 ν).aestronglyMeasurable.sub hVm)] at hW
  exact hW

/-- **Density of simple processes**: when `ι` has a countable cofinal sequence, for a finite measure
`ν` on `ι × Ω`, the simple processes are dense in the space `L2Predictable E 𝓕 ν` of
square-integrable predictable processes. -/
theorem denseRange_toL2Predictable : DenseRange (toL2Predictable E 𝓕 ν) := by
  intro f
  refine EMetric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨W, hW⟩ := exists_eLpNorm_sub_lt_of_memLp_predictable one_le_two ENNReal.ofNat_ne_top
    (Lp.memLp f) hε.ne'
  refine ⟨_, ⟨W, rfl⟩, ?_⟩
  rwa [Lp.edist_def, eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub (coeFn_toL2Predictable W))]

end TauCeti.SimpleProcess

namespace TauCeti.L2Predictable

open SimpleProcess

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ}
  {μ ν : Measure (ι × Ω)} [IsFiniteMeasure ν]

/-- Passing to a smaller measure sends the class of a simple process to its class for that
measure. -/
@[simp]
theorem ofMeasureLE_toL2Predictable_simpleProcess (h : μ ≤ ν) (W : SimpleProcess E 𝓕) :
    letI := isFiniteMeasure_of_le ν h
    ofMeasureLE E 𝓕 h (toL2Predictable E 𝓕 ν W) = toL2Predictable E 𝓕 μ W := by
  let := isFiniteMeasure_of_le ν h
  rw [toL2Predictable_apply, ofMeasureLE_toL2Predictable, toL2Predictable_apply]

/-- To compare continuous maps on predictable spaces for two ordered measures, it suffices to
compare them on the same simple processes. In particular a stopping identity on elementary
integrals extends to all integrands for the larger measure. -/
theorem eq_comp_ofMeasureLE_of_simpleProcess [(atTop : Filter ι).IsCountablyGenerated]
    {F : Type*} [TopologicalSpace F] [T2Space F] (h : μ ≤ ν)
    {f : L2Predictable E 𝓕 ν → F} {g : L2Predictable E 𝓕 μ → F}
    (hf : Continuous f) (hg : Continuous g)
    (heq : letI := isFiniteMeasure_of_le ν h
           ∀ W, f (toL2Predictable E 𝓕 ν W) = g (toL2Predictable E 𝓕 μ W)) :
    f = g ∘ ofMeasureLE E 𝓕 h := by
  refine denseRange_toL2Predictable.equalizer hf (hg.comp (ofMeasureLE E 𝓕 h).continuous) ?_
  funext W
  simp only [Function.comp_apply, ofMeasureLE_toL2Predictable_simpleProcess, heq W]

end TauCeti.L2Predictable
