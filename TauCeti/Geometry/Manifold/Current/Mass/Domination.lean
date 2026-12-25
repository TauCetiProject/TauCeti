/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Geometry.Manifold.Current.SmulLeft

/-!
# Domination of a current by its mass measure

Let `T` be a current of locally finite mass on a manifold with a continuous Riemannian metric, and
let `‖T‖` be its mass measure (`TauCeti.Current.massMeasure`). Then `|T s| ≤ ∫ ‖s x‖ d‖T‖(x)` for
every test form `s`, where `‖s x‖` is the comass of the form of `s` at `x`. So `T` is bounded for
the `L¹(‖T‖)` seminorm of the comass, which is what makes its polar density exist.

The comass of `s` is continuous since the metric is. The support of `s` is covered by finitely many
open sets on which the comass is at most a constant, the sum of these constants times the measures
of the sets being close to the integral, and `T` is evaluated along a subordinate partition of
unity. For a discontinuous metric the inequality can fail.

## Main results

* `TauCeti.TestForm.integrable_norm_formEquiv`: the comass of a test form is integrable for every
  locally finite measure.
* `TauCeti.Current.enorm_apply_le_lintegral_massMeasure`: the domination
  `|T s| ≤ ∫ ‖s x‖ d‖T‖(x)`.
* `TauCeti.Current.abs_apply_le_integral_massMeasure`: the same inequality with a Bochner integral.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7.
-/

public section

open Bundle MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

/-- For `g ≥ 0` measurable, `ε > 0` and a measurable set `K`, the sum over `j < N` of
`(j + 2) ε` times the measure of the level set `{x ∈ K | ⌊g x / ε⌋ = j}` is at most the integral of
`g + 2 ε` over `K`. -/
private theorem sum_measure_floor_eq_mul_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ≥0} (hg : Measurable g) {K : Set X} (hK : MeasurableSet K) {ε : ℝ≥0} (hε : 0 < ε)
    (N : ℕ) : ∑ j : Fin N, μ (K ∩ {x | ⌊g x / ε⌋₊ = j}) * ((j + 2) * ε : ℝ≥0) ≤
      ∫⁻ x in K, g x ∂μ + ε * (2 * μ K) := by
  let L (j : Fin N) : Set X := K ∩ {x | ⌊g x / ε⌋₊ = j}
  have hLm (j : Fin N) : MeasurableSet (L j) :=
    hK.inter (Nat.measurable_floor.comp (hg.div_const ε) (measurableSet_singleton _))
  have hdisj : Pairwise (Function.onFun Disjoint L) := fun i j hij ↦
    disjoint_left.2 fun x hi hj ↦ hij (Fin.ext (hi.2.symm.trans hj.2))
  -- On the level set `L j` the constant exceeds `g` by at most `2 ε`.
  have hlevel (j : Fin N) :
      μ (L j) * ((j + 2) * ε : ℝ≥0) ≤ ∫⁻ x in L j, (g x + 2 * ε : ℝ≥0) ∂μ := by
    rw [mul_comm, ← setLIntegral_const]
    refine setLIntegral_mono' (hLm j) fun x hx ↦ ENNReal.coe_le_coe.2 ?_
    have : (j : ℝ≥0) * ε ≤ g x := by
      rw [← hx.2]
      exact (le_div_iff₀ hε).1 (Nat.floor_le zero_le)
    rw [add_mul]
    gcongr
  calc ∑ j, μ (L j) * ((j + 2) * ε : ℝ≥0) ≤ ∑ j, ∫⁻ x in L j, (g x + 2 * ε : ℝ≥0) ∂μ :=
        Finset.sum_le_sum fun j _ ↦ hlevel j
    _ = ∫⁻ x in ⋃ j, L j, (g x + 2 * ε : ℝ≥0) ∂μ := by
        rw [lintegral_iUnion hLm hdisj, tsum_fintype]
    _ ≤ ∫⁻ x in K, (g x + 2 * ε : ℝ≥0) ∂μ :=
        lintegral_mono_set (iUnion_subset fun j ↦ inter_subset_left)
    _ = ∫⁻ x in K, g x ∂μ + ε * (2 * μ K) := by
        simp only [ENNReal.coe_add]
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        push_cast
        ring

/-- A compact set `K` is covered by finitely many open sets on which a continuous function
`g ≥ 0` has upper bounds `c j`, in such a way that `∑ c j μ(V j)` is at most the integral of `g`
over `K` up to a small error. -/
private theorem exists_open_cover_sum_mul_measure_le {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.OuterRegular]
    [IsFiniteMeasureOnCompacts μ] {g : X → ℝ≥0} (hg : Continuous g) {K : Set X} (hK : IsCompact K)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (N : ℕ) (V : Fin N → Set X) (c : Fin N → ℝ≥0), (∀ j, IsOpen (V j)) ∧ K ⊆ ⋃ j, V j ∧
      (∀ j, ∀ x ∈ V j, g x ≤ c j) ∧ ∑ j, μ (V j) * c j ≤ ∫⁻ x in K, g x ∂μ + η := by
  have hKμ : μ K ≠ ⊤ := hK.measure_lt_top.ne
  -- The mesh `ε` of the levels.
  obtain ⟨ε, hε, hεη⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2 * μ K) (b := η / 2)
    (by finiteness) (ENNReal.half_pos hη.ne').ne'
  obtain ⟨B, hB⟩ := hK.bddAbove_image hg.continuousOn
  let N := ⌊B / ε⌋₊ + 1
  let c (j : Fin N) : ℝ≥0 := (j + 2) * ε
  let L (j : Fin N) : Set X := K ∩ {x | ⌊g x / ε⌋₊ = j}
  -- Open neighbourhoods of the level sets, of almost the same measure.
  obtain ⟨δ, hδ, hδη⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := ∑ j, (c j : ℝ≥0∞))
    (ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.coe_ne_top) (ENNReal.half_pos hη.ne').ne'
  have hG (j : Fin N) : ∃ G ⊇ L j, IsOpen G ∧ μ G < μ (L j) + δ :=
    (L j).exists_isOpen_lt_of_lt _ <| ENNReal.lt_add_right
      (ne_top_of_le_ne_top hKμ (measure_mono inter_subset_left)) (by simpa using hδ.ne')
  choose G hLG hGo hGμ using hG
  refine ⟨N, fun j ↦ G j ∩ {x | g x < c j}, c,
    fun j ↦ (hGo j).inter (isOpen_lt hg continuous_const), fun x hx ↦ ?_,
    fun j x hx ↦ hx.2.le, ?_⟩
  · have hj : ⌊g x / ε⌋₊ < N := Nat.lt_succ_of_le <|
      Nat.floor_mono (div_le_div_of_nonneg_right (hB (mem_image_of_mem _ hx)) hε.le)
    refine mem_iUnion.2 ⟨⟨_, hj⟩, hLG _ ⟨hx, rfl⟩,
      ((div_lt_iff₀ hε).1 (Nat.lt_floor_add_one (g x / ε))).trans_le ?_⟩
    dsimp only [c]
    gcongr
    norm_num
  calc ∑ j, μ (G j ∩ {x | g x < c j}) * c j ≤ ∑ j, (μ (L j) + δ) * c j := by
        gcongr with j
        exact (measure_mono inter_subset_left).trans (hGμ j).le
    _ = ∑ j, μ (L j) * c j + δ * ∑ j, (c j : ℝ≥0∞) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∫⁻ x in K, g x ∂μ + η / 2 + η / 2 := by
        gcongr
        exact (sum_measure_floor_eq_mul_le μ hg.measurable hK.measurableSet hε N).trans
          (by gcongr)
    _ = ∫⁻ x in K, g x ∂μ + η := by rw [add_assoc, ENNReal.add_halves]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

namespace TestForm

variable [MeasurableSpace M] [BorelSpace M]

/-- The extended comass of a test form is measurable. -/
theorem measurable_enorm_formEquiv (s : TestForm I M k) : Measurable fun x ↦ ‖formEquiv s x‖ₑ := by
  have h : (fun x ↦ ‖formEquiv s x‖ₑ) = fun x ↦ ENNReal.ofReal ‖formEquiv s x‖ :=
    funext fun x ↦ (ofReal_norm (formEquiv s x)).symm
  rw [h]
  exact s.continuous_norm_formEquiv.measurable.ennreal_ofReal

/-- The comass of a test form is integrable with respect to every locally finite measure. -/
theorem integrable_norm_formEquiv [T2Space M] (s : TestForm I M k) (μ : Measure M)
    [IsLocallyFiniteMeasure μ] : Integrable (fun x ↦ ‖formEquiv s x‖) μ :=
  s.continuous_norm_formEquiv.integrable_of_hasCompactSupport <|
    .intro s.isCompact_tsupport fun _ hx ↦
      norm_formEquiv_eq_zero (not_not.1 fun h ↦ hx (subset_closure h))

end TestForm

namespace Current

variable [T2Space M] [SigmaCompactSpace M] {T : Current I M k}

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- If the support of a test form `s` is covered by finitely many open sets `V j` on which its
comass is at most `c j`, then `|T s| ≤ ∑ c j ‖T‖(V j)`. -/
private theorem enorm_apply_le_sum_localMass_mul (s : TestForm I M k) {N : ℕ} {V : Fin N → Set M}
    {c : Fin N → ℝ≥0} (hV : ∀ j, IsOpen (V j)) (hsV : closure {x | s x ≠ 0} ⊆ ⋃ j, V j)
    (hc : ∀ j, ∀ x ∈ V j, ‖TestForm.formEquiv s x‖ ≤ c j) :
    ‖T s‖ₑ ≤ ∑ j, T.localMass (V j) * c j := by
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_closure V hV hsV
  have hsum : ∑ j, BundleTest.smulLeftCLM (χ j) s = s :=
    BundleTest.sum_smulLeftCLM_eq_self _ fun x hx ↦ by
      rw [← finsum_eq_sum_of_fintype]
      exact χ.sum_eq_one hx
  calc ‖T s‖ₑ = ‖∑ j, T (BundleTest.smulLeftCLM (χ j) s)‖ₑ := by rw [← map_sum, hsum]
    _ ≤ ∑ j, ‖T (BundleTest.smulLeftCLM (χ j) s)‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ j, T.localMass (V j) * c j := Finset.sum_le_sum fun j _ ↦ by
        refine eNorm_apply_le_localMass_mul ((BundleTest.tsupport_smulLeftCLM_subset _ _).trans
          (inter_subset_left.trans (hχ j))) fun x ↦ ?_
        rw [TestForm.norm_formEquiv_smulLeftCLM, abs_of_nonneg (χ.nonneg j x)]
        by_cases hx : x ∈ V j
        · exact (mul_le_of_le_one_left (norm_nonneg (TestForm.formEquiv s x))
            (χ.le_one j x)).trans (hc j x hx)
        · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ j h), zero_mul]
          exact (c j).coe_nonneg

variable [MeasurableSpace M] [BorelSpace M]

/-- **Domination by the mass measure.** For a current `T` of locally finite mass on a manifold with
a continuous Riemannian metric, `|T s| ≤ ∫ ‖s x‖ d‖T‖(x)` for every test form `s`. -/
theorem enorm_apply_le_lintegral_massMeasure (hT : T.HasLocallyFiniteMass) (s : TestForm I M k) :
    ‖T s‖ₑ ≤ ∫⁻ x, ‖TestForm.formEquiv s x‖ₑ ∂T.massMeasure := by
  let g (x : M) : ℝ≥0 := ⟨‖TestForm.formEquiv s x‖, norm_nonneg (TestForm.formEquiv s x)⟩
  have hg : Continuous g := NNReal.isEmbedding_coe.continuous_iff.2 s.continuous_norm_formEquiv
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  obtain ⟨N, V, c, hV, hsV, hc, hsum⟩ := exists_open_cover_sum_mul_measure_le T.massMeasure hg
    s.isCompact_tsupport (ENNReal.coe_pos.2 hη)
  calc ‖T s‖ₑ ≤ ∑ j, T.localMass (V j) * c j :=
        enorm_apply_le_sum_localMass_mul s hV hsV fun j x hx ↦ NNReal.coe_le_coe.2 (hc j x hx)
    _ = ∑ j, T.massMeasure (V j) * c j := by simp only [T.massMeasure_apply_of_isOpen hT (hV _)]
    _ ≤ ∫⁻ x in closure {x | s x ≠ 0}, g x ∂T.massMeasure + η := hsum
    _ ≤ ∫⁻ x, g x ∂T.massMeasure + η := by
        gcongr
        exact Measure.restrict_le_self
    _ = ∫⁻ x, ‖TestForm.formEquiv s x‖ₑ ∂T.massMeasure + η := rfl

/-- **Domination by the mass measure**, with a Bochner integral. -/
theorem abs_apply_le_integral_massMeasure (hT : T.HasLocallyFiniteMass) (s : TestForm I M k) :
    |T s| ≤ ∫ x, ‖TestForm.formEquiv s x‖ ∂T.massMeasure := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x ↦ norm_nonneg (TestForm.formEquiv s x))
    s.continuous_norm_formEquiv.aestronglyMeasurable, ← Real.norm_eq_abs, ← toReal_eNorm]
  have hfin := (s.integrable_norm_formEquiv T.massMeasure).lintegral_lt_top
  refine ENNReal.toReal_mono hfin.ne ((enorm_apply_le_lintegral_massMeasure hT s).trans_eq ?_)
  exact lintegral_congr fun x ↦ (ofReal_norm (TestForm.formEquiv s x)).symm

end Current

end TauCeti
