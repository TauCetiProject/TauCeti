/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Parry
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.NaturalExtension
public import TauCeti.Dynamics.SymbolicDynamics.NaturalExtension
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
import TauCeti.Dynamics.Entropy.FiniteType.TwoSided
import Mathlib.Dynamics.TopologicalEntropy.Semiconj

/-!
# The two-sided Parry process

The natural extension of the stationary Parry chain gives a shift-invariant probability on
two-sided configurations. It is concentrated on the subshift defined by the transition relation
and retains the measure entropy of the one-sided chain.
-/

public section

open Set Filter Function MeasureTheory ProbabilityTheory
open TauCeti.Probability SymbolicDynamics.FullShift
open scoped ENNReal

namespace TauCeti.ParryData

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {A : α → α → Bool} (P : ParryData A)

/-- The one-sided stationary Parry process on sequences. -/
noncomputable def oneSidedLaw : Measure (ℕ → α) :=
  markovChainLaw P.pmf.toMeasure P.kernel

instance : IsProbabilityMeasure P.oneSidedLaw := by
  unfold oneSidedLaw
  infer_instance

omit [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem oneSidedShift_eq :
    (SymbolicDynamics.FullShift.shift (1 : ℕ) : (ℕ → α) → ℕ → α) =
      TauCeti.Probability.shift α := by
  funext x k
  simp only [SymbolicDynamics.FullShift.shift_apply, TauCeti.Probability.shift_apply,
    Nat.add_comm 1 k]

/-- The symbolic shift preserves the one-sided Parry process. -/
theorem measurePreserving_oneSidedLaw :
    MeasurePreserving (SymbolicDynamics.FullShift.shift (1 : ℕ)) P.oneSidedLaw P.oneSidedLaw := by
  rw [oneSidedShift_eq, oneSidedLaw]
  exact P.invariant_toMeasure_pmf.measurePreserving_shift_markovChainLaw

omit [Nonempty α] in
private theorem kernel_measure_forbidden (i : α) :
    P.kernel i {j | ¬ A i j} = 0 := by
  classical
  rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
  rw [tsum_fintype]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : A i j
  · exact indicator_of_notMem (show j ∉ {k | ¬ A i k} from not_not_intro h) _
  · have hz : P.transition i j = 0 :=
      le_antisymm (le_of_not_gt fun hj ↦ h ((P.transition_pos_iff i j).1 hj))
        (P.transition_nonneg i j)
    rw [indicator_of_mem (show j ∈ {k | ¬ A i k} from h), P.kernel_apply_singleton, hz]
    exact ENNReal.ofReal_zero

/-- Almost every sequence in the one-sided Parry process uses only allowed transitions. -/
theorem ae_mem_sftOneSided : ∀ᵐ x ∂P.oneSidedLaw, x ∈ sftOneSided A := by
  simp only [mem_sftOneSided, ae_all_iff]
  intro n
  let f (x : ℕ → α) := (x n, x (n + 1))
  have hf : Measurable f := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  let bad : Set (α × α) := {p | ¬ A p.1 p.2}
  have hb : MeasurableSet bad := (Set.to_countable _).measurableSet
  have hbad : P.oneSidedLaw.map f bad = 0 := by
    rw [oneSidedLaw, markovChainLaw_map_pair_succ, Measure.compProd_apply hb]
    simp_rw [show ∀ i : α, Prod.mk i ⁻¹' bad = {j | ¬ A i j} from fun _ ↦ rfl,
      P.kernel_measure_forbidden]
    exact lintegral_zero
  exact (ae_map_iff hf.aemeasurable (Set.to_countable _).measurableSet).1
    (ae_iff.2 hbad)

variable [StandardBorelSpace α]

/-- The stationary two-sided Parry process, obtained from the natural extension of the
one-sided process. -/
noncomputable def twoSidedLaw : Measure (ℤ → α) :=
  (naturalExtensionHistoryLaw P.measurePreserving_oneSidedLaw).map shiftHistoryEquiv.symm

instance : IsProbabilityMeasure P.twoSidedLaw := by
  unfold twoSidedLaw
  exact (Measure.isProbabilityMeasure_map_iff shiftHistoryEquiv.symm.measurable.aemeasurable).2
    inferInstance

private theorem measurePreserving_shiftHistoryEquiv_symm :
    MeasurePreserving (shiftHistoryEquiv (α := α)).symm
      (naturalExtensionHistoryLaw P.measurePreserving_oneSidedLaw) P.twoSidedLaw :=
  ⟨shiftHistoryEquiv.symm.measurable, by unfold twoSidedLaw; rfl⟩

/-- The two-sided shift preserves the two-sided Parry process. -/
theorem measurePreserving_twoSidedLaw :
    MeasurePreserving (SymbolicDynamics.FullShift.shift (1 : ℤ)) P.twoSidedLaw P.twoSidedLaw := by
  let e := shiftHistoryEquiv (α := α)
  have hF := measurePreserving_naturalExtensionForward P.measurePreserving_oneSidedLaw
  have hshift : Measurable (SymbolicDynamics.FullShift.shift (1 : ℤ) : (ℤ → α) → ℤ → α) :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (1 + k)
  refine ⟨hshift, ?_⟩
  rw [twoSidedLaw, Measure.map_map hshift e.symm.measurable,
    ← shiftHistoryEquiv_symm_commute.comp_eq, ← Measure.map_map e.symm.measurable hF.measurable,
    hF.map_eq]

omit [Fintype α] [Nonempty α] [StandardBorelSpace α] in
private theorem measurableSet_sftTwoSided [Countable α] : MeasurableSet (sftTwoSided A) := by
  let C : Set (α × α) := {ab | A ab.1 ab.2}
  have hC : MeasurableSet C := (Set.to_countable _).measurableSet
  have h :
      sftTwoSided A = ⋂ n : ℤ, (fun x : ℤ → α ↦ (x n, x (n + 1))) ⁻¹' C := by
    ext x
    simp only [mem_sftTwoSided, mem_iInter, mem_preimage, C, mem_ofPred_eq]
  rw [h]
  exact MeasurableSet.iInter fun n ↦
    hC.preimage ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))

/-- The two-sided Parry process is concentrated on its two-sided subshift of finite type. -/
theorem ae_mem_sftTwoSided : ∀ᵐ x ∂P.twoSidedLaw, x ∈ sftTwoSided A := by
  unfold twoSidedLaw
  apply (ae_map_iff shiftHistoryEquiv.symm.measurable.aemeasurable
    (measurableSet_sftTwoSided (A := A))).2
  have he (n : ℕ) : ∀ᵐ x ∂naturalExtensionHistoryLaw P.measurePreserving_oneSidedLaw,
      x.val n ∈ sftOneSided A := by
    have hc := measurePreserving_naturalExtensionCoordinate P.measurePreserving_oneSidedLaw n
    have h := hc.quasiMeasurePreserving.ae P.ae_mem_sftOneSided
    simpa only [naturalExtensionCoordinate_eq_eval] using h
  filter_upwards [ae_all_iff.2 he] with x hx
  rw [shiftHistoryEquiv_symm_apply]
  exact shiftHistoryConfig_mem_sftTwoSided hx

/-- The two-sided Parry process has measure entropy equal to the logarithm of the Perron root. -/
theorem measureEntropy_twoSidedLaw :
    measureEntropy P.twoSidedLaw (SymbolicDynamics.FullShift.shift (1 : ℤ)) =
      ENNReal.ofReal (Real.log P.root) := by
  rw [← measureEntropy_eq_of_measurableEquiv shiftHistoryEquiv.symm
    P.measurePreserving_shiftHistoryEquiv_symm shiftHistoryEquiv_symm_commute
    (measurePreserving_naturalExtensionForward P.measurePreserving_oneSidedLaw)]
  have h := measureEntropy_naturalExtension P.measurePreserving_oneSidedLaw
  rw [coe_naturalExtensionEquiv] at h
  rw [h, oneSidedShift_eq, oneSidedLaw, P.measureEntropy_markovChainLaw]

private theorem restriction_entropy {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) {μ : Measure X} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ x ∂μ, x ∈ s) {T : X → X} (hT : MeasurePreserving T μ μ)
    (hMaps : MapsTo T s s) :
    let ν := μ.comap (Subtype.val : s → X)
    MeasurePreserving (hMaps.restrict T s s) ν ν ∧
      measureEntropy ν (hMaps.restrict T s s) = measureEntropy μ T := by
  classical
  let ν := μ.comap (Subtype.val : s → X)
  let T' := hMaps.restrict T s s
  have hs₀ : Nonempty s := let ⟨x, hx⟩ := hae.exists; ⟨⟨x, hx⟩⟩
  let x₀ : s := Classical.choice hs₀
  let g₀ : X → X := s.piecewise id (fun _ ↦ x₀.val)
  have hg₀ : Measurable g₀ := measurable_id.piecewise hs measurable_const
  have hg₀s (x : X) : g₀ x ∈ s := by
    by_cases hx : x ∈ s
    · simpa only [g₀, piecewise_eq_of_mem _ _ _ hx, id_eq] using hx
    · simpa only [g₀, piecewise_eq_of_notMem _ _ _ hx] using x₀.property
  let g (x : X) : s := ⟨g₀ x, hg₀s x⟩
  have hg : Measurable g := hg₀.subtype_mk
  have hinc : MeasurePreserving (Subtype.val : s → X) ν μ := by
    refine ⟨measurable_subtypeVal, ?_⟩
    rw [(MeasurableEmbedding.subtypeVal hs).map_comap, Subtype.range_coe_subtype]
    exact Measure.restrict_eq_self_of_ae_mem hae
  have hgcomp : g ∘ (Subtype.val : s → X) = id := by
    funext x
    apply Subtype.ext
    simp only [g, g₀, comp_apply, piecewise_eq_of_mem _ _ _ x.property, id_eq]
  have hgpres : MeasurePreserving g μ ν := by
    refine ⟨hg, ?_⟩
    rw [← hinc.map_eq, Measure.map_map hg measurable_subtypeVal, hgcomp, Measure.map_id]
  have hsub : Measurable T' := (hT.measurable.comp measurable_subtypeVal).subtype_mk
  have hf : IsFactorMap (Subtype.val : s → X) T' T ν μ :=
    IsFactorMap.of_semiconj hinc fun _ ↦ rfl
  have hback : IsFactorMap g T T' μ ν := by
    refine ⟨hgpres, ?_⟩
    filter_upwards [hae] with x hx
    apply Subtype.ext
    simp only [comp_apply, T', MapsTo.val_restrict_apply, g, g₀,
      piecewise_eq_of_mem _ _ _ hx, id_eq, piecewise_eq_of_mem _ _ _ (hMaps hx)]
  have hp := hback.measurePreserving_target hT hsub
  exact ⟨hp, le_antisymm (hback.measureEntropy_le hT.quasiMeasurePreserving hsub)
    (hf.measureEntropy_le hp.quasiMeasurePreserving hT.measurable)⟩

/-- The two-sided Parry probability on the subtype of admissible configurations. -/
noncomputable def probabilityMeasure : ProbabilityMeasure (sftTwoSided A) :=
  ⟨P.twoSidedLaw.comap Subtype.val, by
    constructor
    rw [(MeasurableEmbedding.subtypeVal (measurableSet_sftTwoSided (A := A))).comap_apply,
      image_univ, Subtype.range_coe_subtype]
    have h := congrArg (fun μ : Measure (ℤ → α) ↦ μ univ)
      (Measure.restrict_eq_self_of_ae_mem P.ae_mem_sftTwoSided)
    simpa only [Measure.restrict_apply_univ, measure_univ, ofPred_mem_eq] using h⟩

/-- The Parry probability attains the topological entropy of the two-sided finite-type shift. -/
theorem isMeasureOfMaximalEntropy [UniformSpace α] [DiscreteUniformity α] :
    IsMeasureOfMaximalEntropy
      ((mapsTo_shift_sftTwoSided A 1).restrict (SymbolicDynamics.FullShift.shift (1 : ℤ))
        (sftTwoSided A) (sftTwoSided A))
      P.probabilityMeasure := by
  have hp := restriction_entropy (measurableSet_sftTwoSided (A := A)) P.ae_mem_sftTwoSided
    P.measurePreserving_twoSidedLaw (mapsTo_shift_sftTwoSided A 1)
  have hlog : 0 ≤ Real.log P.root := by
    rw [← P.transitionEntropy]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.mass_pos i).le
      (Finset.sum_nonneg fun j _ ↦ Real.negMulLog_nonneg
        (P.transition_nonneg i j) (P.transition_le_one i j))
  apply IsMeasureOfMaximalEntropy.of_mem_invariantProbabilities
  · exact mem_invariantProbabilities.2 hp.1
  · change (measureEntropy (P.twoSidedLaw.comap Subtype.val) _ : EReal) = _
    rw [hp.2, P.measureEntropy_twoSidedLaw, Dynamics.coverEntropy_restrict,
      coverEntropy_shift_sftTwoSided, ← P.ofReal_root_eq_spectralRadius,
      ENNReal.log_ofReal_of_pos P.root_pos, EReal.coe_ennreal_ofReal,
      max_eq_left (by exact_mod_cast hlog)]

/-- Every nonempty irreducible finite-type shift admits its Parry probability as a measure of
maximal entropy. -/
theorem exists_isMeasureOfMaximalEntropy_of_irreducible
    [UniformSpace α] [DiscreteUniformity α] (hA : Matrix.IsIrreducible (sftTransitionMatrix ℝ A)) :
    ∃ P : ParryData A, IsMeasureOfMaximalEntropy
      ((mapsTo_shift_sftTwoSided A 1).restrict (SymbolicDynamics.FullShift.shift (1 : ℤ))
        (sftTwoSided A) (sftTwoSided A)) P.probabilityMeasure := by
  obtain ⟨Q⟩ := ParryData.nonempty hA
  exact ⟨Q, Q.isMeasureOfMaximalEntropy⟩

end TauCeti.ParryData
