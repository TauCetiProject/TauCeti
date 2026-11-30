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
On the subshift its measure entropy attains the topological entropy, the logarithm
of the spectral radius. Every nonempty irreducible finite-type shift therefore has
its Parry probability as a measure of maximal entropy.

## References

* W. Parry, *Intrinsic Markov chains*, Trans. Amer. Math. Soc. 112 (1964), 55–66.
* P. Walters, *An Introduction to Ergodic Theory*, GTM 79, Springer, 1982, Chapter 8.
* W. Parry and M. Pollicott, *Zeta functions and the periodic orbit structure of hyperbolic
  dynamics*, Astérisque 187–188 (1990), Chapter 1.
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

theorem oneSidedLaw_def : P.oneSidedLaw = markovChainLaw P.pmf.toMeasure P.kernel := by
  unfold oneSidedLaw
  rfl

instance : IsProbabilityMeasure P.oneSidedLaw := by
  unfold oneSidedLaw
  infer_instance

/-- The symbolic shift preserves the one-sided Parry process. -/
theorem measurePreserving_oneSidedLaw :
    MeasurePreserving (SymbolicDynamics.FullShift.shift (1 : ℕ)) P.oneSidedLaw P.oneSidedLaw := by
  rw [shift_one_eq_probabilityShift, oneSidedLaw]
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
  · rw [indicator_of_mem (show j ∈ {k | ¬ A i k} from h), P.kernel_apply_singleton,
      P.transition_eq_zero h]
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

/-- The stationary two-sided Parry process, obtained from the natural extension of the
one-sided process. -/
noncomputable def twoSidedLaw : Measure (ℤ → α) :=
  (naturalExtensionHistoryLaw P.measurePreserving_oneSidedLaw).map shiftHistoryEquiv.symm

theorem twoSidedLaw_def :
    P.twoSidedLaw = (naturalExtensionHistoryLaw P.measurePreserving_oneSidedLaw).map
      shiftHistoryEquiv.symm := by
  unfold twoSidedLaw
  rfl

instance : IsProbabilityMeasure P.twoSidedLaw := by
  unfold twoSidedLaw
  exact (Measure.isProbabilityMeasure_map_iff shiftHistoryEquiv.symm.measurable.aemeasurable).2
    inferInstance

/-- Reconstructing two-sided sequences from their history preserves the process measure. -/
theorem measurePreserving_shiftHistoryEquiv_symm :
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
    ← semiconj_shiftHistoryEquiv_symm.comp_eq, ← Measure.map_map e.symm.measurable hF.measurable,
    hF.map_eq]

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
    P.measurePreserving_shiftHistoryEquiv_symm semiconj_shiftHistoryEquiv_symm
    (measurePreserving_naturalExtensionForward P.measurePreserving_oneSidedLaw)]
  have h := measureEntropy_naturalExtension P.measurePreserving_oneSidedLaw
  rw [coe_naturalExtensionEquiv] at h
  rw [h, shift_one_eq_probabilityShift, oneSidedLaw, P.measureEntropy_markovChainLaw]

/-- The two-sided Parry probability on the subtype of admissible configurations. -/
noncomputable def probabilityMeasure : ProbabilityMeasure (sftTwoSided A) :=
  ⟨P.twoSidedLaw.comap Subtype.val,
    (MeasurableEmbedding.subtypeVal (measurableSet_sftTwoSided (A := A))).isProbabilityMeasure_comap
      (P.ae_mem_sftTwoSided.mono fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)⟩

@[simp]
theorem coe_probabilityMeasure :
    (P.probabilityMeasure : Measure (sftTwoSided A)) = P.twoSidedLaw.comap Subtype.val := by
  unfold probabilityMeasure
  rfl

/-- The Parry probability attains the topological entropy of the two-sided finite-type shift. -/
theorem isMeasureOfMaximalEntropy [UniformSpace α] [DiscreteUniformity α] :
    IsMeasureOfMaximalEntropy
      ((mapsTo_shift_sftTwoSided A 1).restrict (SymbolicDynamics.FullShift.shift (1 : ℤ))
        (sftTwoSided A) (sftTwoSided A))
      P.probabilityMeasure := by
  have hs := measurableSet_sftTwoSided (A := A)
  have hMaps := mapsTo_shift_sftTwoSided A 1
  apply IsMeasureOfMaximalEntropy.of_mem_invariantProbabilities
  · apply mem_invariantProbabilities.2
    rw [P.coe_probabilityMeasure]
    exact measurePreserving_restrict_of_ae_mem P.measurePreserving_twoSidedLaw hs
      P.ae_mem_sftTwoSided hMaps
  · rw [P.coe_probabilityMeasure,
      measureEntropy_restrict_of_ae_mem P.measurePreserving_twoSidedLaw hs
      P.ae_mem_sftTwoSided hMaps, P.measureEntropy_twoSidedLaw, Dynamics.coverEntropy_restrict,
      coverEntropy_shift_sftTwoSided, ← P.ofReal_root_eq_spectralRadius,
      ENNReal.log_ofReal_of_pos P.root_pos, EReal.coe_ennreal_ofReal,
      max_eq_left (by exact_mod_cast P.log_root_nonneg)]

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
