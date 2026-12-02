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

The one-sided process gives an admissible word `w 0, …, w n` the cylinder mass
`left (w 0) * right (w n) / (root ^ n * normalization)`
(`TauCeti.ParryData.oneSidedLaw_setOf_forall_eq_of_forall`), and the two-sided process restricts
to it at the nonnegative times (`TauCeti.ParryData.map_twoSidedLaw_natCast`). For an irreducible
relation the Parry probability does not depend on the scaling of the Perron eigenvectors
(`TauCeti.ParryData.probabilityMeasure_eq_of_isIrreducible`).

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
theorem measurePreserving_shift_oneSidedLaw :
    MeasurePreserving (SymbolicDynamics.FullShift.shift (1 : ℕ)) P.oneSidedLaw P.oneSidedLaw := by
  rw [shift_one_eq_probabilityShift, oneSidedLaw]
  exact P.invariant_toMeasure_pmf.measurePreserving_shift_markovChainLaw

/-- **Cylinder masses of the one-sided Parry process.** The probability of seeing the word `w`
at the first `n + 1` times is the Parry mass of its first letter times its transition
probabilities. -/
theorem oneSidedLaw_setOf_forall_eq (n : ℕ) (w : Fin (n + 1) → α) :
    P.oneSidedLaw {x | ∀ i : Fin (n + 1), x i = w i} =
      ENNReal.ofReal (P.mass (w 0) * ∏ i : Fin n, P.transition (w i.castSucc) (w i.succ)) := by
  have hg : Measurable fun (x : ℕ → α) (i : Fin (n + 1)) ↦ x i := by fun_prop
  have hset : {x : ℕ → α | ∀ i : Fin (n + 1), x i = w i} =
      (fun (x : ℕ → α) (i : Fin (n + 1)) ↦ x i) ⁻¹' {w} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff]
  rw [hset, ← Measure.map_apply hg (measurableSet_singleton w), oneSidedLaw,
    markovChainLaw_map_prefix_apply_singleton, toMeasure_pmf_singleton]
  simp_rw [kernel_apply_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ P.transition_nonneg _ _,
    ← ENNReal.ofReal_mul (P.mass_pos _).le]

/-- **Cylinder masses of admissible words.** The one-sided Parry process gives an admissible
word `w` of length `n + 1` the mass `left (w 0) * right (w n) / (root ^ n * normalization)`. -/
theorem oneSidedLaw_setOf_forall_eq_of_forall {n : ℕ} {w : Fin (n + 1) → α}
    (hw : ∀ i : Fin n, A (w i.castSucc) (w i.succ)) :
    P.oneSidedLaw {x | ∀ i : Fin (n + 1), x i = w i} =
      ENNReal.ofReal
        (P.left (w 0) * P.right (w (Fin.last n)) / (P.root ^ n * P.normalization)) := by
  rw [oneSidedLaw_setOf_forall_eq, P.mass_mul_prod_transition hw]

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
      P.kernel_apply_setOf_not_eq_zero]
    exact lintegral_zero
  exact (ae_map_iff hf.aemeasurable (Set.to_countable _).measurableSet).1
    (ae_iff.2 hbad)

/-- The stationary two-sided Parry process, obtained from the natural extension of the
one-sided process. -/
noncomputable def twoSidedLaw : Measure (ℤ → α) :=
  (naturalExtensionHistoryLaw P.measurePreserving_shift_oneSidedLaw).map shiftHistoryEquiv.symm

theorem twoSidedLaw_def :
    P.twoSidedLaw = (naturalExtensionHistoryLaw P.measurePreserving_shift_oneSidedLaw).map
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
      (naturalExtensionHistoryLaw P.measurePreserving_shift_oneSidedLaw) P.twoSidedLaw :=
  ⟨shiftHistoryEquiv.symm.measurable, by unfold twoSidedLaw; rfl⟩

/-- The two-sided shift preserves the two-sided Parry process. -/
theorem measurePreserving_shift_twoSidedLaw :
    MeasurePreserving (SymbolicDynamics.FullShift.shift (1 : ℤ)) P.twoSidedLaw P.twoSidedLaw := by
  let e := shiftHistoryEquiv (α := α)
  have hF := measurePreserving_naturalExtensionForward P.measurePreserving_shift_oneSidedLaw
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
  have he (n : ℕ) : ∀ᵐ x ∂naturalExtensionHistoryLaw P.measurePreserving_shift_oneSidedLaw,
      x.val n ∈ sftOneSided A := by
    have hc := measurePreserving_naturalExtensionCoordinate P.measurePreserving_shift_oneSidedLaw n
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
    (measurePreserving_naturalExtensionForward P.measurePreserving_shift_oneSidedLaw)]
  have h := measureEntropy_naturalExtension P.measurePreserving_shift_oneSidedLaw
  rw [coe_naturalExtensionEquiv] at h
  rw [h, shift_one_eq_probabilityShift, oneSidedLaw, P.measureEntropy_markovChainLaw]

/-- The two-sided Parry process restricts at the nonnegative times to the one-sided process, so
its cylinder masses there are given by `oneSidedLaw_setOf_forall_eq`. -/
theorem map_twoSidedLaw_natCast :
    P.twoSidedLaw.map (fun (x : ℤ → α) (k : ℕ) ↦ x k) = P.oneSidedLaw := by
  have hr : Measurable fun (x : ℤ → α) (k : ℕ) ↦ x k := by fun_prop
  have h : (fun (x : ℤ → α) (k : ℕ) ↦ x k) ∘ shiftHistoryEquiv.symm =
      naturalExtensionCoordinate (T := SymbolicDynamics.FullShift.shift (1 : ℕ)) 0 := by
    funext y k
    simp only [comp_apply, shiftHistoryEquiv_symm_apply, shiftHistoryConfig_natCast,
      naturalExtensionCoordinate_eq_eval]
  rw [twoSidedLaw, Measure.map_map hr shiftHistoryEquiv.symm.measurable, h]
  exact (measurePreserving_naturalExtensionCoordinate P.measurePreserving_shift_oneSidedLaw
    0).map_eq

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

/-- For an irreducible relation, the Parry probability does not depend on the choice of Parry
data, that is, on the scaling of the Perron eigenvectors. -/
theorem probabilityMeasure_eq_of_isIrreducible (hA : (sftTransitionMatrix ℝ A).IsIrreducible)
    (Q : ParryData A) : P.probabilityMeasure = Q.probabilityMeasure := by
  have h₁ : P.oneSidedLaw = Q.oneSidedLaw := by
    simp only [oneSidedLaw_def, P.pmf_eq_of_isIrreducible hA Q, P.kernel_eq_of_isIrreducible hA Q]
  have key : ∀ (μ ν : Measure (ℕ → α)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hμ : MeasurePreserving (SymbolicDynamics.FullShift.shift (1 : ℕ)) μ μ)
      (hν : MeasurePreserving (SymbolicDynamics.FullShift.shift (1 : ℕ)) ν ν),
      μ = ν → naturalExtensionHistoryLaw hμ = naturalExtensionHistoryLaw hν := by
    rintro μ _ _ _ hμ hν rfl
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_probabilityMeasure, coe_probabilityMeasure, twoSidedLaw, twoSidedLaw, key _ _ _ _ h₁]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The topological entropy of the two-sided finite-type shift is the logarithm of the Perron
root. -/
theorem coverEntropy_restrict_shift_sftTwoSided [UniformSpace α] [DiscreteUniformity α] :
    Dynamics.coverEntropy ((mapsTo_shift_sftTwoSided A 1).restrict
      (SymbolicDynamics.FullShift.shift (1 : ℤ)) (sftTwoSided A) (sftTwoSided A)) univ =
      (ENNReal.ofReal (Real.log P.root) : EReal) := by
  rw [Dynamics.coverEntropy_restrict, coverEntropy_shift_sftTwoSided,
    ← P.ofReal_root_eq_spectralRadius, ENNReal.log_ofReal_of_pos P.root_pos,
    EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast P.log_root_nonneg)]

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
    exact measurePreserving_restrict_of_ae_mem P.measurePreserving_shift_twoSidedLaw hs
      P.ae_mem_sftTwoSided hMaps
  · rw [P.coe_probabilityMeasure,
      measureEntropy_restrict_of_ae_mem P.measurePreserving_shift_twoSidedLaw hs
      P.ae_mem_sftTwoSided hMaps, P.measureEntropy_twoSidedLaw,
      P.coverEntropy_restrict_shift_sftTwoSided]

/-- Every nonempty irreducible finite-type shift admits its Parry probability as a measure of
maximal entropy. -/
theorem exists_isMeasureOfMaximalEntropy_of_isIrreducible
    [UniformSpace α] [DiscreteUniformity α] (hA : Matrix.IsIrreducible (sftTransitionMatrix ℝ A)) :
    ∃ P : ParryData A, IsMeasureOfMaximalEntropy
      ((mapsTo_shift_sftTwoSided A 1).restrict (SymbolicDynamics.FullShift.shift (1 : ℤ))
        (sftTwoSided A) (sftTwoSided A)) P.probabilityMeasure := by
  obtain ⟨Q⟩ := ParryData.nonempty hA
  exact ⟨Q, Q.isMeasureOfMaximalEntropy⟩

end TauCeti.ParryData
