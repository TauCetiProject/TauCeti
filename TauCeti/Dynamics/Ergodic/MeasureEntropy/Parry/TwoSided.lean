/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Parry
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.NaturalExtension
public import TauCeti.Dynamics.Ergodic.NaturalExtension.Markov
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Cylinder
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.TwoSided
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
import TauCeti.Dynamics.Entropy.FiniteType
import TauCeti.Dynamics.Entropy.FiniteType.TwoSided
import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import Mathlib.Dynamics.TopologicalEntropy.Semiconj

/-!
# The two-sided Parry process

The natural extension of the stationary Parry chain gives a shift-invariant probability on
two-sided configurations. It is concentrated on the subshift defined by the transition relation
and retains the measure entropy of the one-sided chain.
On the subshift its measure entropy attains the topological entropy, the logarithm
of the spectral radius. Every nonempty irreducible finite-type shift therefore has
its Parry probability as a measure of maximal entropy.

The one-sided process likewise gives a probability on the one-sided subshift of finite type
(`TauCeti.ParryData.oneSidedProbabilityMeasure`), which is a measure of maximal entropy of the shift
`TauCeti.sftShift A`
(`TauCeti.ParryData.isMeasureOfMaximalEntropy_oneSidedProbabilityMeasure`). Its cylinder masses are
given by `TauCeti.ParryData.oneSidedProbabilityMeasure_real_sftCylinder_succ`.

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
  rw [fullShift_shift_one_eq_shift, oneSidedLaw]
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

/-- The one-sided Parry probability on the subtype of admissible sequences. -/
noncomputable def oneSidedProbabilityMeasure : ProbabilityMeasure (sftOneSided A) :=
  ⟨P.oneSidedLaw.comap Subtype.val,
    (MeasurableEmbedding.subtypeVal (measurableSet_sftOneSided (A := A))).isProbabilityMeasure_comap
      (P.ae_mem_sftOneSided.mono fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)⟩

@[simp]
theorem coe_oneSidedProbabilityMeasure :
    (P.oneSidedProbabilityMeasure : Measure (sftOneSided A)) =
      P.oneSidedLaw.comap Subtype.val := by
  unfold oneSidedProbabilityMeasure
  rfl

/-- **Cylinder masses of the one-sided Parry probability.** The cylinder `[x 0, …, x n]` of the
one-sided subshift of finite type has mass
`left (x 0) * right (x n) / (root ^ n * normalization)`. -/
theorem oneSidedProbabilityMeasure_real_sftCylinder_succ (x : sftOneSided A) (n : ℕ) :
    (P.oneSidedProbabilityMeasure : Measure (sftOneSided A)).real (sftCylinder x (n + 1)) =
      P.left (x.val 0) * P.right (x.val n) / (P.root ^ n * P.normalization) := by
  have himage : Subtype.val '' sftCylinder x (n + 1) =
      {y : ℕ → α | ∀ i : Fin (n + 1), y i = x.val i} ∩ sftOneSided A := by
    rw [sftCylinder_eq_preimage_cylinder, Subtype.image_preimage_val, inter_comm]
    congr 1
    ext y
    rw [PiNat.mem_cylinder_iff, mem_ofPred_eq, Fin.forall_iff]
  have hnull : P.oneSidedLaw (sftOneSided A)ᶜ = 0 := ae_iff.1 P.ae_mem_sftOneSided
  rw [coe_oneSidedProbabilityMeasure, measureReal_def,
    (MeasurableEmbedding.subtypeVal measurableSet_sftOneSided).comap_apply, himage,
    measure_inter_conull hnull,
    P.oneSidedLaw_setOf_forall_eq_of_forall (w := fun i ↦ x.val i)
      fun i ↦ mem_sftOneSided.1 x.property i, ENNReal.toReal_ofReal]
  · simp only [Fin.val_zero, Fin.val_last]
  · exact div_nonneg (mul_nonneg (P.left_pos _).le (P.right_pos _).le)
      (mul_pos (pow_pos P.root_pos n) P.normalization_pos).le

/-- The shift of the one-sided subshift of finite type preserves the one-sided Parry
probability. -/
theorem measurePreserving_sftShift_oneSidedProbabilityMeasure :
    MeasurePreserving (sftShift A) (P.oneSidedProbabilityMeasure : Measure (sftOneSided A))
      P.oneSidedProbabilityMeasure := by
  rw [coe_oneSidedProbabilityMeasure, sftShift_eq_restrict]
  exact measurePreserving_restrict_of_ae_mem P.measurePreserving_shift_oneSidedLaw
    measurableSet_sftOneSided P.ae_mem_sftOneSided _

/-- The one-sided Parry probability has measure entropy equal to the logarithm of the Perron
root. -/
theorem measureEntropy_oneSidedProbabilityMeasure :
    measureEntropy (P.oneSidedProbabilityMeasure : Measure (sftOneSided A)) (sftShift A) =
      ENNReal.ofReal (Real.log P.root) := by
  rw [coe_oneSidedProbabilityMeasure, sftShift_eq_restrict,
    measureEntropy_restrict_of_ae_mem P.measurePreserving_shift_oneSidedLaw
      measurableSet_sftOneSided P.ae_mem_sftOneSided,
    fullShift_shift_one_eq_shift, oneSidedLaw_def, P.measureEntropy_markovChainLaw]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The topological entropy of the shift of the one-sided subshift of finite type is the logarithm
of the Perron root. -/
theorem coverEntropy_sftShift [UniformSpace α] [DiscreteUniformity α] :
    Dynamics.coverEntropy (sftShift A) univ = (ENNReal.ofReal (Real.log P.root) : EReal) := by
  rw [TauCeti.coverEntropy_sftShift,
    ← P.ofReal_root_eq_spectralRadius, ENNReal.log_ofReal_of_pos P.root_pos,
    EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast P.log_root_nonneg)]

/-- The one-sided Parry probability is a measure of maximal entropy of the shift of the one-sided
subshift of finite type. -/
theorem isMeasureOfMaximalEntropy_oneSidedProbabilityMeasure [UniformSpace α]
    [DiscreteUniformity α] :
    IsMeasureOfMaximalEntropy (sftShift A) P.oneSidedProbabilityMeasure :=
  .of_mem_invariantProbabilities
    (mem_invariantProbabilities.2 P.measurePreserving_sftShift_oneSidedProbabilityMeasure)
    (by rw [P.measureEntropy_oneSidedProbabilityMeasure, P.coverEntropy_sftShift])

/-- The stationary two-sided Parry process: the two-sided stationary chain law of the Parry chain,
obtained from the natural extension of the one-sided process. -/
noncomputable def twoSidedLaw : Measure (ℤ → α) :=
  markovChainLawTwoSided P.invariant_toMeasure_pmf

theorem twoSidedLaw_def : P.twoSidedLaw = markovChainLawTwoSided P.invariant_toMeasure_pmf := by
  unfold twoSidedLaw
  rfl

instance : IsProbabilityMeasure P.twoSidedLaw := by
  rw [twoSidedLaw_def]
  infer_instance

/-- The two-sided shift preserves the two-sided Parry process. -/
theorem measurePreserving_shift_twoSidedLaw :
    MeasurePreserving (SymbolicDynamics.FullShift.shift (1 : ℤ)) P.twoSidedLaw P.twoSidedLaw := by
  rw [twoSidedLaw_def]
  exact measurePreserving_shift_markovChainLawTwoSided _

/-- The two-sided Parry process is concentrated on its two-sided subshift of finite type. -/
theorem ae_mem_sftTwoSided : ∀ᵐ x ∂P.twoSidedLaw, x ∈ sftTwoSided A := by
  rw [twoSidedLaw_def]
  have he (n : ℕ) : ∀ᵐ y ∂markovChainLawTwoSided P.invariant_toMeasure_pmf,
      naturalExtensionCoordinate n (twoSidedPathHistory y) ∈ sftOneSided A :=
    ((measurePreserving_naturalExtensionCoordinate
      P.invariant_toMeasure_pmf.measurePreserving_shift_markovChainLaw n).comp
      (measurePreserving_twoSidedPathHistory_markovChainLawTwoSided
        P.invariant_toMeasure_pmf)).quasiMeasurePreserving.ae P.ae_mem_sftOneSided
  filter_upwards [ae_all_iff.2 he] with y hy
  refine mem_sftTwoSided.2 fun k ↦ ?_
  have h := mem_sftOneSided.1 (hy (-k).toNat) k.toNat
  rwa [naturalExtensionCoordinate_twoSidedPathHistory,
    naturalExtensionCoordinate_twoSidedPathHistory,
    show ((k.toNat : ℕ) : ℤ) - (-k).toNat = k by omega,
    show ((k.toNat + 1 : ℕ) : ℤ) - (-k).toNat = k + 1 by omega] at h

/-- The two-sided Parry process has measure entropy equal to the logarithm of the Perron root. -/
theorem measureEntropy_twoSidedLaw :
    measureEntropy P.twoSidedLaw (SymbolicDynamics.FullShift.shift (1 : ℤ)) =
      ENNReal.ofReal (Real.log P.root) := by
  have hT := P.invariant_toMeasure_pmf.measurePreserving_shift_markovChainLaw
  rw [twoSidedLaw_def, measureEntropy_eq_of_measurableEquiv twoSidedPathHistory
    (measurePreserving_twoSidedPathHistory_markovChainLawTwoSided P.invariant_toMeasure_pmf)
    (fun y ↦ (naturalExtensionForward_twoSidedPathHistory y).symm)
    (measurePreserving_shift_markovChainLawTwoSided _)]
  have h := measureEntropy_naturalExtension hT
  rw [coe_naturalExtensionEquiv] at h
  rw [h, P.measureEntropy_markovChainLaw]

/-- The two-sided Parry process restricts at the nonnegative times to the one-sided process, so
its cylinder masses there are given by `oneSidedLaw_setOf_forall_eq`. -/
theorem map_twoSidedLaw_natCast :
    P.twoSidedLaw.map (fun (x : ℤ → α) (k : ℕ) ↦ x k) = P.oneSidedLaw := by
  have h : (fun (x : ℤ → α) (k : ℕ) ↦ x k) = restrictNat 0 :=
    funext fun x ↦ funext fun k ↦ by rw [restrictNat_apply, zero_add]
  rw [h, twoSidedLaw_def, map_restrictNat_markovChainLawTwoSided, oneSidedLaw_def]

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
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_probabilityMeasure, coe_probabilityMeasure, twoSidedLaw_def, twoSidedLaw_def]
  congr 1
  refine (eq_markovChainLawTwoSided _ (measurePreserving_shift_markovChainLawTwoSided _) ?_).symm
  rw [map_restrictNat_markovChainLawTwoSided]
  simp only [P.pmf_eq_of_isIrreducible hA Q, P.kernel_eq_of_isIrreducible hA Q]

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
