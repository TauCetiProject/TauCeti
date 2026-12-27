/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Gibbs.Potential.APriori
public import TauCeti.Probability.Gibbs.Potential.FiniteRange
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import TauCeti.Data.Int.Interval
import TauCeti.MeasureTheory.Measure.Domination
import TauCeti.Probability.Gibbs.Potential.Quasilocal
import TauCeti.Probability.Gibbs.Tail

/-!
# Uniqueness under bounded boundary interaction

Suppose a cofinal family of finite windows have a common bound `D` on the change of their
Hamiltonian when only exterior spins change. Then any two Gibbs probabilities dominate
each other up to a factor `exp (2 * D)`. The comparison starts on cylinders inside the
window, since the finite-volume distributions can be singular on exterior events.

Conditioning on a positive tail event preserves the Gibbs property. Absolute continuity
with respect to that conditional law therefore forces every Gibbs probability to give the
event full mass. Agreement on the tail yields uniqueness, in particular on the integer line.
For bounded finite-range interactions on the line, only sets close to one of the two
endpoints contribute to the energy difference, giving a bound independent of the interval.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems* (2017),
  Theorem 6.40, Corollary 6.41 and Lemma 6.43, pp. 295–296, and proof on p. 319.
* H.-O. Georgii, *Gibbs Measures and Phase Transitions* (2011), (8.38).
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti

variable {Γ I E : Type*} [Group Γ] [MulAction Γ I] [MeasurableSpace E] [TopologicalSpace E]
  [Countable I]

namespace Potential

variable {Φ : Potential I E}

/-- A uniform boundary energy bound on a cofinal collection of windows gives a uniform
comparison on all events for Gibbs probabilities with a common nonzero σ-finite prior. -/
theorem le_smul_of_isGibbs_of_boundary_bounded [DecidableEq I]
    {ρ : Measure E} [SigmaFinite ρ] [NeZero ρ]
    {hΦ : Φ.IsAdmissible ρ} {μ ν : Measure (⊤ : Subshift Γ I E)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ)
    (hν : (gibbsSpecificationWith Γ hΦ).IsGibbs ν) {D : ℝ}
    (hD : ∀ s : Finset I, ∃ Λ : Finset I, s ⊆ Λ ∧ ∀ ω η : I → E,
      (∀ i ∈ Λ, ω i = η i) → |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤ D) :
    μ ≤ ENNReal.ofReal (Real.exp (2 * D)) • ν := by
  let c := ENNReal.ofReal (Real.exp (2 * D))
  have : IsFiniteMeasure (c • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  -- Work on the ambient product so the generating algebra consists of ordinary cylinders.
  have hmap : μ.map Subtype.val ≤ (c • ν).map Subtype.val := by
    refine Measure.le_of_generateFrom_isSetAlgebra isSetAlgebra_measurableCylinders
      generateFrom_measurableCylinders.symm fun A hA ↦ ?_
    have hm := MeasurableSet.of_mem_measurableCylinders hA
    obtain ⟨s, t, -, rfl⟩ := (mem_measurableCylinders A).1 hA
    obtain ⟨Λ, hs, hΛ⟩ := hD s
    rw [Measure.map_apply measurable_subtypeVal hm, Measure.map_apply measurable_subtypeVal hm,
      _root_.smul_apply, smul_eq_mul, ← hμ.lintegral_kernel Λ (measurable_subtypeVal hm),
      ← hν.lintegral_kernel Λ (measurable_subtypeVal hm)]
    simp only [gibbsSpecificationWith_kernel, gibbsKernelWith_apply_preimage]
    -- Average the pointwise comparison first over the second boundary, then the first.
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_le_const (ae_of_all _ fun η ↦ ?_)
    refine le_trans (le_iInf fun ω ↦ ?_) (iInf_le_lintegral _)
    refine gibbsDistributionWith_apply_le_mul ρ (fun ζ ↦ hΛ _ _ fun i hi ↦ ?_) hm fun ζ ↦ ?_
    · rw [updateFinset_apply_of_mem hi, updateFinset_apply_of_mem hi]
    · rw [mem_cylinder, mem_cylinder]
      congr! 1
      funext i
      simp only [Finset.restrict_def, updateFinset_apply_of_mem (hs i.property)]
  refine Measure.le_iff.2 fun A hA ↦ ?_
  obtain ⟨B, hB, rfl⟩ := hA
  simpa only [Measure.map_apply measurable_subtypeVal hB] using hmap B

variable (Γ) in
/-- **At most one Gibbs probability under bounded boundary interaction (general prior).** For any
nonzero σ-finite prior `ρ`, an admissible potential has at most one Gibbs probability if every
finite set lies in a window where changing the exterior changes the energy by at most a common
constant. -/
theorem subsingleton_gibbsMeasures_gibbsSpecificationWith_of_boundary_bounded [DecidableEq I]
    {ρ : Measure E} [SigmaFinite ρ] [NeZero ρ] (hΦ : Φ.IsAdmissible ρ) {D : ℝ}
    (hD : ∀ s : Finset I, ∃ Λ : Finset I, s ⊆ Λ ∧ ∀ ω η : I → E,
      (∀ i ∈ Λ, ω i = η i) → |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤ D) :
    (gibbsSpecificationWith Γ hΦ).gibbsMeasures.Subsingleton := by
  apply Specification.subsingleton_gibbsMeasures_of_absolutelyContinuous
  intro κ hκ ξ hξ
  obtain ⟨_, hk⟩ := Specification.mem_gibbsMeasures_iff.1 hκ
  obtain ⟨_, hx⟩ := Specification.mem_gibbsMeasures_iff.1 hξ
  exact Measure.absolutelyContinuous_of_le_smul (le_smul_of_isGibbs_of_boundary_bounded hk hx hD)

variable (Γ) [Finite E] [MeasurableSingletonClass E]

/-- **At most one Gibbs probability under bounded boundary interaction.** For finite spins, an
absolutely summable potential has at most one Gibbs probability if every finite set lies in a
window where changing the exterior changes the energy by at most a common constant. -/
theorem subsingleton_gibbsMeasures_of_boundary_bounded (hΦ : Φ.IsAbsSummable) {D : ℝ}
    (hD : ∀ s : Finset I, ∃ Λ : Finset I, s ⊆ Λ ∧ ∀ ω η : I → E,
      (∀ i ∈ Λ, ω i = η i) → |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤ D) :
    (gibbsSpecification Γ hΦ).gibbsMeasures.Subsingleton := by
  rcases isEmpty_or_nonempty E with hE | hE
  · intro μ hμ ν hν
    have := (Specification.mem_gibbsMeasures_iff.1 hμ).1
    have := (Specification.mem_gibbsMeasures_iff.1 hν).1
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    have hI : IsEmpty I := ⟨fun i ↦ hE.elim (ω.val i)⟩
    have hsub : Subsingleton (⊤ : Subshift Γ I E) :=
      ⟨fun x y ↦ Subtype.ext (funext fun i ↦ hI.elim i)⟩
    ext s _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · simp [Subsingleton.eq_univ_of_nonempty hs]
  · classical
    rw [← gibbsSpecificationWith_count]
    exact subsingleton_gibbsMeasures_gibbsSpecificationWith_of_boundary_bounded Γ
      hΦ.isAdmissible_count hD

/-- **At most one Gibbs probability in one dimension.** It suffices to bound the boundary
interaction uniformly on the intervals `[-n, n]`. -/
theorem subsingleton_gibbsMeasures_of_boundary_bounded_int [MulAction Γ ℤ] {Ψ : Potential ℤ E}
    (hΨ : Ψ.IsAbsSummable) {D : ℝ}
    (hD : ∀ (n : ℕ) (ω η : ℤ → E), (∀ i ∈ Finset.Icc (-(n : ℤ)) n, ω i = η i) →
      |Ψ.hamiltonian (Finset.Icc (-(n : ℤ)) n) ω -
        Ψ.hamiltonian (Finset.Icc (-(n : ℤ)) n) η| ≤ D) :
    (gibbsSpecification Γ hΨ).gibbsMeasures.Subsingleton :=
  subsingleton_gibbsMeasures_of_boundary_bounded Γ hΨ fun s ↦
    ⟨_, s.subset_Icc_neg_sup_natAbs, hD _⟩

/-- **At most one Gibbs probability for bounded finite-range interactions on the integer line.** -/
theorem subsingleton_gibbsMeasures_of_finiteRange_int [MulAction Γ ℤ] {Ψ : Potential ℤ E} {R : ℕ}
    (hR : ∀ B ω, (∃ i ∈ B, ∃ j ∈ B, (R : ℤ) < |i - j|) → Ψ B ω = 0)
    {M : ℝ} (hM : ∀ B ω, |Ψ B ω| ≤ M) :
    (gibbsSpecification Γ (isAbsSummable_of_finiteRange_int hR)).gibbsMeasures.Subsingleton :=
  subsingleton_gibbsMeasures_of_boundary_bounded_int Γ (isAbsSummable_of_finiteRange_int hR)
    fun _ _ _ ↦ abs_hamiltonian_sub_le_of_finiteRange_int hR hM

variable [Nonempty E] [DiscreteTopology E]

/-- **Uniqueness under bounded boundary interaction.** For finite spins, an absolutely
summable potential has exactly one Gibbs probability if every finite set lies in a window
where changing the exterior changes the energy by at most a common constant. -/
theorem existsUnique_isGibbs_of_boundary_bounded (hΦ : Φ.IsAbsSummable) {D : ℝ}
    (hD : ∀ s : Finset I, ∃ Λ : Finset I, s ⊆ Λ ∧ ∀ ω η : I → E,
      (∀ i ∈ Λ, ω i = η i) → |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤ D) :
    ∃! μ : Measure (⊤ : Subshift Γ I E),
      IsProbabilityMeasure μ ∧ (gibbsSpecification Γ hΦ).IsGibbs μ := by
  obtain ⟨μ, hμ⟩ := exists_isGibbs_gibbsSpecification Γ hΦ
  exact ⟨μ, hμ, fun ν hν ↦ subsingleton_gibbsMeasures_of_boundary_bounded Γ hΦ hD
    (Specification.mem_gibbsMeasures_iff.2 hν) (Specification.mem_gibbsMeasures_iff.2 hμ)⟩

/-- **One-dimensional uniqueness** (Friedli–Velenik, Theorem 6.40). It suffices to bound
the boundary interaction uniformly on the intervals `[-n, n]`. -/
theorem existsUnique_isGibbs_of_boundary_bounded_int [MulAction Γ ℤ] {Ψ : Potential ℤ E}
    (hΨ : Ψ.IsAbsSummable) {D : ℝ}
    (hD : ∀ (n : ℕ) (ω η : ℤ → E), (∀ i ∈ Finset.Icc (-(n : ℤ)) n, ω i = η i) →
      |Ψ.hamiltonian (Finset.Icc (-(n : ℤ)) n) ω -
        Ψ.hamiltonian (Finset.Icc (-(n : ℤ)) n) η| ≤ D) :
    ∃! μ : Measure (⊤ : Subshift Γ ℤ E),
      IsProbabilityMeasure μ ∧ (gibbsSpecification Γ hΨ).IsGibbs μ := by
  obtain ⟨μ, hμ⟩ := exists_isGibbs_gibbsSpecification Γ hΨ
  exact ⟨μ, hμ, fun ν hν ↦ subsingleton_gibbsMeasures_of_boundary_bounded_int Γ hΨ hD
    (Specification.mem_gibbsMeasures_iff.2 hν) (Specification.mem_gibbsMeasures_iff.2 hμ)⟩

/-- **Uniqueness for bounded finite-range interactions on the integer line**
(Friedli–Velenik, Corollary 6.41, with a uniform energy bound). -/
theorem existsUnique_isGibbs_of_finiteRange_int [MulAction Γ ℤ] {Ψ : Potential ℤ E} {R : ℕ}
    (hR : ∀ B ω, (∃ i ∈ B, ∃ j ∈ B, (R : ℤ) < |i - j|) → Ψ B ω = 0)
    {M : ℝ} (hM : ∀ B ω, |Ψ B ω| ≤ M) :
    ∃! μ : Measure (⊤ : Subshift Γ ℤ E),
      IsProbabilityMeasure μ ∧
        (gibbsSpecification Γ (isAbsSummable_of_finiteRange_int hR)).IsGibbs μ :=
  existsUnique_isGibbs_of_boundary_bounded_int Γ (isAbsSummable_of_finiteRange_int hR)
    fun _ _ _ ↦ abs_hamiltonian_sub_le_of_finiteRange_int hR hM

end Potential

end TauCeti
