/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Gibbs.Potential.APriori
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import TauCeti.MeasureTheory.Measure.Domination
import TauCeti.Probability.Gibbs.Potential.Quasilocal
import TauCeti.Probability.Gibbs.Tail
import TauCeti.Probability.Process.Tail.Subshift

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

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti

variable {Γ I E : Type*} [Group Γ] [MulAction Γ I] [MeasurableSpace E] [TopologicalSpace E]
  [Countable I]

/-- If all Gibbs probabilities of a specification are mutually absolutely continuous,
there is at most one. -/
theorem Specification.subsingleton_gibbsMeasures_of_absolutelyContinuous
    {X : Subshift Γ I E} {γ : Specification X}
    (hac : ∀ μ ∈ γ.gibbsMeasures, ∀ ν ∈ γ.gibbsMeasures, μ ≪ ν) :
    γ.gibbsMeasures.Subsingleton := by
  intro μ hμ ν hν
  obtain ⟨_, hγμ⟩ := Specification.mem_gibbsMeasures_iff.1 hμ
  obtain ⟨_, hγν⟩ := Specification.mem_gibbsMeasures_iff.1 hν
  refine Specification.eq_of_forall_tail_eq hγμ hγν fun A hA ↦ ?_
  by_cases h0 : μ A = 0
  · exact h0.trans (hac ν hν μ hμ h0).symm
  have hm := Subshift.measurableSet_of_forall_measurableSet_exterior hA
  have hcond := Specification.mem_gibbsMeasures_iff.2 ⟨cond_isProbabilityMeasure h0, hγμ.cond hA⟩
  have hz : μ[|A] Aᶜ = 0 := by simp [cond_apply hm]
  have hone (κ) (hκ : κ ∈ γ.gibbsMeasures) [IsProbabilityMeasure κ] : κ A = 1 :=
    (prob_compl_eq_zero_iff hm).1 (hac κ hκ _ hcond hz)
  exact (hone μ hμ).trans (hone ν hν).symm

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

variable (Γ) [Finite E] [Nonempty E] [MeasurableSingletonClass E] [DiscreteTopology E]

/-- **Uniqueness under bounded boundary interaction.** For finite spins, an absolutely
summable potential has exactly one Gibbs probability if every finite set lies in a window
where changing the exterior changes the energy by at most a common constant. -/
theorem existsUnique_isGibbs_of_boundary_bounded (hΦ : Φ.IsAbsSummable) {D : ℝ}
    (hD : ∀ s : Finset I, ∃ Λ : Finset I, s ⊆ Λ ∧ ∀ ω η : I → E,
      (∀ i ∈ Λ, ω i = η i) → |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤ D) :
    ∃! μ : Measure (⊤ : Subshift Γ I E),
      IsProbabilityMeasure μ ∧ (gibbsSpecification Γ hΦ).IsGibbs μ := by
  classical
  obtain ⟨μ, hμ⟩ := exists_isGibbs_gibbsSpecification Γ hΦ
  refine ⟨μ, hμ, fun ν hν ↦ ?_⟩
  suffices (gibbsSpecification Γ hΦ).gibbsMeasures.Subsingleton from
    this (Specification.mem_gibbsMeasures_iff.2 hν) (Specification.mem_gibbsMeasures_iff.2 hμ)
  rw [← gibbsSpecificationWith_count]
  apply Specification.subsingleton_gibbsMeasures_of_absolutelyContinuous
  intro κ hκ ξ hξ
  obtain ⟨_, hk⟩ := Specification.mem_gibbsMeasures_iff.1 hκ
  obtain ⟨_, hx⟩ := Specification.mem_gibbsMeasures_iff.1 hξ
  exact Measure.absolutelyContinuous_of_le_smul (le_smul_of_isGibbs_of_boundary_bounded hk hx hD)

/-- **One-dimensional uniqueness** (Friedli–Velenik, Theorem 6.40). It suffices to bound
the boundary interaction uniformly on the intervals `[-n, n]`. -/
theorem existsUnique_isGibbs_of_boundary_bounded_int [MulAction Γ ℤ] {Ψ : Potential ℤ E}
    (hΨ : Ψ.IsAbsSummable) {D : ℝ}
    (hD : ∀ (n : ℕ) (ω η : ℤ → E), (∀ i ∈ Finset.Icc (-(n : ℤ)) n, ω i = η i) →
      |Ψ.hamiltonian (Finset.Icc (-(n : ℤ)) n) ω -
        Ψ.hamiltonian (Finset.Icc (-(n : ℤ)) n) η| ≤ D) :
    ∃! μ : Measure (⊤ : Subshift Γ ℤ E),
      IsProbabilityMeasure μ ∧ (gibbsSpecification Γ hΨ).IsGibbs μ := by
  refine existsUnique_isGibbs_of_boundary_bounded Γ hΨ (D := D) fun s ↦ ?_
  let n := s.sup Int.natAbs
  refine ⟨Finset.Icc (-(n : ℤ)) n, fun i hi ↦ Finset.mem_Icc.2 ?_, hD n⟩
  have : i.natAbs ≤ n := Finset.le_sup (f := Int.natAbs) hi
  omega

section FiniteRange

variable {S : Type*} {Ψ : Potential ℤ S} {R : ℕ}

/-- An interaction of range `R` on the line has only finitely many nonzero terms at each site.
Consequently the series of sup norms is summable. -/
theorem isAbsSummable_of_finiteRange_int
    (hR : ∀ B ω, (∃ i ∈ B, ∃ j ∈ B, (R : ℤ) < |i - j|) → Ψ B ω = 0) :
    Ψ.IsAbsSummable := by
  rw [isAbsSummable_iff]
  intro i
  refine summable_of_hasFiniteSupport
    (((Finset.Icc (i - R) (i + R)).powerset.finite_toSet.preimage
      Subtype.val_injective.injOn).subset fun B hB ↦ ?_)
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_powerset]
  intro j hj
  rw [Finset.mem_Icc]
  by_contra h
  have hz : Ψ B.val = 0 :=
    funext fun ω ↦ hR _ ω ⟨i, B.property, j, hj, by rw [← not_le, abs_le]; omega⟩
  exact hB (by simp [supNorm_def, hz])

/-- Terms meeting the interval but outside both endpoint families have unchanged energy. -/
private theorem eq_of_notMem_boundary_powersets
    (hR : ∀ B ω, (∃ i ∈ B, ∃ j ∈ B, (R : ℤ) < |i - j|) → Ψ B ω = 0)
    {a b : ℤ} {ω η : ℤ → S} (h : ∀ i ∈ Finset.Icc a b, ω i = η i)
    {B : Finset ℤ} (hi : ¬Disjoint B (Finset.Icc a b))
    (hB : B ∉ (Finset.Icc (a - R) (a + R)).powerset ∪ (Finset.Icc (b - R) (b + R)).powerset) :
    Ψ B ω = Ψ B η := by
  by_cases ho : B ⊆ Finset.Icc a b
  · exact Ψ.dependsOn B fun i hi ↦ h i (ho hi)
  suffices ∃ i ∈ B, ∃ j ∈ B, (R : ℤ) < |i - j| by rw [hR B ω this, hR B η this]
  by_contra! hd
  apply hB
  obtain ⟨i, hiB, hi⟩ := Finset.not_disjoint_iff.mp hi
  obtain ⟨j, hjB, hj⟩ := Finset.not_subset.mp ho
  rw [Finset.mem_Icc] at hi hj
  rw [Finset.mem_union, Finset.mem_powerset, Finset.mem_powerset]
  by_cases hj' : j < a
  · left
    intro k hk
    rw [Finset.mem_Icc]
    have hki := abs_le.mp (hd k hk i hiB)
    have hkj := abs_le.mp (hd k hk j hjB)
    omega
  · right
    intro k hk
    rw [Finset.mem_Icc]
    have hki := abs_le.mp (hd k hk i hiB)
    have hkj := abs_le.mp (hd k hk j hjB)
    omega

/-- Uniform boundary estimate for bounded finite-range interactions on the line. There are
at most `2 ^ (2 * R + 1)` contributing subsets per endpoint, each changing by at most `2 * M`. -/
theorem abs_hamiltonian_sub_le_of_finiteRange_int
    (hR : ∀ B ω, (∃ i ∈ B, ∃ j ∈ B, (R : ℤ) < |i - j|) → Ψ B ω = 0)
    {M : ℝ} (hM : ∀ B ω, |Ψ B ω| ≤ M) {a b : ℤ} {ω η : ℤ → S}
    (h : ∀ i ∈ Finset.Icc a b, ω i = η i) :
    |Ψ.hamiltonian (Finset.Icc a b) ω - Ψ.hamiltonian (Finset.Icc a b) η| ≤
      (2 ^ (2 * R + 1) + 2 ^ (2 * R + 1) : ℝ) * (2 * M) := by
  let Λ := Finset.Icc a b
  let W (i : ℤ) := (Finset.Icc (i - R) (i + R)).powerset
  have hc (i : ℤ) : (W i).card = 2 ^ (2 * R + 1) := by
    rw [Finset.card_powerset, Int.card_Icc]
    congr 1
    omega
  have hm := (abs_nonneg _).trans (hM ∅ ω)
  have hs := (isAbsSummable_of_finiteRange_int hR).hasSum_hamiltonian Λ
    (fun B _ ↦ ⟨M, forall_mem_range.2 (hM B)⟩)
  let T := {B : Finset ℤ | ¬Disjoint B Λ}
  have hsum := (hasSum_subtype_iff_indicator (s := T) (f := fun B ↦ Ψ B ω - Ψ B η)).mp
    ((hs ω).sub (hs η))
  rw [← hsum.tsum_eq, tsum_eq_sum (s := W a ∪ W b)]
  · refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hcard := Finset.card_union_le (W a) (W b)
    rw [hc, hc] at hcard
    calc
      _ ≤ ∑ _B ∈ W a ∪ W b, 2 * M := by
        refine Finset.sum_le_sum fun B _ ↦ ?_
        rw [indicator_apply]
        split
        · exact (abs_sub _ _).trans (by linarith [hM B ω, hM B η])
        · simp [hm]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  intro B hB
  by_cases hi : B ∈ T
  · rw [indicator_of_mem hi, sub_eq_zero]
    exact eq_of_notMem_boundary_powersets hR h hi hB
  exact indicator_of_notMem hi _

end FiniteRange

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
