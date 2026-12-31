/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Gibbs.Potential.APriori
import TauCeti.Probability.Gibbs.Potential.Quasilocal

/-!
# Finite-window domination for Gibbs measures

If the Hamiltonian in a window lies between `-C` and `C`, the Gibbs distribution of its
spins is bounded by `exp (2 * C)` times the normalized product of the a priori measure, the
measure `TauCeti.Potential.aprioriMarginalBound`.
The same bound holds for every probability measure invariant under the kernel of the window, in
particular for every Gibbs probability measure of the potential, since its marginal is the average
of these conditional laws. The bound is uniform in the boundary configuration.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  (2.14), Corollary (4.13), and the proof of Theorem (4.23)(b).
-/

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti.Potential

variable {I E : Type*} [MeasurableSpace E] {ρ : Measure E} {D : Finset I}

/-- The reference bound `exp (2 * C) • ((ρ ^ D) univ)⁻¹ • ρ ^ D` for the marginal on the window `D`
of a Gibbs distribution whose Hamiltonian in `D` is at most `C` in absolute value: `exp (2 * C)`
times the normalized product of the a priori measure. -/
public noncomputable def aprioriMarginalBound (ρ : Measure E) (D : Finset I) (C : ℝ) :
    Measure (D → E) :=
  ENNReal.ofReal (Real.exp (2 * C)) •
    (((Measure.pi fun _ : D ↦ ρ) univ)⁻¹ • Measure.pi fun _ : D ↦ ρ)

/-- The reference bound is `exp (2 * C)` times the normalized product measure. -/
public theorem aprioriMarginalBound_def (ρ : Measure E) (D : Finset I) (C : ℝ) :
    aprioriMarginalBound ρ D C = ENNReal.ofReal (Real.exp (2 * C)) •
      (((Measure.pi fun _ : D ↦ ρ) univ)⁻¹ • Measure.pi fun _ : D ↦ ρ) :=
  (rfl)

/-- The reference bound is a finite measure, for every a priori measure: the product measure is
normalized to mass at most one. -/
public instance isFiniteMeasure_aprioriMarginalBound (C : ℝ) :
    IsFiniteMeasure (aprioriMarginalBound ρ D C) := by
  constructor
  rw [aprioriMarginalBound_def, _root_.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

variable [DecidableEq I] {Φ : Potential I E}

/-- An upper bound for the Hamiltonian on the configurations with a fixed exterior gives a
lower bound for the partition function by a multiple of the product reference mass. -/
public theorem le_partitionFunctionWith_of_hamiltonian_le {ω : I → E} {C : ℝ}
    (hH : ∀ ζ : D → E, Φ.hamiltonian D (updateFinset ω D ζ) ≤ C) :
    ENNReal.ofReal (Real.exp (-C)) * (Measure.pi fun _ : D ↦ ρ) univ ≤
      Φ.partitionFunctionWith ρ D ω := by
  rw [partitionFunctionWith_def, ← lintegral_const]
  exact lintegral_mono fun ζ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hH ζ)))

/-- If the absolute Hamiltonian in `D` is bounded by `C` at a fixed boundary, the marginal
of the Gibbs distribution there is dominated by `exp (2 * C)` times the normalized product
reference measure. -/
public theorem map_restrict_gibbsDistributionWith_le {ω : I → E} {C : ℝ}
    (hH : ∀ ζ : D → E, |Φ.hamiltonian D (updateFinset ω D ζ)| ≤ C) :
    (Φ.gibbsDistributionWith ρ D ω).map (D.restrict (π := fun _ ↦ E)) ≤
      aprioriMarginalBound ρ D C := by
  let P := Measure.pi fun _ : D ↦ ρ
  let c := ENNReal.ofReal (Real.exp C)
  let d := ENNReal.ofReal (Real.exp (-C))
  let Z := Φ.partitionFunctionWith ρ D ω
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hdc : d⁻¹ = c := by
    dsimp [d, c]
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]
  have hZ : Z⁻¹ ≤ c * (P univ)⁻¹ := by
    have h := ENNReal.inv_le_inv.2
      (le_partitionFunctionWith_of_hamiltonian_le (ρ := ρ) fun ζ ↦ (abs_le.1 (hH ζ)).2)
    rwa [ENNReal.mul_inv (Or.inl hd) (Or.inl ENNReal.ofReal_ne_top), hdc] at h
  have hw : (P.withDensity fun ζ : D → E ↦
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian D (updateFinset ω D ζ)))) ≤ c • P := by
    rw [← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun ζ ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    exact (neg_le_abs _).trans (hH ζ)
  rw [Φ.map_restrict_gibbsDistributionWith ρ D ω, aprioriMarginalBound_def]
  refine Measure.le_iff.2 fun A _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul]
  have hc : c * c = ENNReal.ofReal (Real.exp (2 * C)) := by
    rw [two_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc
    _ ≤ (c * (P univ)⁻¹) * (c * P A) := by
      exact mul_le_mul' hZ (by simpa only [_root_.smul_apply, smul_eq_mul] using hw A)
    _ = _ := by
      simp only [_root_.smul_apply, smul_eq_mul]
      rw [← hc]
      unfold P
      ac_rfl

/-- A common upper bound for the conditional marginals on `D` also bounds the marginal
of any probability measure invariant under the kernel on `D`. -/
public theorem map_restrict_le_of_bind_kernel_eq_of_forall [Countable I]
    [SigmaFinite ρ] [NeZero ρ] {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace E]
    (hΦ : Φ.IsAdmissible ρ) {μ : Measure (⊤ : Subshift Γ I E)} [IsProbabilityMeasure μ]
    (hμ : μ.bind ((gibbsSpecificationWith Γ hΦ).kernel D) = μ)
    {ν : Measure (D → E)}
    (hν : ∀ ω, (Φ.gibbsDistributionWith ρ D ω).map (D.restrict (π := fun _ ↦ E)) ≤ ν) :
    μ.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have hD := D.measurable_restrict (X := fun _ ↦ E)
  rw [Measure.map_apply (hD.comp measurable_subtypeVal) hA, preimage_comp]
  have hA' := measurable_subtypeVal (hD hA) (p := fun ω ↦ ω ∈ (⊤ : Subshift Γ I E))
  rw [← hμ, Measure.bind_apply hA'
    ((gibbsSpecificationWith Γ hΦ).measurable_kernel D).aemeasurable]
  simp only [gibbsSpecificationWith_kernel, gibbsKernelWith_apply_preimage]
  refine lintegral_le_const (ae_of_all _ fun ω ↦ ?_)
  have h := hν ω.val A
  rwa [Measure.map_apply hD hA] at h

/-- If the oscillations of interactions crossing `D` have finite sum `C`, the marginal of
any probability measure invariant under `γ_D` is bounded by `exp (2 * C)` times the marginal
of the Gibbs distribution at any fixed boundary `ω`. One-site energies may be unbounded. -/
public theorem map_restrict_le_of_crossing_oscillation [Countable I]
    [SigmaFinite ρ] [NeZero ρ] {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace E]
    (hΦ : Φ.IsAdmissible ρ) (ω : I → E)
    (hD : ∑' B : {B : Finset I // ¬Disjoint B D ∧ ¬B ⊆ D}, Φ.oscENNReal B ≠ ∞)
    {μ : Measure (⊤ : Subshift Γ I E)} [IsProbabilityMeasure μ]
    (hμ : μ.bind ((gibbsSpecificationWith Γ hΦ).kernel D) = μ) :
    μ.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤
      ENNReal.ofReal (Real.exp (2 *
        (∑' B : {B : Finset I // ¬Disjoint B D ∧ ¬B ⊆ D}, Φ.oscENNReal B).toReal)) •
        (Φ.gibbsDistributionWith ρ D ω).map (D.restrict (π := fun _ ↦ E)) := by
  refine map_restrict_le_of_bind_kernel_eq_of_forall hΦ hμ fun η ↦
    Measure.le_iff.2 fun A hA ↦ ?_
  have hm := D.measurable_restrict (X := fun _ ↦ E)
  rw [Measure.map_apply hm hA, _root_.smul_apply, smul_eq_mul, Measure.map_apply hm hA]
  refine gibbsDistributionWith_apply_le_mul ρ (Λ := D) ?_ (hm hA) ?_
  · intro ζ
    refine (ENNReal.ofReal_le_iff_le_toReal hD).mp
      (Φ.ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal_of_eq D
        (s := {B | ¬B ⊆ D}) fun B _ hB ↦ Φ.dependsOn B fun i hi ↦ ?_)
    simp only [mem_ofPred_eq, not_not] at hB
    have hiD := hB hi
    rw [updateFinset_apply_of_mem hiD, updateFinset_apply_of_mem hiD]
  · intro ζ
    simp only [mem_preimage, restrict_updateFinset]

/-- A probability measure invariant under the kernel `γ_D` of an admissible potential has the same
finite-window marginal bound on `D` as the conditional laws, when the Hamiltonian is bounded
uniformly in the boundary: its marginal is the average of these conditional laws. -/
public theorem map_restrict_le_of_bind_kernel_eq [Countable I]
    [SigmaFinite ρ] [NeZero ρ] {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace E]
    (hΦ : Φ.IsAdmissible ρ) {μ : Measure (⊤ : Subshift Γ I E)} [IsProbabilityMeasure μ]
    (hμ : μ.bind ((gibbsSpecificationWith Γ hΦ).kernel D) = μ) {C : ℝ}
    (hH : ∀ x, |Φ.hamiltonian D x| ≤ C) :
    μ.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤
      aprioriMarginalBound ρ D C := by
  exact map_restrict_le_of_bind_kernel_eq_of_forall hΦ hμ fun ω ↦
    map_restrict_gibbsDistributionWith_le fun ζ ↦ hH (updateFinset ω D ζ)

/-- A Gibbs probability measure has the same finite-window marginal bound as its
conditional laws when the Hamiltonian is bounded uniformly in the boundary. -/
public theorem map_restrict_le_of_isGibbs_gibbsSpecificationWith [Countable I]
    [SigmaFinite ρ] [NeZero ρ] {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace E]
    (hΦ : Φ.IsAdmissible ρ) {μ : Measure (⊤ : Subshift Γ I E)} [IsProbabilityMeasure μ]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ) {C : ℝ}
    (hH : ∀ x, |Φ.hamiltonian D x| ≤ C) :
    μ.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤
      aprioriMarginalBound ρ D C :=
  map_restrict_le_of_bind_kernel_eq hΦ (hμ.bind_kernel D) hH

end TauCeti.Potential
