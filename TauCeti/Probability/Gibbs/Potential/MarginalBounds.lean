/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Gibbs.Potential.APriori

/-!
# Finite-window domination for Gibbs measures

If the Hamiltonian in a window lies between `-C` and `C`, the Gibbs distribution of its
spins is bounded by `exp (2 * C)` times the normalized product of the a priori measure.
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

variable {I E : Type*} [DecidableEq I] [MeasurableSpace E]
  {Φ : Potential I E} {ρ : Measure E} {D : Finset I}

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
      ENNReal.ofReal (Real.exp (2 * C)) •
        (((Measure.pi fun _ : D ↦ ρ) univ)⁻¹ • Measure.pi fun _ : D ↦ ρ) := by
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
  rw [Φ.map_restrict_gibbsDistributionWith ρ D ω]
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

/-- A probability measure invariant under the kernel `γ_D` of an admissible potential has the same
finite-window marginal bound on `D` as the conditional laws, when the Hamiltonian is bounded
uniformly in the boundary: its marginal is the average of these conditional laws. -/
public theorem map_restrict_le_of_bind_kernel_eq [Countable I]
    [SigmaFinite ρ] [NeZero ρ] {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace E]
    (hΦ : Φ.IsAdmissible ρ) {μ : Measure (⊤ : Subshift Γ I E)} [IsProbabilityMeasure μ]
    (hμ : μ.bind ((gibbsSpecificationWith Γ hΦ).kernel D) = μ) {C : ℝ}
    (hH : ∀ x, |Φ.hamiltonian D x| ≤ C) :
    μ.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤
      ENNReal.ofReal (Real.exp (2 * C)) •
        (((Measure.pi fun _ : D ↦ ρ) univ)⁻¹ • Measure.pi fun _ : D ↦ ρ) := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have hD := D.measurable_restrict (X := fun _ ↦ E)
  rw [Measure.map_apply (hD.comp measurable_subtypeVal) hA, preimage_comp]
  have hA' := measurable_subtypeVal (hD hA) (p := fun ω ↦ ω ∈ (⊤ : Subshift Γ I E))
  rw [← hμ, Measure.bind_apply hA'
    ((gibbsSpecificationWith Γ hΦ).measurable_kernel D).aemeasurable]
  simp only [gibbsSpecificationWith_kernel, gibbsKernelWith_apply_preimage]
  let P := Measure.pi fun _ : D ↦ ρ
  let c := (ENNReal.ofReal (Real.exp (2 * C)) • ((P univ)⁻¹ • P)) A
  calc
    _ ≤ ∫⁻ _ : (⊤ : Subshift Γ I E), c ∂μ := by
      refine lintegral_mono fun ω ↦ ?_
      have h := map_restrict_gibbsDistributionWith_le (ρ := ρ) (ω := ω.val)
        (fun ζ ↦ hH (updateFinset ω.val D ζ)) A
      rwa [Measure.map_apply hD hA] at h
    _ = _ := by simp only [lintegral_const, measure_univ, mul_one, c, P]

/-- A Gibbs probability measure has the same finite-window marginal bound as its
conditional laws when the Hamiltonian is bounded uniformly in the boundary. -/
public theorem map_restrict_le_of_isGibbs_gibbsSpecificationWith [Countable I]
    [SigmaFinite ρ] [NeZero ρ] {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace E]
    (hΦ : Φ.IsAdmissible ρ) {μ : Measure (⊤ : Subshift Γ I E)} [IsProbabilityMeasure μ]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ) {C : ℝ}
    (hH : ∀ x, |Φ.hamiltonian D x| ≤ C) :
    μ.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤
      ENNReal.ofReal (Real.exp (2 * C)) •
        (((Measure.pi fun _ : D ↦ ρ) univ)⁻¹ • Measure.pi fun _ : D ↦ ρ) :=
  map_restrict_le_of_bind_kernel_eq hΦ (hμ.bind_kernel D) hH

end TauCeti.Potential
