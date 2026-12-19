/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Potential.APriori
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Basic
import TauCeti.Probability.Gibbs.LocalLimit
import TauCeti.Probability.Gibbs.Potential.Quasilocal

/-!
# The Gibbs correspondence has closed graph

Let `Φ_n` be absolutely summable potentials with bounded measurable energies on the full shift of
configurations `I → E`, over countably many sites and with a finite nonzero a priori measure `ρ`,
converging to such a potential `Φ` in every seminorm `‖Φ_n - Φ‖_i = ∑_{B ∋ i} ‖Φ_{n,B} - Φ_B‖∞`.
If Gibbs measures `μ_n` of `Φ_n` converge locally to `μ`, then `μ` is Gibbs for `Φ` (Georgii,
Theorem (4.23)(c)). No standard Borel hypothesis on the spin space is needed.

In a finite volume `Λ` the Hamiltonians differ by at most `δ_n = ∑_{i ∈ Λ} ‖Φ_n - Φ‖_i`
(`TauCeti.Potential.IsAbsSummable.abs_hamiltonian_sub_le`), so the Gibbs kernels differ by at most
`e^{2 δ_n} - 1` on every event (`TauCeti.Potential.abs_toReal_gibbsDistributionWith_sub_le`). The
measures `μ_n` are therefore asymptotically invariant under the kernels of `Φ`, and the local limit
theorem for such measures (`TauCeti.Specification.isGibbs_of_tendsto_toReal_bind_sub`) applies.

## Main results

* `TauCeti.Potential.IsAbsSummable.abs_hamiltonian_sub_le`: the Hamiltonians in `Λ` of two
  absolutely summable potentials with bounded energies differ by at most
  `∑_{i ∈ Λ} ∑_{B ∋ i} sup_ω |Φ_B(ω) - Ψ_B(ω)|`.
* `TauCeti.Potential.mem_gibbsSet_of_tendsto`: the closed graph theorem, along any nontrivial
  filter.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter Studies in
  Mathematics 9, de Gruyter (2011), Proposition (4.19), p. 68, and Theorem (4.23)(c), p. 72.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti.Potential

variable {I E : Type*}

/-- **Hamiltonians of nearby potentials.** For absolutely summable potentials `Φ` and `Ψ` with
bounded energies, the Hamiltonians in a finite volume `Λ` differ by at most
`∑_{i ∈ Λ} ∑_{B ∋ i} sup_ω |Φ_B(ω) - Ψ_B(ω)|`. -/
theorem IsAbsSummable.abs_hamiltonian_sub_le {Φ Ψ : Potential I E} (hΦ : Φ.IsAbsSummable)
    (hΨ : Ψ.IsAbsSummable) (hbΦ : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|))
    (hbΨ : ∀ B, BddAbove (range fun ω ↦ |Ψ B ω|)) (Λ : Finset I) (ω : I → E) :
    |Φ.hamiltonian Λ ω - Ψ.hamiltonian Λ ω| ≤
      ∑ i ∈ Λ, ∑' B : {B : Finset I | i ∈ B}, ⨆ x, |Φ B x - Ψ B x| := by
  -- the energies `Φ_B - Ψ_B` form a potential `D`, absolutely summable with bounded energies
  let D : Potential I E :=
    ⟨fun B x ↦ Φ B x - Ψ B x, fun B x y h ↦ by beta_reduce; rw [Φ.dependsOn B h, Ψ.dependsOn B h],
      by funext x; simp [apply_empty]⟩
  have hD (B : Finset I) (x : I → E) : D B x = Φ B x - Ψ B x :=
    congrFun (congrFun (coe_mk _ _ _) B) x
  have hDle (B : Finset I) (x : I → E) : |D B x| ≤ Φ.supNorm B + Ψ.supNorm B := by
    rw [hD]
    exact (abs_sub _ _).trans (add_le_add (Φ.abs_apply_le_supNorm (hbΦ B) x)
      (Ψ.abs_apply_le_supNorm (hbΨ B) x))
  have hDb (B : Finset I) : BddAbove (range fun x ↦ |D B x|) :=
    ⟨_, forall_mem_range.2 (hDle B)⟩
  have hDs : D.IsAbsSummable := D.isAbsSummable_iff.2 fun i ↦ Summable.of_nonneg_of_le
    (fun B ↦ D.supNorm_nonneg _)
    (fun B ↦ D.supNorm_le (add_nonneg (Φ.supNorm_nonneg _) (Ψ.supNorm_nonneg _)) (hDle B))
    ((Φ.isAbsSummable_iff.1 hΦ i).add (Ψ.isAbsSummable_iff.1 hΨ i))
  have hH : D.hamiltonian Λ ω = Φ.hamiltonian Λ ω - Ψ.hamiltonian Λ ω := by
    rw [D.hamiltonian_def]
    simp only [hD]
    exact ((hΦ.hasSum_hamiltonian Λ (fun B _ ↦ hbΦ B) ω).sub
      (hΨ.hasSum_hamiltonian Λ (fun B _ ↦ hbΨ B) ω)).tsum_eq
  rw [← hH]
  simpa only [supNorm_def, hD] using hDs.abs_hamiltonian_le hDb Λ ω

variable {Γ : Type*} [Group Γ] [MulAction Γ I] [Countable I] [DecidableEq I]
  [TopologicalSpace E] [MeasurableSpace E]

/-- **The Gibbs correspondence has closed graph** (Georgii, Theorem (4.23)(c)). Let `Φ n` be
absolutely summable potentials with bounded measurable energies, converging along a nontrivial
filter to such a potential `Φ₀` in every seminorm `∑_{B ∋ i} sup_ω |Φ_{n,B}(ω) - Φ₀_B(ω)|`, and
let `ρ` be a finite nonzero a priori measure. If Gibbs measures `μ n` of `Φ n` on the full shift
converge locally to `μ₀`, then `μ₀` is Gibbs for `Φ₀`. -/
theorem mem_gibbsSet_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] (Φ : ι → Potential I E)
    (Φ₀ : Potential I E) (ρ : Measure E) [IsFiniteMeasure ρ] [NeZero ρ]
    (hmeas : ∀ n B, Measurable (Φ n B)) (hmeas₀ : ∀ B, Measurable (Φ₀ B))
    (hbdd : ∀ n B, BddAbove (range fun ω ↦ |Φ n B ω|))
    (hbdd₀ : ∀ B, BddAbove (range fun ω ↦ |Φ₀ B ω|))
    (hΦ : ∀ n, (Φ n).IsAbsSummable) (hΦ₀ : Φ₀.IsAbsSummable)
    (hlim : ∀ i : I, Tendsto (fun n ↦ ∑' B : {B : Finset I | i ∈ B},
      ⨆ ω, |Φ n B ω - Φ₀ B ω|) l (𝓝 0))
    {μ : ι → ProbabilityMeasure (⊤ : Subshift Γ I E)}
    (hμ : ∀ n, μ n ∈
      (gibbsSpecificationWith Γ ((hΦ n).isAdmissible (ρ := ρ) (hmeas n) (hbdd n))).gibbsSet)
    {μ₀ : ProbabilityMeasure (⊤ : Subshift Γ I E)}
    (hconv : Tendsto μ l (@nhds _ (localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))) μ₀)) :
    μ₀ ∈ (gibbsSpecificationWith Γ (hΦ₀.isAdmissible (ρ := ρ) hmeas₀ hbdd₀)).gibbsSet := by
  have hcyl (A : Set (I → E)) (hA : A ∈ measurableCylinders fun _ : I ↦ E) :
      Tendsto (fun n ↦ (μ n : Measure (⊤ : Subshift Γ I E)) ((↑) ⁻¹' A)) l
        (𝓝 ((μ₀ : Measure (⊤ : Subshift Γ I E)) ((↑) ⁻¹' A))) := by
    simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ENNReal.tendsto_coe.2 (tendsto_localConvergence_iff.1 hconv A hA)
  refine Specification.mem_gibbsSet_iff.2 (Specification.isGibbs_of_tendsto_toReal_bind_sub
    (hΦ₀.isUniformlyQuasilocal_gibbsSpecificationWith Γ hmeas₀ hbdd₀) (fun Λ A hA ↦ ?_) hcyl)
  -- In `Λ` the Hamiltonians of `Φ n` and `Φ₀` differ by at most `δ n`, which tends to `0`.
  set δ : ι → ℝ := fun n ↦ ∑ i ∈ Λ, ∑' B : {B : Finset I | i ∈ B}, ⨆ ω, |Φ n B ω - Φ₀ B ω|
  have hδ : Tendsto (fun n ↦ Real.exp (2 * δ n) - 1) l (𝓝 0) := by
    have h : Tendsto δ l (𝓝 0) := by simpa using tendsto_finsetSum Λ fun i _ ↦ hlim i
    have h2 : Tendsto (fun n ↦ 2 * δ n) l (𝓝 0) := by simpa using h.const_mul 2
    simpa using ((Real.continuous_exp.tendsto 0).comp h2).sub_const 1
  obtain ⟨s, t, ht, rfl⟩ := (mem_measurableCylinders A).1 hA
  have hC : MeasurableSet ((↑) ⁻¹' cylinder (α := fun _ : I ↦ E) s t : Set (⊤ : Subshift Γ I E)) :=
    measurable_subtypeVal (MeasurableSet.cylinder s ht)
  refine squeeze_zero_norm (fun n ↦ ?_) hδ
  set ν : Measure (⊤ : Subshift Γ I E) := ↑(μ n)
  set γ := gibbsSpecificationWith Γ ((hΦ n).isAdmissible (ρ := ρ) (hmeas n) (hbdd n))
  set γ₀ := gibbsSpecificationWith Γ (hΦ₀.isAdmissible (ρ := ρ) hmeas₀ hbdd₀)
  -- `ν` is invariant under `γ_Λ`, and `γ₀_Λ` is within `e^{2 δ n} - 1` of `γ_Λ`
  have hinv : ν ((↑) ⁻¹' cylinder (α := fun _ : I ↦ E) s t) =
      ν.bind (γ.kernel Λ) ((↑) ⁻¹' cylinder (α := fun _ : I ↦ E) s t) := by
    rw [(Specification.mem_gibbsSet_iff.1 (hμ n)).bind_kernel Λ]
  rw [hinv, Measure.bind_apply hC (γ₀.measurable_kernel Λ).aemeasurable,
    Measure.bind_apply hC (γ.measurable_kernel Λ).aemeasurable, ← γ₀.integral_kernel_real Λ hC,
    ← γ.integral_kernel_real Λ hC,
    ← integral_sub (γ₀.integrable_kernel_real Λ hC ν) (γ.integrable_kernel_real Λ hC ν)]
  refine (norm_integral_le_of_norm_le_const (C := Real.exp (2 * δ n) - 1)
    (.of_forall fun ω ↦ ?_)).trans_eq (by simp [ν])
  rw [Real.norm_eq_abs, abs_sub_comm, measureReal_def, measureReal_def]
  simp only [γ, γ₀, gibbsSpecificationWith_kernel, gibbsKernelWith_apply_preimage]
  exact abs_toReal_gibbsDistributionWith_sub_le ρ
    (fun ζ ↦ (hΦ n).abs_hamiltonian_sub_le hΦ₀ (hbdd n) hbdd₀ Λ _)
    (MeasurableSet.cylinder s ht) fun ζ ↦ Iff.rfl

end TauCeti.Potential
