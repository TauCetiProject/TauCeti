/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.Basic
import TauCeti.MeasureTheory.Constructions.Cylinder.FiniteCoordinates
import TauCeti.Probability.Kernel.Integral

/-!
# Local functions of the Ising configurations

A function of the Ising configurations is *local* when it depends on the spins at finitely many
sites. Local functions are closed under negation, addition and subtraction, are integrable against
every finite measure, and their integrals converge along measures that converge on the cylinder
events. These are the observables on which the plus and minus states are defined and compared.

## Main definitions

* `TauCeti.IsLocal`: the function depends on finitely many spins.

## Main results

* `TauCeti.isLocal_indicator_plusOn`: the indicator of the event that the spins in a finite set are
  all `+1` is local.
* `TauCeti.IsingConfig.integral_eq_sum_of_forall_eq`: the integral of a function of the spins in
  `Λ` is a finite sum over the spin patterns on `Λ`.
* `TauCeti.IsLocal.tendsto_integral`: integrals of local functions converge along measures that
  converge on the cylinder events.
* `TauCeti.IsLocal.integrable_integral_isingKernel`: the kernel expectations of a local function
  are integrable in the boundary condition.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti

variable {d : ℕ} {β h : ℝ} {f g : IsingConfig d → ℝ}

/-- A function of the configuration that depends on finitely many spins. -/
def IsLocal (f : IsingConfig d → ℝ) : Prop :=
  ∃ Λ : Finset (Site d), ∀ ω ω' : IsingConfig d, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω'

theorem isLocal_def :
    IsLocal f ↔ ∃ Λ : Finset (Site d), ∀ ω ω' : IsingConfig d,
      (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω' :=
  Iff.rfl

/-! ### Closure properties -/

/-- The negative of a local function is local. -/
theorem IsLocal.neg (hf : IsLocal f) : IsLocal (-f) := by
  obtain ⟨Λ, hΛ⟩ := hf
  exact ⟨Λ, fun ω ω' hω ↦ congrArg Neg.neg (hΛ ω ω' hω)⟩

/-- The sum of two local functions is local. -/
theorem IsLocal.add (hf : IsLocal f) (hg : IsLocal g) : IsLocal (f + g) := by
  obtain ⟨Λ, hΛ⟩ := hf
  obtain ⟨Δ, hΔ⟩ := hg
  exact ⟨Λ ∪ Δ, fun ω ω' hω ↦ congrArg₂ (· + ·)
    (hΛ ω ω' fun i hi ↦ hω i (Finset.mem_union_left _ hi))
    (hΔ ω ω' fun i hi ↦ hω i (Finset.mem_union_right _ hi))⟩

/-- The difference of two local functions is local. -/
theorem IsLocal.sub (hf : IsLocal f) (hg : IsLocal g) : IsLocal (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- The indicator of `plusOn A` is local. -/
theorem isLocal_indicator_plusOn (A : Finset (Site d)) :
    IsLocal ((plusOn A).indicator (1 : IsingConfig d → ℝ)) := by
  rw [plusOn_eq_preimage_cylinder]
  exact ⟨A, fun ω ω' hω ↦ dependsOn_cylinder_indicator_const
    (α := fun _ : Site d ↦ Bool) {fun _ ↦ false} (1 : ℝ) hω⟩

/-! ### Integration -/

/-- The integral of a function of the spins in `Λ` against a finite measure is the sum of its
values at the configurations that are `η` on `Λ` and `+1` elsewhere, weighted by the masses of the
cylinder events `{σ_Λ = η}`. -/
theorem IsingConfig.integral_eq_sum_of_forall_eq {Λ : Finset (Site d)}
    (hf : ∀ ω ω' : IsingConfig d, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω')
    (ρ : Measure (IsingConfig d)) [IsFiniteMeasure ρ] :
    ∫ ω, f ω ∂ρ = ∑ η : Λ → Bool,
      f ⟨Function.updateFinset (fun _ ↦ false) Λ η, Subshift.mem_top _⟩ *
        ρ.real (Subtype.val ⁻¹' cylinder (α := fun _ : Site d ↦ Bool) Λ {η}) := by
  simpa only [smul_eq_mul, mul_comm] using
    Subshift.integral_eq_sum_of_forall_eq hf (fun _ ↦ false) ρ

/-- A local function is integrable against every finite measure. -/
theorem IsLocal.integrable (hf : IsLocal f) (ρ : Measure (IsingConfig d)) [IsFiniteMeasure ρ] :
    Integrable f ρ := by
  obtain ⟨Λ, hΛ⟩ := hf
  exact integrable_of_forall_eq hΛ ρ

/-- Integrals of a local function converge along measures whose masses of cylinder events
converge. -/
theorem IsLocal.tendsto_integral (hf : IsLocal f) {ι : Type*} {l : Filter ι}
    {ρ : ι → Measure (IsingConfig d)} {μ : Measure (IsingConfig d)} [IsFiniteMeasure μ]
    (h : ∀ A ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      Tendsto (fun i ↦ ρ i (Subtype.val ⁻¹' A)) l (𝓝 (μ (Subtype.val ⁻¹' A)))) :
    Tendsto (fun i ↦ ∫ ω, f ω ∂ρ i) l (𝓝 (∫ ω, f ω ∂μ)) := by
  obtain ⟨Λ, hΛ⟩ := hf
  exact tendsto_integral_of_forall_eq hΛ h

/-- The kernel expectations of a local function are integrable in the boundary condition. -/
theorem IsLocal.integrable_integral_isingKernel (hf : IsLocal f) (Λ : Finset (Site d))
    (ν : Measure (IsingConfig d)) [IsFiniteMeasure ν] :
    Integrable (fun ω ↦ ∫ x, f x ∂isingKernel d β h Λ ω) ν := by
  obtain ⟨Δ, hΔ⟩ := hf
  obtain ⟨C, hC⟩ := exists_norm_le_of_forall_eq hΔ
  have hle := (⊤ : Subshift (Multiplicative (Site d)) (Site d) Bool).exterior_le Λ
  exact integrable_of_integrable_trim hle
    ((isingKernel d β h Λ).integrable_integral_of_norm_le (ν.trim hle)
      (stronglyMeasurable_of_forall_eq hΔ) hC)

end TauCeti
