/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.Basic
import TauCeti.Data.Finset.Pi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Basic

/-!
# Local functions of the Ising configurations

A function of the Ising configurations is *local* when it depends on the spins at finitely many
sites. Local functions are closed under negation, finite sums, subtraction and the spin flip, are
integrable against every finite measure, and their integrals converge along measures that converge
on cylinder events to a finite measure. These observables are used to compare the plus and minus
states.

## Main definitions

* `TauCeti.IsLocal`: the function depends on finitely many spins.

## Main results

* `TauCeti.isLocal_indicator_plusOn`: the indicator of the event that the spins in a finite set are
  all `+1` is local.
* `TauCeti.IsLocal.exists_eq_sub_antitone`: a local function is a difference of two local functions
  that are nondecreasing in the spins.
* `TauCeti.IsLocal.tendsto_integral`: integrals of local functions converge along measures that
  converge on cylinder events to a finite measure.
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

/-- A constant function is local. -/
theorem isLocal_const (c : ℝ) : IsLocal fun _ : IsingConfig d ↦ c :=
  ⟨∅, fun _ _ _ ↦ rfl⟩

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

/-- A finite sum of local functions is local. -/
theorem IsLocal.sum {ι : Type*} {s : Finset ι} {f : ι → IsingConfig d → ℝ}
    (hf : ∀ i ∈ s, IsLocal (f i)) : IsLocal (∑ i ∈ s, f i) :=
  Finset.sum_induction _ IsLocal (fun _ _ ↦ IsLocal.add) (isLocal_const 0) hf

/-- A local function of the flipped spins is local. -/
theorem IsLocal.comp_spinFlip (hf : IsLocal f) : IsLocal (f ∘ spinFlip) := by
  obtain ⟨Λ, hΛ⟩ := hf
  exact ⟨Λ, fun x y hxy ↦ hΛ _ _ fun i hi ↦ by simp [hxy i hi]⟩

/-- The indicator of `plusOn A` is local. -/
theorem isLocal_indicator_plusOn (A : Finset (Site d)) :
    IsLocal ((plusOn A).indicator (1 : IsingConfig d → ℝ)) := by
  rw [plusOn_eq_preimage_cylinder]
  refine ⟨A, fun ω ω' hω ↦ ?_⟩
  rw [← Pi.one_comp (Subtype.val : IsingConfig d → Site d → Bool),
    Set.indicator_comp_right, Set.indicator_comp_right]
  exact dependsOn_cylinder_indicator_const
    (α := fun _ : Site d ↦ Bool) {fun _ ↦ false} (1 : ℝ) hω

/-- **A local function is a difference of functions nondecreasing in the spins.** Both functions are
local: a large multiple of the number of spins `+1` in a finite set, and its sum with `f`. -/
theorem IsLocal.exists_eq_sub_antitone (hf : IsLocal f) :
    ∃ g k : IsingConfig d → ℝ, Antitone g ∧ IsLocal g ∧ Antitone k ∧ IsLocal k ∧ f = g - k := by
  have hloc := hf
  obtain ⟨Λ, hΛ⟩ := hf
  -- As `f` depends on finitely many spins, it is bounded.
  obtain ⟨C, hC⟩ : ∃ C, ∀ ω, |f ω| ≤ C := by
    obtain ⟨F, rfl⟩ := exists_eq_comp_restrict_of_forall_eq hΛ
    obtain ⟨C, hC⟩ := (finite_range fun η ↦ |F η|).bddAbove
    exact ⟨C, fun ω ↦ hC (mem_range_self _)⟩
  let n (i : Site d) : IsingConfig d → ℝ := (plusOn {i}).indicator 1
  let k : IsingConfig d → ℝ := ∑ i ∈ Λ, fun ω ↦ 2 * C * n i ω
  have hC0 : 0 ≤ 2 * C := mul_nonneg zero_le_two ((abs_nonneg _).trans (hC (plusConfig d)))
  have hn (i : Site d) : Antitone (n i) := antitone_indicator_plusOn {i}
  have hterm (i : Site d) {ω ω' : IsingConfig d} (h : ω ≤ ω') :
      2 * C * n i ω' ≤ 2 * C * n i ω := mul_le_mul_of_nonneg_left (hn i h) hC0
  have hk : Antitone k := fun ω ω' h ↦ by
    simp only [k, Finset.sum_apply]
    exact Finset.sum_le_sum fun i _ ↦ hterm i h
  have hkloc : IsLocal k := IsLocal.sum fun i _ ↦ by
    obtain ⟨Δ, hΔ⟩ := isLocal_indicator_plusOn (d := d) {i}
    exact ⟨Δ, fun ω ω' h ↦ congrArg (2 * C * ·) (hΔ ω ω' h)⟩
  refine ⟨f + k, k, fun ω ω' h ↦ ?_, hloc.add hkloc, hk, hkloc, (add_sub_cancel_right f k).symm⟩
  by_cases heq : ∀ i ∈ Λ, ω.val i = ω'.val i
  · exact add_le_add (hΛ ω ω' heq).ge (hk h)
  -- If a spin in `Λ` differs, it is `+1` in `ω` and `-1` in `ω'`, and `k` drops by `2 C`.
  push Not at heq
  obtain ⟨i, hi, hne⟩ := heq
  have hle : ω.val i ≤ ω'.val i := Subtype.coe_le_coe.2 h i
  obtain ⟨h0, h1⟩ : ω.val i = false ∧ ω'.val i = true := by
    revert hne hle
    cases ω.val i <;> cases ω'.val i <;> simp
  have hkey : k ω' + 2 * C ≤ k ω := by
    simp only [k, Finset.sum_apply]
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
    have h2 : n i ω = 1 := Set.indicator_of_mem (by simpa using h0) _
    have h3 : n i ω' = 0 := Set.indicator_of_notMem (by simp [h1]) _
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Λ.erase i) ↦ hterm j h
    rw [h2, h3]
    linarith
  have h5 := (abs_le.1 (hC ω')).2
  have h6 := (abs_le.1 (hC ω)).1
  simp only [Pi.add_apply]
  linarith

/-! ### Integration -/

/-- A local function is integrable against every finite measure. -/
theorem IsLocal.integrable (hf : IsLocal f) (ρ : Measure (IsingConfig d)) [IsFiniteMeasure ρ] :
    Integrable f ρ := by
  obtain ⟨Λ, hΛ⟩ := hf
  exact integrable_of_forall_eq hΛ ρ

/-- Integrals of a local function converge along measures whose cylinder masses converge to those
of a finite measure. -/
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
  -- Regard the kernel as measurable for the full σ-algebra, not only for the exterior one.
  let κ := (isingKernel d β h Λ).comap id
    (measurable_id'' ((⊤ : Subshift (Multiplicative (Site d)) (Site d) Bool).exterior_le Λ))
  simpa only [κ, Kernel.comap_apply, id_eq] using
    Measure.integrable_integral_bind κ.aemeasurable (hf.integrable (κ ∘ₘ ν))

end TauCeti
