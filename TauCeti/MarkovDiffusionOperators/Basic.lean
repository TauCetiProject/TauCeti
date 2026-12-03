/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Probability.UniformOn

/-!
# Diffusion triples

A `DiffusionTriple` packages a measure, a dense non-unital test algebra, a carré du champ
and its generator. Its diffusion axiom uses Mathlib's Fréchet derivative, and its
integration-by-parts axiom fixes the nonpositive sign convention for the generator.
-/

public section

open Filter MeasureTheory MeasurableSpace
open scoped BigOperators ENNReal Topology

namespace TauCeti.MarkovDiffusionOperators

/-- A diffusion triple in the sense of Bakry–Gentil–Ledoux, Definitions 3.1.1, 3.1.3 and 3.1.8.
The test algebra `A₀` consists of actual functions, not almost-everywhere equivalence classes.
The total operators `Γ` and `L` are constrained only on this algebra, with their algebraic
and diffusion identities holding almost everywhere for `μ`. -/
structure DiffusionTriple (E : Type*) [MeasurableSpace E] where
  /-- The reference measure. -/
  μ : Measure E
  /-- The reference measure is σ-finite. -/
  sigmaFinite : SigmaFinite μ
  /-- A finite reference measure is normalized to have mass one. -/
  isProbabilityMeasure_of_isFiniteMeasure : IsFiniteMeasure μ → IsProbabilityMeasure μ
  /-- The measurable sets are countably generated modulo null sets. -/
  countablyGenerated_ae : ∃ S : Set (Set E), S.Countable ∧ (∀ s ∈ S, MeasurableSet s) ∧
    ∀ s, MeasurableSet s → ∃ t, MeasurableSet[generateFrom S] t ∧ μ (symmDiff s t) = 0
  /-- The non-unital algebra of test functions. -/
  A₀ : NonUnitalSubalgebra ℝ (E → ℝ)
  /-- Test functions are measurable, not just almost everywhere measurable. -/
  measurable : ∀ {f}, f ∈ A₀ → Measurable f
  /-- Test functions are bounded pointwise. -/
  bounded : ∀ {f}, f ∈ A₀ → ∃ C : ℝ, ∀ x, |f x| ≤ C
  /-- Test functions belong to every `Lp` with exponent at least one. -/
  memLp : ∀ {f}, f ∈ A₀ → ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → MemLp f p μ
  /-- The test functions are dense in every finite-exponent `Lp` with exponent at least one. -/
  dense : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    Dense {u : Lp ℝ p μ | ∃ f ∈ A₀, (u : E → ℝ) =ᵐ[μ] f}
  /-- Smooth compositions that vanish at the origin preserve the test algebra. -/
  comp_mem : ∀ {k : ℕ} {ψ : (Fin k → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ → ψ 0 = 0 →
    ∀ {f : Fin k → E → ℝ}, (∀ i, f i ∈ A₀) → (fun x => ψ (fun i => f i x)) ∈ A₀
  /-- An exhaustion by test functions increasing to `1` almost everywhere. -/
  exhaustion : ∃ u : ℕ → E → ℝ, (∀ n, u n ∈ A₀) ∧
    ∀ᵐ x ∂μ, Monotone (fun n => u n x) ∧ Tendsto (fun n => u n x) atTop (𝓝 1)
  /-- The carré du champ. -/
  Γ : (E → ℝ) → (E → ℝ) → E → ℝ
  /-- The generator on test functions. -/
  L : (E → ℝ) → E → ℝ
  /-- The carré du champ of two test functions is a test function. -/
  gamma_mem : ∀ {f g}, f ∈ A₀ → g ∈ A₀ → Γ f g ∈ A₀
  /-- The generator preserves the test algebra. -/
  generator_mem : ∀ {f}, f ∈ A₀ → L f ∈ A₀
  /-- The carré du champ is symmetric on the test algebra. -/
  gamma_comm : ∀ {f g}, f ∈ A₀ → g ∈ A₀ → Γ f g =ᵐ[μ] Γ g f
  /-- The carré du champ is additive in its first argument. -/
  gamma_add : ∀ {f f' g}, f ∈ A₀ → f' ∈ A₀ → g ∈ A₀ → Γ (f + f') g =ᵐ[μ] Γ f g + Γ f' g
  /-- The carré du champ is homogeneous in its first argument. -/
  gamma_smul : ∀ (c : ℝ) {f g}, f ∈ A₀ → g ∈ A₀ → Γ (c • f) g =ᵐ[μ] c • Γ f g
  /-- The carré du champ is nonnegative on the diagonal. -/
  gamma_nonneg : ∀ {f}, f ∈ A₀ → 0 ≤ᵐ[μ] Γ f f
  /-- The chain rule for `Γ`, with partial derivatives evaluated in coordinate directions. -/
  diffusion : ∀ {k : ℕ} {ψ : (Fin k → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ → ψ 0 = 0 →
    ∀ {f : Fin k → E → ℝ}, (∀ i, f i ∈ A₀) → ∀ {g}, g ∈ A₀ →
      Γ (fun x => ψ (fun i => f i x)) g =ᵐ[μ]
        fun x => ∑ i, fderiv ℝ ψ (fun j => f j x) (Pi.single i 1) * Γ (f i) g x
  /-- Integration by parts with the nonpositive generator convention. -/
  integral_mul_generator : ∀ {f g}, f ∈ A₀ → g ∈ A₀ →
    ∫ x, g x * L f x ∂μ = -∫ x, Γ f g x ∂μ
  /-- The reference measure is infinitesimally invariant under `L`. -/
  integral_generator : ∀ {f}, f ∈ A₀ → ∫ x, L f x ∂μ = 0

-- The uniform measure on `Bool` admits a diffusion triple with zero carré du champ and generator.
noncomputable example : DiffusionTriple Bool := by
  have hbound (f : Bool → ℝ) : ∀ x, |f x| ≤ max |f false| |f true| := by
    intro x
    cases x
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine {
    μ := ProbabilityTheory.uniformOn Set.univ
    sigmaFinite := inferInstance
    isProbabilityMeasure_of_isFiniteMeasure := fun _ => inferInstance
    countablyGenerated_ae := ?_
    A₀ := ⊤
    measurable := fun {f} _ => measurable_of_finite f
    bounded := fun {f} _ => ⟨_, hbound f⟩
    memLp := ?_
    dense := ?_
    comp_mem := fun _ _ _ _ => NonUnitalAlgebra.mem_top
    exhaustion := ?_
    Γ := fun _ _ => 0
    L := fun _ => 0
    gamma_mem := fun _ _ => NonUnitalAlgebra.mem_top
    generator_mem := fun _ => NonUnitalAlgebra.mem_top
    gamma_comm := fun _ _ => Filter.EventuallyEq.rfl
    gamma_add := by intros; simp only [add_zero]; exact Filter.EventuallyEq.rfl
    gamma_smul := by intros; simp only [smul_zero]; exact Filter.EventuallyEq.rfl
    gamma_nonneg := fun _ => Filter.EventuallyLE.rfl
    diffusion := by intros; exact Filter.Eventually.of_forall (fun x => by simp)
    integral_mul_generator := by intros; simp
    integral_generator := by intros; simp }
  · refine ⟨countableGeneratingSet Bool, countable_countableGeneratingSet,
      fun s hs => measurableSet_countableGeneratingSet hs, ?_⟩
    intro s hs
    refine ⟨s, ?_, by simp⟩
    rwa [generateFrom_countableGeneratingSet]
  · intro f _ p _ _
    have hf : Measurable f := measurable_of_finite f
    have hb : ∀ᵐ x ∂ProbabilityTheory.uniformOn (Set.univ : Set Bool),
        ‖f x‖ ≤ max |f false| |f true| :=
      Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using hbound f x
    exact MemLp.of_bound hf.aestronglyMeasurable _ hb
  · intro p _ _
    refine dense_univ.mono fun u _ => ?_
    exact ⟨u, NonUnitalAlgebra.mem_top, Filter.EventuallyEq.rfl⟩
  · refine ⟨fun _ _ => 1, fun _ => NonUnitalAlgebra.mem_top, ?_⟩
    exact Filter.Eventually.of_forall fun _ => ⟨monotone_const, tendsto_const_nhds⟩

end TauCeti.MarkovDiffusionOperators
