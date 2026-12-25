/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Transition
import TauCeti.Probability.Kernel.Invariance

/-!
# The lazy version of a kernel

`Kernel.lazyKernel κ` stays at the current state with weight `1 / 2` and otherwise moves
according to `κ`: its row at `x` is `2⁻¹ • (δ_x + κ x)`. Holding in place removes periodicity
and, for a reversible chain on a finite state space, moves every eigenvalue `l` of the transition
matrix to `(1 + l) / 2 ≥ 0`, which is why many mixing bounds are stated for lazy chains.

The lazy kernel of a Markov kernel is Markov, it has the same finite invariant measures as `κ`,
and it satisfies detailed balance with respect to exactly the same measures as `κ`, since between
disjoint sets it carries half the flux of `κ`. On a finite state space its real transition matrix
is `(1 + P) / 2`.

## Main declarations

* `ProbabilityTheory.Kernel.lazyKernel`: the lazy version of a kernel.
* `ProbabilityTheory.Kernel.invariant_lazyKernel_iff`: a finite measure is invariant for the lazy
  kernel exactly when it is invariant for `κ`.
* `ProbabilityTheory.Kernel.isReversible_lazyKernel_iff`: the lazy kernel is reversible for `π`
  exactly when `κ` is.
* `ProbabilityTheory.Kernel.transitionMatrix_lazyKernel`: the real transition matrix of the lazy
  kernel is `2⁻¹ • (1 + P)`.
* `ProbabilityTheory.Kernel.comp_apply_eq_smul_dirac_add_smul`: kernels that stay put or move to
  a fixed law `ρ`, with rows `a • δ_x + b • ρ`, are closed under composition, and the holding
  weights multiply.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 1.3 and Exercise 12.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- The lazy version of a kernel: from `x` it stays at `x` with weight `1 / 2` and otherwise
moves according to `κ x`, so that its row at `x` is `2⁻¹ • (δ_x + κ x)`. -/
def lazyKernel (κ : Kernel α α) : Kernel α α where
  toFun x := (2⁻¹ : ℝ≥0∞) • (Measure.dirac x + κ x)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [smul_apply, add_apply, smul_eq_mul]
    exact (((Kernel.id : Kernel α α).measurable_coe hs).add (κ.measurable_coe hs)).const_mul _

/-- The row of the lazy kernel at `x` is `2⁻¹ • (δ_x + κ x)`. -/
@[simp]
theorem lazyKernel_apply (κ : Kernel α α) (x : α) :
    lazyKernel κ x = (2⁻¹ : ℝ≥0∞) • (Measure.dirac x + κ x) := (rfl)

/-- The lazy version of a Markov kernel is a Markov kernel. -/
instance isMarkovKernel_lazyKernel (κ : Kernel α α) [IsMarkovKernel κ] :
    IsMarkovKernel (lazyKernel κ) :=
  ⟨fun x => ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

/-- Away from its starting point, the lazy kernel moves with half the weight of `κ`. -/
theorem lazyKernel_apply_of_notMem (κ : Kernel α α) {x : α} {s : Set α} (hs : MeasurableSet s)
    (hx : x ∉ s) : lazyKernel κ x s = 2⁻¹ * κ x s := by
  simp [Measure.dirac_apply' x hs, hx]

/-- On a set containing its starting point, the lazy kernel adds the holding weight `1 / 2` to half
the weight of `κ`. In particular the holding probability `lazyKernel κ x {x}` is
`2⁻¹ * (1 + κ x {x})`. -/
theorem lazyKernel_apply_of_mem (κ : Kernel α α) {x : α} {s : Set α} (hx : x ∈ s) :
    lazyKernel κ x s = 2⁻¹ * (1 + κ x s) := by
  simp [Measure.dirac_apply_of_mem hx, mul_add]

/-- The lazy kernel stays in every set containing its starting point, in particular at the
starting point itself, with probability at least `1 / 2`. -/
theorem inv_two_le_lazyKernel_apply_of_mem (κ : Kernel α α) {x : α} {s : Set α} (hx : x ∈ s) :
    2⁻¹ ≤ lazyKernel κ x s := by
  rw [lazyKernel_apply_of_mem κ hx]
  exact le_mul_of_one_le_right' le_self_add

/-- A finite measure is invariant for the lazy version of `κ` exactly when it is invariant
for `κ`. -/
@[simp]
theorem invariant_lazyKernel_iff {κ : Kernel α α} {μ : Measure α} [IsFiniteMeasure μ] :
    (lazyKernel κ).Invariant μ ↔ κ.Invariant μ :=
  invariant_iff_of_apply_eq_smul_dirac_add_smul ENNReal.inv_two_add_inv_two (by simp)
    fun x => by rw [lazyKernel_apply, smul_add]

/-- The lazy version of `κ` satisfies detailed balance with respect to `π` exactly when `κ`
does, for every measure `π` and every kernel `κ`. -/
@[simp]
theorem isReversible_lazyKernel_iff {κ : Kernel α α} {π : Measure α} :
    (lazyKernel κ).IsReversible π ↔ κ.IsReversible π := by
  have hflux {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
      ∫⁻ x in A, lazyKernel κ x B ∂π = 2⁻¹ * ∫⁻ x in A, κ x B ∂π := by
    rw [← lintegral_const_mul _ (κ.measurable_coe hB)]
    exact setLIntegral_congr_fun hA fun x hx =>
      lazyKernel_apply_of_notMem κ hB (hAB.notMem_of_mem_left hx)
  simp only [isReversible_iff_on_disjoint]
  refine forall₂_congr fun A B => forall₃_congr fun hA hB hAB => ?_
  rw [hflux hA hB hAB, hflux hB hA hAB.symm]
  exact ENNReal.mul_right_inj (by simp) (by simp)

/-- Composition of two kernels that stay put or move to the same law `ρ`. If the row of `κ` at
`x` is `a • δ_x + b • ρ` and that of `η` is `c • δ_x + d • ρ`, then the kernel `η ∘ₖ κ`, which
applies `κ` first, has row `(a * c) • δ_x + (a * d + b * (c + d * ρ univ)) • ρ`: it stays put only
if both steps do. For probability measures `ρ` and weights with `a + b = c + d = 1`, the weight of
`ρ` is `1 - a * c`. -/
theorem comp_apply_eq_smul_dirac_add_smul {κ η : Kernel α α} {a b c d : ℝ≥0∞} {ρ : Measure α}
    (hκ : ∀ x, κ x = a • Measure.dirac x + b • ρ) (hη : ∀ x, η x = c • Measure.dirac x + d • ρ)
    (x : α) :
    (η ∘ₖ κ) x = (a * c) • Measure.dirac x + (a * d + b * (c + d * ρ Set.univ)) • ρ := by
  ext s hs
  rw [comp_apply' _ _ _ hs, hκ x, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ (η.measurable_coe hs)]
  simp_rw [hη, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (measurable_one.indicator hs),
    lintegral_indicator_one hs, MeasureTheory.lintegral_const]
  ring

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The real transition matrix of the lazy version of a finite kernel is `(1 + P) / 2`, on every
state space with measurable singletons. -/
@[simp]
theorem transitionMatrix_lazyKernel [DecidableEq S] (κ : Kernel S S) [IsFiniteKernel κ] :
    (lazyKernel κ).transitionMatrix = (2⁻¹ : ℝ) • (1 + κ.transitionMatrix) := by
  ext x y
  by_cases hxy : x = y <;> simp [measureReal_add_apply, hxy, -smul_add]

end ProbabilityTheory.Kernel
