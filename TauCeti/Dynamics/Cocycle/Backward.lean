/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Dynamics.Cocycle.Basic
public import TauCeti.Topology.Algebra.IsOpenUnits
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The backward cocycle

Let `A` generate the cocycle `A_n(x) = A(T^(n-1) x) ⋯ A(x)` over an invertible map `T`. The
backward generator `B(y) = A(T⁻¹ y)⁻¹` generates over `T⁻¹` the cocycle `B_n(x) = A_n(T⁻ⁿ x)⁻¹`,
which carries the fibre over `x` to the fibre over `T⁻ⁿ x`. If `T` preserves a measure, the backward
generator satisfies the hypotheses of the multiplicative ergodic theorem together with `A`.

## Main definitions

* `TauCeti.backwardGenerator`: the generator `A(T⁻¹ y)⁻¹` of the backward cocycle.

## Main results

* `TauCeti.cocycle_backwardGenerator`: `B_n(x) = A_n(T⁻ⁿ x)⁻¹`.
* `TauCeti.cocycle_mul_cocycle_backwardGenerator`: `A_n(T⁻ⁿ x) B_n(x) = 1`.
* `MeasureTheory.MeasurePreserving.integrable_posLog_backwardGenerator`,
  `MeasureTheory.MeasurePreserving.integrable_posLog_inverse_backwardGenerator`: the integrability
  conditions for the backward generator.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Section 4.3, pp. 53–59.
-/

public section

open MeasureTheory TopologicalSpace
open scoped Ring

namespace TauCeti

variable {Ω M : Type*} [MeasurableSpace Ω] [MonoidWithZero M] {A : Ω → M} {T : Ω ≃ᵐ Ω} {x : Ω}

/-- The generator `y ↦ A(T⁻¹ y)⁻¹` over `T⁻¹` of the backward cocycle of `A` over an invertible map
`T`. The inverse is `Ring.inverse`, so the value is `0` where `A(T⁻¹ y)` is not invertible. -/
noncomputable def backwardGenerator (A : Ω → M) (T : Ω ≃ᵐ Ω) (y : Ω) : M := (A (T.symm y))⁻¹ʳ

variable (A T) in
/-- Unfolding `backwardGenerator`. -/
theorem backwardGenerator_apply (y : Ω) : backwardGenerator A T y = (A (T.symm y))⁻¹ʳ := (rfl)

/-- The backward generator at `T x` is the inverse of the generator at `x`. -/
@[simp]
theorem backwardGenerator_apply_apply (A : Ω → M) (T : Ω ≃ᵐ Ω) (x : Ω) :
    backwardGenerator A T (T x) = (A x)⁻¹ʳ := by
  rw [backwardGenerator_apply, T.symm_apply_apply]

/-- The backward generator is invertible at `y` when `A` is invertible at `T⁻¹ y`. -/
theorem isUnit_backwardGenerator {y : Ω} (h : IsUnit (A (T.symm y))) :
    IsUnit (backwardGenerator A T y) := h.ringInverse

/-- **The backward cocycle.** If `A` is invertible at the points `T⁻¹ x, …, T⁻ⁿ x`, then the
backward cocycle over `n` steps from `x` is the inverse of the cocycle over the `n` steps from
`T⁻ⁿ x` to `x`. -/
theorem cocycle_backwardGenerator {n : ℕ} (hx : ∀ j < n, IsUnit (A (T.symm^[j + 1] x))) :
    cocycle (backwardGenerator A T) T.symm n x = (cocycle A T n (T.symm^[n] x))⁻¹ʳ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hT : T (T.symm^[n + 1] x) = T.symm^[n] x := by
      rw [Function.iterate_succ_apply', T.apply_symm_apply]
    rw [cocycle_succ, ih fun j hj ↦ hx j (hj.trans n.lt_succ_self), cocycle_succ', hT,
      Ring.inverse_mul (Or.inr (hx n n.lt_succ_self)), backwardGenerator_apply,
      Function.iterate_succ_apply']

/-- If `A` is invertible at the points `T⁻¹ x, …, T⁻ⁿ x`, then it is invertible along the first `n`
points of the orbit of `T⁻ⁿ x` under `T`. -/
theorem isUnit_iterate_symm_iterate {n : ℕ} (hx : ∀ j < n, IsUnit (A (T.symm^[j + 1] x))) :
    ∀ j < n, IsUnit (A (T^[j] (T.symm^[n] x))) := fun j hj ↦ by
  obtain ⟨k, rfl⟩ : ∃ k, n = j + (k + 1) := ⟨n - 1 - j, by omega⟩
  rw [Function.iterate_add_apply, Function.LeftInverse.iterate T.apply_symm_apply j]
  exact hx k (by omega)

/-- If `A` is invertible at the points `T⁻¹ x, …, T⁻ⁿ x`, then the cocycle over `n` steps from
`T⁻ⁿ x` undoes the backward cocycle over `n` steps from `x`. -/
theorem cocycle_mul_cocycle_backwardGenerator {n : ℕ}
    (hx : ∀ j < n, IsUnit (A (T.symm^[j + 1] x))) :
    cocycle A T n (T.symm^[n] x) * cocycle (backwardGenerator A T) T.symm n x = 1 := by
  rw [cocycle_backwardGenerator hx, Ring.mul_inverse_cancel _
    (isUnit_cocycle (isUnit_iterate_symm_iterate hx))]

/-- If the operators `A` are invertible at the points `T⁻¹ x, …, T⁻ⁿ x`, then the backward cocycle
over `n` steps from `x` is injective. -/
theorem injective_cocycle_backwardGenerator {R E : Type*} [Semiring R] [TopologicalSpace E]
    [AddCommMonoid E] [Module R E] {A : Ω → E →L[R] E} {n : ℕ}
    (hx : ∀ j < n, IsUnit (A (T.symm^[j + 1] x))) :
    Function.Injective ⇑(cocycle (backwardGenerator A T) T.symm n x) :=
  injective_cocycle fun j hj ↦ isUnit_backwardGenerator <| by
    rw [← Function.iterate_succ_apply' T.symm]
    exact hx j hj

end TauCeti

open TauCeti

namespace MeasureTheory.MeasurePreserving

variable {Ω R : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω ≃ᵐ Ω} {A : Ω → R}

/-- The backward generator of an almost everywhere invertible generator is almost everywhere
invertible. -/
theorem ae_isUnit_backwardGenerator [MonoidWithZero R] (hT : MeasurePreserving T μ μ)
    (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) : ∀ᵐ x ∂μ, IsUnit (backwardGenerator A T x) :=
  ((hT.symm T).quasiMeasurePreserving.ae hinv).mono fun _ ↦ isUnit_backwardGenerator

/-- The backward generator of an almost everywhere strongly measurable generator is almost
everywhere strongly measurable, if the units are open with continuous inversion. This applies to the
operators of a finite-dimensional normed space. -/
theorem aestronglyMeasurable_backwardGenerator [MonoidWithZero R] [TopologicalSpace R]
    [IsOpenUnits R] [PseudoMetrizableSpace R] [SecondCountableTopology R]
    (hT : MeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ) :
    AEStronglyMeasurable (backwardGenerator A T) μ := by
  borelize R
  exact (IsOpenUnits.measurable_ringInverse.comp_aemeasurable
    (hA.comp_measurePreserving (hT.symm T)).aemeasurable).aestronglyMeasurable

/-- If `log⁺ ‖A⁻¹‖` is integrable, then `log⁺ ‖B‖` is integrable for the backward generator `B`. -/
theorem integrable_posLog_backwardGenerator [SeminormedRing R] (hT : MeasurePreserving T μ μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    Integrable (fun x ↦ Real.posLog ‖backwardGenerator A T x‖) μ :=
  (hT.symm T).integrable_comp_of_integrable hA₂

/-- If `A` is almost everywhere invertible and `log⁺ ‖A‖` is integrable, then `log⁺ ‖B⁻¹‖` is
integrable for the backward generator `B`. -/
theorem integrable_posLog_inverse_backwardGenerator [SeminormedRing R]
    (hT : MeasurePreserving T μ μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ) :
    Integrable (fun x ↦ Real.posLog ‖(backwardGenerator A T x)⁻¹ʳ‖) μ := by
  refine ((hT.symm T).integrable_comp_of_integrable hA₁).congr ?_
  filter_upwards [(hT.symm T).quasiMeasurePreserving.ae hinv] with x hx
  rw [Function.comp_apply, backwardGenerator_apply, Ring.inverse_inverse hx]

end MeasureTheory.MeasurePreserving
