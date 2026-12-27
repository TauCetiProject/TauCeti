/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Eigentriple
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import TauCeti.Dynamics.Entropy.FiniteType
import TauCeti.Dynamics.Entropy.Pressure.FiniteType
import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Exponential

/-!
# The Ruelle–Perron–Frobenius theorem

This file states the Ruelle–Perron–Frobenius theorem for the Ruelle operator `L` of a Lipschitz
potential `φ` on a one-sided subshift of finite type with primitive transition matrix
(`TauCeti.exists_ruelleOperator_eigen`): existence of the eigentriple `(r, h, ν)`
(`TauCeti.IsRuelleEigentriple`), the identity of the topological pressure of `φ` with `log r`,
uniform convergence of `r^(-n) L^n f` to `(∫ f dν) h` for continuous `f`, and exponential
convergence for Lipschitz `f`. The identity of the pressure with `log r` holds for every eigentriple
(`TauCeti.IsRuelleEigentriple.topologicalPressure_eq_log`); for the potential `0` it says that `r`
is the spectral radius of the transition matrix
(`TauCeti.IsRuelleEigentriple.ofReal_eigenvalue_eq_spectralRadius`). The eigentriple is unique
(`TauCeti.IsRuelleEigentriple.unique`).

## References

* W. Parry and M. Pollicott, *Zeta functions and the periodic orbit structure of hyperbolic
  dynamics*, Astérisque 187–188 (1990), Theorem 2.2.
-/

public section

open Dynamics Filter Topology MeasureTheory

namespace TauCeti

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- The topological pressure of a potential whose Ruelle operator has the eigentriple `(r, h, ν)` is
`log r`. -/
theorem IsRuelleEigentriple.topologicalPressure_eq_log [UniformSpace α] [DiscreteUniformity α]
    {A : α → α → Bool} {φ h : C(sftOneSided A, ℝ)} {r : ℝ} {ν : Measure (sftOneSided A)}
    (H : IsRuelleEigentriple φ r h ν) :
    topologicalPressure (sftShift A) φ = Real.log r :=
  have := H.nonempty
  topologicalPressure_sftShift_eq_log_of_ruelleOperator_eq_smul H.eigenfunction_pos
    H.ruelleOperator_eigenfunction

/-- The eigenvalue of the Ruelle operator of the zero potential is the spectral radius of the
transition matrix. -/
theorem IsRuelleEigentriple.ofReal_eigenvalue_eq_spectralRadius [TopologicalSpace α]
    [DiscreteTopology α] {A : α → α → Bool} {h : C(sftOneSided A, ℝ)} {r : ℝ}
    {ν : Measure (sftOneSided A)} (H : IsRuelleEigentriple 0 r h ν) :
    ENNReal.ofReal r = spectralRadius ℝ (sftTransitionMatrix ℝ A) := by
  -- The pressure needs a uniformity on the alphabet, the discrete one.
  let u : UniformSpace α := (⊥ : UniformSpace α).replaceTopology
    (DiscreteTopology.eq_bot.trans UniformSpace.toTopologicalSpace_bot.symm)
  have : DiscreteUniformity α := ⟨UniformSpace.replaceTopology_eq _ _⟩
  -- Both sides are the exponential of the topological entropy.
  refine ENNReal.log_injective ?_
  rw [ENNReal.log_ofReal_of_pos H.eigenvalue_pos, ← H.topologicalPressure_eq_log,
    FunLike.coe_zero, topologicalPressure_zero, sftShift_eq_restrict,
    coverEntropy_restrict, coverEntropy_shift_sftOneSided]

variable [MeasurableSingletonClass α]

/-- **The Ruelle–Perron–Frobenius theorem.** Let the transition matrix of the relation `A` on a
nonempty finite discrete alphabet be primitive, and let the potential `φ` on `sftOneSided A` be
Lipschitz for `d_θ`, `0 ≤ θ < 1`. Then there are `r`, a strictly positive `h`, Lipschitz for
`d_θ`, and a probability `ν` with `L h = r h`, `∫ L f dν = r ∫ f dν` and `∫ h dν = 1`, such that

* the topological pressure of `φ` for the shift is `log r`;
* `r^(-n) L^n f` converges uniformly to `(∫ f dν) h` for every continuous `f`;
* for some `C` and `ρ < 1`, and every `f` with norm and Lipschitz constant for `d_θ` at most `M`,
  the norm and the Lipschitz constant of `r^(-n) L^n f - (∫ f dν) h` are at most `C ρ^n M`. -/
theorem exists_ruelleOperator_eigen [Nonempty α] [DecidableEq α] [UniformSpace α]
    [DiscreteUniformity α] {A : α → α → Bool} (hA : (sftTransitionMatrix ℝ A).IsPrimitive) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) {φ : C(sftOneSided A, ℝ)} (hφ : φ ∈ sftLipschitz A θ) :
    ∃ (r : ℝ) (h : C(sftOneSided A, ℝ)) (ν : Measure (sftOneSided A)),
      IsRuelleEigentriple φ r h ν ∧ h ∈ sftLipschitz A θ ∧
      topologicalPressure (sftShift A) φ = Real.log r ∧
      (∀ f : C(sftOneSided A, ℝ), Tendsto (fun n : ℕ ↦ (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f)
        atTop (𝓝 ((∫ x, f x ∂ν) • h))) ∧
      ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (f : C(sftOneSided A, ℝ)) (M : ℝ), ‖f‖ ≤ M →
        (∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
          |f x - f y| ≤ M * θ ^ m) →
        ∀ n : ℕ,
          ‖(r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f - (∫ x, f x ∂ν) • h‖ ≤ C * ρ ^ n * M ∧
          ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
            |((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f - (∫ x, f x ∂ν) • h) x -
              ((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f - (∫ x, f x ∂ν) • h) y| ≤
                C * ρ ^ n * M * θ ^ m := by
  obtain ⟨r, h, ν, H⟩ := exists_isRuelleEigentriple hA hθ₁ hφ
  exact ⟨r, h, ν, H, H.eigenfunction_mem_sftLipschitz hA hθ₀ hφ,
    H.topologicalPressure_eq_log,
    H.tendsto_inv_pow_smul_ruelleOperator_pow hA hθ₁ hφ,
    H.exists_norm_inv_pow_smul_ruelleOperator_pow_sub_le_mul_pow hA hθ₁ hφ⟩

end TauCeti
