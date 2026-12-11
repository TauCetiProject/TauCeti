/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Basic
import TauCeti.Analysis.Normed.Operator.CompactFamily

/-!
# Uniform inverses for compact families of periodic differential operators

For continuous families of real-linear coefficient loops `S p` and `J p`, invertibility of
`ζ ↦ ζ' - S p ζ` on a compact parameter set persists for `S p - δ • J p`, on a common closed
interval of weights about zero. The inverses are uniformly bounded from `H⁰` to `H¹`.
The period can be any positive real number. These are estimates for periodic loop operators;
they do not assert invertibility of a differential operator on an entire cylinder.

The weighted coefficient `S - δ J` is the end-operator perturbation occurring in Floer theory.
The Sobolev realization is the existing `CircleSobolev.loopOperator`; the uniformity follows
from operator-norm continuity and compactness.

The file also records the parameter derivative of `ζ ↦ ζ' - S ν ζ` along a family of loops that
is differentiable in the uniform norm (`TauCeti.CircleSobolev.hasDerivAt_loopOperator`): it is
minus multiplication by the derivative of the loops.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, for the periodic asymptotic operator at a nondegenerate orbit.
-/

public section

open Filter Set Topology

namespace TauCeti.CircleSobolev

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (T : ℝ) [Fact (0 < T)]

/-- On a compact parameter set where the unweighted periodic operators are invertible,
all sufficiently small positive or negative weights have uniformly bounded inverses
`H⁰(E) →L[ℝ] H¹(E)`. No positivity or complex-linearity assumption on `J` is needed. -/
theorem exists_pos_isInvertible_loopOperator_sub_smul_norm_inverse_le
    {K : Set P} (hK : IsCompact K)
    (S J : P → C(AddCircle T, E →L[ℝ] E)) (hS : ContinuousOn S K) (hJ : ContinuousOn J K)
    (hinv : ∀ p ∈ K, (loopOperator T (S p)).IsInvertible) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ p ∈ K, ∀ δ : ℝ, |δ| ≤ ε →
      (loopOperator T (S p - δ • J p)).IsInvertible ∧
        ‖(loopOperator T (S p - δ • J p)).inverse‖ ≤ C := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact hK.exists_pos_isInvertible_map_sub_smul_norm_inverse_le (continuous_loopOperator T)
    S J hS hJ hinv

/-- **The parameter derivative of the loop operators.** If a family of loops `S` has the
derivative `S'` at `μ` in the uniform norm on loops, then the operators `L_{S ν} ζ = ζ' - S ν ζ`
from `H¹(E)` to `H⁰(E)` have the derivative at `μ` minus multiplication by the loop `S'`. -/
theorem hasDerivAt_loopOperator {S : ℝ → C(AddCircle T, E →L[ℝ] E)} {S' : C(AddCircle T, E →L[ℝ] E)}
    {μ : ℝ} (h : HasDerivAt S S' μ) :
    HasDerivAt (fun ν ↦ loopOperator T (S ν)) (-mulLoop T (by norm_num) S') μ := by
  -- Multiplication by a loop is continuous and linear in the loop.
  set M : C(AddCircle T, E →L[ℝ] E) →L[ℝ] (CircleSobolev 1 E →L[ℝ] CircleSobolev 0 E) :=
    ((ContinuousLinearMap.compL ℝ _ _ _ ((ofContinuousMap (E := E) T).restrictScalars ℝ)).comp
      ((ContinuousLinearMap.compL ℝ _ _ _).flip
        ((toContinuousMap (E := E) (s := 1) T (by norm_num)).restrictScalars ℝ))).comp
      ContinuousMap.applyContinuousLinearMap
  have hM (X : C(AddCircle T, E →L[ℝ] E)) : M X = mulLoop T (by norm_num) X :=
    ContinuousLinearMap.ext fun a ↦ (mulLoop_apply T _ X a).symm
  -- `L_{S ν} = L_{S μ} + M_{S μ} - M_{S ν}`.
  have hL (ν : ℝ) : loopOperator T (S ν) = loopOperator T (S μ) + M (S μ) - M (S ν) := by
    have h := loopOperator_sub T (S μ) (S μ - S ν)
    rw [sub_sub_cancel, mulLoop_sub] at h
    rw [h, hM, hM]
    abel
  -- The instances of `HasDerivAt` for `C(AddCircle T, _)` are matched by elaborating `h` against
  -- the normed instances that `HasFDerivAt.comp_hasDerivAt` expects.
  have hd := (hasDerivAt_const μ (loopOperator T (S μ) + M (S μ))).sub
    ((M.hasFDerivAt (x := S μ)).comp_hasDerivAt (f := S) μ (by exact h))
  rw [zero_sub] at hd
  rw [show (fun ν ↦ loopOperator T (S ν)) =
    fun ν ↦ loopOperator T (S μ) + M (S μ) - M (S ν) from funext fun ν ↦ by rw [hL ν], ← hM S']
  exact hd

end TauCeti.CircleSobolev
