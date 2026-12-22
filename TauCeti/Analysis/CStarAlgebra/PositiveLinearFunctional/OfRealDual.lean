/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import Mathlib.Analysis.RCLike.Extend

/-!
# Positive complex functionals from real functionals

A real continuous functional `f` on a C⋆-algebra `A` that is nonnegative on `A₊` induces a positive
complex functional `PositiveContinuousLinearMap.ofRealDual f hf : A →P[ℂ] ℂ`: the complex-linear
extension (`StrongDual.extendRCLike`) of the hermitian part `(f + f ∘ star) / 2` of `f`. It agrees
with `f` on self-adjoint elements (`PositiveContinuousLinearMap.ofRealDual_apply_of_isSelfAdjoint`).
This is how a positive real functional obtained from the Hahn–Banach separation theorem becomes a
positive functional in the usual complex sense.
-/

public section

open scoped ComplexOrder

namespace PositiveContinuousLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
/-- The complex-linear extension of the hermitian part `(f + f ∘ star) / 2` of `f` agrees with `f`
on self-adjoint elements. -/
private theorem extendRCLike_hermitianPart_apply (f : StrongDual ℝ A) {p : A}
    (hp : IsSelfAdjoint p) :
    StrongDual.extendRCLike (𝕜 := ℂ)
      ((1 / 2 : ℝ) • (f + f.comp (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap)) p = (f p : ℂ) := by
  set g : StrongDual ℝ A :=
    (1 / 2 : ℝ) • (f + f.comp (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap)
  have hg : g p = f p := by
    simp only [g, one_div, smul_apply, add_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, starL'_apply, hp.star_eq]
    ring
  have hgI : g ((RCLike.I : ℂ) • p) = 0 := by
    simp [g, star_smul, hp.star_eq]
  rw [StrongDual.extendRCLike_apply, hgI, hg]
  simp

/-- The positive complex functional induced by a real functional `f` that is nonnegative on `A₊`:
the complex-linear extension of the hermitian part `(f + f ∘ star) / 2` of `f`. It agrees with
`f` on self-adjoint elements (`PositiveContinuousLinearMap.ofRealDual_apply_of_isSelfAdjoint`). -/
noncomputable def ofRealDual (f : StrongDual ℝ A) (hf : ∀ p : A, 0 ≤ p → 0 ≤ f p) :
    A →P[ℂ] ℂ :=
  mk₀ (StrongDual.extendRCLike
      ((1 / 2 : ℝ) • (f + f.comp (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap)))
    fun p hp ↦ by
      rw [extendRCLike_hermitianPart_apply f hp.isSelfAdjoint]
      exact Complex.zero_le_real.2 (hf p hp)

/-- `PositiveContinuousLinearMap.ofRealDual f hf` agrees with `f` on self-adjoint elements. -/
theorem ofRealDual_apply_of_isSelfAdjoint (f : StrongDual ℝ A) (hf : ∀ p : A, 0 ≤ p → 0 ≤ f p)
    {p : A} (hp : IsSelfAdjoint p) : ofRealDual f hf p = (f p : ℂ) := by
  rw [ofRealDual, mk₀_apply, extendRCLike_hermitianPart_apply f hp]

end PositiveContinuousLinearMap
