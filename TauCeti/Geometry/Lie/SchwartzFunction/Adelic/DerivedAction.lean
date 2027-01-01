/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Operations
import TauCeti.Algebra.Lie.BaseChange.Hom

/-!
# The derived action of left translation on adelic Schwartz functions

Let `G` be a real Lie group with a height `H` and `Gf` a topological group. The complexified Lie
algebra of `G` acts on `TauCeti.AdelicSchwartzFunction I H Gf` through the derivative of left
translation `Φ ↦ Φ (y⁻¹ ·)`: a real tangent vector `X` acts by `-L_X`. The sign makes this a
homomorphism of Lie algebras, because left differentiation reverses brackets.

## Main definitions

* `TauCeti.AdelicSchwartzFunction.leftDerivedAction`: the action, with `1 ⊗ X ↦ -L_X`.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf] (H : GroupHeight G)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable (I Gf) in
/-- **The derivative of left translation** on adelic Schwartz functions: the action of the
complexified Lie algebra in which a real tangent vector `X` acts by `-L_X`. -/
def leftDerivedAction : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆
    Module.End ℂ (AdelicSchwartzFunction I H Gf) :=
  LieHom.liftBaseChange ℂ
    { toFun X := -(leftDeriv X : AdelicSchwartzFunction I H Gf →L[ℂ] _).toLinearMap
      map_add' X Y := by
        ext1 Φ
        simp [leftDeriv_add, add_comm]
      map_smul' c X := by
        ext1 Φ
        simp [leftDeriv_smul]
      map_lie' {X Y} := by
        ext1 Φ
        simp [leftDeriv_lie, LieRing.of_associative_ring_bracket] }

variable {H}

@[simp]
theorem leftDerivedAction_tmul (c : ℂ) (X : GroupLieAlgebra I G)
    (Φ : AdelicSchwartzFunction I H Gf) :
    leftDerivedAction I Gf H (c ⊗ₜ[ℝ] X) Φ = -(c • leftDeriv X Φ) := by
  simp [leftDerivedAction]

end TauCeti.AdelicSchwartzFunction
