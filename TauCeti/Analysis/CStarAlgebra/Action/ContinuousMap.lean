/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Basic
public import TauCeti.Analysis.Complex.Circle.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Translation actions on algebras of continuous functions

A continuous action of a topological group `G` on a compact space `X` induces a point-norm
continuous action `ofMulAction G X` of `G` on the commutative C⋆-algebra `C(X, ℂ)` by
translation, `(g • f)(x) = f (g⁻¹ • x)`. Each automorphism is composition with the
homeomorphism `x ↦ g⁻¹ • x`, and continuity of the orbit of `f` is continuity of the curried
map `(g, x) ↦ f (g⁻¹ • x)`, since the norm topology on `C(X, ℂ)` is the compact-open topology.

For a discrete group `G` continuity of the orbits is automatic, and the same formula defines an
action `ofMulActionBounded G X` on the C⋆-algebra `X →ᵇ ℂ` of bounded continuous functions on an
arbitrary topological space `X` on which `G` acts by homeomorphisms.

The *rotation action* `rotation` of the real line on `C(S¹, ℂ)` is the translation action of
the circle group pulled back along `t ↦ exp (i t)`, `Circle.expContinuousMonoidHom`, so that
`rotation t f z = f (exp (-i t) z)`. It is the basic example of a C⋆-dynamical system on a
commutative algebra. The coordinate function `Circle.coordinate`, `u(z) = z`, a unitary of
`C(S¹, ℂ)` by `Circle.coordinate_mem_unitary`, is an eigenvector of the rotation action,
`α_t(u) = exp (-i t) u`, `rotation_coordinate`.

## References

Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2, for translation actions on
`C₀(X)`.
-/

public section

noncomputable section

namespace TauCeti.CStarAction

variable (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The translation action `(g • f)(x) = f (g⁻¹ • x)` on `C(X, ℂ)` induced by a continuous
action of a topological group on a compact space. -/
def ofMulAction : CStarAction G C(X, ℂ) where
  toMonoidHom :=
    { toFun g := (Homeomorph.smul g⁻¹).compStarAlgEquiv' ℂ ℂ
      map_one' := by
        ext
        simp
      map_mul' g h := by
        ext
        simp [mul_smul] }
  continuous_orbit f :=
    (ContinuousMap.curry (f.comp ⟨fun p : G × X => p.1⁻¹ • p.2, by fun_prop⟩)).continuous

variable {G X}

@[simp]
theorem ofMulAction_apply_apply (g : G) (f : C(X, ℂ)) (x : X) :
    ofMulAction G X g f x = f (g⁻¹ • x) :=
  (rfl)

end TauCeti.CStarAction

namespace TauCeti.CStarAction

open scoped BoundedContinuousFunction

variable (G X : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The translation action `(g • f)(x) = f (g⁻¹ • x)` on the bounded continuous functions
`X →ᵇ ℂ` induced by an action of a discrete group by homeomorphisms. The space `X` need not be
compact. -/
def ofMulActionBounded : CStarAction G (X →ᵇ ℂ) where
  toMonoidHom :=
    { toFun g :=
        { toFun f := f.compContinuous ⟨(g⁻¹ • ·), continuous_const_smul g⁻¹⟩
          invFun f := f.compContinuous ⟨(g • ·), continuous_const_smul g⟩
          left_inv _ := by ext; simp
          right_inv _ := by ext; simp
          map_mul' _ _ := by ext; simp
          map_add' _ _ := by ext; simp
          map_star' _ := by ext; simp
          map_smul' _ _ := by ext; simp }
      map_one' := by
        ext
        simp
      map_mul' g h := by
        ext
        simp [mul_smul] }
  continuous_orbit _ := continuous_of_discreteTopology

variable {G X}

@[simp]
theorem ofMulActionBounded_apply_apply (g : G) (f : X →ᵇ ℂ) (x : X) :
    ofMulActionBounded G X g f x = f (g⁻¹ • x) :=
  (rfl)

/-- For the action of `G` on itself by left multiplication, `ofMulActionBounded` is precomposition
with `x ↦ g⁻¹ * x`. -/
theorem ofMulActionBounded_self_apply (g : G) (f : G →ᵇ ℂ) :
    ofMulActionBounded G G g f = f.compContinuous (ContinuousMap.mulLeft g⁻¹) :=
  BoundedContinuousFunction.ext fun x ↦ by simp [smul_eq_mul]

end TauCeti.CStarAction

namespace TauCeti.CStarAction

open Complex

/-- The rotation action of the real line on `C(S¹, ℂ)`: the real number `t` acts by
`f ↦ (z ↦ f (exp (i t)⁻¹ z))`. -/
def rotation : CStarAction (Multiplicative ℝ) C(Circle, ℂ) :=
  (ofMulAction Circle Circle).comp Circle.expContinuousMonoidHom

@[simp]
theorem rotation_apply_apply (t : Multiplicative ℝ) (f : C(Circle, ℂ)) (z : Circle) :
    rotation t f z = f ((Circle.exp t.toAdd)⁻¹ * z) := by
  simp [rotation]

/-- The coordinate function is an eigenvector of the rotation action. -/
theorem rotation_coordinate (t : ℝ) :
    rotation (Multiplicative.ofAdd t) Circle.coordinate = exp (-I * t) • Circle.coordinate := by
  ext z
  simp [Circle.coe_exp, ← Complex.exp_neg, mul_comm]

end TauCeti.CStarAction
