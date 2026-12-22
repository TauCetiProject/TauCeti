/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Infinitesimal operators along a curve in the group

For a continuous representation `π` of a group `G` on a normed space `V` and a curve `γ : ℝ → G`,
`ContRepresentation.infinitesimal π γ v` is the derivative at `0` of the orbit `s ↦ π (γ s) v`.
When `γ` is a one-parameter subgroup this is the infinitesimal operator of `π` in the direction of
`γ`. No smooth structure on `G` is involved, so the operator can be computed on explicit vectors
of a concrete model from a formula for `π (γ s)`. As for `deriv`, the value is `0` when the orbit
is not differentiable at `0`.

## Main definitions

* `ContRepresentation.infinitesimal π γ v`: the derivative at `0` of `s ↦ π (γ s) v`.

## Main results

* `ContRepresentation.infinitesimal_eq_of_hasDerivAt`: a derivative of the orbit at `0` is the
  value of the infinitesimal operator.
* `ContRepresentation.infinitesimal_neg`: compatibility with negation, for every vector.
* `ContRepresentation.infinitesimal_add`, `ContRepresentation.infinitesimal_sub`,
  `ContRepresentation.infinitesimal_smul`: linearity on the vectors with differentiable orbit.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §2.1.5, pp. 75–76.
-/

public section

noncomputable section

namespace ContRepresentation

variable {G V R : Type*} [Monoid G] [NormedAddCommGroup V] [NormedSpace ℝ V] [Ring R] [Module R V]
  {π : ContRepresentation R G V} {γ : ℝ → G} {v w : V}

/-- The **infinitesimal operator** of a representation along a curve `γ` in the group: the
derivative at `0` of the orbit `s ↦ π (γ s) v`. -/
def infinitesimal (π : ContRepresentation R G V) (γ : ℝ → G) (v : V) : V :=
  deriv (fun s ↦ π (γ s) v) 0

/-- The infinitesimal operator is the derivative of the orbit at `0`. -/
theorem infinitesimal_def (π : ContRepresentation R G V) (γ : ℝ → G) (v : V) :
    π.infinitesimal γ v = deriv (fun s ↦ π (γ s) v) 0 :=
  (rfl)

/-- A derivative of the orbit at `0` is the value of the infinitesimal operator. -/
theorem infinitesimal_eq_of_hasDerivAt (h : HasDerivAt (fun s ↦ π (γ s) v) w 0) :
    π.infinitesimal γ v = w :=
  h.deriv

/-- An orbit that is differentiable at `0` has the infinitesimal operator as its derivative. -/
theorem hasDerivAt_infinitesimal (h : DifferentiableAt ℝ (fun s ↦ π (γ s) v) 0) :
    HasDerivAt (fun s ↦ π (γ s) v) (π.infinitesimal γ v) 0 :=
  h.hasDerivAt

/-- The infinitesimal operator vanishes at `0`. -/
@[simp]
theorem infinitesimal_zero (π : ContRepresentation R G V) (γ : ℝ → G) :
    π.infinitesimal γ 0 = 0 := by
  simp [infinitesimal_def]

/-- The infinitesimal operator commutes with negation. -/
@[simp]
theorem infinitesimal_neg (π : ContRepresentation R G V) (γ : ℝ → G) (v : V) :
    π.infinitesimal γ (-v) = -π.infinitesimal γ v := by
  simp only [infinitesimal_def, map_neg, deriv.fun_neg]

/-- The infinitesimal operator is additive on vectors with differentiable orbits. -/
theorem infinitesimal_add (hv : DifferentiableAt ℝ (fun s ↦ π (γ s) v) 0)
    (hw : DifferentiableAt ℝ (fun s ↦ π (γ s) w) 0) :
    π.infinitesimal γ (v + w) = π.infinitesimal γ v + π.infinitesimal γ w :=
  infinitesimal_eq_of_hasDerivAt <| by
    simpa only [map_add] using (hasDerivAt_infinitesimal hv).fun_add (hasDerivAt_infinitesimal hw)

/-- The infinitesimal operator is compatible with subtraction on vectors with differentiable
orbits. -/
theorem infinitesimal_sub (hv : DifferentiableAt ℝ (fun s ↦ π (γ s) v) 0)
    (hw : DifferentiableAt ℝ (fun s ↦ π (γ s) w) 0) :
    π.infinitesimal γ (v - w) = π.infinitesimal γ v - π.infinitesimal γ w :=
  infinitesimal_eq_of_hasDerivAt <| by
    simpa only [map_sub] using (hasDerivAt_infinitesimal hv).fun_sub (hasDerivAt_infinitesimal hw)

/-- The infinitesimal operator commutes with the coefficients on vectors with differentiable
orbits. -/
theorem infinitesimal_smul [SMulCommClass ℝ R V] [ContinuousConstSMul R V] (c : R)
    (hv : DifferentiableAt ℝ (fun s ↦ π (γ s) v) 0) :
    π.infinitesimal γ (c • v) = c • π.infinitesimal γ v :=
  infinitesimal_eq_of_hasDerivAt <| by
    simpa only [map_smul] using (hasDerivAt_infinitesimal hv).fun_const_smul c

end ContRepresentation
