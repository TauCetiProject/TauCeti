/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.PositiveDegrees.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Dual
import TauCeti.LinearAlgebra.Dual.DoubleDual

/-!
# Real dual spaces for scattering diagrams

A Kontsevich–Soibelman space identifies the ambient vector space with the real characters
of a degree lattice, compatibly with the integral dual lattice. Evaluating at a degree gives
the real normal that coorients a wall. The cutoff functional determines a point on the positive
side of every hyperplane indexed by a nonzero allowed degree.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §2,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Space.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : (N →+ ℤ) →+ V}

/-- A model of the real dual of a degree group, with its compatible integral dual lattice. -/
@[ext]
structure KSSpace (h : Toric.IsIntegralLattice i) where
  /-- Real-linear evaluation as a character of the degree group. -/
  evaluation : V ≃ₗ[ℝ] (N →+ ℝ)
  /-- On lattice points, evaluation agrees with the integral character. -/
  evaluation_lattice (m : N →+ ℤ) (n : N) : evaluation (i m) n = (m n : ℝ)

namespace KSSpace

attribute [simp] evaluation_lattice

variable {h : Toric.IsIntegralLattice i} (s : KSSpace h)

/-- The real normal given by evaluation at a degree. -/
def normal (n : N) : V →ₗ[ℝ] ℝ where
  toFun x := s.evaluation x n
  map_add' x y := by simp
  map_smul' r x := by simp

/-- A degree normal evaluates the ambient character at that degree. -/
@[simp]
theorem normal_apply (n : N) (x : V) : s.normal n x = s.evaluation x n :=
  (rfl)

/-- A degree normal is the real extension of integral evaluation at that degree. -/
theorem normal_eq_realCharacter (n : N) :
    s.normal n = h.realCharacter (AddMonoidHom.eval n) :=
  h.eq_realCharacter fun m => (s.normal_apply n (i m)).trans (s.evaluation_lattice m n)

/-- The integral dual lattice determines the real dual model uniquely. -/
instance : Subsingleton (KSSpace h) where
  allEq a b := by
    ext x n
    rw [← normal_apply, ← normal_apply, normal_eq_realCharacter, normal_eq_realCharacter]

/-- An integral dual lattice of a reflexive degree group determines a real dual model. -/
def ofLattice [Module.IsReflexive ℤ N]
    (h : Toric.IsIntegralLattice i) : KSSpace h := by
  letI := h.finiteDimensional
  let ev : N ≃ₗ[ℤ] ((N →+ ℤ) →+ ℤ) := (evalAddEquiv (N := N)).toIntLinearEquiv
  let f := (Module.evalEquiv ℝ V).trans <|
    h.dual.isBaseChange.equiv.dualMap.trans <|
      (LinearMap.liftBaseChangeEquiv ℝ).symm.trans <|
        (ev.symm.congrLeft ℝ ℝ).trans (addMonoidHomLequivInt ℝ).symm
  refine ⟨f, fun m n => ?_⟩
  have hf (x : V) (n : N) : f x n = h.realCharacter (evalAddEquiv n) x := by
    simp [f, ev, LinearEquiv.congrLeft_apply, Module.Dual.eval_apply]
  rw [hf, h.realCharacter_apply, evalAddEquiv_apply]
  rfl

/-- A reflexive degree group gives a unique real dual model for its integral dual lattice. -/
instance [Module.IsReflexive ℤ N] : Unique (KSSpace h) where
  default := ofLattice h
  uniq _ := Subsingleton.elim _ _

/-- The point corresponding to the cutoff functional, viewed as a real character. -/
def degreePoint (d : PositiveDegrees N) : V :=
  s.evaluation.symm ((Int.castAddHom ℝ).comp d.degree)

/-- The cutoff functional evaluates each degree at its integer weight. -/
@[simp]
theorem evaluation_degreePoint (d : PositiveDegrees N) (n : N) :
    s.evaluation (s.degreePoint d) n = (d.degree n : ℝ) := by
  simp [degreePoint]

/-- Every nonzero allowed degree has strictly positive evaluation at the degree point. -/
theorem normal_degreePoint_pos (d : PositiveDegrees N) {n : N}
    (hn : n ∈ d.monoid) (hn0 : n ≠ 0) : 0 < s.normal n (s.degreePoint d) := by
  simpa only [normal_apply, evaluation_degreePoint] using
    (Int.cast_pos.mpr (d.degree_pos hn hn0) : (0 : ℝ) < d.degree n)

end KSSpace

end TauCeti
