/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import TauCeti.Analysis.Convex.Polyhedron.SignCell.Basic

/-!
# The feasible set and the linearized cone of a nonlinear program

A nonlinear program in a real normed space `E` minimizes an objective over the *feasible set*
`{x | (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0}` of a family `g : ι → E → ℝ` of inequality constraints
and a family `h : κ → E → ℝ` of equality constraints. The inequality constraint `i` is *active*
at `x` when `g i x = 0`.

First-order optimality conditions compare two cones at a feasible point `x`: the geometric
tangent cone `posTangentConeAt (feasibleSet g h) x` of the feasible set, and the *linearized
cone*, the directions `d` with `fderiv ℝ (g i) x d ≤ 0` for every active `i` and
`fderiv ℝ (h j) x d = 0` for every `j`. The linearized cone is computed from the derivatives of
the constraints alone. This file defines the feasible set and the linearized cone, and proves that
the tangent cone is always contained in the linearized cone. Constraint qualifications are
conditions under which the two cones, or their polars, agree; the inclusion can be strict (on
`{x : ℝ | x ^ 2 ≤ 0} = {0}` at `0`, the tangent cone is `{0}` and the linearized cone is `ℝ`).

The linearized cone is defined with `fderiv`, which is `0` at a point of non-differentiability, so
an active `g i` or an `h j` that is not differentiable at `x` imposes no condition. The inclusion
therefore needs no differentiability hypothesis, nor that `x` be feasible. The inactive
inequality constraints do not enter the linearized cone.

Second-order optimality conditions restrict the linearized cone further to the *critical cone* of
an objective `f`, the directions of the linearized cone along which `f` does not increase to first
order. A tangent direction of the feasible set with this property is critical.

## Main definitions

* `TauCeti.NonlinearProgramming.feasibleSet g h`: the feasible set of the constraints `g`, `h`.
* `TauCeti.NonlinearProgramming.linearizedCone g h x`: the linearized cone at `x`, a
  `PointedCone ℝ E`, the weak sign cell cone of the derivatives of the active inequality
  constraints (sign `≤ 0`) and the equality constraints (sign `= 0`).
* `TauCeti.NonlinearProgramming.criticalCone f g h x`: the critical cone of `f` at `x`, the
  `PointedCone ℝ E` of the directions of the linearized cone along which `f` does not increase to
  first order.

## Main statements

* `TauCeti.NonlinearProgramming.posTangentConeAt_feasibleSet_subset_linearizedCone`: the tangent
  cone of the feasible set is contained in the linearized cone.
* `TauCeti.NonlinearProgramming.isClosed_linearizedCone`: the linearized cone is closed. Its
  convexity is `PointedCone.convex`.
* `TauCeti.NonlinearProgramming.linearizedCone_eq_top_iff`: the linearized cone is the whole
  space exactly when the relevant derivatives vanish.
* `TauCeti.NonlinearProgramming.isClosed_criticalCone`: the critical cone is closed.
* `TauCeti.NonlinearProgramming.mem_criticalCone_of_mem_posTangentConeAt`: a tangent direction
  along which `f` does not increase to first order is critical.

## References

* N. Andréasson, A. Evgrafov and M. Patriksson, *An Introduction to Optimization: Foundations
  and Fundamental Algorithms*, Chalmers University of Technology, 2005, chapter 5: Lemma 5.10,
  p. 124 (inequality constraints), and the proof of Proposition 5.36, p. 134 (equality
  constraints written as two inequalities).
* F. Pacaud, *Sensitivity analysis for parametric nonlinear programming: a tutorial*,
  arXiv:2504.15851, Definition 2.1, (2.10) (the critical cone).
-/

public section

open Set

namespace TauCeti.NonlinearProgramming

variable {E ι κ : Type*}

section FeasibleSet

/-- The feasible set of the inequality constraints `g i ≤ 0` and the equality constraints
`h j = 0`. -/
def feasibleSet (g : ι → E → ℝ) (h : κ → E → ℝ) : Set E :=
  {x | (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0}

variable {g : ι → E → ℝ} {h : κ → E → ℝ} {x : E}

@[simp]
theorem mem_feasibleSet : x ∈ feasibleSet g h ↔ (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0 :=
  Iff.rfl

/-- The feasible set is the intersection of the sublevel sets `{g i ≤ 0}` and the zero sets
`{h j = 0}`. -/
theorem feasibleSet_eq_iInter_inter_iInter (g : ι → E → ℝ) (h : κ → E → ℝ) :
    feasibleSet g h = (⋂ i, {x | g i x ≤ 0}) ∩ ⋂ j, {x | h j x = 0} := by
  ext; simp

/-- Without constraints every point is feasible. -/
@[simp]
theorem feasibleSet_of_isEmpty [IsEmpty ι] [IsEmpty κ] (g : ι → E → ℝ) (h : κ → E → ℝ) :
    feasibleSet g h = univ := by
  ext; simp

end FeasibleSet

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

section LinearizedCone

/-- The linearized cone at `x` of the constraints `g i ≤ 0` and `h j = 0`: the cone of
directions `d` with `fderiv ℝ (g i) x d ≤ 0` for every inequality constraint active at `x` (that
is, `g i x = 0`) and `fderiv ℝ (h j) x d = 0` for every equality constraint. -/
noncomputable def linearizedCone (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) : PointedCone ℝ E :=
  Convex.weakSignCellCone
    (Sum.elim (fun i : {i // g i x = 0} ↦ fderiv ℝ (g i) x) fun j ↦ fderiv ℝ (h j) x)
    (Sum.elim (fun _ ↦ .neg) fun _ ↦ .zero)

variable {g : ι → E → ℝ} {h : κ → E → ℝ} {x d : E}

@[simp]
theorem mem_linearizedCone :
    d ∈ linearizedCone g h x ↔
      (∀ i, g i x = 0 → fderiv ℝ (g i) x d ≤ 0) ∧ ∀ j, fderiv ℝ (h j) x d = 0 := by
  rw [linearizedCone, ← SetLike.mem_coe, Convex.coe_weakSignCellCone, Convex.mem_weakSignCell,
    Sum.forall]
  simp

/-- The linearized cone is closed, since the derivatives `fderiv ℝ (g i) x` and
`fderiv ℝ (h j) x` are continuous linear maps. -/
theorem isClosed_linearizedCone (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) :
    IsClosed (linearizedCone g h x : Set E) := by
  rw [linearizedCone, Convex.coe_weakSignCellCone]
  exact Convex.isClosed_weakSignCell _ _

/-- The linearized cone is the whole space exactly when the derivatives of the active inequality
constraints and of the equality constraints all vanish. -/
theorem linearizedCone_eq_top_iff :
    linearizedCone g h x = ⊤ ↔
      (∀ i, g i x = 0 → fderiv ℝ (g i) x = 0) ∧ ∀ j, fderiv ℝ (h j) x = 0 := by
  refine ⟨fun htop ↦ ?_, fun ⟨hg, hh⟩ ↦ ?_⟩
  · have hmem (d : E) := mem_linearizedCone.1 (htop ▸ Submodule.mem_top (x := d))
    refine ⟨fun i hi ↦ ?_, fun j ↦ ContinuousLinearMap.ext fun d ↦ (hmem d).2 j⟩
    ext d
    have := (hmem (-d)).1 i hi
    rw [map_neg] at this
    exact le_antisymm ((hmem d).1 i hi) (by simpa using this)
  · ext d
    simp +contextual [hg, hh]

/-- Without constraints the linearized cone is the whole space. -/
@[simp]
theorem linearizedCone_of_isEmpty [IsEmpty ι] [IsEmpty κ] (g : ι → E → ℝ) (h : κ → E → ℝ)
    (x : E) : linearizedCone g h x = ⊤ :=
  linearizedCone_eq_top_iff.2 ⟨isEmptyElim, isEmptyElim⟩

/-- **The tangent cone lies in the linearized cone.** Every tangent direction of the feasible set
at `x` makes every active inequality constraint nonincreasing and every equality constraint
stationary to first order. No differentiability of the constraints and no feasibility of `x` is
assumed. -/
theorem posTangentConeAt_feasibleSet_subset_linearizedCone (g : ι → E → ℝ) (h : κ → E → ℝ)
    (x : E) : posTangentConeAt (feasibleSet g h) x ⊆ linearizedCone g h x := by
  intro d hd
  rw [SetLike.mem_coe, mem_linearizedCone]
  refine ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩
  · -- An active constraint attains its maximum `0` on the feasible set at `x`.
    by_cases hdiff : DifferentiableAt ℝ (g i) x
    · have hmax : IsMaxOn (g i) (feasibleSet g h) x := fun y hy ↦ hi ▸ hy.1 i
      exact hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hdiff.hasFDerivAt.hasFDerivWithinAt hd
    · simp [fderiv_zero_of_not_differentiableAt hdiff]
  · -- A differentiable equality constraint vanishes at `x`, which lies in the closure of the
    -- feasible set, so it attains both its maximum and its minimum there.
    by_cases hdiff : DifferentiableAt ℝ (h j) x
    · have hx : h j x ∈ closure ({0} : Set ℝ) :=
        hdiff.continuousAt.continuousWithinAt.mem_closure
          (mem_closure_of_nonempty_tangentConeAt ⟨d, hd⟩) fun y hy ↦ hy.2 j
      rw [closure_singleton, mem_singleton_iff] at hx
      have hmax : IsMaxOn (h j) (feasibleSet g h) x := fun y hy ↦ by simp [hy.2 j, hx]
      have hmin : IsMinOn (h j) (feasibleSet g h) x := fun y hy ↦ by simp [hy.2 j, hx]
      have hf := hdiff.hasFDerivAt.hasFDerivWithinAt (s := feasibleSet g h)
      exact le_antisymm (hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hf hd)
        (hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hf hd)
    · simp [fderiv_zero_of_not_differentiableAt hdiff]

end LinearizedCone

section CriticalCone

/-- The critical cone at `x` of the objective `f` and the constraints `g i ≤ 0` and `h j = 0`: the
cone of directions `d` of the linearized cone along which `f` does not increase to first order,
`fderiv ℝ f x d ≤ 0`. Second-order optimality conditions test the Hessian of the Lagrangian on
these directions. -/
noncomputable def criticalCone (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) :
    PointedCone ℝ E where
  carrier := {d | d ∈ linearizedCone g h x ∧ fderiv ℝ f x d ≤ 0}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' hd₁ hd₂ :=
    ⟨add_mem hd₁.1 hd₂.1, by rw [map_add]; exact add_nonpos hd₁.2 hd₂.2⟩
  smul_mem' c _ hd :=
    ⟨Submodule.smul_mem _ c hd.1, by
      rw [← Nonneg.coe_smul, map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos c.val_nonneg hd.2⟩

variable {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {x d : E}

@[simp]
theorem mem_criticalCone :
    d ∈ criticalCone f g h x ↔ d ∈ linearizedCone g h x ∧ fderiv ℝ f x d ≤ 0 :=
  Iff.rfl

theorem criticalCone_le_linearizedCone (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) :
    criticalCone f g h x ≤ linearizedCone g h x :=
  fun _ hd ↦ hd.1

/-- The critical cone is closed. Its convexity is `PointedCone.convex`. -/
theorem isClosed_criticalCone (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) :
    IsClosed (criticalCone f g h x : Set E) :=
  (isClosed_linearizedCone g h x).inter
    (isClosed_le (fderiv ℝ f x).continuous continuous_const)

/-- A tangent direction of the feasible set along which `f` does not increase to first order is
critical. -/
theorem mem_criticalCone_of_mem_posTangentConeAt (hd : d ∈ posTangentConeAt (feasibleSet g h) x)
    (hfd : fderiv ℝ f x d ≤ 0) : d ∈ criticalCone f g h x :=
  ⟨posTangentConeAt_feasibleSet_subset_linearizedCone g h x hd, hfd⟩

end CriticalCone

end TauCeti.NonlinearProgramming
