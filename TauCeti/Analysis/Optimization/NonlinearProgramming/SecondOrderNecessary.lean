/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Optimization.NonlinearProgramming.ConstraintQualification
public import TauCeti.Analysis.Optimization.NonlinearProgramming.Lagrangian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.LocalExtr.SecondOrderNecessary
import TauCeti.Analysis.Optimization.NonlinearProgramming.MangasarianFromovitz

/-!
# The second-order necessary condition of nonlinear programming

For a nonlinear program with objective `f`, finitely many inequality constraints `g i ≤ 0` and
equality constraints `h j = 0` in a real Banach space, this file proves the second-order
necessary condition under the linear independence constraint qualification. Let `x` be a local
minimizer of `f` on the feasible set at which LICQ holds, with every inactive constraint
continuous at `x`, and let `(μ, ν)` be a Karush–Kuhn–Tucker multiplier at `x` (under LICQ there
is exactly one, `IsLocalMinOn.existsUnique_isKKTMultiplier_of_licq`). If `f`, the constraints
`g i` with `μ i ≠ 0` and the `h j` are `C²` at `x`, then the Hessian of the Lagrangian,
`lagrangianHessian f g h x μ ν`, is nonnegative on the critical cone `criticalCone f g h x`.

The critical cone may be larger than the subspace on which every active constraint is held at
equality to first order: an active constraint with multiplier `0` is held only to the
first-order inequality (`TauCeti.NonlinearProgramming.IsKKTMultiplier.mem_criticalCone_iff`).
The condition on the critical cone is accordingly stronger than the one on that subspace.

The proof goes through the set `T` of feasible points at which every constraint `g i` with
`μ i ≠ 0` vanishes. It is the feasible set of the program whose inequality constraints are the
`g i` with `μ i = 0` and whose equality constraints are the `g i` with `μ i ≠ 0` and the `h j`.
That program satisfies LICQ at `x` too, since its constraint family is a reindexing of the
original one; so by `TauCeti.NonlinearProgramming.posTangentConeAt_feasibleSet_eq_linearizedCone`
every critical direction is tangent to `T` at `x`. On `T` the Lagrangian equals `f`, so it has a
local minimum on `T` at `x`, and it is stationary at `x`. The second-order necessary condition on
a set, `IsLocalMinOn.fderiv_fderiv_self_nonneg_of_mem_posTangentConeAt`, concludes.

## Main statements

* `IsLocalMinOn.lagrangianHessian_nonneg_of_licq`: the second-order necessary condition under
  LICQ.

## References

* F. Pacaud, *Sensitivity analysis for parametric nonlinear programming: a tutorial*,
  arXiv:2504.15851, Theorem 2.4, p. 5.
* A. Nemirovski, *Optimization II: Numerical Methods for Nonlinear Continuous Optimization*,
  lecture notes, Technion, 1999, Theorem 8.2.7, p. 167 (on the subspace where every active
  constraint is held at equality).
-/

public section

open Filter

namespace TauCeti.NonlinearProgramming

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Fintype ι] [Fintype κ] {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {x d : E}
  {μ : ι → ℝ} {ν : κ → ℝ}

/-- Under LICQ, a critical direction is tangent to the set of feasible points at which every
constraint `g i` with a nonzero multiplier vanishes, the feasible set of the program with
inequality constraints `g i` for `μ i = 0` and equality constraints `g i` for `μ i ≠ 0` and
`h j`. -/
private theorem IsKKTMultiplier.mem_posTangentConeAt_of_mem_criticalCone
    (hkkt : IsKKTMultiplier f g h x μ ν) (hx : x ∈ feasibleSet g h)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hg : ∀ i, μ i ≠ 0 → HasStrictFDerivAt (g i) (fderiv ℝ (g i) x) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x) (hl : LICQ g h x)
    (hd : d ∈ criticalCone f g h x) :
    d ∈ posTangentConeAt (feasibleSet (fun i : {i // μ i = 0} ↦ g i)
      (Sum.elim (fun i : {i // μ i ≠ 0} ↦ g i) h)) x := by
  -- A constraint with a nonzero multiplier is active, by complementary slackness.
  have hact (i : ι) (hi : μ i ≠ 0) : g i x = 0 :=
    (_root_.mul_eq_zero.1 (hkkt.mul_eq_zero i)).resolve_left hi
  obtain ⟨hxg, hxh⟩ := mem_feasibleSet.1 hx
  -- The constraint family of LICQ for the new program is a reindexing of the original one.
  have hl' : LICQ (fun i : {i // μ i = 0} ↦ g i) (Sum.elim (fun i : {i // μ i ≠ 0} ↦ g i) h) x := by
    let e : {i : {i // μ i = 0} // g i x = 0} ⊕ ({i // μ i ≠ 0} ⊕ κ) → {i // g i x = 0} ⊕ κ :=
      Sum.elim (fun i ↦ .inl ⟨i.val.val, i.property⟩)
        (Sum.elim (fun i ↦ .inl ⟨i.val, hact i.val i.property⟩) .inr)
    have he : e.Injective := by
      rintro (⟨⟨i, hi⟩, _⟩ | ⟨i, hi⟩ | j) (⟨⟨i', hi'⟩, _⟩ | ⟨i', hi'⟩ | j') hee <;>
        simp [e] at hee <;> grind
    rw [licq_iff]
    convert (licq_iff.1 hl).comp e he using 1
    ext (⟨⟨i, _⟩, _⟩ | ⟨i, _⟩ | j) <;> simp [e]
  have hm := hl'.mfcq
  have hxT : x ∈ feasibleSet (fun i : {i // μ i = 0} ↦ g i)
      (Sum.elim (fun i : {i // μ i ≠ 0} ↦ g i) h) :=
    mem_feasibleSet.2 ⟨fun i ↦ hxg i, Sum.forall.2 ⟨fun i ↦ hact i i.property, hxh⟩⟩
  rw [posTangentConeAt_feasibleSet_eq_linearizedCone hxT (fun i hi ↦ hgc i hi)
    (Sum.forall.2 ⟨fun i ↦ hg i i.property, hh⟩) hm.linearIndependent hm.exists_forall_fderiv_lt]
  obtain ⟨hdl, hdμ⟩ := hkkt.mem_criticalCone_iff.1 hd
  obtain ⟨hdg, hdh⟩ := mem_linearizedCone.1 hdl
  exact mem_linearizedCone.2 ⟨fun i hi ↦ hdg i hi,
    Sum.forall.2 ⟨fun i ↦ hdμ i ((hkkt.nonneg i).lt_of_ne' i.property), hdh⟩⟩

/-- **The second-order necessary condition.** Let `x` be a local minimizer of `f` on the feasible
set at which the linear independence constraint qualification holds, with every inactive
inequality constraint continuous at `x`, and let `(μ, ν)` be a Karush–Kuhn–Tucker multiplier at
`x`. If `f`, the inequality constraints with a nonzero multiplier (which are active) and the
equality constraints are `C²` at `x`, then the Hessian of the Lagrangian is nonnegative on every
direction of the critical cone. -/
theorem _root_.IsLocalMinOn.lagrangianHessian_nonneg_of_licq
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hx : x ∈ feasibleSet g h)
    (hkkt : IsKKTMultiplier f g h x μ ν) (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, μ i ≠ 0 → ContDiffAt ℝ 2 (g i) x) (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (hl : LICQ g h x) (hd : d ∈ criticalCone f g h x) :
    0 ≤ lagrangianHessian f g h x μ ν d := by
  set T := feasibleSet (fun i : {i // μ i = 0} ↦ g i) (Sum.elim (fun i : {i // μ i ≠ 0} ↦ g i) h)
  -- The set `T` lies in the feasible set, and on it the Lagrangian is the objective.
  have hTS : T ⊆ feasibleSet g h := fun y hy ↦ by
    obtain ⟨hyg, hyh⟩ := mem_feasibleSet.1 hy
    refine mem_feasibleSet.2 ⟨fun i ↦ ?_, fun j ↦ hyh (.inr j)⟩
    by_cases hi : μ i = 0
    · exact hyg ⟨i, hi⟩
    · exact (hyh (.inl ⟨i, hi⟩)).le
  have hLT (y : E) (hy : y ∈ T) : lagrangian f g h μ ν y = f y := by
    obtain ⟨-, hyh⟩ := mem_feasibleSet.1 hy
    refine lagrangian_eq_of_forall_mul_eq_zero (fun i ↦ ?_) fun j ↦ ?_
    · by_cases hi : μ i = 0
      · simp [hi]
      · simp [show g i y = 0 from hyh (.inl ⟨i, hi⟩)]
    · simp [show h j y = 0 from hyh (.inr j)]
  have hLx : lagrangian f g h μ ν x = f x :=
    lagrangian_eq_of_forall_mul_eq_zero hkkt.mul_eq_zero fun j ↦ by
      simp [(mem_feasibleSet.1 hx).2 j]
  have hL := contDiffAt_lagrangian (ν := ν) hf hg fun j _ ↦ hh j
  rw [← fderiv_fderiv_lagrangian_apply (ν := ν) hf hg fun j _ ↦ hh j]
  refine IsLocalMinOn.fderiv_fderiv_self_nonneg_of_mem_posTangentConeAt (s := T) ?_
    ((hL.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero)
    (hkkt.fderiv_lagrangian_eq_zero (hf.differentiableAt two_ne_zero)
      (fun i hi ↦ (hg i hi).differentiableAt two_ne_zero)
      fun j _ ↦ (hh j).differentiableAt two_ne_zero)
    (hkkt.mem_posTangentConeAt_of_mem_criticalCone hx hgc
      (fun i hi ↦ (hg i hi).hasStrictFDerivAt_fderiv two_ne_zero)
      (fun j ↦ (hh j).hasStrictFDerivAt_fderiv two_ne_zero) hl hd)
  filter_upwards [hmin.mono hTS, self_mem_nhdsWithin] with y hy hyT
  rw [hLT y hyT, hLx]
  exact hy

end TauCeti.NonlinearProgramming
