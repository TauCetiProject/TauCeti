/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.RepresentationTheory.Continuous.OneParameter.Smooth
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Smooth orbit derivatives along one-parameter subgroups

Restricting a smooth vector of a real Lie-group representation to an exponential
one-parameter subgroup preserves smoothness. Its orbit derivatives are the orbits of
the corresponding powers of the derived operator.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, Theorem 3.3.
-/

public section

open TauCeti
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {R : Type*} [Ring R] [Module R V] {π : ContRepresentation R G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A smooth vector stays smooth upon restriction to a one-parameter subgroup. -/
theorem IsLieSmoothVector.restrict_oneParameterSubgroup {v : V}
    (hv : IsLieSmoothVector I π v) (X : LeftInvariantDerivation I G) :
    IsLieSmoothVector 𝓘(ℝ) (π.restrict (oneParameterSubgroup X).toMonoidHom) v := by
  rw [isLieSmoothVector_iff_contDiff]
  exact (contMDiff_iff_contDiff.1
    (((isLieSmoothVector_iff I π).1 hv).comp (contMDiff_oneParameterSubgroup X)))

/-- The derivative along the exponential orbit at time `t` is the orbit of the
derived action at the same time. -/
theorem IsLieSmoothVector.hasDerivAt_lieExp_smul_orbit {v : V}
    (hv : IsLieSmoothVector I π v) (X : LeftInvariantDerivation I G) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ π (lieExp (s • X)) v)
      (π (lieExp (t • X)) (lieDerivative π X v)) t := by
  have h := hv.hasDerivAt_apply_mul_lieExp_smul X (lieExp (t • X))
  rw [← hv.apply_lieDerivative X (lieExp (t • X))] at h
  have hshift := HasDerivAt.comp_add_const t (-t) (by simpa only [add_neg_cancel] using h)
  have heq (s : ℝ) : π (lieExp (t • X) * lieExp ((s + -t) • X)) v =
      π (lieExp (s • X)) v := by
    rw [← lieExp_add_smul, ← add_assoc, add_comm t s, add_assoc, add_neg_cancel, add_zero]
  simpa only [heq] using hshift

variable [SMulCommClass ℝ R V] [ContinuousConstSMul R V]

/-- Every derivative of the exponential orbit is the orbit of a power of the
corresponding derived endomorphism. -/
theorem iteratedDeriv_lieExp_smul_orbit (X : LeftInvariantDerivation I G)
    (n : ℕ) (v : lieSmoothVectors I π) :
    iteratedDeriv n (fun s : ℝ ↦ π (lieExp (s • X)) (v : V)) =
      fun t ↦ π (lieExp (t • X)) ((lieSmoothVectorsDerivative I π X ^ n) v : V) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, pow_succ']
    funext t
    simp only [mul_apply_eq_comp, coe_lieSmoothVectorsDerivative_apply]
    exact (((mem_lieSmoothVectors I π).1 ((lieSmoothVectorsDerivative I π X ^ n) v).property
      ).hasDerivAt_lieExp_smul_orbit X t).deriv

end ContRepresentation
