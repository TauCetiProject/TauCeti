/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Convexity of nonnegative quadratic maps

A quadratic map with nonnegative values is convex, since
`a Q(x) + b Q(y) - Q(a x + b y) = a b Q(x - y)` when `a + b = 1`. A quadratic form with nonnegative
values has a minimum on every nonempty finite-dimensional affine subspace, attained by orthogonal
projection. The form may be degenerate, and the scalars may be any linearly ordered field.

## Main results

* `QuadraticMap.convexOn_of_nonneg`: a quadratic map with nonnegative values is convex.
* `QuadraticMap.exists_isMinOn_affineSubspace`: a quadratic form with nonnegative values attains its
  minimum on a finite-dimensional affine subspace.
-/

public section

namespace QuadraticMap

/-- **A quadratic map with nonnegative values is convex.** -/
theorem convexOn_of_nonneg {R M N : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [PartialOrder N] [IsOrderedAddMonoid N]
    [Module R N] [PosSMulMono R N] {Q : QuadraticMap R M N} (hQ : ∀ x, 0 ≤ Q x) :
    ConvexOn R Set.univ Q := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h : a • Q x + b • Q y - Q (a • x + b • y) = (a * b) • Q (x - y) := by
    obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    rw [sub_eq_add_neg x, QuadraticMap.map_add Q, QuadraticMap.map_add Q, Q.map_neg, Q.map_smul,
      Q.map_smul, polar_smul_left, polar_smul_right, polar_neg_right]
    module
  rw [← sub_nonneg, h]
  exact smul_nonneg (mul_nonneg ha hb) (hQ _)

/-- **A quadratic form with nonnegative values attains its minimum on a finite-dimensional affine
subspace**, at the foot of a perpendicular from the origin. -/
theorem exists_isMinOn_affineSubspace {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : ∀ x, 0 ≤ Q x) {S : AffineSubspace K V}
    [FiniteDimensional K S.direction] (hS : (S : Set V).Nonempty) : ∃ p ∈ S, IsMinOn Q S p := by
  obtain ⟨x, hx⟩ := hS
  -- Write `x = u + p` with `u` in the direction of `S` and `p` orthogonal to it.
  have htop := Q.isSymm_polarBilin.sup_orthogonal_eq_top (fun y ↦ by simpa using hQ y) S.direction
  obtain ⟨u, hu, p, hp, hup⟩ := Submodule.mem_sup.mp (htop.symm ▸ Submodule.mem_top (x := x))
  have hpS : p ∈ S := by
    simpa [← hup] using AffineSubspace.vadd_mem_of_mem_direction (neg_mem hu) hx
  refine ⟨p, hpS, isMinOn_iff.mpr fun q hq ↦ ?_⟩
  have hperp : polar Q p (q - p) = 0 := by
    rw [polar_comm, ← polarBilin_apply_apply]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hp _ (S.vsub_mem_direction hq hpS)
  rw [← add_sub_cancel p q, QuadraticMap.map_add Q, hperp, add_zero]
  exact le_add_of_nonneg_right (hQ _)

end QuadraticMap
