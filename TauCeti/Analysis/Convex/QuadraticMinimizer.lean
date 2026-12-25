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
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Convexity and minimum points of nonnegative quadratic maps

A quadratic map with nonnegative values is convex, since
`a Q(x) + b Q(y) - Q(a x + b y) = a b Q(x - y)` when `a + b = 1`. This file proves the convexity
and, over a linearly ordered field, two results on the minimum points of `Q`. No norm or topology is
involved.

* A quadratic form with nonnegative values, possibly degenerate, has a minimum on every nonempty
  finite-dimensional affine subspace, attained by orthogonal projection.
* A positive definite quadratic map has at most one minimum point on a convex set: at the midpoint
  `m` of two minimum points `a` and `b`, the parallelogram identity gives
  `Q m = (Q a + Q b) / 2 - Q (a - b) / 4`.

For a torus moment map `μ` and the norm square `ν ↦ ⟨ν, K ν⟩` on `𝔤*`, the uniqueness makes the
closest point to the origin of a convex hull of fixed-point values unique.

## Main results

* `QuadraticMap.convexOn_of_nonneg`: a quadratic map with nonnegative values is convex.
* `QuadraticMap.exists_isMinOn_affineSubspace`: a quadratic form with nonnegative values attains its
  minimum on a finite-dimensional affine subspace.
* `QuadraticMap.PosDef.subsingleton_isMinOn`: a positive definite quadratic map has at most one
  minimum point on a convex set.
-/

public section

open Set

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

namespace QuadraticMap.PosDef

/-- **A positive definite quadratic map has at most one minimum point on a convex set.** For a
positive definite quadratic map `Q : W → 𝕜` over a linearly ordered field and a convex set
`C ⊆ W`, `Q` has at most one minimum point on `C`: at the midpoint `m` of two minimum points `a`
and `b`, `Q m = (Q a + Q b) / 2 - Q (a - b) / 4`. -/
theorem subsingleton_isMinOn {𝕜 W : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup W] [Module 𝕜 W] {Q : QuadraticMap 𝕜 W 𝕜} (hQ : Q.PosDef) {C : Set W}
    (hC : Convex 𝕜 C) : {a ∈ C | IsMinOn Q C a}.Subsingleton := by
  rintro a ⟨ha, hamin⟩ b ⟨hb, hbmin⟩
  have hmid : (1 / 2 : 𝕜) • (a + b) ∈ C := by
    simpa [smul_add] using
      hC ha hb (by norm_num : (0 : 𝕜) ≤ 1 / 2) (by norm_num : (0 : 𝕜) ≤ 1 / 2) (by norm_num)
  have hma : Q a ≤ Q ((1 / 2 : 𝕜) • (a + b)) := hamin hmid
  have hab : Q a ≤ Q b := hamin hb
  have hba : Q b ≤ Q a := hbmin ha
  rw [QuadraticMap.map_smul, smul_eq_mul, QuadraticMap.map_add Q] at hma
  by_contra hne
  have hpos := hQ (a - b) (sub_ne_zero.2 hne)
  rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg,
    QuadraticMap.polar_neg_right] at hpos
  nlinarith

end QuadraticMap.PosDef
