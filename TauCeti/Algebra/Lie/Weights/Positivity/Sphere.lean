/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.Positivity
import TauCeti.LinearAlgebra.QuadraticForm.IntegerPoints

/-!
# Integral weights on a sphere

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero and let `H` be a splitting Cartan subalgebra. The invariant form
`TauCeti.invForm` is positive definite on the lattice of integral weights
(`TauCeti.IsIntegralWeight.exists_pos_rat_invForm_self`). This file proves the corresponding
finiteness statement: a sphere `⟨x, x⟩ = c` contains only finitely many points of that lattice, and
of each of its translates. The translation is by an arbitrary linear form `a`, and neither `a` nor
the scalar `c` of `K` is assumed to be rational. Translated by the Weyl vector, it bounds the
weights at which the Casimir element takes a given value
(`TauCeti/Algebra/Lie/HighestWeight/SimpleSubmodule.lean`).

## The argument

The form is a sum of squares over the roots, `⟨x, x⟩ = ∑_α ⟨α, x⟩²` (`TauCeti.invForm_eq_sum_root`).
For an integral weight `u`, the number `⟨α, u⟩ = ⟨α, α⟩ u(α^∨) / 2` is an integer multiple of the
positive rational number `⟨α, α⟩ / 2`. So the equation `⟨a + u, a + u⟩ = c` says that the integers
`u(α^∨)` are the coordinates of a point on an ellipsoid with positive rational weights, whose centre
is determined by `a`. Such an ellipsoid contains only finitely many integer points
(`TauCeti.finite_setOf_sum_smul_intCast_add_sq_eq`), and the integers `u(α^∨)` determine `u`,
because the coroots span `H`.

## Main results

* `TauCeti.finite_setOf_isIntegralWeight_invForm_add_self_eq`: **for a linear form `a` and a scalar
  `c`, only finitely many integral weights `u` satisfy `⟨a + u, a + u⟩ = c`**.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §8.5, for the
  positive definite form on the rational span of the roots.
-/

public section

namespace TauCeti

open LieAlgebra LieAlgebra.IsKilling LieModule Module

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- **A sphere contains only finitely many points of a translate of the lattice of integral
weights.** For a linear form `a` and a scalar `c`, only finitely many integral weights `u` satisfy
`⟨a + u, a + u⟩ = c`. Neither `a` nor `c` is assumed to be rational. -/
theorem finite_setOf_isIntegralWeight_invForm_add_self_eq (a : Dual K H) (c : K) :
    {u : Dual K H | IsIntegralWeight u ∧ invForm (a + u) (a + u) = c}.Finite := by
  choose r hr0 hr using fun α : H.root ↦ exists_pos_rat_invForm_root_self (H.isNonZero_coe_root α)
  -- An integral weight is determined by its values on the coroots.
  have hinj : Function.Injective fun (u : Dual K H) (α : H.root) ↦ u (coroot (α : Weight K H L)) :=
    fun u u' h ↦ LinearMap.ext_on_range
      (RootPairing.IsRootSystem.span_coroot_eq_top (P := rootSystem H)) (congr_fun h)
  -- These values are the coordinates of an integer point of an ellipsoid.
  refine (((finite_setOf_sum_smul_intCast_add_sq_eq (fun α ↦ pow_pos (half_pos (hr0 α)) 2)
    (fun α ↦ 2 * invForm (α : Dual K H) a / r α) c).image fun n α ↦ (n α : K)).preimage
      hinj.injOn).subset fun u ⟨hu, huc⟩ ↦ ?_
  choose n hn using fun α : H.root ↦ hu.exists_int_apply_coroot (α : Weight K H L)
  refine ⟨n, ?_, funext fun α ↦ (hn α).symm⟩
  rw [Set.mem_ofPred_eq, ← huc, invForm_eq_sum_root, ← Finset.sum_coe_sort H.root]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hr0' : (r α : K) ≠ 0 := Rat.cast_ne_zero.mpr (hr0 α).ne'
  have hu' : invForm (α : Dual K H) u = r α * n α / 2 := by
    have h := invForm_coroot_weight u (α : Weight K H L)
    rw [hn, hr, (invForm_isSymm (H := H)).eq u] at h
    linear_combination -h / 2
  rw [map_add, hu', Rat.smul_def]
  push_cast
  field_simp
  ring

end TauCeti
