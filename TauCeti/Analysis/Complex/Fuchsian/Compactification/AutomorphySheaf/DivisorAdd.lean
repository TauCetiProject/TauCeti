/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Divisor
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Compactness
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite

/-!
# Adding even weights in the automorphy divisor

For weights twice `m` and twice `n`, the two floor corrections can leave a full unit
unaccounted for in the sum. The extra divisor is reduced and independent of the reference
differential. Its points are exactly those where the fractional parts of the two scaled
orbifold defects sum to at least one. In particular, no cusp contributes.
-/

public noncomputable section

open Set TauCeti
open scoped MatrixGroups
open TauCeti.RiemannSurface
open TauCeti.AlgebraicGeometry (WeilDivisor)

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [CompactSpace Γ.CompactifiedQuotient]

/-- The points where addition of the two floor corrections produces a carry. -/
def automorphyCarryPoints (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace Γ.CompactifiedQuotient] (m n : ℕ) : Finset Γ.CompactifiedQuotient :=
  Set.Finite.toFinset (s := {x : Γ.CompactifiedQuotient |
    1 ≤ Int.fract (m * orbifoldDefect x) + Int.fract (n * orbifoldDefect x)}) (by
      have := finite_cuspOrbit (Γ := Γ)
      refine (finite_support_orbifoldDefect (Subgroup.finite_ellipticOrbits Γ)).subset ?_
      intro x hx
      rw [Function.mem_support]
      intro he
      norm_num [he] at hx)

theorem mem_automorphyCarryPoints {m n : ℕ} {x : Γ.CompactifiedQuotient} :
    x ∈ automorphyCarryPoints Γ m n ↔
      1 ≤ Int.fract (m * orbifoldDefect x) + Int.fract (n * orbifoldDefect x) := by
  simp [automorphyCarryPoints]

@[simp]
theorem ofCusp_notMem_automorphyCarryPoints (m n : ℕ) (C : Γ.CuspOrbit) :
    ofCusp C ∉ automorphyCarryPoints Γ m n := by
  norm_num [mem_automorphyCarryPoints, orbifoldDefect_ofCusp]

variable (ω : OneForm Γ.CompactifiedQuotient)

/-- The divisor for the sum of two even weights differs from the sum of their divisors
by one copy of each point where the fractional parts produce a carry. -/
theorem automorphyDivisor_add (m n : ℕ) :
    automorphyDivisor ω (m + n) = automorphyDivisor ω m + automorphyDivisor ω n +
      WeilDivisor.ofFinset (automorphyCarryPoints Γ m n) := by
  classical
  refine Finsupp.ext fun x ↦ ?_
  simp only [Finsupp.add_apply, automorphyDivisor_apply, Nat.cast_add, add_mul]
  simp only [← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_ofFinset, mem_automorphyCarryPoints]
  split
  next h => rw [Int.floor_add_eq_add_add_one_iff.mpr h]; ring
  next h => rw [Int.floor_add_eq_add_iff.mpr (lt_of_not_ge h)]; ring

/-- The excess degree at the combined weight counts the carry points without multiplicity. -/
theorem degree_automorphyDivisor_add (m n : ℕ) :
    WeilDivisor.degree (automorphyDivisor ω (m + n)) =
      WeilDivisor.degree (automorphyDivisor ω m) + WeilDivisor.degree (automorphyDivisor ω n) +
        (automorphyCarryPoints Γ m n).card := by
  rw [automorphyDivisor_add, map_add, map_add, WeilDivisor.degree_ofFinset]

end Subgroup.CompactifiedQuotient
