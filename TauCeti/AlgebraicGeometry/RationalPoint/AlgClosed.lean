/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Residue degrees of closed points over an algebraically closed field

Over an algebraically closed field `k`, every closed point of a scheme locally of finite type
over `k` is a `k`-rational point, so its residue degree over `k` is one
(`AlgebraicGeometry.Scheme.Hom.residueDegree_eq_one_of_isClosed`). Summing residue degrees over
a set of closed points therefore counts the points
(`AlgebraicGeometry.Scheme.Hom.finsum_mem_residueDegree_eq_ncard` and
`AlgebraicGeometry.Scheme.Hom.finsum_mem_natCast_residueDegree_eq_ncard`).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}

/-- Over an algebraically closed field, a closed point of a scheme locally of finite type has
residue degree one. -/
theorem residueDegree_eq_one_of_isClosed (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {x : X} (hx : IsClosed ({x} : Set X)) : f.residueDegree x = 1 := by
  simpa only [pointOfClosedPoint_apply] using
    TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section
      (pointOfClosedPoint_comp f x hx) (default : Spec (.of k))

/-- Over an algebraically closed field, the sum of residue degrees (cast into any additive
commutative monoid with one, such as `ℤ`) of a locally finite-type morphism over a set of closed
points counts those points. Both sides are `0` when the set is infinite, by the conventions of
`finsum` and `Set.ncard`. -/
theorem finsum_mem_natCast_residueDegree_eq_ncard (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {s : Set X} (hs : ∀ x ∈ s, IsClosed ({x} : Set X)) {M : Type*} [AddCommMonoidWithOne M] :
    ∑ᶠ x ∈ s, (f.residueDegree x : M) = (s.ncard : M) := by
  rw [finsum_mem_congr rfl fun x hx ↦ by
    rw [f.residueDegree_eq_one_of_isClosed (hs x hx), Nat.cast_one]]
  obtain hinf | hfin := s.infinite_or_finite
  · rw [hinf.ncard, Nat.cast_zero]
    by_cases h1 : (1 : M) = 0
    · simp [h1]
    · exact finsum_mem_eq_zero_of_infinite (by simpa [Function.support_const h1] using hinf)
  · simp [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card s hfin]

/-- Over an algebraically closed field, the sum of residue degrees of a locally finite-type
morphism over a set of closed points counts those points. Both sides are `0` when the set is
infinite, by the conventions of `finsum` and `Set.ncard`. -/
theorem finsum_mem_residueDegree_eq_ncard (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {s : Set X} (hs : ∀ x ∈ s, IsClosed ({x} : Set X)) :
    ∑ᶠ x ∈ s, f.residueDegree x = s.ncard := by
  simpa using f.finsum_mem_natCast_residueDegree_eq_ncard hs (M := ℕ)

end AlgebraicGeometry.Scheme.Hom
