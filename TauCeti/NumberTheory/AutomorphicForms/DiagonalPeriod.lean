/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import TauCeti.Data.Fintype.Fiber.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.ZMod.Basic

/-!
# The finite diagonal period

For a finite correspondence with two maps `a : S → X` and `b : S → Y`, the diagonal period of
`f : X × Y → A` is `∑ s, f (a s, b s)`. For a graph, take `a = id`; keeping both maps also
allows the definite correspondences occurring in explicit reciprocity laws. Only the source
`S` must be finite, and the coefficient type need only be an additive commutative monoid.

`TauCeti.diagonalPeriod` is an additive homomorphism, so its additivity and its value at zero
are supplied by the homomorphism API. The period commutes with additive coefficient maps and
scalar multiplication, is unchanged by a bijective relabelling of the source, and has a
nonzero summand whenever it is nonzero. When `X` and `Y` are finite,
`TauCeti.diagonalPeriod_eq_sum_card_fiber_nsmul` expresses it as a sum over `X × Y`, weighted by
the cardinalities of the actual fibres. These multiplicities can vanish in positive
characteristic; the period is a sum, with no division by the size of the source.

The fibre formula uses `Function.sum_occCount_nsmul`, the existing regrouping theorem for
finite families. No geometric properties of the correspondence are needed for these formulas.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, arXiv:1912.11942v3, Theorem 7.2.8(3) and Theorem 7.3.4.
-/

public section

open scoped BigOperators

namespace TauCeti

variable {S X Y A : Type*} [Fintype S] [AddCommMonoid A]

/-- The diagonal period along a finite correspondence, counting every source point. For a graph
`S → Y`, its two maps are `id` and the graph map. -/
def diagonalPeriod (a : S → X) (b : S → Y) : (X × Y → A) →+ A :=
  ∑ s, Pi.evalAddMonoidHom (fun _ : X × Y ↦ A) (a s, b s)

/-- The diagonal period is the sum of the values along the two correspondence maps. This
expansion is kept out of `simp` so that the period's scalar and coefficient identities can
simplify it without expanding the sum. -/
theorem diagonalPeriod_apply (a : S → X) (b : S → Y) (f : X × Y → A) :
    diagonalPeriod a b f = ∑ s, f (a s, b s) := by
  simp [diagonalPeriod]

/-- A constant function contributes its value once for every source point. -/
@[simp]
theorem diagonalPeriod_const (a : S → X) (b : S → Y) (c : A) :
    diagonalPeriod a b (fun _ ↦ c) = Fintype.card S • c := by
  simp [diagonalPeriod_apply]

/-- The period of an empty correspondence is zero. -/
@[simp]
theorem diagonalPeriod_of_isEmpty [IsEmpty S] (a : S → X) (b : S → Y) (f : X × Y → A) :
    diagonalPeriod a b f = 0 := by
  simp [diagonalPeriod_apply]

/-- A bijective relabelling of the source preserves the period, including multiplicities. -/
theorem diagonalPeriod_comp_equiv {S' : Type*} [Fintype S'] (a : S → X) (b : S → Y)
    (e : S' ≃ S) (f : X × Y → A) :
    diagonalPeriod (a ∘ e) (b ∘ e) f = diagonalPeriod a b f := by
  simpa only [diagonalPeriod_apply, Function.comp_apply] using
    e.sum_comp (fun s ↦ f (a s, b s))

/-- Scalar multiplication commutes with the diagonal period for any distributive scalar action. -/
@[simp]
theorem diagonalPeriod_smul {R : Type*} [DistribSMul R A]
    (a : S → X) (b : S → Y) (r : R) (f : X × Y → A) :
    diagonalPeriod a b (r • f) = r • diagonalPeriod a b f := by
  simp [diagonalPeriod_apply, Finset.smul_sum]

/-- A nonzero diagonal period has a nonzero summand. Cancellation prevents the converse. -/
theorem exists_ne_zero_of_diagonalPeriod_ne_zero (a : S → X) (b : S → Y)
    (f : X × Y → A) (h : diagonalPeriod a b f ≠ 0) :
    ∃ s, f (a s, b s) ≠ 0 := by
  contrapose! h
  simp [diagonalPeriod_apply, h]

/-- The diagonal period weights each pair by the number of source points mapping to it. This
counts the fibre rather than merely recording whether the pair is in the image. -/
theorem diagonalPeriod_eq_sum_card_fiber_nsmul [Fintype (X × Y)]
    (a : S → X) (b : S → Y) (f : X × Y → A) :
    diagonalPeriod a b f = ∑ q : X × Y, Nat.card {s : S // (a s, b s) = q} • f q := by
  simpa only [diagonalPeriod_apply, Function.occCount_def] using
    (Function.sum_occCount_nsmul (fun s ↦ (a s, b s))
      (T := Finset.univ) (fun _ ↦ Finset.mem_univ _) f).symm

end TauCeti

/-- Additive coefficient maps, including ring homomorphisms and linear maps, commute with the
diagonal period. -/
@[simp]
theorem TauCeti.map_diagonalPeriod {S X Y A B F : Type*} [Fintype S]
    [AddCommMonoid A] [AddCommMonoid B] [FunLike F A B] [AddMonoidHomClass F A B]
    (φ : F) (a : S → X) (b : S → Y) (f : X × Y → A) :
    φ (TauCeti.diagonalPeriod a b f) = TauCeti.diagonalPeriod a b (φ ∘ f) := by
  simp [TauCeti.diagonalPeriod_apply, map_sum]

/-! ## Multiplicity and cancellation examples -/

namespace TauCeti

-- A singleton graph has period one.
example : diagonalPeriod (id : Unit → Unit) id (fun _ ↦ (1 : ℤ)) = 1 := by simp

-- Two points mapping to the same pair contribute twice, although the image has one point.
example : diagonalPeriod (fun _ : Bool ↦ ()) (fun _ ↦ ()) (fun _ ↦ (1 : ℤ)) = 2 := by simp

-- An empty correspondence contributes zero even for a nonzero function.
example : diagonalPeriod (fun s : Empty ↦ s.elim) (fun s : Empty ↦ s.elim)
    (fun _ : Unit × Unit ↦ (1 : ℤ)) = 0 := by simp

-- Nonzero values on both graph points can cancel.
example : diagonalPeriod (id : Bool → Bool) (fun _ ↦ ())
    (fun q ↦ if q.1 then (1 : ℤ) else -1) = 0 := by
  simp [diagonalPeriod_apply]

-- In characteristic two the two-point multiplicity vanishes.
example : diagonalPeriod (fun _ : Bool ↦ ()) (fun _ ↦ ()) (fun _ ↦ (1 : ZMod 2)) = 0 := by
  simpa only [diagonalPeriod_const, Fintype.card_bool, nsmul_one] using ZMod.natCast_self 2

end TauCeti
