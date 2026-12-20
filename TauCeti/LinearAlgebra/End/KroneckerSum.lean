/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-!
# Kronecker sums on functions on a product

The Kronecker sum of two operators acts on functions on a product by adding their actions
along the two coordinates. `Module.End.or_of_kroneckerSum_single_apply_ne_zero` shows that a
nonzero entry can change at most one coordinate.

Over a commutative ring, when the first index type is finite,
`Module.End.kroneckerSum_mul_sub_mul` identifies the commutator of two such sums with the
Kronecker sum of the commutators. This lets one combine operator relations on the factors.
-/

public section

namespace Module.End

variable {K α β : Type*}

section Semiring

variable [Semiring K] (U : Module.End K (α → K)) (V : Module.End K (β → K))

/-- The Kronecker sum acts by `U` in the first coordinate and by `V` in the second, adding
the two outputs. For finite index types over a commutative semiring this is `U ⊗ 1 + 1 ⊗ V`. -/
def kroneckerSum : Module.End K (α × β → K) :=
  LinearMap.pi fun p ↦
    LinearMap.proj p.1 ∘ₗ U ∘ₗ LinearMap.funLeft K K (fun a ↦ (a, p.2)) +
    LinearMap.proj p.2 ∘ₗ V ∘ₗ LinearMap.funLeft K K (fun b ↦ (p.1, b))

-- Give the single-coordinate rule and generic linear map rules such as `map_zero` priority.
/-- Evaluate a Kronecker sum by applying the operators to the two slices through a point. -/
@[simp low]
theorem kroneckerSum_apply (f : α × β → K) (p : α × β) :
    U.kroneckerSum V f p =
      U (fun a ↦ f (a, p.2)) p.1 + V (fun b ↦ f (p.1, b)) p.2 := by
  simp [kroneckerSum, funext (LinearMap.funLeft_apply K K (fun a ↦ (a, p.2)) f),
    funext (LinearMap.funLeft_apply K K (fun b ↦ (p.1, b)) f)]

/-- On a single input coordinate, each summand fixes the other coordinate. -/
@[simp]
theorem kroneckerSum_single_apply [DecidableEq α] [DecidableEq β] (p q : α × β) (c : K) :
    U.kroneckerSum V (Pi.single p c) q =
      (if q.2 = p.2 then U (Pi.single p.1 c) q.1 else 0) +
      (if q.1 = p.1 then V (Pi.single p.2 c) q.2 else 0) := by
  by_cases ha : q.1 = p.1 <;> by_cases hb : q.2 = p.2 <;>
    simp [kroneckerSum_apply, Pi.single_apply, funext (Pi.single_apply p.1 c),
      funext (Pi.single_apply p.2 c), Prod.ext_iff, ha, hb, ← Pi.zero_def]

variable {U V}

/-- A nonzero entry of a Kronecker sum comes from a summand fixing the other coordinate. -/
theorem or_of_kroneckerSum_single_apply_ne_zero [DecidableEq α] [DecidableEq β]
    {a a' : α} {b b' : β}
    (h : U.kroneckerSum V (Pi.single (a, b) 1) (a', b') ≠ 0) :
    (b' = b ∧ U (Pi.single a 1) a' ≠ 0) ∨ (a' = a ∧ V (Pi.single b 1) b' ≠ 0) := by
  rw [kroneckerSum_single_apply] at h
  rw [← ite_ne_right_iff, ← ite_ne_right_iff]
  exact not_or_of_imp fun h₁ h₂ ↦ h (by rw [h₁, h₂, zero_add])

end Semiring

variable [Finite α]

/-- Over a commutative semiring, applying two operators in different coordinates commutes
when the first index type is finite. -/
theorem apply_fst_apply_snd_comm [CommSemiring K] (U : Module.End K (α → K))
    (V : Module.End K (β → K)) (f : α × β → K) (a : α) (b : β) :
    U (fun i ↦ V (fun j ↦ f (i, j)) b) a = V (fun j ↦ U (fun i ↦ f (i, j)) a) b := by
  classical
  cases nonempty_fintype α
  -- Expand the first coordinate using row `a` of `U` and pass the finite sum through `V`.
  let w := fun i ↦ U (fun j ↦ if i = j then 1 else 0) a
  calc
    _ = V (∑ i, w i • fun j ↦ f (i, j)) b := by
      rw [LinearMap.pi_apply_eq_sum_univ U, map_sum]
      simp [w, mul_comm]
    _ = _ := by
      refine congrFun (congrArg V (funext fun j ↦ ?_)) b
      rw [LinearMap.pi_apply_eq_sum_univ U]
      simp [w, mul_comm]

/-- When the first index type is finite, the commutator of Kronecker sums over a commutative
ring is the Kronecker sum of the commutators. -/
theorem kroneckerSum_mul_sub_mul [CommRing K] (U D : Module.End K (α → K))
    (V E : Module.End K (β → K)) :
    U.kroneckerSum V * D.kroneckerSum E - D.kroneckerSum E * U.kroneckerSum V =
      (U * D - D * U).kroneckerSum (V * E - E * V) := by
  ext f p
  simp only [LinearMap.sub_apply, Pi.sub_apply, mul_apply_eq_comp, kroneckerSum_apply, ← Pi.add_def,
    map_add, Pi.add_apply]
  rw [U.apply_fst_apply_snd_comm E f, D.apply_fst_apply_snd_comm V f]
  abel

end Module.End
