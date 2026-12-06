/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.BaseChange
public import TauCeti.Algebra.BrauerGroup.Quaternion
public import TauCeti.Algebra.Order.Ring.Ordering.RealClosure
import Mathlib.FieldTheory.IsRealClosed.Real

/-! # Brauer classes vanishing at an ordering

A Brauer class `β` of a field `K` *vanishes at an ordering `P`* of `K` when it becomes trivial
over every real closure of `K` at `P` (`TauCeti.OrderingSpace.IsRealClosure`). The Brauer group of
a real closed field has order two, so this is the vanishing of the local invariant of `β` at `P`.
A class vanishing at every ordering is one that dies under every homomorphism from `K` to a real
closed field (`BrauerGroup.forall_vanishesAt_iff`): a real closed field over `K` contains the real
closure of `K` formed by its elements algebraic over `K`. For the function field of a real surface
this is the hypothesis under which period equals index.

## Main definitions

* `BrauerGroup.VanishesAt β P`: `β` becomes trivial over every real closure of `K` at `P`.

## Main results

* `BrauerGroup.vanishesAt_one`, `BrauerGroup.VanishesAt.mul`, `BrauerGroup.VanishesAt.inv` and
  `BrauerGroup.VanishesAt.pow`: the classes vanishing at `P` are closed under the group
  operations.
* `BrauerGroup.forall_vanishesAt_iff`: a class vanishes at every ordering of `K` exactly when it
  becomes trivial over every real closed field with a `K`-algebra structure.
* `BrauerGroup.forall_vanishesAt_of_not_isSemireal`: over a nonreal field every class vanishes at
  every ordering, as there are none.
* `BrauerGroup.not_vanishesAt_quaternion`: the class of Hamilton's quaternions does not vanish at
  the ordering of `ℝ`.

## References

* O. Benoist, *The period-index problem for real surfaces*, Publ. Math. IHÉS 130 (2019), §0.2
  and §6.4.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), §1.3.
-/

public section

universe u

namespace BrauerGroup

open TauCeti
open TauCeti.BrauerGroup (baseChange baseChange_comp)

variable {K : Type u} [Field K]

/-- A Brauer class `β` of `K` **vanishes at the ordering `P`** when it becomes trivial over every
real closure of `K` at `P`. -/
def VanishesAt (β : BrauerGroup.{u, u} K) (P : OrderingSpace K) : Prop :=
  ∀ (R : Type u) [Field R] [Algebra K R], P.IsRealClosure R → baseChange K R β = 1

variable {β γ : BrauerGroup.{u, u} K} {P : OrderingSpace K}

/-- Unfolds `BrauerGroup.VanishesAt`. -/
theorem vanishesAt_iff :
    β.VanishesAt P ↔
      ∀ (R : Type u) [Field R] [Algebra K R], P.IsRealClosure R → baseChange K R β = 1 :=
  Iff.rfl

/-- A class vanishing at `P` becomes trivial over a real closure of `K` at `P`. -/
theorem VanishesAt.baseChange_eq_one (hβ : β.VanishesAt P) {R : Type u} [Field R] [Algebra K R]
    (h : P.IsRealClosure R) : baseChange K R β = 1 :=
  hβ R h

/-- The trivial class vanishes at every ordering. -/
@[simp] theorem vanishesAt_one (P : OrderingSpace K) : (1 : BrauerGroup.{u, u} K).VanishesAt P :=
  fun _ _ _ _ ↦ map_one _

theorem VanishesAt.mul (hβ : β.VanishesAt P) (hγ : γ.VanishesAt P) : (β * γ).VanishesAt P :=
  fun R _ _ h ↦ by rw [map_mul, hβ R h, hγ R h, one_mul]

theorem VanishesAt.inv (hβ : β.VanishesAt P) : β⁻¹.VanishesAt P :=
  fun R _ _ h ↦ by rw [map_inv, hβ R h, inv_one]

theorem VanishesAt.pow (hβ : β.VanishesAt P) (n : ℕ) : (β ^ n).VanishesAt P :=
  fun R _ _ h ↦ by rw [map_pow, hβ R h, one_pow]

/-- **Vanishing at all real closures.** A Brauer class vanishes at every ordering of `K` exactly
when it becomes trivial over every real closed field with a `K`-algebra structure. A real closed
field `S` over `K` contains the relative algebraic closure of `K`, which is a real closure of `K`
at the restriction of the ordering of `S`
(`TauCeti.OrderingSpace.isRealClosure_algebraicClosure`). -/
theorem forall_vanishesAt_iff :
    (∀ P : OrderingSpace K, β.VanishesAt P) ↔
      ∀ (S : Type u) [Field S] [IsRealClosed S] [Algebra K S], baseChange K S β = 1 := by
  refine ⟨fun hβ S _ _ _ ↦ ?_, fun hβ P R _ _ h ↦ ?_⟩
  · have h := OrderingSpace.isRealClosure_algebraicClosure (F := K) S default
    rw [← baseChange_comp K (algebraicClosure K S) S, MonoidHom.comp_apply,
      hβ _ _ h, map_one]
  · have := h.isRealClosed
    exact hβ R

/-- Over a nonreal field, in which `-1` is a sum of squares, every Brauer class vanishes at every
ordering, since there is none. -/
theorem forall_vanishesAt_of_not_isSemireal (hK : ¬ IsSemireal K) (β : BrauerGroup.{u, u} K)
    (P : OrderingSpace K) : β.VanishesAt P :=
  ((OrderingSpace.isEmpty_iff_not_isSemireal.mpr hK).false P).elim

open scoped Quaternion in
/-- The Brauer class of Hamilton's quaternions does not vanish at the ordering of `ℝ`: `ℝ` is a
real closure of itself, over which the class is not trivial. -/
theorem not_vanishesAt_quaternion (P : OrderingSpace ℝ) :
    ¬ (TauCeti.BrauerGroup.mk (CSA.of ℝ ℍ[ℝ])).VanishesAt P := fun h ↦
  Quaternion.mk_ne_one <| by
    simpa using h.baseChange_eq_one (OrderingSpace.isRealClosure_self P)

end BrauerGroup
