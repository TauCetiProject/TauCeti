/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum
public import TauCeti.GroupTheory.SurfaceGroup.LowGenus
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass

/-!
# Explicit finite-order automorphisms of the torus group

The torus group `S⁺(1, 0)` is the free abelian group on the two handle generators `a` and `b`
(`TauCeti.SurfaceGroup.Orientable.torusEquiv`). Using the exchange relation between `a` and `b`
(`TauCeti.SurfaceGroup.Orientable.commute_torus_a_b`), this file constructs two explicit
finite-order automorphisms:

* `torusNeg`: the central involution `-I` (the hyperelliptic involution), sending both `a` and `b`
  to their inverses, of order two;
* `torusQuarterTurn`: the quarter turn `[[0, -1], [1, 0]]`, sending `a` to `b` and `b` to `a⁻¹`,
  of order four, with square `torusNeg`.

Both are orientation-preserving automorphisms of the torus group (determinant `+1`), and both lie
in `pureMappingClassAut 1 0 = ⊤`. These are explicit algebraic finite-order elements of the torus
mapping class group, matching the finite-order component of the Nielsen–Thurston classification.

## Main results

* `TauCeti.SurfaceGroup.Orientable.torusNeg`: the central involution of `S⁺(1, 0)`.
* `TauCeti.SurfaceGroup.Orientable.torusNeg_apply_a`, `torusNeg_apply_b`: its action on the
  generators.
* `TauCeti.SurfaceGroup.Orientable.torusNeg_sq`, `torusNeg_ne_one`, `orderOf_torusNeg`: it has
  order two.
* `TauCeti.SurfaceGroup.Orientable.torusQuarterTurn`: the quarter turn of `S⁺(1, 0)`.
* `TauCeti.SurfaceGroup.Orientable.torusQuarterTurn_apply_a`, `torusQuarterTurn_apply_b`: its
  action on the generators.
* `TauCeti.SurfaceGroup.Orientable.torusQuarterTurn_pow_two`,
  `torusQuarterTurn_pow_four`, `orderOf_torusQuarterTurn`: it has order four and square
  `torusNeg`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The central involution `-I` as an endomorphism of the torus group. -/
private def torusNegHom : Orientable 1 0 →* Orientable 1 0 :=
  lift (fun i => (a 1 0 i)⁻¹) (fun i => (b 1 0 i)⁻¹) Fin.elim0 <| by
    have hcomm : ∀ i : Fin 1, Commute ((a 1 0 i)⁻¹) ((b 1 0 i)⁻¹) := by
      intro i
      fin_cases i
      exact commute_torus_a_b.inv_left.inv_right
    simpa using orientableWord_of_commute hcomm Fin.elim0

private theorem torusNegHom_comp_self :
    torusNegHom.comp torusNegHom = MonoidHom.id _ := by
  apply Orientable.hom_ext
  · intro i
    fin_cases i
    simp [torusNegHom]
  · intro i
    fin_cases i
    simp [torusNegHom]
  · intro i
    exact i.elim0

/-- The central involution `-I` on `S⁺(1, 0) ≅ ℤ²`: it sends both handle generators to their
inverses. -/
noncomputable def torusNeg : MulAut (Orientable 1 0) :=
  MonoidHom.toMulEquiv torusNegHom torusNegHom torusNegHom_comp_self torusNegHom_comp_self

/-- The central involution sends the first torus generator to its inverse. -/
@[simp]
theorem torusNeg_apply_a : torusNeg (a 1 0 0) = (a 1 0 0)⁻¹ := by
  simp [torusNeg, torusNegHom]

/-- The central involution sends the second torus generator to its inverse. -/
@[simp]
theorem torusNeg_apply_b : torusNeg (b 1 0 0) = (b 1 0 0)⁻¹ := by
  simp [torusNeg, torusNegHom]

/-- The quarter turn `[[0, -1], [1, 0]]` as an endomorphism of the torus group. -/
private def torusQuarterTurnHom : Orientable 1 0 →* Orientable 1 0 :=
  lift (fun _ => b 1 0 0) (fun _ => (a 1 0 0)⁻¹) Fin.elim0 <| by
    have hcomm : ∀ _ : Fin 1, Commute (b 1 0 0) ((a 1 0 0)⁻¹) := fun _ =>
      commute_torus_a_b.symm.inv_right
    simpa using orientableWord_of_commute hcomm Fin.elim0

/-- The inverse quarter turn `[[0, 1], [-1, 0]]` as an endomorphism of the torus group. -/
private def torusQuarterTurnInvHom : Orientable 1 0 →* Orientable 1 0 :=
  lift (fun _ => (b 1 0 0)⁻¹) (fun _ => a 1 0 0) Fin.elim0 <| by
    have hcomm : ∀ _ : Fin 1, Commute ((b 1 0 0)⁻¹) (a 1 0 0) := fun _ =>
      commute_torus_a_b.symm.inv_left
    simpa using orientableWord_of_commute hcomm Fin.elim0

private theorem torusQuarterTurnHom_comp_inv :
    torusQuarterTurnHom.comp torusQuarterTurnInvHom = MonoidHom.id _ := by
  apply Orientable.hom_ext
  · intro i
    fin_cases i
    simp [torusQuarterTurnHom, torusQuarterTurnInvHom]
  · intro i
    fin_cases i
    simp [torusQuarterTurnHom, torusQuarterTurnInvHom]
  · intro i
    exact i.elim0

private theorem torusQuarterTurnInvHom_comp :
    torusQuarterTurnInvHom.comp torusQuarterTurnHom = MonoidHom.id _ := by
  apply Orientable.hom_ext
  · intro i
    fin_cases i
    simp [torusQuarterTurnHom, torusQuarterTurnInvHom]
  · intro i
    fin_cases i
    simp [torusQuarterTurnHom, torusQuarterTurnInvHom]
  · intro i
    exact i.elim0

/-- The quarter turn `[[0, -1], [1, 0]]` on `S⁺(1, 0) ≅ ℤ²`: it sends `a ↦ b` and `b ↦ a⁻¹`. -/
noncomputable def torusQuarterTurn : MulAut (Orientable 1 0) :=
  MonoidHom.toMulEquiv torusQuarterTurnHom torusQuarterTurnInvHom
    torusQuarterTurnInvHom_comp torusQuarterTurnHom_comp_inv

/-- The quarter turn sends the first torus generator to the second. -/
@[simp]
theorem torusQuarterTurn_apply_a : torusQuarterTurn (a 1 0 0) = b 1 0 0 := by
  simp [torusQuarterTurn, torusQuarterTurnHom]

/-- The quarter turn sends the second torus generator to the inverse of the first. -/
@[simp]
theorem torusQuarterTurn_apply_b : torusQuarterTurn (b 1 0 0) = (a 1 0 0)⁻¹ := by
  simp [torusQuarterTurn, torusQuarterTurnHom]

/-- The square of the quarter turn is the central involution. -/
theorem torusQuarterTurn_pow_two : torusQuarterTurn ^ 2 = torusNeg := by
  have h : (torusQuarterTurn ^ 2).toMonoidHom = torusNeg.toMonoidHom := by
    apply Orientable.hom_ext
    · intro i
      fin_cases i
      simp [pow_two, MulAut.mul_apply, torusQuarterTurn_apply_a, torusQuarterTurn_apply_b,
        torusNeg_apply_a]
    · intro i
      fin_cases i
      simp [pow_two, MulAut.mul_apply, torusQuarterTurn_apply_a, torusQuarterTurn_apply_b,
        torusNeg_apply_b]
    · intro i
      exact i.elim0
  apply MulEquiv.ext
  intro x
  exact congrArg (fun f : Orientable 1 0 →* Orientable 1 0 => f x) h

/-- The central involution squares to the identity. -/
theorem torusNeg_sq : torusNeg ^ 2 = 1 := by
  have h : (torusNeg ^ 2).toMonoidHom = (1 : MulAut (Orientable 1 0)).toMonoidHom := by
    apply Orientable.hom_ext
    · intro i
      fin_cases i
      simp [pow_two, MulAut.mul_apply, torusNeg_apply_a]
    · intro i
      fin_cases i
      simp [pow_two, MulAut.mul_apply, torusNeg_apply_b]
    · intro i
      exact i.elim0
  apply MulEquiv.ext
  intro x
  exact congrArg (fun f : Orientable 1 0 →* Orientable 1 0 => f x) h

/-- The central involution is not the identity. -/
theorem torusNeg_ne_one : torusNeg ≠ 1 := by
  intro h
  have ha : a 1 0 0 = (a 1 0 0)⁻¹ := by
    have h1 := congrArg (fun φ : MulAut (Orientable 1 0) => φ (a 1 0 0)) h
    simpa [torusNeg_apply_a] using h1.symm
  have ha' := congrArg torusEquiv ha
  rw [torusEquiv_a, map_inv, torusEquiv_a] at ha'
  have hcoord := congrArg (fun x : Multiplicative (Fin 2 → ℤ) =>
    (Multiplicative.toAdd x) 0) ha'
  simp [Pi.single] at hcoord

/-- The central involution has order two. -/
theorem orderOf_torusNeg : orderOf torusNeg = 2 :=
  orderOf_eq_prime_iff.mpr ⟨torusNeg_sq, torusNeg_ne_one⟩

/-- The quarter turn has fourth power one. -/
theorem torusQuarterTurn_pow_four : torusQuarterTurn ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, torusQuarterTurn_pow_two, torusNeg_sq]

/-- The quarter turn has order four. -/
theorem orderOf_torusQuarterTurn : orderOf torusQuarterTurn = 4 := by
  have h2 : ¬(torusQuarterTurn ^ (2 : ℕ) ^ (1 : ℕ) = 1) := by
    simpa [torusQuarterTurn_pow_two] using torusNeg_ne_one
  have h4 : torusQuarterTurn ^ (2 : ℕ) ^ (2 : ℕ) = 1 := by
    simpa using torusQuarterTurn_pow_four
  exact orderOf_eq_prime_pow h2 h4

end Orientable

end SurfaceGroup

end TauCeti
