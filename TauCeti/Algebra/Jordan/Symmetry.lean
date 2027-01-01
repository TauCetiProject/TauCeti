/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.AutomorphismGroup
public import TauCeti.Algebra.Jordan.FundamentalFormula
import TauCeti.Algebra.Group.Action.Basic
import TauCeti.Algebra.Ring.Hom
import Mathlib.Tactic.LinearCombination

/-!
# Exchanging idempotents by a Jordan symmetry

In a unital commutative Jordan algebra without 2-torsion, an element `u` with square one gives
an involutive automorphism `Q(u)` by the quadratic representation. This follows from
`Q(Q(u)x) = Q(u) Q(x) Q(u)` of `TauCeti.Jordan.fundamentalFormula` by evaluating at the unit
and polarizing. See Faraut and Korányi, *Analysis on Symmetric Cones*, §II.3.

Suppose two idempotents satisfy `Q(p)q = a² p` and `Q(q)p = a² q` with `a` and `1 + a` units
in the scalar ring. Then a single symmetry exchanges them. Write `s = p + q - 1`. On the
two idempotents `s²` acts as `a²`, but `s/a` need not square to the unit of the whole algebra.
Adding `(s² - a² 1) / (a (1 + a))` corrects its square while preserving the required action.
This argument applies in particular to the exceptional Jordan algebra.
-/

public section

namespace TauCeti.Jordan

section Symmetry

variable (R : Type*) [CommSemiring R] {J : Type*} [NonAssocCommRing J] [IsCommJordan J]
  [Module R J] [SMulCommClass R J J] (h₂ : IsSMulRegular J (2 : ℕ)) {u : J}

include h₂ in
/-- The quadratic representation of an element of square one is an involution. -/
theorem involutive_quadratic (hu : u * u = 1) : Function.Involutive (quadratic R u) := by
  have h := fundamentalFormula R h₂ u 1
  rw [quadratic_apply_one, hu, quadratic_one] at h
  intro x
  simpa only [LinearMap.comp_apply, one_apply_eq_self] using (LinearMap.congr_fun h x).symm

include h₂ in
/-- The quadratic representation of an element of square one preserves products. -/
theorem quadratic_apply_mul_of_mul_self_eq_one (hu : u * u = 1) (x y : J) :
    quadratic R u (x * y) = quadratic R u x * quadratic R u y := by
  refine AddHomClass.map_mul_of_map_mul_self _ h₂ (fun z ↦ ?_) x y
  have h := LinearMap.congr_fun (fundamentalFormula R h₂ u z) 1
  simpa only [LinearMap.comp_apply, quadratic_apply_one, hu] using h.symm

/-- The automorphism induced by a symmetry `u` of a Jordan algebra. -/
def symmetry (hu : u * u = 1) : automorphismGroup R J :=
  ⟨LinearEquiv.ofInvolutive _ (involutive_quadratic R h₂ hu),
    mem_automorphismGroup_iff_map_mul.mpr (quadratic_apply_mul_of_mul_self_eq_one R h₂ hu)⟩

/-- A symmetry acts by its quadratic representation. -/
@[simp]
theorem symmetry_apply (hu : u * u = 1) (x : J) :
    (symmetry R h₂ hu : J ≃ₗ[R] J) x = quadratic R u x :=
  (rfl)

/-- The automorphism induced by a symmetry squares to the identity. -/
@[simp]
theorem symmetry_mul_self (hu : u * u = 1) :
    symmetry R h₂ hu * symmetry R h₂ hu = 1 := by
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, symmetry_apply, Subgroup.coe_one,
    one_apply_eq_self]
  exact involutive_quadratic R h₂ hu x

end Symmetry

section Exchange

variable {K J : Type*} [CommRing K] [NonAssocCommRing J]
  [Module K J] [SMulCommClass K J J] {p q : J} {a : K}

attribute [local instance] IsScalarTower.of_commMagma

-- For s = p + q - 1, the error s² - a² annihilates both idempotents.
private theorem _root_.IsIdempotentElem.sub_smul_one_mul_eq_zero (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpq : quadratic K p q = a ^ 2 • p) :
    ((p + q - 1) * (p + q - 1) - a ^ 2 • (1 : J)) * p = 0 := by
  rw [quadratic_apply, hp.eq] at hpq
  simp only [sub_mul, mul_sub, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc,
    hp.eq, hq.eq, mul_comm q p, mul_comm (p * q) p]
  linear_combination (norm := module) hpq

variable [IsCommJordan J]

-- The correction term c = s² - a² satisfies s c = -c. It changes s/a into a symmetry
-- without changing its action on p or s p.
private theorem correction_mul (s x : J) (t : K) :
    (s * s - t • (1 : J)) * (s * x) = s * ((s * s - t • (1 : J)) * x) := by
  simp only [sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm,
    IsJordan.lmul_lmul_comm_lmul]

private theorem exchange_mul_self {s c : J}
    (hc : c = s * s - a ^ 2 • (1 : J)) (hsc : s * c = -c) :
    ((1 + a) • s + c) * ((1 + a) • s + c) = (a * (1 + a)) ^ 2 • (1 : J) := by
  have hcc : c * c = (1 - a ^ 2) • c := by
    calc
      c * c = c * (s * s - a ^ 2 • (1 : J)) := congrArg (c * ·) hc
      _ = _ := by
        have hcomm : c * (s * s) = s * (c * s) := by rw [hc, correction_mul]
        simp only [mul_sub, hcomm, mul_comm c s, hsc, mul_neg, mul_smul_comm, mul_one]
        module
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm c s, hsc, hcc]
  linear_combination (norm := module) -((1 + a) ^ 2) • hc

/-- If `Q(p)q = a² p` and `Q(q)p = a² q` for idempotents `p` and `q`, with `a` and `1 + a` units,
there is an element `u` of square one with `Q(u)p = q`. This needs no cancellation of `2`. -/
theorem _root_.IsIdempotentElem.exists_mul_self_eq_one_and_quadratic_apply_eq
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hpq : quadratic K p q = a ^ 2 • p)
    (hqp : quadratic K q p = a ^ 2 • q) (hd : IsUnit (a * (1 + a))) :
    ∃ u : J, u * u = 1 ∧ quadratic K u p = q := by
  let s := p + q - 1
  let c := s * s - a ^ 2 • (1 : J)
  have hcp : c * p = 0 := hp.sub_smul_one_mul_eq_zero hq hpq
  have hcq : c * q = 0 := by
    simpa only [add_comm q p] using hq.sub_smul_one_mul_eq_zero hp hqp
  have hsc : s * c = -c := by
    rw [mul_comm s c]
    dsimp only [s]
    simp only [mul_sub, mul_add, hcp, hcq, mul_one, add_zero, zero_sub]
  have hcs : c * (s * p) = 0 := by
    rw [correction_mul, hcp, mul_zero]
  have hsp : s * p = p * q := by
    simp only [s, sub_mul, add_mul, hp.eq, mul_comm q p, one_mul, add_sub_cancel_left]
  have hspq : (2 : K) • (s * (s * p)) = a ^ 2 • (p + q) := by
    rw [hsp]
    rw [quadratic_apply, hp.eq] at hpq
    rw [quadratic_apply, hq.eq, mul_comm q p] at hqp
    simp only [s, sub_mul, add_mul, one_mul]
    linear_combination (norm := module) hpq + hqp
  let v := (1 + a) • s + c
  have hv : v * v = (a * (1 + a)) ^ 2 • (1 : J) := exchange_mul_self rfl hsc
  have hvp : quadratic K v p = (a * (1 + a)) ^ 2 • q := by
    rw [quadratic_apply, hv]
    simp only [v, add_mul, smul_mul_assoc, hcp, add_zero, mul_smul_comm, hcs, one_mul]
    linear_combination (norm := module) (1 + a) ^ 2 • hspq
  obtain ⟨_⟩ := hd.nonempty_invertible
  refine ⟨⅟(a * (1 + a)) • v, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, hv]
    rw [← mul_smul, ← sq, ← invOf_pow, invOf_smul_smul]
  · rw [quadratic_smul, LinearMap.smul_apply, hvp, ← invOf_pow, invOf_smul_smul]

end Exchange

end TauCeti.Jordan
