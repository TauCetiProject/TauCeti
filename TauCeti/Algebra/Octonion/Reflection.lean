/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import Mathlib.Tactic.LinearCombination

/-!
# Reflections in imaginary octonions

Left multiplication lifts the negative of a reflection of the imaginary submodule to
the full octonion algebra. The reflection identity only requires that the reflecting
vector have invertible norm. A product of `n` reflections lifts with sign `(-1)^n`.
Given an invertible lift, every linear lift of the same map is a scalar multiple of it.
-/

public section

namespace TauCeti.Octonion

variable {R : Type*} [CommRing R]

/-- Left multiplication by an imaginary octonion of invertible norm intertwines
multiplication by `x` with multiplication by its negative reflection. -/
theorem mul_mul_eq_neg_reflection_mul (u x : imaginary R)
    [Invertible ((normQuadraticForm R).restrict (imaginary R) u)] (y : Octonion R) :
    (u : Octonion R) * (x * y) =
      (↑(-QuadraticMap.reflection ((normQuadraticForm R).restrict (imaginary R)) u x) :
        Octonion R) * (u * y) := by
  have h := conj_mul_mul_add_conj_mul_mul (u : Octonion R) x y
  have hu := mem_imaginary_iff_conj_eq_neg.mp u.property
  rw [hu, mem_imaginary_iff_conj_eq_neg.mp x.property, neg_mul, neg_mul] at h
  have hsq := conj_mul_mul (u : Octonion R) y
  rw [hu, neg_mul, neg_eq_iff_eq_neg] at hsq
  have hp : QuadraticMap.polar ((normQuadraticForm R).restrict (imaginary R)) u x =
      QuadraticMap.polar (normQuadraticForm R) u x := by simp [QuadraticMap.polar]
  have hc (a : R) : (⅟((normQuadraticForm R).restrict (imaginary R) u) * a) *
      norm (u : Octonion R) = a := by
    rw [← normQuadraticForm_apply, ← QuadraticMap.restrict_apply (normQuadraticForm R)
      (imaginary R) u, mul_right_comm, invOf_mul_self, one_mul]
  simp only [QuadraticMap.reflection_apply, Submodule.coe_neg, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, neg_mul, sub_mul, smul_mul_assoc, hsq, smul_neg, smul_smul,
    hc, hp]
  linear_combination (norm := module) -h

/-- A product of `n` reflections in imaginary octonions of invertible norm lifts with
sign `(-1)^n` to a linear equivalence sending the unit to a vector of invertible norm. -/
theorem exists_lift_of_prod_reflections
    {l : List (QuadraticMap.orthogonalGroup ((normQuadraticForm R).restrict (imaginary R)))}
    (hl : ∀ r ∈ l, ∃ (u : imaginary R)
      (_ : Invertible ((normQuadraticForm R).restrict (imaginary R) u)),
      QuadraticMap.reflectionOrthogonal ((normQuadraticForm R).restrict (imaginary R)) u = r) :
    ∃ T : Octonion R ≃ₗ[R] Octonion R, IsUnit (norm (T 1)) ∧
      ∀ (x : imaginary R) (y : Octonion R),
        T (x * y) = (↑((-1 : R) ^ l.length • l.prod.val x) : Octonion R) * T y := by
  induction l with
  | nil => exact ⟨LinearEquiv.refl R _, by simp, by simp⟩
  | cons r l ih =>
    obtain ⟨u, hu, rfl⟩ := hl r (List.mem_cons_self ..)
    obtain ⟨T, ht, hT⟩ := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))
    have hn : IsUnit (norm (u : Octonion R)) :=
      by simpa using isUnit_of_invertible ((normQuadraticForm R).restrict (imaginary R) u)
    let := hn.invertible
    refine ⟨T.trans (mulLeftEquiv u), ?_, fun x y ↦ ?_⟩
    · rw [LinearEquiv.trans_apply, mulLeftEquiv_apply, norm_mul]
      exact hn.mul ht
    simp only [LinearEquiv.trans_apply, mulLeftEquiv_apply, hT, List.prod_cons, Subgroup.coe_mul,
      mul_apply_eq_comp, QuadraticMap.coe_reflectionOrthogonal]
    rw [mul_mul_eq_neg_reflection_mul u ((-1 : R) ^ l.length • l.prod.val x)]
    simp [pow_succ]

/-- If a linear equivalence intertwines left multiplication by each imaginary octonion
`x` with left multiplication by `f x`, every linear map doing so is a scalar multiple of it. -/
theorem exists_smul_of_lifts
    {T : Octonion R ≃ₗ[R] Octonion R} {U : Octonion R →ₗ[R] Octonion R}
    {f : imaginary R → imaginary R}
    (hT : ∀ (x : imaginary R) (y : Octonion R), T (x * y) = (f x : Octonion R) * T y)
    (hU : ∀ (x : imaginary R) (y : Octonion R), U (x * y) = (f x : Octonion R) * U y) :
    ∃ a : R, ∀ y, U y = a • T y := by
  obtain ⟨a, ha⟩ := (forall_map_mul_imaginary_eq_iff
    (T := T.symm.toLinearMap ∘ₗ U)).mp (fun x y ↦ by
      apply T.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        hU, hT])
  refine ⟨a, fun y ↦ ?_⟩
  simpa using congrArg T (LinearMap.congr_fun ha y)

end TauCeti.Octonion
