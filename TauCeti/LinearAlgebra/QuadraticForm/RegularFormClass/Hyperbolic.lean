/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic

/-!
# The hyperbolic class in `RegularFormClass`

This module defines the regular-form isometry class `TauCeti.hyperbolicClass` of the hyperbolic
plane `⟨1, -1⟩` over a field in which two is invertible, computes its rank and form-class
identities, characterizes binary diagonal planes representing it, and proves the Witt splitting
step `TauCeti.exists_hyperbolicPlane_prod_equivalent` producing a diagonal complement
presentation.

## Main definitions

* `TauCeti.hyperbolicClass`: the isometry class of the hyperbolic plane.

## Main results

* `TauCeti.formClass_hyperbolicPlane`, `TauCeti.formClass_hyperbolicSum`: the regular-form
  classes of the hyperbolic plane and of `TauCeti.hyperbolicSum`.
* `TauCeti.RegularFormClass.mk_binary_eq_hyperbolicClass_iff`: the plane `⟨a, b⟩` is hyperbolic
  exactly when `-ab` is a square.
* `TauCeti.exists_hyperbolicPlane_prod_equivalent`: in characteristic not two, every
  finite-dimensional nondegenerate isotropic form splits off a hyperbolic plane and a diagonal
  complement presentation.
-/

public section

open QuadraticMap QuadraticForm

namespace TauCeti

universe u v

variable {K : Type u} [Field K] [Invertible (2 : K)]

section HyperbolicClass

/-- The diagonal presentation `⟨1, -1⟩` presents the hyperbolic plane. -/
@[simp]
theorem presentedForm_one_neg_one :
    presentedForm (⟨2, ![1, -1]⟩ : RegularFormPresentation K) = hyperbolicPlane K := by
  ext x
  rw [presentedForm_apply, hyperbolicPlane_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, Units.val_neg, one_mul,
    neg_mul]
  ring

/-- The isometry class of the hyperbolic plane `⟨1, -1⟩`.

As with `TauCeti.hyperbolicPlane`, the invertibility hypothesis is not used by the formula; it
confines the definition to characteristic not two, where `⟨1, -1⟩` is the hyperbolic plane. -/
public def hyperbolicClass (K : Type u) [Field K] [_i2 : Invertible (2 : K)] :
    RegularFormClass K :=
  Quotient.mk (regularFormSetoid K) ⟨2, ![1, -1]⟩

/-- The defining presentation of the hyperbolic class. -/
theorem hyperbolicClass_def :
    hyperbolicClass K = Quotient.mk (regularFormSetoid K) ⟨2, ![1, -1]⟩ := (rfl)

/-- The hyperbolic class has rank two. -/
@[simp]
theorem rank_hyperbolicClass : RegularFormClass.rank (hyperbolicClass K) = 2 := by
  rw [hyperbolicClass_def, RegularFormClass.rank_mk]

/-- The sum of `m` hyperbolic classes has rank `2 * m`. -/
theorem rank_nsmul_hyperbolicClass (m : ℕ) :
    RegularFormClass.rank (m • hyperbolicClass K) = 2 * m := by
  rw [RegularFormClass.rank_nsmul, rank_hyperbolicClass, mul_comm]

/-- The class of the hyperbolic plane, as a form, is the hyperbolic class. -/
@[simp]
theorem formClass_hyperbolicPlane :
    formClass (hyperbolicPlane K) nondegenerate_hyperbolicPlane = hyperbolicClass K := by
  rw [hyperbolicClass_def]
  refine formClass_mk _ _ _ ?_
  rw [presentedForm_one_neg_one]
  exact QuadraticMap.Equivalent.refl _

/-- Over a field of characteristic not two, `hyperbolicSum K j` has class
`j • hyperbolicClass K`. -/
@[simp]
theorem formClass_hyperbolicSum (j : ℕ) :
    formClass (hyperbolicSum K j) (nondegenerate_hyperbolicSum j) = j • hyperbolicClass K := by
  induction j with
  | zero =>
    rw [zero_nsmul, formClass_eq_zero_iff]
    exact Module.finrank_zero_of_subsingleton
  | succ j ih =>
    have hequiv : (hyperbolicSum K (j + 1)).Equivalent
        ((hyperbolicPlane K).prod (hyperbolicSum K j)) :=
      ⟨{ toLinearEquiv :=
          (QuadraticMap.IsometryEquiv.consPi
            fun _ : Fin (j + 1) ↦ hyperbolicPlane K).symm.toLinearEquiv
         map_app' x := by
          have h := (QuadraticMap.IsometryEquiv.consPi
            fun _ : Fin (j + 1) ↦ hyperbolicPlane K).symm.map_app x
          simpa only [LinearEquiv.toFun_eq_coe, QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
            QuadraticMap.prod_apply, QuadraticMap.pi_apply, hyperbolicSum_apply,
            hyperbolicPlane_apply] using h }⟩
    have heq :=
      (formClass_eq_iff (hyperbolicSum K (j + 1)) (nondegenerate_hyperbolicSum (j + 1))
        ((hyperbolicPlane K).prod (hyperbolicSum K j))
        (nondegenerate_hyperbolicPlane.prod (nondegenerate_hyperbolicSum j))).mpr hequiv
    rw [heq,
      formClass_prod _ nondegenerate_hyperbolicPlane _ (nondegenerate_hyperbolicSum j),
      formClass_hyperbolicPlane, ih, succ_nsmul']

/-- **Hyperbolicity of a diagonal plane.** The class of `⟨a, b⟩` is the hyperbolic class exactly
when `-ab` is a square. -/
@[simp]
theorem RegularFormClass.mk_binary_eq_hyperbolicClass_iff (a b : Kˣ) :
    Quotient.mk (regularFormSetoid K) ⟨2, ![a, b]⟩ = hyperbolicClass K ↔ IsSquare (-(a * b)) := by
  have hdisc : IsSquare (a * b * ((1 : Kˣ) * (-1))) ↔ IsSquare (-(a * b)) := by simp
  rw [hyperbolicClass_def, RegularFormClass.mk_eq_mk_iff, presentedForm_one_neg_one,
    presentedForm_two, ← hdisc]
  refine ⟨fun h ↦ ((equivalent_binary_iff a b 1 (-1)).mp (h.trans ?_)).1,
    equivalent_weightedSumSquares_hyperbolicPlane_of_isSquare⟩
  exact (equivalent_weightedSumSquares_hyperbolicPlane_of_isSquare ⟨1, by simp⟩).symm

end HyperbolicClass

/-- Over a field in which two is invertible, every finite-dimensional nondegenerate isotropic
quadratic form splits as the orthogonal sum of a hyperbolic plane and a nondegenerate diagonal
form. -/
theorem exists_hyperbolicPlane_prod_equivalent {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hiso : ¬Q.Anisotropic) :
    ∃ p : RegularFormPresentation K,
      Q.Equivalent ((hyperbolicPlane K).prod (presentedForm p)) := by
  obtain ⟨x, y, -, hxQ, hyQ, hxy⟩ :=
    exists_isotropic_pair_of_radical_eq_bot hQ.radical_eq_bot hiso
  obtain ⟨p, hp⟩ := exists_presentedForm_equivalent _
    (hQ.nondegenerate_restrict_orthogonal_span_pair hxQ hyQ hxy)
  exact ⟨p, (Q.equivalent_hyperbolicPlane_prod_restrict_orthogonal hxQ hyQ hxy).trans
    (QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hp)⟩

end TauCeti
