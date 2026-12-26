/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Flat.Localization
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.RingTheory.LaurentSeries.Transcendence

/-!
# Detecting transcendence by a pole on a curve

Let `A` be a finite type algebra over an algebraically closed field `k`. A regular function on
`Spec A` is transcendental over `k` exactly when it has a pole along some branch with values in
`k((t))`. This allows one to find a branch at infinity of an affine variety by specifying a
coordinate taking infinitely many values.

The generic fibre of a transcendental function is a nonempty affine scheme of finite type
over `k(X)`. Its closed points give function fields of one variable, in which we can take a
Laurent expansion at a pole (Stichtenoth, *Algebraic Function Fields and Codes*, Corollary 1.1.20).
-/

public section

open Polynomial TensorProduct

namespace TauCeti

variable {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- An element of a finite type algebra over an algebraically closed field is transcendental
precisely when some algebra map to Laurent series sends it to a series of negative order. -/
theorem transcendental_iff_exists_algHom_order_neg {a : A} :
    Transcendental k a ↔ ∃ φ : A →ₐ[k] LaurentSeries k, (φ a).order < 0 := by
  refine ⟨fun ha ↦ ?_, fun ⟨φ, hφ⟩ h ↦
    LaurentSeries.transcendental_of_order_ne_zero hφ.ne (h.algHom φ)⟩
  -- The generic fibre is nonzero by flatness of the fraction field.
  let : Algebra k[X] A := (aeval a).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((aeval a).commutes c).symm
  have : Algebra.FiniteType k[X] A := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] A
  let B := RatFunc k ⊗[k[X]] A
  have hinj : Function.Injective (algebraMap k[X] A) := transcendental_iff_injective.mp ha
  have : Module.Flat k[X] (RatFunc k) := IsLocalization.flat _ (nonZeroDivisors k[X])
  have : Nontrivial B :=
    (Algebra.TensorProduct.includeLeft_injective (S := RatFunc k) (A := RatFunc k) hinj).nontrivial
  -- A closed point of the generic fibre retains the transcendence of the parameter.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let F := B ⧸ m
  let : Field F := Ideal.Quotient.field m
  have : Module.Finite (RatFunc k) F := finite_of_finite_type_of_isJacobsonRing (RatFunc k) F
  have hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
  let g : A →ₐ[k[X]] F := (Ideal.Quotient.mkₐ k[X] m).comp Algebra.TensorProduct.includeRight
  have hg : Transcendental k (g a) := by
    have hX : algebraMap k[X] A X = a := aeval_X a
    rw [← hX, g.commutes, IsScalarTower.algebraMap_apply k[X] (RatFunc k) F, RatFunc.algebraMap_X]
    exact (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).mpr
      RatFunc.transcendental_X
  -- Expand at a pole. Its leading coefficient witnesses a negative exponent.
  obtain ⟨P, hP⟩ := Place.exists_ord_neg hF hg
  obtain ⟨t, -, ht⟩ := P.exists_ne_zero_ord_eq 1
  have hdeg := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  refine ⟨(P.laurentSeriesExpansion hdeg ht).comp (g.restrictScalars k), ?_⟩
  have hc := P.laurentCoeff_ord_ne_zero hdeg ht hg.ne_zero
  rw [Place.laurentCoeff_apply] at hc
  exact (HahnSeries.order_le_of_coeff_ne_zero hc).trans_lt hP

end TauCeti
