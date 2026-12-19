/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Transcendental
public import Mathlib.RingTheory.Polynomial.Content
public import TauCeti.Algebra.Polynomial.Bivariate.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.ContentIdeal

/-!
# Primitive polynomial relations and algebraic specialization

If `y` is algebraic over `k(x)` for a field `k`, clearing coefficient denominators and removing
the content gives a primitive relation `P(x, y) = 0`
with `P ∈ k[X][Y]`. Primitivity ensures that specializing `X` at any scalar leaves a nonzero
polynomial in `Y`, even at a zero of the denominators of the original relation.
If the specialized inner value is algebraic over `k`, every root of the resulting polynomial
is algebraic over `k` as well.
-/

public noncomputable section

open Polynomial
open scoped IntermediateField Polynomial.Bivariate

/-- Algebraicity over `k(x)` gives a primitive bivariate polynomial relation. Consequently no
scalar specialization of its inner variable is the zero polynomial. -/
theorem IsAlgebraic.exists_isPrimitive_aevalAeval_eq_zero
    {k F : Type*} [Field k] [Field F] [Algebra k F] {x y : F}
    (hy : IsAlgebraic k⟮x⟯ y) :
    ∃ P : k[X][Y], P.IsPrimitive ∧ aevalAeval x y P = 0 := by
  by_cases hx : IsAlgebraic k x
  · have : Algebra.IsAlgebraic k k⟮x⟯ := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
    have hy' := hy.restrictScalars k
    refine ⟨(minpoly k y).map (C : k →+* k[X]),
      ((minpoly.monic hy'.isIntegral).map _).isPrimitive, ?_⟩
    have hC : (Polynomial.aeval x).toRingHom.comp (C : k →+* k[X]) = algebraMap k F := by
      ext c
      simp
    simpa only [aevalAeval_eq_eval₂, eval₂_map, hC, aeval_def] using minpoly.aeval k y
  have hx' : Transcendental k x := not_isAlgebraic_iff.mp hx
  let := Classical.arbitrary (NormalizedGCDMonoid k[X])
  let : Algebra k[X] k⟮x⟯ := (Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x)).toAlgebra
  let : Algebra k[X] F := (Polynomial.aeval x).toAlgebra
  have : IsScalarTower k[X] k⟮x⟯ F := .of_algebraMap_eq fun p ↦
    Polynomial.aeval_algHom_apply (k⟮x⟯).val (IntermediateField.AdjoinSimple.gen k x) p
  have : IsFractionRing k[X] k⟮x⟯ := hx'.isFractionRing_adjoin_simple
  obtain ⟨P, hP, hPy⟩ := (IsFractionRing.isAlgebraic_iff k[X] k⟮x⟯ F).mpr hy
  have hrel : aevalAeval x y P = 0 := by
    simpa only [aeval_def, aevalAeval_eq_eval₂, RingHom.algebraMap_toAlgebra] using hPy
  refine ⟨P.primPart, P.isPrimitive_primPart, ?_⟩
  have hc : Polynomial.aeval x P.content ≠ 0 :=
    fun h ↦ hP (content_eq_zero_iff.mp
      (transcendental_iff.mp hx' P.content h))
  have h := hrel
  rw [P.eq_C_content_mul_primPart, map_mul, aevalAeval_C] at h
  exact (mul_eq_zero.mp h).resolve_left hc

/-- In a primitive bivariate relation over a field, algebraicity of the inner value implies
algebraicity of the outer value. -/
theorem Polynomial.IsPrimitive.isAlgebraic_of_aevalAeval_eq_zero
    {k K : Type*} [Field k] [Field K] [Algebra k K] {P : k[X][Y]} (hP : P.IsPrimitive)
    {w z : K} (h : aevalAeval w z P = 0) (hw : IsAlgebraic k w) : IsAlgebraic k z := by
  let Q : Polynomial k⟮w⟯ := P.map (aeval (IntermediateField.AdjoinSimple.gen k w)).toRingHom
  have hQ : Q ≠ 0 := by
    intro h0
    have h := P.contentIdeal_map_eq_map_contentIdeal
      (aeval (IntermediateField.AdjoinSimple.gen k w)).toRingHom
    dsimp only [Q] at h0
    rw [h0, contentIdeal_zero, (isPrimitive_iff_contentIdeal_eq_top P).mp hP,
      Ideal.map_top] at h
    exact bot_ne_top h
  have hroot : aeval z Q = 0 := by
    simpa only [Q, aeval_map_aeval, IntermediateField.algebraMap_apply,
      IntermediateField.AdjoinSimple.coe_gen] using h
  have : Algebra.IsAlgebraic k k⟮w⟯ := IntermediateField.isAlgebraic_adjoin_simple hw.isIntegral
  have hz : IsAlgebraic k⟮w⟯ z := ⟨Q, hQ, hroot⟩
  exact hz.restrictScalars k
