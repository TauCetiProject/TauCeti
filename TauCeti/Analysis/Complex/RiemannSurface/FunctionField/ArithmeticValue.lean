/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Holomorphic
public import TauCeti.FieldTheory.RatFunc.Polynomial.Relation
import Mathlib.RingTheory.Polynomial.ContentIdeal

/-!
# Algebraic values of meromorphic functions

Let `k` be a subfield of `ℂ`, and let `f` be algebraic over `k(g)` in the meromorphic function
field of a connected Riemann surface. At any point where
both functions are finite, algebraicity of the value of `g` over `k` implies algebraicity of
the value of `f` over `k`.

The polynomial relation is made primitive before specialization. Thus the conclusion also
holds at zeros of denominators of its original coefficients; excluding those points would
lose precisely the special values for which the result is useful.
-/

public noncomputable section

open Polynomial OnePoint
open scoped IntermediateField Polynomial.Bivariate Manifold

namespace TauCeti.RiemannSurface.MeromorphicFunction

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ConnectedSpace X]

/-- A primitive relation between two meromorphic functions specializes to an algebraic
relation between their finite values when the value of the inner variable is algebraic. -/
theorem isAlgebraic_of_isPrimitive_aevalAeval_eq_zero {k : Subfield ℂ}
    {f g : MeromorphicFunction X} {P : k[X][Y]} (hP : P.IsPrimitive)
    (hrel : aevalAeval g f P = 0) {x : X} {z w : ℂ}
    (hfx : f x = z) (hgx : g x = w) (hw : IsAlgebraic k w) : IsAlgebraic k z := by
  let A := holomorphicSubalgebra ({x} : Set X)
  let F : A := ⟨f, by simp [A, mem_holomorphicSubalgebra, hfx]⟩
  let G : A := ⟨g, by simp [A, mem_holomorphicSubalgebra, hgx]⟩
  let e := (evalFiniteOn (Set.mem_singleton x)).restrictScalars k
  have hrelA : aevalAeval G F P = 0 := by
    apply Subtype.val_injective
    exact (aevalAeval_algHom_apply (A.val.restrictScalars k) G F P).symm.trans hrel
  have hval : aevalAeval w z P = 0 := by
    have h := congrArg e hrelA
    rw [map_zero, ← aevalAeval_algHom_apply e] at h
    simpa only [e, AlgHom.restrictScalars_apply, evalFiniteOn_apply, F, G,
      finitePart_of_eq_coe hfx, finitePart_of_eq_coe hgx] using h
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
      IntermediateField.AdjoinSimple.coe_gen] using hval
  have : Algebra.IsAlgebraic k k⟮w⟯ := IntermediateField.isAlgebraic_adjoin_simple hw.isIntegral
  exact (show IsAlgebraic k⟮w⟯ z from ⟨Q, hQ, hroot⟩).restrictScalars k

/-- A finite value of a function algebraic over `k(g)` is algebraic over `k` whenever the
finite value of `g` is algebraic over `k`. -/
theorem isAlgebraic_of_isAlgebraic_adjoin {k : Subfield ℂ}
    {f g : MeromorphicFunction X} (hf : IsAlgebraic k⟮g⟯ f) {x : X} {z w : ℂ}
    (hfx : f x = z) (hgx : g x = w) (hw : IsAlgebraic k w) : IsAlgebraic k z := by
  obtain ⟨P, hP, hrel⟩ := hf.exists_isPrimitive_aevalAeval_eq_zero
  exact isAlgebraic_of_isPrimitive_aevalAeval_eq_zero hP hrel hfx hgx hw

end TauCeti.RiemannSurface.MeromorphicFunction
