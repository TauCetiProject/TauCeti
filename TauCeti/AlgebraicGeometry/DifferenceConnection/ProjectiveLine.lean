/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling.FunctionField

/-!
# Rational `q`-difference connections on the projective line

Over a field `K` (for example `K = ℂ`), the automorphism `projectiveLine.qShift K q` (`z ↦ q z`)
induces on `k(ℙ¹_K) ≃ₐ[K] K(X)` the rescaling `TauCeti.RatFunc.rescale q : K(X) ≃ₐ[K] K(X)`
(`projectiveLine.functionFieldEquiv_intertwines_qShift`). Composing
`RationalDifferenceConnection.genericFiberEquivalence` with scalar extension along
`functionFieldEquiv K` yields an equivalence `projectiveLine.qDifferenceEquivalence` from rational
`q`-difference connections on `(ℙ¹_K, z ↦ q z)` to finite-dimensional `q`-difference modules over
`K(X)`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

section Equivalence

variable (K : Type u) [Field K]

/-- **Generic fiber equivalence for `q`-difference connections on `ℙ¹_K`.** Rational difference
connections with rational horizontal morphisms on `(ℙ¹_K, z ↦ q z)` (in particular for `K = ℂ`)
are equivalent to finite-dimensional `q`-difference modules over `(K(X), z ↦ q z)`. -/
def qDifferenceEquivalence (q : Kˣ) :
    RationalDifferenceConnection.WithRationalHom (qShift K q) ≌
      (FrobeniusModuleCat.isFiniteProjective
        (TauCeti.RatFunc.rescale q).toRingHom).FullSubcategory :=
  (RationalDifferenceConnection.genericFiberEquivalence (qShift K q)).trans
    (FrobeniusModuleCat.extendScalarsFiniteProjectiveEquivalence
      (functionFieldEquiv K).toRingEquiv (functionFieldEquiv_intertwines_qShift K q))

/-- The forward functor of `qDifferenceEquivalence` takes the generic fiber and transports scalars
along `functionFieldEquiv K`. -/
@[simp]
theorem qDifferenceEquivalence_functor (q : Kˣ) :
    (qDifferenceEquivalence K q).functor =
      RationalDifferenceConnection.genericFiberFunctor (qShift K q) ⋙
        FrobeniusModuleCat.extendScalarsFiniteProjective
          (functionFieldEquiv K).toRingEquiv.toRingHom
          (functionFieldEquiv_intertwines_qShift K q) := by
  rw [qDifferenceEquivalence, Equivalence.trans_functor,
    RationalDifferenceConnection.genericFiberEquivalence_functor,
    FrobeniusModuleCat.extendScalarsFiniteProjectiveEquivalence_functor]

/-- The quasi-inverse of `qDifferenceEquivalence` extends scalars back to `k(ℙ¹_K)` and applies
the trivial-bundle realization. -/
@[simp]
theorem qDifferenceEquivalence_inverse (q : Kˣ) :
    (qDifferenceEquivalence K q).inverse =
      FrobeniusModuleCat.extendScalarsFiniteProjective
          (functionFieldEquiv K).toRingEquiv.symm.toRingHom
          (RingHom.comp_symm_eq_symm_comp (σ := (functionFieldEquiv K).toRingEquiv)
            (τ := (functionFieldEquiv K).toRingEquiv)
            (functionFieldEquiv_intertwines_qShift K q).symm).symm ⋙
        (RationalDifferenceConnection.genericFiberEquivalence (qShift K q)).inverse := by
  rw [qDifferenceEquivalence, Equivalence.trans_inverse,
    FrobeniusModuleCat.extendScalarsFiniteProjectiveEquivalence_inverse]

end Equivalence

end

end TauCeti.AlgebraicGeometry.projectiveLine
