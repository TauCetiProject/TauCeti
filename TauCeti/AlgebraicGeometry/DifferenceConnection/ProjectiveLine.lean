/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Rational `q`-difference connections on the projective line

Scaling the first homogeneous coordinate by `q⁻¹` gives the automorphism `qShift R q` of
`ℙ¹_R`, which acts on the affine coordinate `z = X₁ / X₀` of the first polynomial chart as
`z ↦ q z`. Over a field `K` (for example `K = ℂ`), the identification
`projectiveLine.functionFieldEquiv K : k(ℙ¹_K) ≃ₐ[K] K(X)` intertwines the function-field
automorphism induced by `qShift K q` with `TauCeti.RatFunc.rescale q : K(X) ≃ₐ[K] K(X)`.
Composing `RationalDifferenceConnection.genericFiberEquivalence` with scalar extension along
`functionFieldEquiv K` yields an equivalence `projectiveLine.qDifferenceEquivalence` from rational
`q`-difference connections on `(ℙ¹_K, z ↦ q z)` to finite-dimensional `q`-difference modules over
`K(X)`.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

section QShift

variable (R : Type u) [CommRing R]

/-- The `q`-shift automorphism `z ↦ q z` on `ℙ¹_R`, realized as `scalingBy R q⁻¹` so that the
affine coordinate `X₁ / X₀` on the first polynomial chart is multiplied by `q`. -/
def qShift (q : Rˣ) : projectiveLine R ≅ projectiveLine R :=
  scalingBy R q⁻¹

/-- Shifting by `q = 1` is the identity automorphism. -/
@[simp]
theorem qShift_one : qShift R 1 = Iso.refl _ := by
  simp [qShift]

/-- Composition of `q`-shifts multiplies the parameters. -/
theorem qShift_mul (q₁ q₂ : Rˣ) :
    qShift R (q₁ * q₂) = qShift R q₂ ≪≫ qShift R q₁ := by
  simp [qShift, mul_inv_rev, scalingBy_mul]

/-- A `q`-shift is an automorphism over `Spec R`. -/
@[reassoc, simp]
theorem qShift_hom_over (q : Rˣ) :
    (qShift R q).hom ≫ (projectiveLine R ↘ Spec (.of R)) =
      (projectiveLine R ↘ Spec (.of R)) :=
  scalingBy_hom_over R q⁻¹

/-- On the first polynomial chart, `qShift R q` multiplies the affine coordinate by `q`. -/
theorem polynomialPoint_chartZero_comp_qShift {A : Type u} [CommRing A]
    (f : R →+* A) (a : A) (q : Rˣ) :
    polynomialPoint R f 0 a ≫ (qShift R q).hom =
      polynomialPoint R f 0 (f (q : R) * a) := by
  simpa [qShift] using polynomialPoint_chartZero_comp_scalingBy R f a q⁻¹

end QShift

section Equivalence

variable (K : Type u) [Field K]

/-- `functionFieldEquiv K` intertwines the function-field endomorphism of `qShift K q` with
`TauCeti.RatFunc.rescale q`. -/
theorem functionFieldEquiv_intertwines_qShift (q : Kˣ) :
    (functionFieldEquiv K).toRingHom.comp (qShift K q).hom.functionFieldMap.hom =
      (TauCeti.RatFunc.rescale q).toRingHom.comp (functionFieldEquiv K).toRingHom := by
  simpa [qShift] using functionFieldEquiv_scalingBy_functionFieldMap K q⁻¹

/-- Evaluation of `(qShift K q).hom.functionFieldMap` under `functionFieldEquiv K`. -/
@[simp]
theorem functionFieldEquiv_qShift_functionFieldMap (q : Kˣ)
    (x : (projectiveLine K).functionField) :
    functionFieldEquiv K ((qShift K q).hom.functionFieldMap x) =
      TauCeti.RatFunc.rescale q (functionFieldEquiv K x) :=
  congrArg (fun φ : (projectiveLine K).functionField →+* RatFunc K ↦ φ x)
    (functionFieldEquiv_intertwines_qShift K q)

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
