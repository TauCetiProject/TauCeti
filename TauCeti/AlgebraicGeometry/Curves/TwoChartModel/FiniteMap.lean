/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AlgHom
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve

/-!
# Finite morphisms between two-chart models

An extension of algebraic function fields induces a morphism of their two-chart models. When the
chosen parameters are transcendental over the base field, both two-chart models are proper integral
curves over `k`, and any dominant `k`-morphism between them is finite
(`AlgebraicGeometry.Scheme.IsCurveOver.isFinite_of_isDominant`).

This gives the global finiteness assertion for the normalization morphism (`isFinite_map`, and
`isFinite_homOfAlgHom` for arbitrary choices of transcendental parameters). It applies to
inseparable extensions as well.

See Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section III.2 and
Appendix B.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

section Map

variable {k F F' : Type u} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']

/-- The morphism of two-chart models induced by a finite function-field extension is finite.
This includes inseparable extensions. -/
theorem isFinite_map (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    {x : F} (hx : x ≠ 0) {x' : F'} (hx' : x' ≠ 0)
    (h : algebraMap F F' x = x') (hxt : Transcendental k x) :
    IsFinite (map hF hF' hx hx' h) := by
  have hx't : Transcendental k x' := by
    rw [← h]
    exact (transcendental_algebraMap_iff (algebraMap F F').injective).mpr hxt
  have := isCurveOver (hF := hF) (hx := hx) hxt
  have := isCurveOver (hF := hF') (hx := hx') hx't
  exact _root_.AlgebraicGeometry.Scheme.IsCurveOver.isFinite_of_isDominant k
    (map hF hF' hx hx' h)

end Map

section HomOfAlgHom

variable {k F F' : Type u} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

/-- The morphism of two-chart models induced by a `k`-algebra homomorphism `φ : F →ₐ[k] F'` of
algebraic function fields over `k` is finite, for arbitrary choices of transcendental parameters
`x ∈ F` and `x' ∈ F'`. Integrality of `F' / F` under `φ` is automatic from `hF` and `hF'`. -/
theorem isFinite_homOfAlgHom (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    {x : F} (hx : x ≠ 0) {x' : F'} (hx' : x' ≠ 0)
    (hxt : Transcendental k x) (hx't : Transcendental k x') (φ : F →ₐ[k] F') :
    IsFinite (homOfAlgHom hF hF' hx hx' hxt hx't φ) := by
  have := isCurveOver (hF := hF) (hx := hx) hxt
  have := isCurveOver (hF := hF') (hx := hx') hx't
  exact _root_.AlgebraicGeometry.Scheme.IsCurveOver.isFinite_of_isDominant k
    (homOfAlgHom hF hF' hx hx' hxt hx't φ)

end HomOfAlgHom

end TauCeti.AlgebraicGeometry.twoChartModel
