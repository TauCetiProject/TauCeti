/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Modification

/-!
# The normalization of a curve with rational function field

An integral proper curve over `k` with function field `k(t)` has normalization isomorphic to
`ℙ¹_k` over `k`. Its normalization is a regular proper curve with the same function field, so
this is the normalization form of `AlgebraicGeometry.Scheme.isoProjectiveLine`.
It applies to rational singular curves, such as nodal and cuspidal cubics.

## Main results

* `AlgebraicGeometry.Scheme.exists_normalization_iso_projectiveLine_of_algEquiv`: an
  isomorphism of the function field with `k(t)` gives an isomorphism of the normalization
  with `ℙ¹_k` over `k`.

## References

* R. Hartshorne, *Algebraic Geometry*, Corollary I.6.12 and Exercise IV.1.8.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]

/-- **A curve with rational function field has normalization `ℙ¹_k`.** If `X` is a curve over `k`
and `e : k(t) ≃ₐ[k] k(X)` identifies the rational function field with its function field, the
normalization of `X` in its function field is isomorphic to `ℙ¹_k` over `k`: it is a regular proper
curve with function field `k(X) ≅ k(t)` (`AlgebraicGeometry.Scheme.isoProjectiveLine`). -/
theorem exists_normalization_iso_projectiveLine_of_algEquiv
    (e : RatFunc k ≃ₐ[k] X.functionField) :
    ∃ i : (X.fromSpecStalk (genericPoint X)).normalization ≅ projectiveLine k,
      i.hom.IsOver (Spec (.of k)) := by
  have := IsCurveOver.isDiscreteValuationRing_stalk_normalization k (X := X)
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  exact ⟨isoProjectiveLine _
    (e.trans ((X.fromSpecStalk (genericPoint X)).fromNormalization.functionFieldAlgEquiv k)),
    inferInstance⟩

end AlgebraicGeometry.Scheme
