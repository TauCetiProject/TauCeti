/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RationalPoint.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.Place.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rational
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
import TauCeti.FieldTheory.FunctionField.Consequences.SeparablePlace

/-!
# Separable points on smooth proper curves

Let `X` be an integral proper curve smooth over a field `k`, of any genus and with no assumption
on `k`. Then `X` has a closed point whose residue field is a finite separable extension of `k`, so
`X` acquires a rational point over a finite separable extension of `k`. Over an imperfect field a
closed point may have inseparable residue field, so this is not automatic.

Every place of the function field `k(X)` is the place of a point of `X` with the same residue
field. So a place of `k(X)` with separable residue field of some degree gives a separable point of
`X` of that degree. The bounded-degree versions in genus zero
(`TauCeti.AlgebraicGeometry.Curves.Genus.Zero`) and in genus at least two
(`TauCeti.AlgebraicGeometry.Curves.Genus.SeparablePoint`) are found this way.

## Main results

* `AlgebraicGeometry.Scheme.exists_finrank_residueField_eq_degree_and_isSeparable`: a place of
  `k(X)` with separable residue field is the place of a point whose residue field is finite and
  separable over `k`, of the same degree.
* `AlgebraicGeometry.Scheme.exists_finiteDimensional_residueField_and_isSeparable`: a smooth proper
  integral curve has a point whose residue field is finite and separable over `k`.
* `AlgebraicGeometry.Scheme.exists_finiteDimensional_and_isSeparable_and_section`: such a curve has
  a rational point over a finite separable extension `K / k`.
* `AlgebraicGeometry.Scheme.Hom.exists_finiteDimensional_section_of_isSepClosed`: such a curve has
  a rational point over a finite subextension of any separably closed extension of `k`, such as a
  separable closure.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.10.2 (separating elements).
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open Module (finrank)

namespace AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]

/-- **A separable place of a smooth proper curve is a separable point.** Let `X` be an integral
proper scheme over `k`, smooth of relative dimension one, and `P` a place of `k(X)` whose residue
field is separable over `k`. Then some point `x` of `X` has residue field `κ(x)` a finite separable
extension of `k` of degree `deg P`. -/
theorem exists_finrank_residueField_eq_degree_and_isSeparable (P : Place k X.functionField)
    [Algebra.IsSeparable k P.ResidueField] :
    ∃ x : X, FiniteDimensional k (X.residueField x) ∧ finrank k (X.residueField x) = P.degree ∧
      Algebra.IsSeparable k (X.residueField x) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := IsCurveOver.of_smooth k X
  have := isDiscreteValuationRing_stalk_of_smooth (X := X) k
  obtain ⟨x, rfl⟩ := CodimensionOnePoint.toPlace_surjective (k := k)
    (IsCurveOver.valuativeCriterion_existence k X) (IsCurveOver.coheight_le_one (k := k)) P
  let e := X.toPlaceResidueFieldAlgEquiv (k := k) (x : X)
  have := (X.toPlace (k := k) (x : X)).finiteDimensional_residueField
    (IsCurveOver.isFunctionField (k := k) (X := X))
  exact ⟨x, e.symm.toLinearEquiv.finiteDimensional, (X.toPlace_degree (x : X)).symm,
    AlgEquiv.Algebra.isSeparable e.symm⟩

/-- **A smooth proper curve has a separable point.** Let `X` be an integral proper scheme over `k`,
smooth of relative dimension one. Then some point `x` of `X` has residue field `κ(x)` a finite
separable extension of `k`. -/
theorem exists_finiteDimensional_residueField_and_isSeparable :
    ∃ x : X, FiniteDimensional k (X.residueField x) ∧ Algebra.IsSeparable k (X.residueField x) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := IsCurveOver.of_smooth k X
  have hF := IsCurveOver.isFunctionField (k := k) (X := X)
  -- The differentials of `k(X)` are one-dimensional, being the generic stalk of the invertible
  -- sheaf `Ω_{X/k}`, so `k(X)` has a separating element `t`.
  have := isInvertible_relativeDifferentials (X := X) k
  obtain ⟨t, -, _⟩ := exists_transcendental_and_isSeparable_adjoin_of_isInvertible hF
  -- A place of `k(X)` above a suitable rational place of `k(t)` has separable residue field.
  obtain ⟨P, -, _⟩ := exists_place_degree_le_finrank_and_isSeparable hF t
  obtain ⟨x, h₁, -, h₂⟩ := X.exists_finrank_residueField_eq_degree_and_isSeparable P
  exact ⟨x, h₁, h₂⟩

/-- **A smooth proper curve has a rational point over a finite separable extension.** Let `X` be
an integral proper scheme over `k`, smooth of relative dimension one. Then there is a finite
separable extension `K / k` such that `X ×_k K` has a `K`-rational point, that is, a section over
`Spec K`. -/
theorem exists_finiteDimensional_and_isSeparable_and_section :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K), FiniteDimensional k K ∧
      Algebra.IsSeparable k K ∧
      ∃ s : Spec (.of K) ⟶
        pullback (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K))),
        s ≫ pullback.snd _ _ = 𝟙 _ := by
  obtain ⟨x, h₁, h₂⟩ := X.exists_finiteDimensional_residueField_and_isSeparable (k := k)
  exact ⟨_, _, _, h₁, h₂, X.exists_section_pullback_residueField x⟩

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- **A smooth proper curve has a rational point over a finite subextension of a separably closed
field.** Let `p : X ⟶ Spec k` be proper and smooth of relative dimension one, with `X` integral,
and let `K` be a separably closed field extension of `k`, such as a separable closure or an
algebraic closure of `k`. Then for some finite subextension `E` of `K / k`, the base change
`Spec E ×_k X` has an `E`-rational point, that is, a section over `Spec E`. -/
theorem exists_finiteDimensional_section_of_isSepClosed {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsIntegral X] [IsProper p] [SmoothOfRelativeDimension 1 p]
    (K : Type u) [Field K] [Algebra k K] [IsSepClosed K] :
    ∃ (E : IntermediateField k K) (_ : FiniteDimensional k E)
      (s : Spec (.of E) ⟶ pullback (Spec.algebraMap k E) p), s ≫ pullback.fst _ p = 𝟙 _ := by
  let : X.Over (Spec (.of k)) := ⟨p⟩
  have : IsProper (X ↘ Spec (.of k)) := ‹IsProper p›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 p›
  -- A point `x` with residue field finite and separable over `k` embeds into `K`.
  obtain ⟨x, _, _⟩ := X.exists_finiteDimensional_residueField_and_isSeparable (k := k)
  let φ : X.residueField x →ₐ[k] K := IsSepClosed.lift
  let ψ := φ.equivFieldRange
  let q := (X.residueFieldPointEquiv (k := k) x ψ.toAlgHom).val
  exact ⟨φ.fieldRange, ψ.toLinearEquiv.finiteDimensional,
    pullback.lift (𝟙 _) q.val (by rw [Category.id_comp]; exact q.property.symm),
    pullback.lift_fst _ _ _⟩

end AlgebraicGeometry.Scheme.Hom
