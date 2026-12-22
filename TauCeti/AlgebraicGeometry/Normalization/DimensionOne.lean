/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.GenericPoints
public import TauCeti.AlgebraicGeometry.Scheme.UniversallyResolvable
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.RelativelyAmple
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Resolution of one-dimensional schemes by normalization

Let `X` be a locally Noetherian scheme of dimension at most one with finitely many irreducible
components, and let `ν : X' ⟶ X` be its normalization in the residue fields of the generic points
of its components (`AlgebraicGeometry.Scheme.fromGenericPointScheme`). When `ν` is finite, `X'` is
a normal locally Noetherian scheme of dimension at most one, hence regular: its local rings are
fields and discrete valuation rings. Every closed nowhere dense subset `Z ⊆ X` then pulls back to a
strict normal crossings support on `X'`: since `ν` maps generic points of components to generic
points of components, which `Z` avoids, every point of `ν⁻¹ Z` has codimension exactly one.

Over a Noetherian scheme whose affine coordinate rings are Nagata the normalization is finite. It
is then a projective separable alteration of generic degree one, and so resolves `X` together with
any closed nowhere dense boundary `Z`, in the form required by universal resolvability
(`AlgebraicGeometry.Scheme.IsUniversallyPResolvable`).

## Main results

* `AlgebraicGeometry.Scheme.isRegular_normalization_fromGenericPointScheme`: a finite normalization
  of a locally Noetherian scheme of dimension at most one is regular.
* `AlgebraicGeometry.Scheme.isSNCSupport_preimage_fromNormalization_fromGenericPointScheme`: the
  preimage of a closed nowhere dense subset in this normalization is a strict normal crossings
  support.
* `AlgebraicGeometry.Scheme.exists_resolution_of_isNagata_of_topologicalKrullDim_le_one`: a
  Noetherian scheme of dimension at most one with Nagata affine coordinate rings has, for every
  closed nowhere dense boundary, a projective separable alteration of generic degree one from a
  regular scheme under which the boundary becomes a strict normal crossings support.

## References

* [Stacks Project, Lemma 33.41.1](https://stacks.math.columbia.edu/tag/0C45) and
  [Lemma 54.15.1](https://stacks.math.columbia.edu/tag/0BI4): resolution of curves by
  normalization.
* L. Illusie, Y. Laszlo, F. Orgogozo (eds.), *Travaux de Gabber sur l'uniformisation locale et la
  cohomologie étale des schémas quasi-excellents*, Astérisque 363–364 (2014), Exposé X,
  Remark 3.3.4(ii).
-/

public section

open CategoryTheory Order TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable (X : Scheme.{u}) [Finite (irreducibleComponents X)]

/-- **Resolution of one-dimensional schemes: regularity.** Let `X` be a locally Noetherian scheme
of dimension at most one with finitely many irreducible components. If its normalization in the
residue fields of the generic points of its components is finite over `X`, then it is a regular
scheme: it is normal, locally Noetherian and of dimension at most one. -/
theorem isRegular_normalization_fromGenericPointScheme [IsLocallyNoetherian X]
    (hX : topologicalKrullDim X ≤ 1) [IsFinite X.fromGenericPointScheme.fromNormalization] :
    IsRegular X.fromGenericPointScheme.normalization :=
  have := LocallyOfFiniteType.isLocallyNoetherian X.fromGenericPointScheme.fromNormalization
  .of_isNormalScheme_of_topologicalKrullDim_le_one
    (X.fromGenericPointScheme.fromNormalization.topologicalKrullDim_le.trans hX)

/-- **Resolution of one-dimensional schemes: the boundary.** Let `X` be a locally Noetherian scheme
of dimension at most one with finitely many irreducible components, whose normalization in the
residue fields of the generic points of its components is finite over `X`. Then the preimage in
this normalization of a closed nowhere dense subset of `X` is a strict normal crossings support. -/
theorem isSNCSupport_preimage_fromNormalization_fromGenericPointScheme [IsLocallyNoetherian X]
    (hX : topologicalKrullDim X ≤ 1) [IsFinite X.fromGenericPointScheme.fromNormalization]
    {Z : Set X} (hZ : IsClosed Z) (hZ' : IsNowhereDense Z) :
    X.fromGenericPointScheme.normalization.IsSNCSupport
      (X.fromGenericPointScheme.fromNormalization ⁻¹' Z) := by
  let ν := X.fromGenericPointScheme.fromNormalization
  have := X.isRegular_normalization_fromGenericPointScheme hX
  refine isSNCSupport_of_forall_coheight_eq_one (hZ.preimage ν.continuous) (fun y hy ↦ ?_)
    fun _ _ ↦ inferInstance
  -- `ν` maps the generic points of components to generic points of components, which `Z` avoids,
  -- so `y` is not maximal: its coheight is positive, and at most the dimension.
  have h₀ : coheight y ≠ 0 := fun h ↦ Set.disjoint_left.mp hZ'.disjoint_genericPoints hy
    ((Hom.isMaximallyDominating_iff _).mp
      X.isMaximallyDominating_fromNormalization_fromGenericPointScheme y
      (Scheme.isMax_iff_mem_genericPoints.mp (coheight_eq_zero.mp h)))
  have h₁ : coheight y ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans
      (ν.topologicalKrullDim_le.trans hX)
  exact le_antisymm h₁ (one_le_iff_ne_zero.mpr h₀)

omit [Finite (irreducibleComponents X)] in
/-- **Resolution of one-dimensional Nagata schemes.** Let `X` be a Noetherian scheme of dimension
at most one whose affine coordinate rings are Nagata, and `Z ⊆ X` a closed nowhere dense subset.
Then there is a projective separable alteration `f : X' ⟶ X` of generic degree one with `X'`
regular and `f⁻¹ Z` a strict normal crossings support: the normalization of `X` in the residue
fields of the generic points of its components. -/
theorem exists_resolution_of_isNagata_of_topologicalKrullDim_le_one [IsNoetherian X]
    (hX : ∀ U : X.Opens, IsAffineOpen U → TauCeti.Ring.IsNagata Γ(X, U))
    (hdim : topologicalKrullDim X ≤ 1) {Z : Set X} (hZ : IsClosed Z) (hZ' : IsNowhereDense Z) :
    ∃ (X' : Scheme.{u}) (f : X' ⟶ X), IsProjective f ∧ f.IsSeparableAlteration ∧
      f.IsPAlteration ∅ ∧ IsRegular X' ∧ X'.IsSNCSupport (f ⁻¹' Z) := by
  have : Finite (irreducibleComponents X) :=
    (finite_irreducibleComponents_of_isNoetherian (X := X)).to_subtype
  have := X.isFinite_fromNormalization_fromGenericPointScheme_of_isNagata hX
  have hf := X.isPAlteration_empty_fromNormalization_fromGenericPointScheme
  exact ⟨_, _, inferInstance, Hom.isSeparableAlteration_of_isPAlteration_empty hf, hf,
    X.isRegular_normalization_fromGenericPointScheme hdim,
    X.isSNCSupport_preimage_fromNormalization_fromGenericPointScheme hdim hZ hZ'⟩

end AlgebraicGeometry.Scheme
