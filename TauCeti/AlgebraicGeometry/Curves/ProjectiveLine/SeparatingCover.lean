/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.FiniteCover
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rational
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Generic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Separating covers of the projective line

For a separating rational function on a regular proper integral curve, the associated finite
flat cover is étale over the complement of a finite branch locus. A smooth proper integral
curve over any field admits such a cover.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.10.2 and Appendix B.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

section Regular

variable [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  {t : X.functionField} (ht : Transcendental k t)

/-- The projective-line morphism is étale near the generic point precisely when `t` is
separating. -/
theorem homToProjectiveLine_etaleAt_genericPoint_iff :
    (∃ U : X.Opens, genericPoint X ∈ U ∧ Etale (U.ι ≫ homToProjectiveLine ht)) ↔
      Algebra.IsSeparable k⟮t⟯ X.functionField := by
  rw [(homToProjectiveLine ht).etaleAt_genericPoint_iff_isSeparable_functionField]
  let : Algebra (projectiveLine k).functionField X.functionField :=
    (homToProjectiveLine ht).functionFieldMap.hom.toAlgebra
  exact Algebra.IsSeparable.iff_of_equiv_equiv
    (projectiveLine.functionFieldEquivAdjoin k ht).toRingEquiv
    (RingEquiv.refl X.functionField)
    (homToProjectiveLine_functionFieldMap ht).symm

/-- A separating rational function gives a morphism with a finite branch locus. -/
theorem homToProjectiveLine_branchLocus_finite
    (hsep : Algebra.IsSeparable k⟮t⟯ X.functionField) :
    (homToProjectiveLine ht).branchLocus.Finite := by
  have := IsCurveOver.isNoetherian k X
  exact (homToProjectiveLine ht).branchLocus_finite_of_etaleAt_genericPoint
    (IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
    ((homToProjectiveLine_etaleAt_genericPoint_iff ht).mpr hsep)

/-- The projective-line morphism is étale over the complement of its branch locus. -/
theorem etale_homToProjectiveLine_morphismRestrict_branchLocusCompl :
    Etale (homToProjectiveLine ht ∣_
      (homToProjectiveLine ht).branchLocusCompl (homToProjectiveLine ht).isClosed_branchLocus) := by
  have : IsLocallyNoetherian (projectiveLine k) :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k ↘ Spec (.of k))
  have : TauCeti.AlgebraicGeometry.IsRegular (projectiveLine k) :=
    ⟨fun _ ↦ inferInstance⟩
  exact (homToProjectiveLine ht).etale_morphismRestrict_branchLocusCompl
    (homToProjectiveLine ht).isClosed_branchLocus

end Regular

/-- A smooth proper integral curve admits a finite flat surjection to the projective line
which is étale away from a finite branch locus. -/
theorem exists_isFinite_flat_surjective_projectiveLine_finite_branchLocus_etale [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] :
    ∃ (f : X ⟶ projectiveLine k) (_ : f.IsOver (Spec (.of k))) (_ : IsFinite f),
      Flat f ∧ Surjective f ∧ f.branchLocus.Finite ∧
        Etale (f ∣_ f.branchLocusCompl f.isClosed_branchLocus) := by
  have := IsCurveOver.of_smooth k X
  have := isInvertible_relativeDifferentials (X := X) k
  obtain ⟨t, ht, hsep⟩ := exists_transcendental_and_isSeparable_adjoin_of_isInvertible
    (IsCurveOver.isFunctionField (k := k) (X := X))
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := isDiscreteValuationRing_stalk_of_smooth k (X := X)
  exact ⟨homToProjectiveLine ht, inferInstance, inferInstance, inferInstance, inferInstance,
    homToProjectiveLine_branchLocus_finite ht hsep,
    etale_homToProjectiveLine_morphismRestrict_branchLocusCompl ht⟩

end AlgebraicGeometry.Scheme
