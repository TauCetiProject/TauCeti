/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.Bialgebra.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.LinearAlgebra.Matrix.Alternating.Lift

/-!
# Smoothness of the orthogonal group scheme of a quadratic form

Let `q` be a quadratic form on `Rⁿ` over a commutative ring `R`, with orthogonal group scheme `O(q)`
(`TauCeti.QuadraticOrthogonal.groupScheme`). **If the polar form of `q` is perfect, that is, if its
discriminant is a unit, then `O(q)` is smooth over `R`.** For `n` even this is the hypothesis that
`q` is nondegenerate (`QuadraticForm.IsDiscrNondegenerate`). Nothing is assumed of `2`, and `R` is
an arbitrary commutative ring.

The proof is by infinitesimal lifting. A point of `O(q)` over `B ⧸ I`, where `I ^ 2 = 0`, is an
invertible matrix which preserves `q`. It lifts to such a matrix over `B` by
`Matrix.GeneralLinearGroup.exists_map_eq_of_isUnit_det_add_transpose`. The equation for the
correction of an arbitrary lift is linear, with the Gram matrix of the polar form as its
coefficients, so neither a splitting of `q` nor flatness of an orbit map is needed.

In odd rank a nondegenerate form has a perfect polar form only if `2` is invertible, and `O(q)` need
not be smooth: for the form `x²` in characteristic two it is `μ₂`. The smooth group scheme in odd
rank is `SO(q) = ker(det)`, treated in
`TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel.Smooth`.

## Main results

* `TauCeti.QuadraticOrthogonal.finitePresentation_coordinateHopfAlgebra`: `O(q)` is of finite
  presentation, for every `q`.
* `TauCeti.QuadraticOrthogonal.algebraSmooth_coordinateHopfAlgebra_of_isUnit_polarDiscr` and
  `TauCeti.QuadraticOrthogonal.algebraSmooth_coordinateHopfAlgebra`: the coordinate algebra of
  `O(q)` is smooth if the discriminant of the polar form is a unit, in particular if `q` is
  nondegenerate of even rank.
* `TauCeti.QuadraticOrthogonal.smooth_groupScheme`: the structure morphism of `O(q)` is smooth.
* `TauCeti.QuadraticOrthogonal.faithfullyFlat_coordinateHopfAlgebra_of_even`: `O(q)` is faithfully
  flat over `R`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Theorem C.1.5, for the smoothness of `O(q)` in
  even rank. The proof there uses the orbit map to the space of forms.
* The Stacks Project, Tags 00TH, 00TI and 00TN, for formal smoothness and smooth algebras.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (IsDiscrNondegenerate coefficientMatrix polarDiscr)

namespace TauCeti.QuadraticOrthogonal

universe u

variable (R : Type u) [CommRing R] (n : ℕ) (q : QuadraticForm R (Fin n → R))

/-- **`O(q)` is of finite presentation over `R`**, for every quadratic form `q`. -/
instance finitePresentation_coordinateHopfAlgebra :
    Algebra.FinitePresentation R (coordinateHopfAlgebra R n q) := by
  -- The defining ideal is spanned by the finitely many alternating relations.
  refine Algebra.FinitePresentation.quotient ?_
  rw [definingHopfIdeal_toIdeal, relationSet_def, Matrix.altRelationSet_def]
  exact Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))

variable {R n q}

/-- Points of `O(q)` lift through square-zero ideals when the polar form is perfect. -/
private theorem formallySmooth_coordinateHopfAlgebra
    (hq : IsUnit (polarDiscr q (Pi.basisFun R (Fin n)))) :
    Algebra.FormallySmooth R (coordinateHopfAlgebra R n q) := by
  refine .of_comp_surjective fun B _ _ I hI f ↦ ?_
  set M := (coefficientMatrix q (Pi.basisFun R (Fin n))).map (algebraMap R B) with hMdef
  have hM : IsUnit (M + Mᵀ).det := by
    have h := hq.map (algebraMap R B)
    rwa [QuadraticForm.polarDiscr_def,
      QuadraticForm.toMatrix_polarBilin_eq_coefficientMatrix_add_transpose, RingHom.map_det,
      RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _), transpose_map] at h
  have hMI : (coefficientMatrix q (Pi.basisFun R (Fin n))).map (algebraMap R (B ⧸ I)) =
      M.map (Ideal.Quotient.mk I) := by
    rw [hMdef, Matrix.map_map, ← Ideal.Quotient.algebraMap_eq, ← RingHom.coe_comp,
      ← IsScalarTower.algebraMap_eq]
  let g := pointsMulEquiv R n q (B ⧸ I) (toConv f)
  obtain ⟨G, hG, h⟩ := Matrix.GeneralLinearGroup.exists_map_eq_of_isUnit_det_add_transpose hI hM
    (g : GL (Fin n) (B ⧸ I)) (hMI ▸ (mem_pointsSubgroup_iff_isAltMod _).mp g.property)
  refine ⟨((pointsMulEquiv R n q B).symm
    ⟨G, (mem_pointsSubgroup_iff_isAltMod G).mpr h⟩).ofConv, toConv_injective ?_⟩
  apply (pointsMulEquiv R n q (B ⧸ I)).injective
  refine Subtype.ext ?_
  rw [← AlgHom.mapValue_apply, coe_pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
  exact hG

/-- **`O(q)` is smooth when the polar form of `q` is perfect**: if the discriminant of the polar
form is a unit, the coordinate algebra of `O(q)` is smooth over `R`. The rank is arbitrary; in odd
rank the hypothesis implies that `2` is invertible. -/
theorem algebraSmooth_coordinateHopfAlgebra_of_isUnit_polarDiscr
    (hq : IsUnit (polarDiscr q (Pi.basisFun R (Fin n)))) :
    Algebra.Smooth R (coordinateHopfAlgebra R n q) :=
  ⟨formallySmooth_coordinateHopfAlgebra hq, inferInstance⟩

/-- **`O(q)` is smooth for a nondegenerate form `q` of even rank** over any commutative ring, with
no assumption on `2`. -/
theorem algebraSmooth_coordinateHopfAlgebra (hn : Even n) (hq : IsDiscrNondegenerate q) :
    Algebra.Smooth R (coordinateHopfAlgebra R n q) :=
  algebraSmooth_coordinateHopfAlgebra_of_isUnit_polarDiscr
    ((QuadraticForm.isDiscrNondegenerate_iff_of_even _ (by simpa using hn)).mp hq)

/-- `O(q)` lies in the class of smooth commutative Hopf algebras, for `q` nondegenerate of even
rank. -/
theorem smoothCommHopfAlgProperty_coordinateHopfAlgebra (hn : Even n)
    (hq : IsDiscrNondegenerate q) :
    smoothCommHopfAlgProperty R (coordinateHopfAlgebra R n q) :=
  (smoothCommHopfAlgProperty_iff _).mpr (algebraSmooth_coordinateHopfAlgebra hn hq)

/-- **The structure morphism `O(q) → Spec R` is smooth**, for `q` nondegenerate of even rank. -/
theorem smooth_groupScheme (hn : Even n) (hq : IsDiscrNondegenerate q) :
    AlgebraicGeometry.Smooth (groupScheme R n q).X.hom :=
  (smoothAffineGroupSchemeProperty_iff _ _).mp <|
    (algebraSmooth_iff_smooth_hopfSpec R (coordinateHopfAlgebra R n q)).mp
      (smoothCommHopfAlgProperty_coordinateHopfAlgebra hn hq)

/-- **`O(q)` is faithfully flat over `R`** for `q` nondegenerate of even rank: it is smooth, hence
flat, and it has the identity section. -/
theorem faithfullyFlat_coordinateHopfAlgebra_of_even (hn : Even n) (hq : IsDiscrNondegenerate q) :
    Module.FaithfullyFlat R (coordinateHopfAlgebra R n q) :=
  have := algebraSmooth_coordinateHopfAlgebra hn hq
  Bialgebra.faithfullyFlat_of_flat

end TauCeti.QuadraticOrthogonal
