/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Geometry
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# Geometry of degree-zero Picard schemes over a field

For a smooth proper geometrically connected curve over a field, a representative of its
degree-zero Picard sheaf is universally closed and geometrically irreducible, whether or not the
curve has a rational point. The group structure on the representative gives separatedness over
the field, so a locally finite type representative is proper.
-/

public section

open CategoryTheory Limits Module

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]
  {J : Over (Spec (.of k))}
  (rJ : ((relativePicardDegreeZeroFppfSheaf (C ↘ Spec (.of k))).obj ⋙
    forget AddCommGrpCat).RepresentableBy J)

include rJ in
/-- Over a field, a representative of the degree-zero Picard sheaf of a smooth proper
geometrically connected curve is universally closed. -/
theorem universallyClosed_picZero_of_field : UniversallyClosed J.hom := by
  have := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  exact universallyClosed_picZero_of_representableBy (C ↘ Spec (.of k)) rJ
    (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1))
    (fun K _ _ g ↦ (finrank_cohomology_trivial_pullback k K g 1).le)

include rJ in
/-- Over a field, a representative of the degree-zero Picard sheaf of a smooth proper
geometrically connected curve is geometrically irreducible. -/
theorem geometricallyIrreducible_picZero_of_field : GeometricallyIrreducible J.hom :=
  geometricallyIrreducible_picZero_of_representableBy (C ↘ Spec (.of k)) rJ

include rJ in
/-- Over a field, a locally finite type representative of the degree-zero Picard sheaf of a
smooth proper geometrically connected curve is proper. -/
theorem isProper_picZero_of_field [LocallyOfFiniteType J.hom] :
    IsProper J.hom := by
  let := CommGrpObj.ofRepresentableBy J _ rJ.toMultiplicative
  have : IsSeparated J.hom := isSeparated_of_grpObj J
  have := universallyClosed_picZero_of_field k rJ
  exact ⟨⟩

end

end TauCeti.AlgebraicGeometry
