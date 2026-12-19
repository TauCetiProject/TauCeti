/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Geometry
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# Geometry of degree-zero Picard schemes over a field

The Hilbert scheme of a smooth proper curve supplies the effective divisor schemes in every
degree. Thus the ordered Abel–Jacobi map to a representative of the degree-zero Picard functor
is surjective in any degree at least the genus. The representative is universally closed and
geometrically irreducible, and is proper if it is locally of finite type. The group structure
on the representative gives separatedness over the field.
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
  {x₀ : Spec (.of k) ⟶ C} (hx₀ : x₀ ≫ C ↘ Spec (.of k) = 𝟙 _)
  {J : Over (Spec (.of k))}
  (rJ : ((relativePicardDegreeZeroFppfSheaf (C ↘ Spec (.of k))).obj ⋙
    forget AddCommGrpCat).RepresentableBy J)

private theorem orderedAbelJacobi_cover_properties {d : ℕ}
    (hd : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) ≤ d) :
    Surjective (orderedAbelJacobi (C ↘ Spec (.of k)) hx₀ rJ d).left ∧
      UniversallyClosed J.hom ∧ GeometricallyIrreducible J.hom := by
  let f := C ↘ Spec (.of k)
  let rD := relativeEffectiveCartierDegreeRepresentableBy f
  have := GeometricallyConnected.connectedSpace_of_subsingleton (f := C ↘ Spec (.of k))
  have h (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ Spec (.of k)) :
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d :=
    (finrank_cohomology_one_trivial_pullback_of_smooth k K g).le.trans hd
  exact ⟨orderedAbelJacobi_surjective f hx₀ rD rJ d h,
    universallyClosed_picZero_of_representableBy f hx₀ rD rJ d h,
    geometricallyIrreducible_picZero_of_representableBy f hx₀ rD rJ d h⟩

/-- The ordered Abel–Jacobi map of a pointed smooth proper geometrically connected curve
over a field is surjective in degrees at least the genus. -/
theorem orderedAbelJacobi_surjective_of_field {d : ℕ}
    (hd : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) ≤ d) :
    Surjective (orderedAbelJacobi (C ↘ Spec (.of k)) hx₀ rJ d).left :=
  (orderedAbelJacobi_cover_properties k hx₀ rJ hd).1

include hx₀ rJ in
/-- Over a field, a representative of the degree-zero Picard sheaf of a pointed smooth
proper geometrically connected curve is universally closed. -/
theorem universallyClosed_picZero_of_field : UniversallyClosed J.hom :=
  (orderedAbelJacobi_cover_properties k hx₀ rJ le_rfl).2.1

include hx₀ rJ in
/-- Over a field, a representative of the degree-zero Picard sheaf of a pointed smooth
proper geometrically connected curve is geometrically irreducible. -/
theorem geometricallyIrreducible_picZero_of_field : GeometricallyIrreducible J.hom :=
  (orderedAbelJacobi_cover_properties k hx₀ rJ le_rfl).2.2

include hx₀ rJ in
/-- Over a field, a locally finite type representative of the degree-zero Picard sheaf of a
pointed smooth proper geometrically connected curve is proper. -/
theorem isProper_picZero_of_field [LocallyOfFiniteType J.hom] :
    IsProper J.hom := by
  let := CommGrpObj.ofRepresentableBy J _ rJ.toMultiplicative
  have : IsSeparated J.hom := isSeparated_of_grpObj J
  have := universallyClosed_picZero_of_field k hx₀ rJ
  exact ⟨⟩

end

end TauCeti.AlgebraicGeometry
