/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Fibers.BaseChange

/-!
# Cohomology dimensions on a constant family's residue fibres

Each residue fibre of the base change of a proper scheme over a field is one more field
extension of that scheme. Its structure-sheaf cohomology has the same dimensions.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
  TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

/-- A residue fibre of the base change of a proper scheme has the same structure-sheaf
cohomology dimensions as the original scheme. -/
theorem finrank_cohomology_trivial_residueFiber_eq
    {k R : Type u} [Field k] [CommRing R] [Algebra k R] {C X : Scheme.{u}}
    [C.Over (Spec (.of k))] [X.Over (Spec (.of R))] [IsProper (C ↘ Spec (.of k))]
    {g : X ⟶ C}
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (p : PrimeSpectrum R) (n : ℕ) :
    finrank p.asIdeal.ResidueField (Cohomology (InvertibleSheaf.trivial
      (Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField))).obj n) =
      finrank k (Cohomology (InvertibleSheaf.trivial C).obj n) := by
  have : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  exact finrank_cohomology_trivial_eq_of_isPullback (hX.isPullback_residueFiber p) n

end TauCeti.AlgebraicGeometry
