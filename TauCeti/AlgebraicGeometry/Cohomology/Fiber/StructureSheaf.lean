/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-!
# Cohomology of the structure sheaf at a field-valued point

For a quasi-compact quasi-separated morphism over an affine base, the structure sheaf
cohomology of a residue fibre computes the fibre dimensions. Over a local ring this applies
in particular to the closed point. These fibre dimensions are invariant under base change; for a
family obtained by base change from a field, they agree with those on the original scheme.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

/-- For a quasi-compact quasi-separated scheme over a local ring, structure sheaf cohomology
after base change along the residue map has the dimension at the closed point. -/
theorem finrank_cohomology_trivial_eq_fiberCohomologyFinrank_closedPoint
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} {π : X ⟶ Spec (.of R)}
    [QuasiCompact π] [QuasiSeparated π]
    {Y : Scheme.{u}} [Y.Over (Spec (.of (IsLocalRing.ResidueField R)))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of (IsLocalRing.ResidueField R))) π
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) (n : ℕ) :
    Module.finrank (IsLocalRing.ResidueField R) (Cohomology (InvertibleSheaf.trivial Y).obj n) =
      fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj π n (IsLocalRing.closedPoint R) := by
  have he : Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) default =
      IsLocalRing.closedPoint R := IsLocalRing.PrimeSpectrum.comap_residue R _
  refine (finrank_cohomology_congr _ (InvertibleSheaf.pullbackTrivialObjIso g) n).symm.trans ?_
  rw [H.finrank_cohomology_pullback_eq_fiberCohomologyFinrank _ n default, he]

/-- The fibre dimensions of structure sheaf cohomology are invariant under base change. -/
theorem fiberCohomologyFinrank_trivial_baseChange {X X' S S' : Scheme.{u}} {f : X ⟶ S}
    {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X} (H : IsPullback g' f' f g) (n : ℕ) (s' : S')
    [CompactSpace (f.fiber (g s'))] [QuasiSeparatedSpace (f.fiber (g s'))] :
    fiberCohomologyFinrank (InvertibleSheaf.trivial X').obj f' n s' =
      fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f n (g s') := by
  rw [← fiberCohomologyFinrank_congr (InvertibleSheaf.pullbackTrivialObjIso g'),
    H.fiberCohomologyFinrank_baseChange]

/-- In a family obtained by base change from a quasi-compact quasi-separated scheme
over a field, the fibre dimensions of structure sheaf cohomology are constant. -/
theorem fiberCohomologyFinrank_trivial_eq_finrank_cohomology
    {k : Type u} [Field k] {C S X : Scheme.{u}} [C.Over (Spec (.of k))]
    [QuasiCompact (C ↘ Spec (.of k))] [QuasiSeparated (C ↘ Spec (.of k))]
    {g : X ⟶ C} {f : X ⟶ S} {t : S ⟶ Spec (.of k)}
    (H : IsPullback g f (C ↘ Spec (.of k)) t) (n : ℕ) (s : S) :
    fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f n s =
      Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj n) := by
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  rw [H.fiberCohomologyFinrank_trivial_baseChange, fiberCohomologyFinrank_eq_finrank_cohomology]

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.Scheme.Modules

/-- Over an affine base, the fibre cohomology dimension of the structure sheaf at a prime
is the dimension of structure sheaf cohomology on the pullback to its residue field. -/
theorem fiberCohomologyFinrank_trivial_eq_finrank_cohomology_pullback
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))]
    (p : PrimeSpectrum R) (n : ℕ) :
    fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj (X ↘ Spec (.of R)) n p =
      Module.finrank p.asIdeal.ResidueField (Cohomology (InvertibleSheaf.trivial
        (Limits.pullback (X ↘ Spec (.of R))
          (Spec.algebraMap R p.asIdeal.ResidueField))).obj n) := by
  rw [fiberCohomologyFinrank_eq_finrank_cohomology_pullback]
  exact finrank_cohomology_congr p.asIdeal.ResidueField
    (InvertibleSheaf.pullbackTrivialObjIso (Limits.pullback.fst _ _)) n

end AlgebraicGeometry.Scheme.Modules
