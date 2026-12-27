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

For a quasi-compact quasi-separated morphism, the cohomology dimensions of the structure
sheaf on a field-valued fibre agree with those on the corresponding residue fibre.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

/-- The dimension of the cohomology of the structure sheaf after pullback to a field
is the fibre dimension at the image of the field-valued point. -/
theorem finrank_cohomology_trivial_eq_fiberCohomologyFinrank
    {X S : Scheme.{u}} {π : X ⟶ S} [QuasiCompact π] [QuasiSeparated π]
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    {g : Y ⟶ X} {t : Spec (.of k) ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of k)) π t) (n : ℕ) (x : Spec (.of k)) :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj n) =
      fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj π n (t x) := by
  have : QuasiCompact (Y ↘ Spec (.of k)) := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated (Y ↘ Spec (.of k)) := MorphismProperty.of_isPullback H inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of k))
  rw [← H.fiberCohomologyFinrank_baseChange _ n x,
    fiberCohomologyFinrank_congr (InvertibleSheaf.pullbackTrivialObjIso g)]
  exact (fiberCohomologyFinrank_eq_finrank_cohomology _ x n).symm

end CategoryTheory.IsPullback
