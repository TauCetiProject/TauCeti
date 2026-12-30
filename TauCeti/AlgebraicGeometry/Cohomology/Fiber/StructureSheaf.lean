/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.ConstantField

/-!
# Cohomology of the structure sheaf at a field-valued point

The fibre cohomology of the structure sheaf is the cohomology of the structure sheaf of the fibre
(`AlgebraicGeometry.Scheme.Hom.fiberCohomologyFinrank_trivial`). If the fibre is quasi-compact and
quasi-separated, the finrank of this cohomology does not change under extension to a field-valued
point above it, for instance a geometric one
(`CategoryTheory.IsPullback.finrank_cohomology_trivial_eq_fiberCohomologyFinrank`). In
degree zero the finrank is one for a universally closed, geometrically reduced and geometrically
connected fibre (`AlgebraicGeometry.Scheme.Hom.fiberCohomologyFinrank_zero_trivial_eq_one`). In a
family obtained by base change from a quasi-compact quasi-separated scheme over a field, every fibre
has the cohomology finranks of the original scheme.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

/-- **Fibre cohomology of the structure sheaf under base change.** For a cartesian square
`g' ≫ f = f' ≫ g` such that the fibre of `f` at `g s'` is quasi-compact and quasi-separated, the
structure sheaf cohomology of this fibre and that of the fibre of `f'` at `s'` have the same finrank
over the residue fields. This is an equality of dimensions when they are finite-dimensional. -/
theorem fiberCohomologyFinrank_trivial_baseChange
    {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}
    (H : IsPullback g' f' f g) (n : ℕ) (s' : S')
    [CompactSpace (f.fiber (g s'))] [QuasiSeparatedSpace (f.fiber (g s'))] :
    fiberCohomologyFinrank (InvertibleSheaf.trivial X').obj f' n s' =
      fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f n (g s') := by
  rw [← fiberCohomologyFinrank_congr (InvertibleSheaf.pullbackTrivialObjIso g')]
  exact H.fiberCohomologyFinrank_baseChange _ n s'

/-- **Cohomology of the structure sheaf of a fibre at a field-valued point.** Let `t : Spec k ⟶ S`
be a field-valued point at `s`, and let `Y` be the base change of `X` along `t`. If the fibre `X_s`
is quasi-compact and quasi-separated, `Hⁿ(Y, 𝒪_Y)` over `k` and `Hⁿ(X_s, 𝒪)` over `κ(s)` have the
same finrank. -/
theorem finrank_cohomology_trivial_eq_fiberCohomologyFinrank
    {X S : Scheme.{u}} {π : X ⟶ S} {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    {g : Y ⟶ X} {t : Spec (.of k) ⟶ S} (H : IsPullback g (Y ↘ Spec (.of k)) π t) (n : ℕ)
    {x : Spec (.of k)} {s : S} (hs : t x = s)
    [CompactSpace (π.fiber (t x))] [QuasiSeparatedSpace (π.fiber (t x))] :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj n) =
      fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj π n s := by
  rw [← hs, ← finrank_cohomology_congr k (InvertibleSheaf.pullbackTrivialObjIso g) n]
  exact H.finrank_cohomology_pullback_eq_fiberCohomologyFinrank _ n x

/-- In a family obtained by base change from a quasi-compact quasi-separated scheme
over a field, the fibre finranks of structure sheaf cohomology are those of the original scheme. -/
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

namespace AlgebraicGeometry.Scheme.Hom

/-- The fibre cohomology finrank of `𝒪_X` at `s` is the finrank over `κ(s)` of the cohomology
`Hⁿ(X_s, 𝒪_{X_s})` of the structure sheaf of the fibre. -/
theorem fiberCohomologyFinrank_trivial {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) (s : S) :
    fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f n s =
      letI := f.fiberOverSpecResidueField s
      Module.finrank (S.residueField s)
        (Cohomology (InvertibleSheaf.trivial (f.fiber s)).obj n) := by
  let := f.fiberOverSpecResidueField s
  rw [fiberCohomologyFinrank_def]
  exact finrank_cohomology_congr _ (InvertibleSheaf.pullbackTrivialObjIso (f.fiberι s)) n

/-- If the fibre `X_s` of `f` at `s` is universally closed, for instance proper, geometrically
reduced and geometrically connected over `κ(s)`, then it has only constant global functions:
`dim_{κ(s)} H⁰(X_s, 𝒪) = 1`. -/
@[simp↓]
theorem fiberCohomologyFinrank_zero_trivial_eq_one {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    [UniversallyClosed (f.fiberToSpecResidueField s)]
    [GeometricallyReduced (f.fiberToSpecResidueField s)]
    [GeometricallyConnected (f.fiberToSpecResidueField s)] :
    Modules.fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 0 s = 1 := by
  let K : Type u := S.residueField s
  let F : Scheme.{u} := f.fiber s
  let : F.Over (Spec (.of K)) := f.fiberOverSpecResidueField s
  have : UniversallyClosed (F ↘ Spec (.of K)) := ‹UniversallyClosed (f.fiberToSpecResidueField s)›
  have : GeometricallyReduced (F ↘ Spec (.of K)) :=
    ‹GeometricallyReduced (f.fiberToSpecResidueField s)›
  have : GeometricallyConnected (F ↘ Spec (.of K)) :=
    ‹GeometricallyConnected (f.fiberToSpecResidueField s)›
  rw [f.fiberCohomologyFinrank_trivial]
  exact finrank_cohomology_zero_trivial_eq_one_of_geometricallyReduced_of_geometricallyConnected K

end AlgebraicGeometry.Scheme.Hom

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
