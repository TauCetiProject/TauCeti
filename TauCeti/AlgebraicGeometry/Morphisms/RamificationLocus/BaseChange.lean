/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus.IdealSheaf

/-!
# Base change of the ramification and branch loci

Let `f : X ⟶ Y` be a morphism of schemes over `Spec R` whose sheaf of relative differentials
`cokernel (cotangentMap R f)` is of finite type, for instance a morphism locally of finite type.
The ramification ideal sheaf `ramificationIdealSheaf R f`, the zeroth Fitting ideal sheaf of the
relative differentials, cuts out exactly the ramification locus of `f`
(`TauCeti.AlgebraicGeometry.support_ramificationIdealSheaf`).

Since the ramification ideal sheaf is compatible with every base change `R → S`
(`TauCeti.AlgebraicGeometry.comap_ramificationIdealSheaf`), so is the ramification locus. Let
`X' = X ×_R S` and `Y' = Y ×_R S`, with projections `g_X : X' ⟶ X` and `g_Y : Y' ⟶ Y`, and let
`f' : X' ⟶ Y'` be an `S`-morphism with `g_X ≫ f = f' ≫ g_Y`. Then:

* `f'` is ramified at `x'` exactly when `f` is ramified at `g_X x'`
  (`CategoryTheory.IsPullback.ramificationLocus_eq_preimage`);
* `y'` is a branch point of `f'` exactly when `g_Y y'` is a branch point of `f`
  (`CategoryTheory.IsPullback.branchLocus_eq_preimage`), since the square formed by `g_X`, `f'`,
  `f` and `g_Y` is cartesian.

If moreover `g_X` is surjective, for instance when `Spec S ⟶ Spec R` is, then `f'` is formally
unramified exactly when `f` is
(`CategoryTheory.IsPullback.formallyUnramified_iff`). Formal unramifiedness thus descends along
every surjective base change, flat or not, for morphisms whose relative differentials are of
finite type. Mathlib's descent of formal unramifiedness (`AlgebraicGeometry.FormallyUnramified`
along `@Surjective ⊓ @Flat ⊓ @QuasiCompact`) makes the opposite trade-off: it places no finiteness
hypothesis on `f`, but asks for a flat, quasi-compact base change.

For a field extension `K / k` and a morphism `f` of `k`-schemes locally of finite type, this says
that extending the constants to `K` creates no new branch points and loses none: the branch locus
of the base change of `f` is the preimage of the branch locus of `f`. No assumption is placed on
`k`, on `K / k`, which may be transcendental or inseparable, or on the schemes.

## Main results

* `CategoryTheory.IsPullback.ramificationLocus_eq_preimage`: the ramification locus of a base
  change is the preimage of the ramification locus.
* `CategoryTheory.IsPullback.branchLocus_eq_preimage`: the branch locus of a base change is the
  preimage of the branch locus.
* `CategoryTheory.IsPullback.formallyUnramified_iff`: along a surjective base change, a morphism
  with relative differentials of finite type is formally unramified iff its base change is.

## References

* The Stacks Project, Section 29.36 (Tag 02G3), *Unramified morphisms*, and Tag 0C3C (Fitting
  ideals of finite-type quasi-coherent modules).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section IV.2.
-/

public section

universe u

open CategoryTheory Limits

namespace CategoryTheory.IsPullback

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y X' Y' : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [X'.Over (Spec (.of S))] [Y'.Over (Spec (.of S))]
  {f : X ⟶ Y} [f.IsOver (Spec (.of R))] {f' : X' ⟶ Y'} [f'.IsOver (Spec (.of S))]
  {g_X : X' ⟶ X} {g_Y : Y' ⟶ Y}

/-- **The ramification locus of a base change is the preimage of the ramification locus.** Let
`X' = X ×_R S` and `Y' = Y ×_R S` be the base changes of `R`-schemes `X` and `Y` along `R → S`,
and let `f' : X' ⟶ Y'` be an `S`-morphism lying over `f : X ⟶ Y`, whose relative differentials are
of finite type (for instance `f` locally of finite type). Then `f'` is ramified at `x'` exactly
when `f` is ramified at the image of `x'` in `X`. -/
theorem ramificationLocus_eq_preimage [(cokernel (cotangentMap R f)).IsFiniteType]
    (H_X : IsPullback g_X (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (H_Y : IsPullback g_Y (Y' ↘ Spec (.of S)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (w : g_X ≫ f = f' ≫ g_Y) :
    f'.ramificationLocus = g_X ⁻¹' f.ramificationLocus := by
  have : (cokernel (cotangentMap S f')).IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso (R := X'.ringCatSheaf)
      (cotangentCokernelBaseChangeIso H_X H_Y w)
  rw [← support_ramificationIdealSheaf S f', ← comap_ramificationIdealSheaf H_X H_Y w,
    Scheme.IdealSheafData.support_comap, ← support_ramificationIdealSheaf R f,
    TopologicalSpace.Closeds.coe_preimage]

/-- **The branch locus of a base change is the preimage of the branch locus.** Let
`X' = X ×_R S` and `Y' = Y ×_R S` be the base changes of `R`-schemes `X` and `Y` along `R → S`,
and let `f' : X' ⟶ Y'` be an `S`-morphism lying over `f : X ⟶ Y`, whose relative differentials are
of finite type (for instance `f` locally of finite type). Then a point `y'` of `Y'` is a branch
point of `f'` exactly when its image in `Y` is a branch point of `f`. For a field extension
`K / k`, extending the constants creates no new branch points. -/
theorem branchLocus_eq_preimage [(cokernel (cotangentMap R f)).IsFiniteType]
    (H_X : IsPullback g_X (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (H_Y : IsPullback g_Y (Y' ↘ Spec (.of S)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (w : g_X ≫ f = f' ≫ g_Y) :
    f'.branchLocus = g_Y ⁻¹' f.branchLocus := by
  -- The square formed by `g_X`, `f'`, `f` and `g_Y` is cartesian, by pasting with `H_Y`.
  have H : IsPullback g_X f' f g_Y :=
    IsPullback.of_bot (by simpa only [comp_over] using H_X) w H_Y
  rw [Scheme.Hom.branchLocus_def, Scheme.Hom.branchLocus_def,
    H_X.ramificationLocus_eq_preimage H_Y w, Scheme.image_preimage_eq_of_isPullback H]

/-- **Formal unramifiedness descends along surjective base changes, for morphisms with relative
differentials of finite type.** Let `X' = X ×_R S` and
`Y' = Y ×_R S` be the base changes of `R`-schemes `X` and `Y` along `R → S`, with the projection
`g_X : X' ⟶ X` surjective (for instance when `Spec S ⟶ Spec R` is surjective, as for a field
extension), and let `f' : X' ⟶ Y'` be an `S`-morphism lying over `f : X ⟶ Y`, whose relative
differentials are of finite type (for instance `f` locally of finite type). Then `f'` is formally
unramified iff `f` is. No flatness of `S` over `R` is needed, in exchange for the finiteness
hypothesis on the relative differentials of `f`. -/
theorem formallyUnramified_iff [(cokernel (cotangentMap R f)).IsFiniteType] [Surjective g_X]
    (H_X : IsPullback g_X (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (H_Y : IsPullback g_Y (Y' ↘ Spec (.of S)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (w : g_X ≫ f = f' ≫ g_Y) :
    FormallyUnramified f' ↔ FormallyUnramified f := by
  rw [← Scheme.Hom.ramificationLocus_eq_empty_iff, ← Scheme.Hom.ramificationLocus_eq_empty_iff,
    H_X.ramificationLocus_eq_preimage H_Y w, Set.preimage_eq_empty_iff, g_X.surjective.range_eq,
    Set.disjoint_univ]

end CategoryTheory.IsPullback
