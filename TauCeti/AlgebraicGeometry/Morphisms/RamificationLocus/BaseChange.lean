/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus.IdealSheaf
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.CokernelPullback
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback

/-!
# Base change of the ramification and branch loci

Let `f : X ⟶ Y` be a morphism of schemes over `Spec R` whose sheaf of relative differentials
`cokernel (cotangentMap R f)` is of finite type, for instance a morphism locally of finite type.
The ramification ideal sheaf `ramificationIdealSheaf R f`, the zeroth Fitting ideal sheaf of the
relative differentials, cuts out exactly the ramification locus of `f`
(`TauCeti.AlgebraicGeometry.support_ramificationIdealSheaf`).

Since the relative differentials are compatible with every base change
(`TauCeti.AlgebraicGeometry.cotangentCokernelPullbackIso`) and Fitting ideals commute with
pullback, so are the ramification ideal sheaf and the ramification locus. Let
`X' = X ×_Y Y'` be the base change of `f` along a morphism `g_Y : Y' ⟶ Y` of schemes over
`Spec R`, with projections `g_X : X' ⟶ X` and `f' : X' ⟶ Y'`. Then:

* `f'` is ramified at `x'` exactly when `f` is ramified at `g_X x'`
  (`CategoryTheory.IsPullback.ramificationLocus_eq_preimage`);
* `y'` is a branch point of `f'` exactly when `g_Y y'` is a branch point of `f`
  (`CategoryTheory.IsPullback.branchLocus_eq_preimage`).

If moreover `g_X` is surjective, for instance when `g_Y` is, then `f'` is formally unramified
exactly when `f` is (`CategoryTheory.IsPullback.formallyUnramified_iff`). Formal unramifiedness
thus descends along every surjective base change, flat or not, for morphisms whose relative
differentials are of finite type. Mathlib's descent of formal unramifiedness
(`AlgebraicGeometry.FormallyUnramified` along `@Surjective ⊓ @Flat ⊓ @QuasiCompact`) makes the
opposite trade-off: it places no finiteness hypothesis on `f`, but asks for a flat, quasi-compact
base change.

The base change `g_Y` is arbitrary: it may be a base change of the ground ring, the inclusion of
a fibre, or an open immersion. For a field extension `K / k` and a morphism `f` of `k`-schemes
locally of finite type, with `X_K = X ×_k K` and `Y_K = Y ×_k K` viewed as `k`-schemes, this says
that extending the constants to `K` creates no new branch points and loses none: the branch locus
of the base change of `f` is the preimage of the branch locus of `f`. No assumption is placed on
`k`, on `K / k`, which may be transcendental or inseparable, or on the schemes.

Étaleness, which also asks for flatness, descends along base changes `g_Y` that are fpqc covers
(`TauCeti.AlgebraicGeometry.IsFpqcCover`), such as a field extension of the constants or any
surjective, flat morphism that is quasi-compact or locally of finite presentation: for an open `U`
of `Y`, the base change `f'` is étale at every point over `g_Y⁻¹ U` exactly when `f` is étale at
every point over `U` (`CategoryTheory.IsPullback.disjoint_preimage_nonEtaleLocus_iff`).

## Main results

* `CategoryTheory.IsPullback.ramificationLocus_eq_preimage`: the ramification locus of a base
  change is the preimage of the ramification locus.
* `CategoryTheory.IsPullback.branchLocus_eq_preimage`: the branch locus of a base change is the
  preimage of the branch locus.
* `CategoryTheory.IsPullback.formallyUnramified_iff`: along a surjective base change, a morphism
  with relative differentials of finite type is formally unramified iff its base change is.
* `CategoryTheory.IsPullback.disjoint_preimage_nonEtaleLocus_iff`: along an fpqc cover, a morphism
  is étale over an open iff its base change is étale over the preimage of that open.

## References

* The Stacks Project, Section 29.36 (Tag 02G3), *Unramified morphisms*, and Tag 0C3C (Fitting
  ideals of finite-type quasi-coherent modules).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section IV.2.
* Mathlib's descent of morphism properties, `Mathlib.CategoryTheory.MorphismProperty.Descent`
  (`CategoryTheory.MorphismProperty.iff_of_isPullback`), and fpqc descent of étaleness,
  `Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent`, both by Christian Merten, for
  `CategoryTheory.IsPullback.disjoint_preimage_nonEtaleLocus_iff`.
-/

public section

universe u

open CategoryTheory Limits

namespace CategoryTheory.IsPullback

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g_X : X' ⟶ X} {g_Y : Y' ⟶ Y}
  (H : IsPullback g_X f' f g_Y) (R : Type u) [CommRing R]
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [X'.Over (Spec (.of R))]
  [Y'.Over (Spec (.of R))] [f.IsOver (Spec (.of R))] [f'.IsOver (Spec (.of R))]
  [g_X.IsOver (Spec (.of R))] [g_Y.IsOver (Spec (.of R))]

include H

/-- **The ramification locus of a base change is the preimage of the ramification locus.** Let
`X' = X ×_Y Y'` be the base change of a morphism `f : X ⟶ Y` of `R`-schemes along an
`R`-morphism `g_Y : Y' ⟶ Y`, with projections `g_X : X' ⟶ X` and `f' : X' ⟶ Y'`, and suppose
the relative differentials of `f` are of finite type (for instance `f` locally of finite type).
Then `f'` is ramified at `x'` exactly when `f` is ramified at `g_X x'`. -/
theorem ramificationLocus_eq_preimage [(cokernel (cotangentMap R f)).IsFiniteType] :
    f'.ramificationLocus = g_X ⁻¹' f.ramificationLocus := by
  have : (cokernel (cotangentMap R f')).IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso (R := X'.ringCatSheaf) (cotangentCokernelPullbackIso R H)
  -- Fitting ideals commute with pullback, so the ramification ideal sheaf does too.
  have hI : (ramificationIdealSheaf R f).comap g_X = ramificationIdealSheaf R f' := by
    rw [ramificationIdealSheaf_eq_fittingIdeal_cokernel R f,
      ramificationIdealSheaf_eq_fittingIdeal_cokernel R f',
      ← Scheme.Modules.fittingIdeal_pullback g_X (cokernel (cotangentMap R f)) 0]
    exact Scheme.Modules.fittingIdeal_congr _ (cotangentCokernelPullbackIso R H) 0
  rw [← support_ramificationIdealSheaf R f', ← hI, Scheme.IdealSheafData.support_comap,
    ← support_ramificationIdealSheaf R f, TopologicalSpace.Closeds.coe_preimage]

/-- **The branch locus of a base change is the preimage of the branch locus.** Let
`X' = X ×_Y Y'` be the base change of a morphism `f : X ⟶ Y` of `R`-schemes along an
`R`-morphism `g_Y : Y' ⟶ Y`, with projections `g_X : X' ⟶ X` and `f' : X' ⟶ Y'`, and suppose
the relative differentials of `f` are of finite type (for instance `f` locally of finite type).
Then a point `y'` of `Y'` is a branch point of `f'` exactly when `g_Y y'` is a branch point of
`f`. For a field extension `K / k`, extending the constants creates no new branch points. -/
theorem branchLocus_eq_preimage [(cokernel (cotangentMap R f)).IsFiniteType] :
    f'.branchLocus = g_Y ⁻¹' f.branchLocus := by
  rw [Scheme.Hom.branchLocus_def, Scheme.Hom.branchLocus_def, H.ramificationLocus_eq_preimage R,
    Scheme.image_preimage_eq_of_isPullback H]

/-- **Formal unramifiedness descends along surjective base changes, for morphisms with relative
differentials of finite type.** Let `X' = X ×_Y Y'` be the base change of a morphism
`f : X ⟶ Y` of `R`-schemes along an `R`-morphism `g_Y : Y' ⟶ Y`, with the projection
`g_X : X' ⟶ X` surjective (for instance when `g_Y` is surjective, as for a field extension of
the constants), and suppose the relative differentials of `f` are of finite type (for instance
`f` locally of finite type). Then the projection `f' : X' ⟶ Y'` is formally unramified iff `f`
is. No flatness of `g_Y` is needed, in exchange for the finiteness hypothesis on the relative
differentials of `f`. -/
theorem formallyUnramified_iff [(cokernel (cotangentMap R f)).IsFiniteType] [Surjective g_X] :
    FormallyUnramified f' ↔ FormallyUnramified f := by
  rw [← Scheme.Hom.ramificationLocus_eq_empty_iff, ← Scheme.Hom.ramificationLocus_eq_empty_iff,
    H.ramificationLocus_eq_preimage R, Set.preimage_eq_empty_iff, g_X.surjective.range_eq,
    Set.disjoint_univ]

end CategoryTheory.IsPullback

namespace CategoryTheory.IsPullback

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g_X : X' ⟶ X} {g_Y : Y' ⟶ Y}

/-- **Étaleness over an open descends along fpqc covers.** Let `X' = X ×_Y Y'` be the base change
of a morphism `f : X ⟶ Y` along an fpqc cover `g_Y : Y' ⟶ Y`, for instance a surjective, flat
morphism that is quasi-compact or locally of finite presentation, with projections
`g_X : X' ⟶ X` and `f' : X' ⟶ Y'`, and let `U` be an open of `Y`. Then `f'` is étale at every
point over `g_Y⁻¹ U` exactly when `f` is étale at every point over `U`. For `U = Y` this is the
descent of étaleness. -/
theorem disjoint_preimage_nonEtaleLocus_iff (H : IsPullback g_X f' f g_Y) [IsFpqcCover g_Y]
    (U : Y.Opens) :
    Disjoint (f' ⁻¹ᵁ (g_Y ⁻¹ᵁ U) : Set X') f'.nonEtaleLocus ↔
      Disjoint (f ⁻¹ᵁ U : Set X) f.nonEtaleLocus := by
  rw [← Scheme.Hom.etale_morphismRestrict_iff, ← Scheme.Hom.etale_morphismRestrict_iff]
  -- Over `U`, the restriction of `f'` is the base change of the restriction of `f` along the
  -- restriction of `g_Y`, which is again an fpqc cover.
  have hsq := (isPullback_morphismRestrict f' (g_Y ⁻¹ᵁ U)).paste_vert H.flip
  rw [← morphismRestrict_ι] at hsq
  have hU := hsq.of_bot' (isPullback_morphismRestrict f U)
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @Etale.{u} (Q := RingHom.Etale)
  have := IsFpqcCover.descendsAlong @Etale.{u}
  exact MorphismProperty.iff_of_isPullback (Q := @IsFpqcCover) hU
    (MorphismProperty.of_isPullback (isPullback_morphismRestrict g_Y U).flip ‹_›)

end CategoryTheory.IsPullback
