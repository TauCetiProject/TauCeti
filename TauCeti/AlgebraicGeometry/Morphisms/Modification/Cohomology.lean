/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Length
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Leray
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Contraction
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Cohomology along modifications: injectivity on `H¹(𝒪)` and vanishing above the dimension

Let `X` be a normal integral scheme and `g : Y ⟶ X` a modification from a reduced scheme. Then
`𝒪_X ≅ g_* 𝒪_Y` (`TauCeti.AlgebraicGeometry.IsModification.isContraction`), so pullback
`H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X) ≅ H¹(Y, 𝒪_Y)` is injective
(`TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`), by
`AlgebraicGeometry.Scheme.Hom.cohomologyPullback_unit_one_injective`. This is the monotonicity on
which Lipman's resolution of two-dimensional schemes rests: the first cohomology of the structure
sheaf can only grow along modifications with reduced source of a normal surface.

For a modification `p : X ⟶ Spec A` from a reduced scheme `X` of a Noetherian local domain `A` of
dimension two, the closed fibre has dimension at most one, so when `X` is projective over `A`, or
more generally has an affine morphism to a projective spectrum, quasi-coherent cohomology on `X`
vanishes in degrees at least two
(`IsModification.subsingleton_cohomology_of_ringKrullDim_le_of_isAffineHom_to_proj`).
The map `H¹(X', N) ⟶ H⁰(X, R¹ g_* N)` of the five-term exact sequence of a morphism
`g : X' ⟶ X` (`AlgebraicGeometry.Scheme.Hom.lerayFiveTermMap`) is surjective once
`H²(X, g_* N) = 0`. For `X` as above
(reduced, with an affine morphism to a projective spectrum), `g` quasi-compact and
quasi-separated and `N` quasi-coherent, `g_* N` is quasi-coherent, so this holds
(`IsModification.lerayFiveTermMap_surjective_of_isAffineHom_to_proj`). When moreover `X` is
normal and integral, `g` is a modification from a reduced scheme and `N = 𝒪_{X'}`, then
`g_* 𝒪_{X'} ≅ 𝒪_X` (`TauCeti.AlgebraicGeometry.IsModification.isContraction`), and this is the
surjectivity in the short exact sequence
`0 ⟶ H¹(X, 𝒪_X) ⟶ H¹(X', 𝒪_{X'}) ⟶ H⁰(X, R¹ g_* 𝒪_{X'}) ⟶ 0` of Stacks, Lemma 54.8.1 (0AXF);
its exactness on the left and in the middle hold for every isomorphism `𝒪_X ≅ g_* 𝒪_{X'}`
(`AlgebraicGeometry.Scheme.Hom.lerayEdge_comp_cohomologyMap_one_injective` and
`AlgebraicGeometry.Scheme.Hom.exact_lerayEdge_comp_cohomologyMap_lerayFiveTermMap`).

If moreover `g` is affine away from a point `x` of `X`, then `R¹ g_* N` is supported at `x`, so it
vanishes as soon as `H⁰(X, R¹ g_* N)` does, and in particular as soon as `H¹(X', N) = 0`
(`AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_one_of_isAffineHom_morphismRestrict` and
`IsModification.isZero_higherDirectImage_one_of_isAffineHom_to_proj`). This is
the step of Stacks, Lemma 54.8.4 (0BG0), which deduces `R¹ g_* 𝒪_{X'} = 0` from
`H¹(X', 𝒪_{X'}) = 0`.

For a normal Noetherian local domain `A` of dimension at most two, a modification with reduced
source is an isomorphism away from the closed point. Its positive coherent cohomology therefore
has finite length over `A`, giving the finite numerical invariant used to maximize first
cohomology in the reduction to rational singularities. This requires no projective embedding.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`: pullback is
  injective on the first cohomology of the structure sheaf along a modification with reduced
  source of a normal integral scheme.
* `IsModification.subsingleton_cohomology_of_ringKrullDim_le_of_isAffineHom_to_proj`: on a
  modification from a reduced scheme of a Noetherian local domain `A` with an affine morphism to a
  projective spectrum, quasi-coherent cohomology vanishes in every positive degree at least
  `dim A`.
* `IsModification.lerayFiveTermMap_surjective_of_isAffineHom_to_proj`: on such a modification (from
  a reduced scheme) of a local ring of dimension at most two, `H¹(X', N) ⟶ H⁰(X, R¹ g_* N)` is
  surjective for every quasi-compact quasi-separated `g : X' ⟶ X` and quasi-coherent `N`.
* `IsModification.isZero_higherDirectImage_one_of_isAffineHom_to_proj`: on such a modification of a
  local ring of dimension at most two, if `g : X' ⟶ X` is quasi-compact, quasi-separated and affine
  away from one point, and `N` is quasi-coherent with `H¹(X', N) = 0`, then `R¹ g_* N = 0`.

## References

* [The Stacks Project, Lemma 54.8.1 (0AXF)](https://stacks.math.columbia.edu/tag/0AXF).
* [The Stacks Project, Lemma 54.8.5 (0B4P)](https://stacks.math.columbia.edu/tag/0B4P).
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

universe u

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **The first cohomology of the structure sheaf grows along modifications of a normal integral
scheme.** If `X` is a normal integral scheme and `g : Y ⟶ X` is a modification from a reduced
scheme, then `𝒪_X ≅ g_* 𝒪_Y` (`TauCeti.AlgebraicGeometry.IsModification.isContraction`), so
pullback `H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X) ≅ H¹(Y, 𝒪_Y)` is injective. -/
theorem cohomologyPullback_unit_one_injective [IsReduced Y] [IsIntegral X] [IsNormalScheme X]
    (g : Y ⟶ X) [IsModification g] :
    Function.Injective (g.cohomologyPullback (SheafOfModules.unit X.ringCatSheaf) 1) :=
  have := isContraction g
  g.cohomologyPullback_unit_one_injective fun _ ↦ inferInstance

open TauCeti.AlgebraicGeometry.Scheme.Modules in
/-- **Cohomology of a projective modification of a local scheme vanishes from its dimension
on.**
Let `A` be a Noetherian local domain and `p : X ⟶ Spec A` a modification from a reduced scheme
with an affine morphism to a projective spectrum, as for a scheme projective over `A`. Then every
quasi-coherent sheaf on `X` has vanishing cohomology in each degree `q ≠ 0` with `dim A ≤ q`. For
`dim A = 2` these are the degrees `q ≥ 2`. -/
theorem subsingleton_cohomology_of_ringKrullDim_le_of_isAffineHom_to_proj {A : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsReduced X]
    (p : X ⟶ Spec (.of A)) [IsModification p]
    {B : Type u} {σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : ℕ → σ}
    [GradedRing 𝒜]
    (f : X ⟶ Proj 𝒜) [IsAffineHom f] (F : X.Modules) [F.IsQuasicoherent] {q : ℕ}
    (hq : ringKrullDim A ≤ q) (hq₀ : q ≠ 0) : Subsingleton (Cohomology F q) := by
  apply p.subsingleton_cohomology_of_topologicalKrullDim_fiber_closedPoint_lt_of_isAffineHom_to_proj
    f F
  -- The closed fibre has dimension below `q`.
  rcases lt_or_ge 0 (ringKrullDim A) with hA | hA
  · exact (topologicalKrullDim_fiber_closedPoint_lt p hA).trans_le hq
  -- Over a field the closed fibre is all of `X`, of dimension at most `dim A = 0 < q`.
  have hX : topologicalKrullDim X ≤ 0 :=
    ((topologicalKrullDim_le p).trans_eq (topologicalKrullDim_Spec (.of A))).trans hA
  refine ((((p.fiberHomeo _).isHomeomorph.topologicalKrullDim_eq).trans_le
    (topologicalKrullDim_subspace_le X _)).trans hX).trans_lt ?_
  exact_mod_cast Nat.pos_of_ne_zero hq₀

open TauCeti.AlgebraicGeometry.Scheme.Modules in
/-- **The five-term map onto `H⁰(X, R¹ g_* N)` is surjective over a projective modification of a
local surface.** Let `A` be a Noetherian local domain of dimension at most two and
`p : X ⟶ Spec A` a modification from a reduced scheme with an affine morphism to a projective
spectrum, as for a scheme projective over `A`. Then for every quasi-compact quasi-separated
morphism `g : Y ⟶ X` and every quasi-coherent `N` on `Y`, the map `H¹(Y, N) ⟶ H⁰(X, R¹ g_* N)`
of the five-term exact sequence (`AlgebraicGeometry.Scheme.Hom.lerayFiveTermMap`) is surjective:
`g_* N` is quasi-coherent, so `H²(X, g_* N) = 0`.

For `X` normal and integral, `g` a modification from a reduced scheme and `N = 𝒪_Y`, the
structure map `𝒪_X ⟶ g_* 𝒪_Y` is an isomorphism (`isContraction`), and together with
`AlgebraicGeometry.Scheme.Hom.lerayEdge_comp_cohomologyMap_one_injective` and
`AlgebraicGeometry.Scheme.Hom.exact_lerayEdge_comp_cohomologyMap_lerayFiveTermMap` this is the
short exact sequence `0 ⟶ H¹(X, 𝒪_X) ⟶ H¹(Y, 𝒪_Y) ⟶ H⁰(X, R¹ g_* 𝒪_Y) ⟶ 0` of Stacks,
Lemma 54.8.1 (0AXF). -/
@[stacks 0AXF "the surjectivity on the right, for `X` with an affine morphism to a projective
spectrum; exactness on the left and in the middle is
`lerayEdge_comp_cohomologyMap_one_injective` and
`exact_lerayEdge_comp_cohomologyMap_lerayFiveTermMap`; the support of `R¹ g_* 𝒪` is not proved"]
theorem lerayFiveTermMap_surjective_of_isAffineHom_to_proj {A : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsReduced X]
    (p : X ⟶ Spec (.of A)) [IsModification p]
    {B : Type u} {σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : ℕ → σ}
    [GradedRing 𝒜] (f : X ⟶ Proj 𝒜) [IsAffineHom f] (hA : ringKrullDim A ≤ 2)
    (g : Y ⟶ X) [QuasiCompact g] [QuasiSeparated g] (N : Y.Modules) [N.IsQuasicoherent] :
    Function.Surjective (g.lerayFiveTermMap N) :=
  have := subsingleton_cohomology_of_ringKrullDim_le_of_isAffineHom_to_proj p f
    ((Scheme.Modules.pushforward g).obj N) (q := 2) (by exact_mod_cast hA) two_ne_zero
  g.lerayFiveTermMap_surjective N

open TauCeti.AlgebraicGeometry.Scheme.Modules in
/-- **A morphism affine away from one point of a projective modification of a local surface has no
`R¹` when it has no `H¹`.** Let `A` be a Noetherian local domain of dimension at most two and
`p : X ⟶ Spec A` a modification from a reduced scheme with an affine morphism to a projective
spectrum. Let `g : Y ⟶ X` be quasi-compact and quasi-separated, and affine over an open `U` of `X`
containing every point other than `x`. For a quasi-coherent `N` on `Y` with `H¹(Y, N) = 0`, the
higher direct image `R¹ g_* N` vanishes. -/
@[stacks 0BG0 "the step `H¹(X', 𝒪_{X'}) = 0 ⟹ R¹ g_* 𝒪_{X'} = 0` of the proof, for `X` with an
affine morphism to a projective spectrum"]
theorem isZero_higherDirectImage_one_of_isAffineHom_to_proj {A : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsReduced X]
    (p : X ⟶ Spec (.of A)) [IsModification p]
    {B : Type u} {σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : ℕ → σ}
    [GradedRing 𝒜] (f : X ⟶ Proj 𝒜) [IsAffineHom f] (hA : ringKrullDim A ≤ 2)
    (g : Y ⟶ X) [QuasiCompact g] [QuasiSeparated g] {U : X.Opens} {x : X}
    (hU : (U : Set X)ᶜ ⊆ {x}) [IsAffineHom (g ∣_ U)] (N : Y.Modules) [N.IsQuasicoherent]
    [Subsingleton (Cohomology N 1)] :
    CategoryTheory.Limits.IsZero ((g.higherDirectImage 1).obj N) :=
  -- `g_* N` is quasi-coherent, so `H²(X, g_* N) = 0`.
  have := subsingleton_cohomology_of_ringKrullDim_le_of_isAffineHom_to_proj p f
    ((Scheme.Modules.pushforward g).obj N) (q := 2) (by exact_mod_cast hA) two_ne_zero
  g.isZero_higherDirectImage_one_of_isAffineHom_morphismRestrict N hU

/-- Positive coherent cohomology on a modification with reduced source of a normal Noetherian
local scheme of dimension at most two has finite length over the base ring. -/
theorem isFiniteLength_cohomology_succ_of_ringKrullDim_le_two {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    {X : Scheme.{u}} [IsReduced X] [X.Over (Spec (.of A))]
    [IsModification (X ↘ Spec (.of A))] (hA : ringKrullDim A ≤ 2)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    IsFiniteLength A (Scheme.Modules.Cohomology M (q + 1)) :=
  Scheme.Modules.isFiniteLength_cohomology_succ_of_isProper
    ((X ↘ Spec (.of A)).centre_subset_singleton_closedPoint hA) M q

end TauCeti.AlgebraicGeometry.IsModification
