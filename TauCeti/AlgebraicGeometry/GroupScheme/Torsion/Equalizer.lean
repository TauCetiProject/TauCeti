/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Point
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.Algebra.Group.Coprime
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected

/-!
# Torsion points of a group scheme with unramified multiplication

Let `G` be a group scheme over `S` and `n` an integer such that multiplication by `n` on `G` is
unramified, for instance étale. Two points `x y : Z ⟶ G` with values in some `Z` over `S`, both
killed by `n`, agree on an open subscheme of `Z`: they factor
through the `n`-torsion `G[n]`, which is unramified over `S`, and the equalizer of two morphisms
into an unramified scheme is open (`isOpenImmersion_equalizer_ι_left`). If `G` is separated over
`S` the equalizer is also closed. So over a connected `Z` two such points that agree somewhere
are equal: the `n`-torsion does not ramify when multiplication by `n` is unramified, for instance
étale, as on an abelian scheme with `n` invertible on the base.

## Main results

* `TauCeti.GroupScheme.isOpenImmersion_equalizer_ι_left_of_zpow_eq_one`: two points killed by `n`
  agree on an open subscheme.
* `TauCeti.GroupScheme.isClopen_range_equalizer_ι_left_of_zpow_eq_one`: for `G` separated, the
  set where two points killed by `n` agree is open and closed.
* `TauCeti.GroupScheme.eq_of_zpow_eq_one_of_comp_eq`: for `G` separated and `Z` connected, two
  points killed by `n` that agree after composition with some `W ⟶ Z`, `W` nonempty, are equal.
* `TauCeti.GroupScheme.eq_one_of_zpow_eq_one_of_comp_zpow_eq_one`: for `G` separated and `Z`
  connected, a point killed by `n` whose composition with some `W ⟶ Z`, `W` nonempty, is killed by
  an integer prime to `n` is the unit point.

## References

* The Stacks Project, Tag 024T.
* `TauCeti.GroupScheme.eq_one_of_zpow_eq_one_of_comp_zpow_eq_one` is adapted from a step of
  `New.ThetaObject.HasSpanningCoords.eq_zero_of_isTranslationLift` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry (Unramified ext_of_preconnectedSpace_of_formallyUnramified)

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {n : ℤ} {Z : Over S}

/-- **Torsion points agree on an open subscheme.** If multiplication by `n` on the group scheme
`G` is unramified, two points of `G` with values in `Z` that are killed by `n` agree on an open
subscheme of `Z`: their equalizer is an open immersion. -/
theorem isOpenImmersion_equalizer_ι_left_of_zpow_eq_one [Unramified (𝟙 G ^ n).left]
    {x y : Z ⟶ G} (hx : x ^ n = 1) (hy : y ^ n = 1) :
    IsOpenImmersion (equalizer.ι x y).left := by
  obtain ⟨x, rfl⟩ := (exists_comp_torsionPoint_iff x).2 hx
  obtain ⟨y, rfl⟩ := (exists_comp_torsionPoint_iff y).2 hy
  -- As `G[n] ⟶ G` is a monomorphism, the equalizer of the two points of `G` is the equalizer of
  -- the two points of `G[n]`, which is open since `G[n]` is unramified over `S`.
  let e := (isEqualizerCompMono (equalizerIsEqualizer x y)
    (torsionPoint G n)).conePointUniqueUpToIso
    (equalizerIsEqualizer (x ≫ torsionPoint G n) (y ≫ torsionPoint G n))
  have he : e.hom ≫ equalizer.ι (x ≫ torsionPoint G n) (y ≫ torsionPoint G n) = equalizer.ι x y :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  -- the structure morphism of `G[n]` is, by definition, the second projection
  have : Unramified (Over.mk (pullback.snd ((𝟙 G ^ n).left) η[G].left)).hom :=
    inferInstanceAs (Unramified (pullback.snd ((𝟙 G ^ n).left) η[G].left))
  have he' : equalizer.ι (x ≫ torsionPoint G n) (y ≫ torsionPoint G n) =
      e.inv ≫ equalizer.ι x y := (Iso.eq_inv_comp e).2 he
  rw [he', Over.comp_left]
  infer_instance

/-- **Torsion points agree on an open and closed set.** Let `G` be a separated group scheme over
`S` on which multiplication by `n` is unramified. The set of points of `Z` over which two points
of `G` with values in `Z`, both killed by `n`, agree is open and closed. -/
theorem isClopen_range_equalizer_ι_left_of_zpow_eq_one [IsSeparated G.hom]
    [Unramified (𝟙 G ^ n).left] {x y : Z ⟶ G} (hx : x ^ n = 1) (hy : y ^ n = 1) :
    IsClopen (Set.range (equalizer.ι x y).left) := by
  have := isOpenImmersion_equalizer_ι_left_of_zpow_eq_one hx hy
  exact ⟨(equalizer.ι x y).left.isClosedEmbedding.isClosed_range,
    (equalizer.ι x y).left.isOpenEmbedding.isOpen_range⟩

/-- **Torsion points that agree somewhere are equal.** Let `G` be a separated group scheme over
`S` on which multiplication by `n` is unramified, and let `Z` be connected. Two points of `G`
with values in `Z` that are killed by `n`, and that agree after composition with some
`q : W ⟶ Z` with `W` nonempty, are equal. -/
theorem eq_of_zpow_eq_one_of_comp_eq [IsSeparated G.hom] [Unramified (𝟙 G ^ n).left]
    [PreconnectedSpace Z.left] {x y : Z ⟶ G} (hx : x ^ n = 1) (hy : y ^ n = 1) {W : Over S}
    [Nonempty W.left] (q : W ⟶ Z) (hq : q ≫ x = q ≫ y) : x = y := by
  obtain ⟨x, rfl⟩ := (exists_comp_torsionPoint_iff x).2 hx
  obtain ⟨y, rfl⟩ := (exists_comp_torsionPoint_iff y).2 hy
  let s := pullback.snd ((𝟙 G ^ n).left) η[G].left
  have : IsSeparated ((𝟙 G ^ n).left ≫ G.hom) := by rwa [Over.w]
  have : IsSeparated (𝟙 G ^ n).left := .of_comp _ G.hom
  -- the structure morphism of `G[n]` is, by definition, the second projection `s`
  have hs : x.left ≫ s = y.left ≫ s := (Over.w x).trans (Over.w y).symm
  have hq' : q ≫ x = q ≫ y := torsionPoint_hom_ext G (by simpa using hq)
  -- both points factor through `G[n]`, which is unramified and separated over `S`
  have hxy : x.left = y.left :=
    ext_of_preconnectedSpace_of_formallyUnramified s hs q.left <| by
      simpa only [Over.comp_left] using congr(($hq').left)
  rw [Over.OverMorphism.ext hxy]

/-- **Torsion of coprime orders.** Let `G` be a separated group scheme over `S` on which
multiplication by `n` is unramified, and let `Z` be connected. A point `x` of `G` with values in `Z`
that is killed by `n`, and whose composition with some `q : W ⟶ Z`, `W` nonempty, is killed by an
integer `m` prime to `n`, is the unit point. -/
theorem eq_one_of_zpow_eq_one_of_comp_zpow_eq_one [IsSeparated G.hom]
    [Unramified (𝟙 G ^ n).left] [PreconnectedSpace Z.left] {x : Z ⟶ G} (hx : x ^ n = 1) {m : ℤ}
    (hmn : IsCoprime m n) {W : Over S} [Nonempty W.left] (q : W ⟶ Z) (hq : (q ≫ x) ^ m = 1) :
    x = 1 := by
  refine eq_of_zpow_eq_one_of_comp_eq hx (one_zpow n) q ?_
  rw [MonObj.comp_one]
  exact hmn.eq_of_zpow_eq_zpow (by rw [hq, one_zpow])
    (by rw [← GrpObj.comp_zpow, hx, MonObj.comp_one, one_zpow])

end TauCeti.GroupScheme
