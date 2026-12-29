/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.EqualizerCarrier
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Equalizer

/-!
# Torsion points of an elliptic curve agree on an open and closed subscheme

Let `E` be an elliptic curve over a scheme `S` and `n` an integer invertible in every residue
field of `S`. Two points `x y : Z ⟶ E` with values in some `Z` over `S`, both killed by
multiplication by `n`, agree on an open and closed subscheme of `Z`. The equalizer of `x` and `y`
is closed in `Z` because `E` is separated over `S` (Mathlib's
`isClosedImmersion_equalizer_ι_left`). It is open because multiplication by `n` on `E` is étale
(`EllipticCurveGeom.etale_mulBy_left_of_forall_intCast_ne_zero`), by the statements for group
schemes with unramified multiplication by `n`
(`TauCeti.GroupScheme.isOpenImmersion_equalizer_ι_left_of_zpow_eq_one` and
`TauCeti.GroupScheme.isClopen_range_equalizer_ι_left_of_zpow_eq_one`).

Applied to `[d]x` and the zero point, this makes each condition `[d]x = 0` open and closed
inside the closed locus where `[n]x = 0`. So the locus where a point is killed by `n`, and at no
point of `Z` by a proper divisor `d` of `n`, is open and closed in the locus where it is killed by
`n`. This is how the points of exact order `n` in every fibre are cut out of a family of elliptic
curves with a point, such as the universal Tate normal form, once `n` is inverted. Without the
invertibility of `n` the equalizer need not be open: over a field of characteristic `p`, the
zero section of `E[p]` is the equalizer of the inclusion `E[p] ⟶ E` and the zero point, and it
is not an open immersion, as the local ring of `E[p]` at the origin is not a field.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.range_equalizer_ι_left_one`: the equalizer of a
  point and the zero point is the set where the point meets the zero section.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isOpenImmersion_equalizer_ι_left_of_mulBy_eq_one`:
  two points killed by `n` agree on an open subscheme.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_opens_ι_comp_left_eq_of_mulBy_eq_one`:
  two sections killed by `n` with the same base change along `f : S' ⟶ S` agree near every point of
  the image of `f`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isClopen_range_equalizer_ι_left_of_mulBy_eq_one`:
  the set where they agree is open and closed.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isOpenImmersion_equalizer_ι_comp_mulBy_left`: for
  any point `x`, the locus where `[d]x = 0` is open in the locus where `[n]x = 0`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.3.1.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) {n : ℤ} {Z : Over S}

/-- **Where a point meets the zero section.** For a point `x` of `E` with values in `Z`, the image
of the equalizer of `x` and the zero point is the set of points of `Z` at which `x` meets the zero
section. -/
theorem range_equalizer_ι_left_one (x : Z ⟶ Over.mk E.structureMap) :
    Set.range (equalizer.ι x 1).left = {z | x.left z = E.zero (Z.hom z)} := by
  simpa using range_equalizer_ι_left_of_left_eq_hom_comp x 1 η[Over.mk E.structureMap] (by simp)

/-- **Torsion points agree on an open subscheme.** If the integer `n` is invertible in every
residue field of `S`, two points of `E` with values in `Z` which are killed by multiplication by
`n` agree on an open subscheme of `Z`: their equalizer is an open immersion into `Z`. It is also
a closed immersion, as for any two points of the separated scheme `E` over `S`. -/
theorem isOpenImmersion_equalizer_ι_left_of_mulBy_eq_one
    (hn : ∀ s : S, (n : S.residueField s) ≠ 0) {x y : Z ⟶ Over.mk E.structureMap}
    (hx : x ≫ E.mulBy n = 1) (hy : y ≫ E.mulBy n = 1) :
    IsOpenImmersion (equalizer.ι x y).left := by
  have : Etale (𝟙 (Over.mk E.structureMap) ^ n).left :=
    E.mulBy_eq_zpow n ▸ E.etale_mulBy_left_of_forall_intCast_ne_zero hn
  rw [comp_mulBy] at hx hy
  exact GroupScheme.isOpenImmersion_equalizer_ι_left_of_zpow_eq_one hx hy

/-- **Torsion sections which agree after a base change agree nearby.** Let the integer `n` be
invertible in every residue field of `S`, and let `x` and `y` be `S`-points of `E` killed by
multiplication by `n`. If `x` and `y` have the same base change along `f : S' ⟶ S`, for instance
along a geometric point of `S`, then they agree on an open neighbourhood of every point
`s` in the image of `f`. -/
theorem exists_opens_ι_comp_left_eq_of_mulBy_eq_one
    (hn : ∀ s : S, (n : S.residueField s) ≠ 0) {x y : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hx : x ≫ E.mulBy n = 1) (hy : y ≫ E.mulBy n = 1) {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S} (hg : IsPullback g E'.structureMap E.structureMap f)
    (h0 : E'.zero ≫ g = f ≫ E.zero) (h : pointsPullback hg h0 x = pointsPullback hg h0 y)
    {s : S} {s' : S'} (hs : f s' = s) : ∃ U : S.Opens, s ∈ U ∧ U.ι ≫ x.left = U.ι ≫ y.left := by
  subst hs
  have := E.isOpenImmersion_equalizer_ι_left_of_mulBy_eq_one hn hx hy
  refine exists_opens_ι_comp_left_eq x y ((range_equalizer_ι_left_of_section x y).ge ?_)
  have h' : f ≫ x.left = f ≫ y.left := by
    rw [← pointsPullback_left_comp hg h0, h, pointsPullback_left_comp]
  simpa using congr($h' s')

/-- **Torsion points agree on an open and closed set.** If the integer `n` is invertible in every
residue field of `S`, the set of points of `Z` over which two points of `E` with values in `Z`,
both killed by multiplication by `n`, agree is open and closed. -/
theorem isClopen_range_equalizer_ι_left_of_mulBy_eq_one
    (hn : ∀ s : S, (n : S.residueField s) ≠ 0) {x y : Z ⟶ Over.mk E.structureMap}
    (hx : x ≫ E.mulBy n = 1) (hy : y ≫ E.mulBy n = 1) :
    IsClopen (Set.range (equalizer.ι x y).left) := by
  have : Etale (𝟙 (Over.mk E.structureMap) ^ n).left :=
    E.mulBy_eq_zpow n ▸ E.etale_mulBy_left_of_forall_intCast_ne_zero hn
  -- instance search does not unfold `(Over.mk E.structureMap).hom` to `E.structureMap`
  have : IsSeparated (Over.mk E.structureMap).hom := inferInstanceAs (IsSeparated E.structureMap)
  rw [comp_mulBy] at hx hy
  exact GroupScheme.isClopen_range_equalizer_ι_left_of_zpow_eq_one hx hy

/-- **The killed-by-`d` locus is open in the killed-by-`n` locus.** Let `x` be any point of `E`
with values in `Z`, and let the integer `n` be invertible in every residue field of `S`. Inside
the closed subscheme of `Z` on which `[n]x = 0`, the closed subscheme on which moreover
`[d]x = 0` is open, for every integer `d`. -/
theorem isOpenImmersion_equalizer_ι_comp_mulBy_left
    (hn : ∀ s : S, (n : S.residueField s) ≠ 0) (x : Z ⟶ Over.mk E.structureMap) (d : ℤ) :
    IsOpenImmersion (equalizer.ι (equalizer.ι (x ≫ E.mulBy n) 1 ≫ x ≫ E.mulBy d) 1).left := by
  refine E.isOpenImmersion_equalizer_ι_left_of_mulBy_eq_one hn ?_ (by simp)
  -- `[n][d]x = [d][n]x` vanishes on the locus where `[n]x = 0`
  have h : (equalizer.ι (x ≫ E.mulBy n) 1 ≫ x) ^ n = 1 := by
    simpa [GrpObj.comp_zpow] using equalizer.condition (x ≫ E.mulBy n) 1
  simp only [comp_mulBy, Category.assoc]
  rw [← zpow_mul, mul_comm, zpow_mul, GrpObj.comp_zpow, GrpObj.comp_zpow, h, one_zpow]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
