/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
import TauCeti.AlgebraicGeometry.Limits.Sigma

/-!
# Coproducts of elliptic curves

Let `E i` be an elliptic curve over a scheme `S i`, for `i` in a small type. The coproduct of the
total spaces is an elliptic curve over the coproduct of the bases
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.sigma`), whose restriction to each `S i` is `E i`
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_sigmaι`). Its pointed Weierstrass charts
are those of the `E i`, regarded as charts of the coproduct
(`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.ofIsOpenImmersion`).

Replacing a family of elliptic curves over the members of a covering of a scheme `S` by its
coproduct reduces descent along the covering to descent along the single morphism `∐ S i ⟶ S`.

## Main definitions

* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.ofIsOpenImmersion`: a chart of the restriction
  of a pointed scheme to an open subscheme of the base, as a chart of the pointed scheme.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.sigma`: the coproduct of a family of elliptic
  curves.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- Let `π' : X' ⟶ S'` be the restriction of `π : X ⟶ S` along an open immersion `j : S' ⟶ S`, and
let `zero'` be the restriction of `zero`. A pointed Weierstrass chart of `π'` is a pointed
Weierstrass chart of `π`, with the same base, included in `S` through `j`. -/
@[expose, simps]
def PointedWeierstrassChart.ofIsOpenImmersion {S S' X X' : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}
    {π' : X' ⟶ S'} {zero' : S' ⟶ X'} {g : X' ⟶ X} {j : S' ⟶ S} [IsOpenImmersion j]
    (h : IsPullback g π' π j) (hz : zero' ≫ g = j ≫ zero) (c : PointedWeierstrassChart π' zero') :
    PointedWeierstrassChart π zero where
  __ := c
  baseMap := c.baseMap ≫ j
  baseMap_open := inferInstance
  toTotal := c.toTotal ≫ g
  isPullback := c.isPullback.paste_horiz h
  pulledZero_toTotal := by simp [hz]

namespace EllipticCurveGeom

variable {ι : Type u} {S : ι → Scheme.{u}} (E : ∀ i, EllipticCurveGeom (S i))

private theorem nonempty_atlas_sigmaMap : Nonempty (PointedWeierstrassAtlas
    (Limits.Sigma.map fun i ↦ (E i).structureMap) (Limits.Sigma.map fun i ↦ (E i).zero)) :=
  ⟨{index := Σ i, (E i).localModel.some.index
    chart k := ((E k.1).localModel.some.chart k.2).ofIsOpenImmersion
      (isPullback_sigmaι_sigmaι_sigmaMap (fun i ↦ (E i).structureMap) k.1).flip
      (Sigma.ι_map (fun i ↦ (E i).zero) k.1).symm
    covers s := by
      obtain ⟨i, s, rfl⟩ := (sigmaOpenCover S).exists_eq s
      obtain ⟨k, x, rfl⟩ := (E i).localModel.some.covers s
      exact ⟨⟨i, k⟩, x, rfl⟩ }⟩

/-- The **coproduct** of a family of elliptic curves `E i` over schemes `S i`: the elliptic curve
`∐ E i` over `∐ S i`. -/
-- An `abbrev`, so that its total space, structure morphism and zero section are reducibly
-- coproducts, and morphisms out of coproducts of schemes compose with them.
noncomputable abbrev sigma : EllipticCurveGeom (∐ S) where
  carrier := ∐ fun i ↦ (E i).carrier
  structureMap := Limits.Sigma.map fun i ↦ (E i).structureMap
  zero := Limits.Sigma.map fun i ↦ (E i).zero
  localModel := by exact nonempty_atlas_sigmaMap E

/-- The restriction of the coproduct `∐ E i` to `S i` is `E i`. -/
theorem isPullback_sigmaι (i : ι) :
    IsPullback (Sigma.ι (fun i ↦ (E i).carrier) i) (E i).structureMap (sigma E).structureMap
      (Sigma.ι S i) :=
  (isPullback_sigmaι_sigmaι_sigmaMap (fun i ↦ (E i).structureMap) i).flip

/-- The inclusion of `E i` in the coproduct `∐ E i` carries the zero section to the zero
section. -/
@[reassoc]
theorem zero_sigmaι (i : ι) :
    (E i).zero ≫ Sigma.ι (fun i ↦ (E i).carrier) i = Sigma.ι S i ≫ (sigma E).zero :=
  (Sigma.ι_map (fun i ↦ (E i).zero) i).symm

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
