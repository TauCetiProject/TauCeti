/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Basic
public import TauCeti.AlgebraicGeometry.Limits.GeometricPushout

import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Sections

/-!
# The affine Ferrand square is a pushout of schemes

Let `p : B → C` be a surjective ring map and `q : D → C` any ring map. The square of affine
schemes

```
Spec C ──▶ Spec B
   │          │
   ▼          ▼
Spec D ──▶ Spec (B ×_C D)
```

is a pushout in the category of *all* schemes, not only of affine schemes
(`RingHom.isPushout_SpecMap_pullback`): two morphisms `Spec B ⟶ T` and `Spec D ⟶ T` to an
arbitrary scheme `T` which agree on `Spec C` glue uniquely to a morphism
`Spec (B ×_C D) ⟶ T`. Together with `RingHom.isPullback_SpecMap_pullback`, the square is both
a pushout and a pullback of schemes. When `q` is finite the map `Spec B ⟶ Spec (B ×_C D)` is
finite (`RingHom.isFinite_SpecMap_pullbackFst`) and `Spec D ⟶ Spec (B ×_C D)` is a closed
immersion (`RingHom.isClosedImmersion_SpecMap_pullbackSnd`), so this is the affine case of
Ferrand's pinching of `Spec B` along the closed subscheme `Spec C` by the finite map
`Spec C ⟶ Spec D`.

## Implementation notes

The square is a geometric pushout (`RingHom.isGeometricPushout_SpecMap_pullback`): the underlying
square of spaces is a pushout (`RingHom.isPushout_base_SpecMap_pullback`) and the section rings
over every open form a pullback (`RingHom.isPullback_SpecMap_pullback_sections`). A geometric
pushout is a pushout of schemes (`TauCeti.AlgebraicGeometry.IsGeometricPushout.isPushout`).

## References

* [D. Ferrand, *Conducteur, descente et pincement*][ferrand], Théorème 5.1.
* The Stacks Project, [Lemma 15.6.2][stacks-0B7J], for the ring fibre product.

[ferrand]: https://www.numdam.org/articles/10.24033/bsmf.2455/
[stacks-0B7J]: https://stacks.math.columbia.edu/tag/0B7J
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace RingHom

variable {B C D : Type u} [CommRing B] [CommRing C] [CommRing D]
variable (p : B →+* C) (q : D →+* C)

/-- For a surjective ring map `p : B → C` and any ring map `q : D → C`, the spectrum of the fibre
product `B ×_C D` is the geometric pushout of `Spec B ← Spec C → Spec D`: it is their pushout as a
topological space, and its structure sheaf is the fibre product of the direct images. -/
theorem isGeometricPushout_SpecMap_pullback (hp : Function.Surjective p) :
    TauCeti.AlgebraicGeometry.IsGeometricPushout (Spec.map (CommRingCat.ofHom p))
      (Spec.map (CommRingCat.ofHom q)) (Spec.map (CommRingCat.ofHom (p.pullbackFst q)))
      (Spec.map (CommRingCat.ofHom (p.pullbackSnd q))) where
  toCommSq := p.commSq_SpecMap_pullback q
  isPushout_base := p.isPushout_base_SpecMap_pullback q hp
  isPullback_app := p.isPullback_SpecMap_pullback_sections q

/-- **Affine Ferrand pushout.** For a surjective ring map `p : B → C` and any ring map
`q : D → C`, the spectrum of the fibre product `B ×_C D` is the pushout of
`Spec B ← Spec C → Spec D` in the category of all schemes. -/
theorem isPushout_SpecMap_pullback (hp : Function.Surjective p) :
    IsPushout (Spec.map (CommRingCat.ofHom p)) (Spec.map (CommRingCat.ofHom q))
      (Spec.map (CommRingCat.ofHom (p.pullbackFst q)))
      (Spec.map (CommRingCat.ofHom (p.pullbackSnd q))) :=
  (p.isGeometricPushout_SpecMap_pullback q hp).isPushout

end RingHom
