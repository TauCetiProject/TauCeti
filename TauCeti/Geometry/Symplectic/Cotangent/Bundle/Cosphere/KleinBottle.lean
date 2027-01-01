/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.KleinBottle
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.AlmostExistence

/-!
# No contractible closed characteristics on the flat Klein bottle

Let `K` be the flat Klein bottle (`TauCeti.FlatKleinBottle`), with cotangent bundle `T*K`, its
canonical symplectic form and the kinetic energy `H` of the flat metric. The projection `ℂ → K` is
a surjective covering map and a local Riemannian isometry, so every contractible closed geodesic
of `K` is constant, and no level of `H`, the unit cosphere bundle `S*K = {H = 1/2}` among them,
carries a closed characteristic contractible in `T*K`
(`TauCeti.FlatKleinBottle.not_hasContractibleClosedCharacteristic_kineticEnergy`). Nor does any
level have the contractible almost existence property
(`TauCeti.FlatKleinBottle.not_hasContractibleAlmostExistence_kineticEnergy`).

This is the example showing that a hypothesis of Barraud, Damian, Humilière and Oancea's theorem
on closed characteristics near the zero section of cotangent bundles of non-orientable closed
manifolds `Q` cannot be dropped: that squaring is not surjective on some higher homotopy group of
`Q`. The Klein bottle is aspherical (`TauCeti.FlatKleinBottle.isAspherical`), so squaring is
surjective on all its higher homotopy groups (`TauCeti.IsAspherical.surjective_pow_homotopyGroup`),
and the conclusion fails as well: `S*K` is a regular level of `H` bounding the relatively compact
domain `{H < 1/2}`, which contains the zero section, yet it carries no contractible closed
characteristic.

## Main results

* `TauCeti.FlatKleinBottle.not_hasContractibleClosedCharacteristic_kineticEnergy`: no level of the
  kinetic energy of the flat Klein bottle carries a contractible closed characteristic.
* `TauCeti.FlatKleinBottle.not_hasContractibleAlmostExistence_kineticEnergy`: no level of it has the
  contractible almost existence property.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorems 5.15 and C.
-/

public section

open Set
open scoped Manifold

namespace TauCeti.FlatKleinBottle

open CotangentBundle

/-- **The cosphere bundles of the flat Klein bottle carry no contractible closed
characteristics.** Write `K` for the flat Klein bottle and `H` for the kinetic energy of its flat
metric. No level of `H`, the unit cosphere bundle `S*K = {H = 1/2}` among them, carries a closed
characteristic contractible in a subset `W` of `T*K`. -/
theorem not_hasContractibleClosedCharacteristic_kineticEnergy
    (W : Set (CotangentBundle 𝓘(ℝ, ℂ) FlatKleinBottle)) (c : ℝ) :
    ¬(symplecticForm 𝓘(ℝ, ℂ) FlatKleinBottle).HasContractibleClosedCharacteristic W
      (kineticEnergy 𝓘(ℝ, ℂ) FlatKleinBottle) c :=
  not_hasContractibleClosedCharacteristic_kineticEnergy_of_isCoveringMap
    (fun x ↦ ⟨EuclideanOrbitSpace.mk DeckGroup ℂ,
      EuclideanOrbitSpace.isLocalRiemannianIsometry_mk DeckGroup,
      EuclideanOrbitSpace.isCoveringMap_mk DeckGroup,
      EuclideanOrbitSpace.mk_surjective DeckGroup x⟩) W c

/-- **No contractible almost existence on the flat Klein bottle.** Write `K` for the flat Klein
bottle and `H` for the kinetic energy of its flat metric. No level of `H`, the unit cosphere bundle
`S*K = {H = 1/2}` among them, has the contractible almost existence property in a subset `W` of
`T*K`. -/
theorem not_hasContractibleAlmostExistence_kineticEnergy
    (W : Set (CotangentBundle 𝓘(ℝ, ℂ) FlatKleinBottle)) (c : ℝ) :
    ¬(symplecticForm 𝓘(ℝ, ℂ) FlatKleinBottle).HasContractibleAlmostExistence W
      (kineticEnergy 𝓘(ℝ, ℂ) FlatKleinBottle) c :=
  not_hasContractibleAlmostExistence_kineticEnergy_of_isCoveringMap
    (fun x ↦ ⟨EuclideanOrbitSpace.mk DeckGroup ℂ,
      EuclideanOrbitSpace.isLocalRiemannianIsometry_mk DeckGroup,
      EuclideanOrbitSpace.isCoveringMap_mk DeckGroup,
      EuclideanOrbitSpace.mk_surjective DeckGroup x⟩) W c

end TauCeti.FlatKleinBottle
