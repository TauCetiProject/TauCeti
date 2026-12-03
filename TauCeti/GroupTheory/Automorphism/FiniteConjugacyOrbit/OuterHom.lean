/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.GroupTheory.GroupAction.Orbit.Basic

/-!
# Finite conjugacy orbits under a group acting by outer automorphisms

A group `M` acting on `G` by outer automorphisms through `f : M →* Out(G)`, such as a mapping
class group acting on a fundamental group, acts on conjugacy classes of homomorphisms
`G →* K`. For a subgroup `Γ` of `M`, the automorphisms of `G` whose outer classes lie in `f(Γ)`
form the subgroup `(Γ.map f).comap OuterAut.mk` of `MulAut G`. A homomorphism has finite
conjugacy orbit under this subgroup exactly when its class has finite orbit under `Γ` acting
through `f`: the orbit of a class under a subgroup of `MulAut G` only depends on the image of the
subgroup in `Out(G)`.

## Main results

* `TauCeti.hasFiniteConjugacyOrbitUnder_comap_map_iff`: finiteness for the automorphisms
  representing `f(Γ)` is finiteness of the orbit under `Γ` acting through `f`.
-/

public section

namespace TauCeti

open MonoidHom _root_.MulAction

variable {G K M : Type*} [Group G] [Group K] [Group M]

/-- **Finite orbits under a group of outer automorphisms.** A homomorphism has finite conjugacy
orbit under the automorphisms whose outer classes come from `Γ` exactly when its class has finite
orbit under `Γ` acting through `f : M →* Out(G)`. -/
theorem hasFiniteConjugacyOrbitUnder_comap_map_iff (f : M →* OuterAut G) (Γ : Subgroup M)
    (ρ : G →* K) :
    HasFiniteConjugacyOrbitUnder ((Γ.map f).comap (OuterAut.mk (G := G))) ρ ↔
      (Set.range fun γ : Γ ↦ f γ • ρ.conjugacyClass).Finite := by
  rw [hasFiniteConjugacyOrbitUnder_iff_outer,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _),
    orbit_subgroup_map]

end TauCeti
