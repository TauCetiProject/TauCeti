/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Center
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# The centre of a monoid algebra under a surjection of monoids

A surjective monoid homomorphism `f : G →* H` induces a surjection `R[G] → R[H]`, which carries
the centre of `R[G]` into the centre of `R[H]`. This file records the resulting homomorphism of
centres, `MonoidAlgebra.centerMapDomain`. For a normal subgroup `N` of a group `G` and
`f : G →* G ⧸ N` it carries the central idempotents of `R[G]` to those of `R[G ⧸ N]`.

It is not surjective in general: for `f : S₃ →* C₂` and `R = 𝔽₃` the generator `t` of `C₂` is not
in the image, since the class sum of the three transpositions maps to `3 t = 0`.
-/

public section

namespace MonoidAlgebra

variable (R : Type*) {G H : Type*} [CommSemiring R] [Monoid G] [Monoid H]

/-- The algebra homomorphism `Z(R[G]) → Z(R[H])` induced by a surjective monoid homomorphism
`f : G →* H`. -/
noncomputable def centerMapDomain (f : G →* H) (hf : Function.Surjective f) :
    Subalgebra.center R (MonoidAlgebra R G) →ₐ[R] Subalgebra.center R (MonoidAlgebra R H) :=
  ((mapDomainAlgHom R R f).comp (Subalgebra.center R (MonoidAlgebra R G)).val).codRestrict _
    fun x ↦ Subalgebra.map_center_le_center (mapDomainAlgHom_surjective hf)
      (Subalgebra.mem_map.mpr ⟨x, x.property, rfl⟩)

variable {R}

/-- `MonoidAlgebra.centerMapDomain` is `MonoidAlgebra.mapDomain` on underlying elements. -/
@[simp]
theorem coe_centerMapDomain (f : G →* H) (hf : Function.Surjective f)
    (x : Subalgebra.center R (MonoidAlgebra R G)) :
    (centerMapDomain R f hf x : MonoidAlgebra R H) = mapDomain f (x : MonoidAlgebra R G) :=
  (rfl)

end MonoidAlgebra
