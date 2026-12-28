/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Components
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient

/-!
# Images of closed subgroups in quotients by their identity components

Let `N` be a closed subgroup of an affine group `G` of finite type over a field, and let `π` be a
homomorphism from `G` whose kernel contains the identity component of `N`. Then the image of `N`
under `π` is finite, since it is a quotient of the finite group of connected components of `N`.
Neither normality of `N` nor any reducedness is required.

## Main declarations

In the `TauCeti.FiniteTypeCommHopfAlgCat` namespace:

* `moduleFinite_quotient_comap_of_kernelHopfIdeal_le_identityComponent`: finiteness of the image.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

/-- The image of a closed subgroup `N` under a homomorphism whose kernel contains the identity
component of `N` is finite. -/
theorem moduleFinite_quotient_comap_of_kernelHopfIdeal_le_identityComponent
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} {K : HopfIdeal k G} {Q : _root_.CommHopfAlgCat.{u} k}
    (π : Q ⟶ G.obj) (hker : CommHopfAlgCat.kernelHopfIdeal π ≤ K.identityComponent) :
    Module.Finite k (CommHopfAlgCat.quotient Q (K.comap π.hom)) := by
  have hle : (K.comap π.hom).map π.hom ≤ K :=
    HopfIdeal.map_le_iff.mpr fun x hx ↦ HopfIdeal.mem_comap.mp hx
  let j := CommHopfAlgCat.quotientMap (K.comap π.hom) K π hle
  let I := HopfAlgebra.identityComponentHopfIdeal (k := k) (H := quotient G K)
  have := moduleFinite_coinvariants_of_le_identityComponentHopfIdeal (quotient G K) I le_rfl
  have hrange (y) : j.hom y ∈ I.coinvariants := by
    obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective Q _ y
    have hjx : j.hom ((CommHopfAlgCat.mkQuotient Q (K.comap π.hom)).hom x) =
        (CommHopfAlgCat.mkQuotient G.obj K).hom (π.hom x) :=
      CommHopfAlgCat.quotientMap_mk _ K π hle x
    rw [hjx]
    refine (HopfIdeal.forall_hom_mem_coinvariants_iff
      (π ≫ CommHopfAlgCat.mkQuotient G.obj K)).mpr ?_ x
    rw [CommHopfAlgCat.kernelHopfIdeal_comp, HopfIdeal.map_le_iff]
    exact fun x hx ↦ (HopfIdeal.mem_identityComponent K x).mp (hker hx)
  exact Module.Finite.of_injective
    (LinearMap.codRestrict (Subalgebra.toSubmodule I.coinvariants) j.hom.toLinearMap hrange)
    ((LinearMap.injective_codRestrict_iff hrange).mpr
      (CommHopfAlgCat.quotientMap_injective_of_comap_le _ K π hle
        (HopfIdeal.comap_toIdeal K π.hom).ge))

end TauCeti.FiniteTypeCommHopfAlgCat
