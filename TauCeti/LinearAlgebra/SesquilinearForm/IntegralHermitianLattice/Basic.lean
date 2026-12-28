/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.Algebra.Star.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.Algebra.Module.Lattice

/-!
# Integral Hermitian lattices

`IntegralHermitianLattice` bundles a `Submodule.IsFullLattice` carrier over a star-stable
subring on which a Hermitian sesquilinear form takes integral values. The first argument of
the form is star-semilinear. `IntegralHermitianLattice.map` transports the carrier along an
isometric linear equivalence. No nondegeneracy of the ambient form is required.

## References

* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, §1.7.
-/

public section

namespace TauCeti

variable {K V W U : Type*} [CommRing K] [StarRing K]
  [AddCommGroup V] [Module K V]

/-- A full lattice over a star-stable subring `R` on which the Hermitian form `H` is integral.
For fixed `R` and `H`, `IntegralHermitianLattice.ext` identifies lattices with equal carriers. -/
@[ext]
structure IntegralHermitianLattice (R : Subring K) (H : V →ₛₗ[starRingEnd K] V →ₗ[K] K) where
  ofCarrier ::
  /-- The underlying `R`-submodule of the ambient module. -/
  carrier : Submodule R V
  /-- The carrier is a full lattice for the ambient scalars. -/
  [isFullLattice : carrier.IsFullLattice K]
  /-- The subring `R` is stable under the involution of `K`. -/
  star_mem : ∀ ⦃a : K⦄, a ∈ R → star a ∈ R
  /-- The form `H` is Hermitian. -/
  isSymm : H.IsSymm
  /-- The form takes values in `R` on pairs of lattice vectors. -/
  integral : ∀ x ∈ carrier, ∀ y ∈ carrier, H x y ∈ R

attribute [instance] IntegralHermitianLattice.isFullLattice

namespace IntegralHermitianLattice

variable {R : Subring K} {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K}

/-- The lattice built on `M` has carrier `M`. -/
@[simp]
theorem carrier_ofCarrier {M : Submodule R V} [M.IsFullLattice K]
    (hR : ∀ ⦃a : K⦄, a ∈ R → star a ∈ R) (hH : H.IsSymm)
    (hM : ∀ x ∈ M, ∀ y ∈ M, H x y ∈ R) :
    (ofCarrier M hR hH hM).carrier = M := rfl

variable [AddCommGroup W] [Module K W] {G : W →ₛₗ[starRingEnd K] W →ₗ[K] K}

/-- Transport `L` along a linear equivalence `e` that preserves the ambient forms. -/
def map (L : IntegralHermitianLattice R H) (e : V ≃ₗ[K] W)
    (he : ∀ x y, G (e x) (e y) = H x y) : IntegralHermitianLattice R G :=
  haveI := Submodule.IsFullLattice.map L.carrier e
  ofCarrier (L.carrier.map ((e : V →ₗ[K] W).restrictScalars R)) L.star_mem
    ⟨fun x y ↦ by
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [he x y, he y x]
      exact L.isSymm.eq x y⟩
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hxy : H x y ∈ R := L.integral x hx y hy
      simpa only [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, he] using hxy)

/-- The carrier of the transported lattice is the image of the original carrier under `e`. -/
@[simp]
theorem carrier_map (L : IntegralHermitianLattice R H) (e : V ≃ₗ[K] W)
    (he : ∀ x y, G (e x) (e y) = H x y) :
    (L.map e he).carrier = L.carrier.map ((e : V →ₗ[K] W).restrictScalars R) := by
  rfl

/-- Membership in a transported lattice is tested by applying the inverse equivalence. -/
@[simp↓]
theorem mem_carrier_map_iff (L : IntegralHermitianLattice R H) (e : V ≃ₗ[K] W)
    (he : ∀ x y, G (e x) (e y) = H x y) {x : W} :
    x ∈ (L.map e he).carrier ↔ e.symm x ∈ L.carrier := by
  rw [carrier_map]
  exact Submodule.mem_map_equiv (e := e.restrictScalars R) L.carrier

/-- Transport along an isometric linear equivalence `e` is injective on lattices. -/
theorem map_injective {e : V ≃ₗ[K] W} (he : ∀ x y, G (e x) (e y) = H x y) :
    Function.Injective fun L : IntegralHermitianLattice R H ↦ L.map e he := fun _ _ h ↦
  IntegralHermitianLattice.ext <| Submodule.map_injective_of_injective
    (f := (e : V →ₗ[K] W).restrictScalars R) e.injective (congrArg carrier h)

/-- Transport along the identity leaves the lattice unchanged. -/
@[simp]
theorem map_id (L : IntegralHermitianLattice R H) :
    L.map (LinearEquiv.refl K V) (G := H)
      (fun x y ↦ by simp only [LinearEquiv.refl_apply]) = L := by
  apply IntegralHermitianLattice.ext
  rw [carrier_map, LinearEquiv.refl_toLinearMap, LinearMap.restrictScalars_id,
    Submodule.map_id]

variable [AddCommGroup U] [Module K U] {J : U →ₛₗ[starRingEnd K] U →ₗ[K] K}

/-- Successive transports coincide with transport along the composite equivalence. -/
theorem map_comp (L : IntegralHermitianLattice R H) (e : V ≃ₗ[K] W) (f : W ≃ₗ[K] U)
    (he : ∀ x y, G (e x) (e y) = H x y) (hf : ∀ x y, J (f x) (f y) = G x y) :
    (L.map e he).map f hf = L.map (e.trans f) (fun x y ↦ by
      simpa only [LinearEquiv.trans_apply] using (hf (e x) (e y)).trans (he x y)) := by
  apply IntegralHermitianLattice.ext
  simp only [carrier_map, ← Submodule.map_comp, LinearEquiv.coe_trans,
    LinearMap.restrictScalars_comp]

end IntegralHermitianLattice

end TauCeti
