/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.UnitriangularP
import TauCeti.RepresentationTheory.Coinvariants.Semisimple

/-!
# Coinvariants under block unitriangular matrices

This file gives two criteria for a representation to have no nonzero coinvariants under a group of
block unitriangular matrices, that is, under the unipotent radical of a standard parabolic subgroup
of a general linear group.

Over a finite ring in which a prime `p` is nilpotent, that is, a finite ring whose order is a power
of `p`, this group is a finite `p`-group. So for a representation on a vector space, over a field of
any characteristic, it is enough that the group fixes no nonzero vector.

For a valuation ring `O` of a field `F`, the block unitriangular matrices over `O` map onto those
over the residue field. Take a representation, over any commutative ring, of a subgroup of `GL_m(F)`
which contains the block unitriangular matrices over `O`. If its restriction to these matrices is
inflated from the residue field, the vanishing of its coinvariants can be checked over the residue
field.

## Main results

* `Representation.coinvariantsKer_unitriangularSubgroup_eq_top`: the criterion in terms of fixed
  vectors, for a representation of `GL_m` of a finite ring in which a prime is nilpotent on a
  vector space.
* `Representation.coinvariantsKer_unitriangularSubgroup_subgroupOf_eq_top_of_surjective`: the
  criterion in terms of the residue field, for any homomorphism `R → S` of commutative rings in
  place of `O ⊆ F`, any quotient of `R`, and any commutative coefficient ring.
-/

public section

open Matrix TauCeti

namespace Representation

/-- **Coinvariants under block unitriangular matrices over a finite ring.** Let `R` be a finite
commutative ring in which a prime `p` is nilpotent, for instance a finite field of characteristic
`p` or `ℤ/pⁿℤ`. If the block unitriangular matrices over `R` fix no nonzero vector of a
representation of `GL_m(R)` on a vector space, then its coinvariants under these matrices are zero.
There is no condition on the characteristic of the coefficient field. -/
theorem coinvariantsKer_unitriangularSubgroup_eq_top {k V R α m : Type*} [Field k] [AddCommGroup V]
    [Module k V] [CommRing R] [Finite R] {p : ℕ} [Fact p.Prime] (hp : IsNilpotent (p : R))
    [Fintype m] [DecidableEq m] [LinearOrder α] {b : m → α} {τ : Representation k (GL m R) V}
    (h : invariants (τ.comp (unitriangularSubgroup b R).subtype) = ⊥) :
    Coinvariants.ker (τ.comp (unitriangularSubgroup b R).subtype) = ⊤ :=
  coinvariantsKer_eq_top_of_isPGroup _ (isPGroup_unitriangularSubgroup b hp) h

/-- **Coinvariants under block unitriangular matrices, tested on a quotient ring.** Let `f : R → S`
be a homomorphism and `q : R → T` a surjective homomorphism of commutative rings, for instance the
inclusion of a valuation ring in its field of fractions and the map to its residue field. Let `H` be
a subgroup of `GL_m(S)` containing the images of the block unitriangular matrices over `R`, and `σ`
a representation of `H` which on these images is inflated from a representation `τ` of `GL_m(T)`. If
the coinvariants of `τ` under the block unitriangular subgroup are zero, then so are those of `σ`
under the intersection of `H` with the block unitriangular subgroup over `S`. -/
theorem coinvariantsKer_unitriangularSubgroup_subgroupOf_eq_top_of_surjective
    {A V R S T α m : Type*} [CommRing A] [AddCommGroup V] [Module A V] [CommRing R] [CommRing S]
    [CommRing T] [Fintype m] [DecidableEq m] [LinearOrder α] {f : R →+* S} {q : R →+* T}
    (hq : Function.Surjective q) {b : m → α} {H : Subgroup (GL m S)}
    (hH : (unitriangularSubgroup b R).map (GeneralLinearGroup.map f) ≤ H)
    {σ : Representation A H V} {τ : Representation A (GL m T) V}
    (hσ : ∀ (g : GL m R) (hg : g ∈ unitriangularSubgroup b R),
      σ ⟨GeneralLinearGroup.map f g, hH (Subgroup.mem_map_of_mem _ hg)⟩ =
        τ (GeneralLinearGroup.map q g))
    (hτ : Coinvariants.ker (τ.comp (unitriangularSubgroup b T).subtype) = ⊤) :
    Coinvariants.ker (σ.comp ((unitriangularSubgroup b S).subgroupOf H).subtype) = ⊤ := by
  rw [eq_top_iff, ← hτ, Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨⟨x, hx⟩, v⟩, rfl⟩
  rw [← map_generalLinearGroupMap_unitriangularSubgroup_of_surjective b hq] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hyH : GeneralLinearGroup.map f y ∈ H := hH (Subgroup.mem_map_of_mem _ hy)
  have hyN : (⟨_, hyH⟩ : H) ∈ (unitriangularSubgroup b S).subgroupOf H := by
    rw [Subgroup.mem_subgroupOf, mem_unitriangularSubgroup, GeneralLinearGroup.val_map_apply]
    exact ((mem_unitriangularSubgroup b).mp hy).map f
  have h := Coinvariants.sub_mem_ker
    (ρ := σ.comp ((unitriangularSubgroup b S).subgroupOf H).subtype) ⟨_, hyN⟩ v
  simpa [hσ y hy] using h

end Representation
