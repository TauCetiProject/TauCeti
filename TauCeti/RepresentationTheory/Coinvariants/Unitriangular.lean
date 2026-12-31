/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.UnitriangularP
import TauCeti.RepresentationTheory.Coinvariants.Semisimple

/-!
# Coinvariants under block unitriangular matrices

This file gives two criteria for a representation to have no nonzero coinvariants under a group of
block unitriangular matrices, that is, under the unipotent radical of a standard parabolic subgroup
of a general linear group.

Over a finite ring of prime characteristic `p` this group is a finite `p`-group. So for a
representation on a vector space, over a field of any characteristic, it is enough that the group
fixes no nonzero vector.

For a valuation ring `O` of a field `F`, the block unitriangular matrices over `O` map onto those
over the residue field. Take a representation, over any commutative ring, of a subgroup of `GL_m(F)`
which contains the block unitriangular matrices over `O`. If it is inflated from the residue field
on the integral matrices, the vanishing of its coinvariants can be checked over the residue field.

## Main results

* `Representation.coinvariantsKer_unitriangularSubgroup_eq_top`: the criterion in terms of fixed
  vectors, for a representation of `GL_m` of a finite ring of prime characteristic on a vector
  space.
* `Representation.coinvariantsKer_unitriangularSubgroup_subgroupOf_eq_top_of_residue`: the criterion
  in terms of the residue field, for any valuation subring and any commutative coefficient ring.
-/

public section

open Matrix TauCeti

namespace Representation

/-- **Coinvariants under block unitriangular matrices over a finite ring.** Let `R` be a finite
commutative ring of prime characteristic `p`, for instance a finite field. If the block
unitriangular matrices over `R` fix no nonzero vector of a representation of `GL_m(R)` on a vector
space, then its coinvariants under these matrices are zero. There is no condition on the
characteristic of the coefficient field. -/
theorem coinvariantsKer_unitriangularSubgroup_eq_top {k V R α m : Type*} [Field k] [AddCommGroup V]
    [Module k V] [CommRing R] [Finite R] (p : ℕ) [Fact p.Prime] [CharP R p] [Fintype m]
    [DecidableEq m] [LinearOrder α] {b : m → α} {τ : Representation k (GL m R) V}
    (h : invariants (τ.comp (unitriangularSubgroup b R).subtype) = ⊥) :
    Coinvariants.ker (τ.comp (unitriangularSubgroup b R).subtype) = ⊤ :=
  coinvariantsKer_eq_top_of_isPGroup _ (isPGroup_unitriangularSubgroup (p := p) b) h

variable {A F V α m : Type*} [CommRing A] [Field F] [AddCommGroup V] [Module A V] [Fintype m]
  [DecidableEq m] [LinearOrder α] {O : ValuationSubring F} {H : Subgroup (GL m F)}

/-- Let `O` be a valuation ring of `F`, let `H` be a subgroup of `GL_m(F)` containing the block
unitriangular matrices over `O`, and let `σ` be a representation of `H` whose restriction to
`H ∩ GL_m(O)` is inflated from a representation `τ` over the residue field. If the coinvariants of
`τ` under the block unitriangular subgroup are zero, then so are those of `σ` under the intersection
of `H` with the block unitriangular subgroup over `F`. -/
theorem coinvariantsKer_unitriangularSubgroup_subgroupOf_eq_top_of_residue {b : m → α}
    {σ : Representation A H V} {τ : Representation A (GL m (IsLocalRing.ResidueField O)) V}
    (hO : (unitriangularSubgroup b O).map (GeneralLinearGroup.map O.subtype) ≤ H)
    (hσ : ∀ (g : GL m O) (hg : GeneralLinearGroup.map O.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map O.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue O) g))
    (hτ : Coinvariants.ker (τ.comp
      (unitriangularSubgroup b (IsLocalRing.ResidueField O)).subtype) = ⊤) :
    Coinvariants.ker (σ.comp ((unitriangularSubgroup b F).subgroupOf H).subtype) = ⊤ := by
  rw [eq_top_iff, ← hτ, Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨⟨x, hx⟩, v⟩, rfl⟩
  rw [← map_generalLinearGroupMap_unitriangularSubgroup b IsLocalRing.residue_surjective] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hyH : GeneralLinearGroup.map O.subtype y ∈ H := hO ⟨y, hy, rfl⟩
  have hyN : (⟨_, hyH⟩ : H) ∈ (unitriangularSubgroup b F).subgroupOf H :=
    Subgroup.mem_subgroupOf.mpr ((mem_unitriangularSubgroup b).mpr
      (((mem_unitriangularSubgroup b).mp hy).map O.subtype))
  have h := Coinvariants.sub_mem_ker
    (ρ := σ.comp ((unitriangularSubgroup b F).subgroupOf H).subtype) ⟨_, hyN⟩ v
  simpa [hσ] using h

end Representation
