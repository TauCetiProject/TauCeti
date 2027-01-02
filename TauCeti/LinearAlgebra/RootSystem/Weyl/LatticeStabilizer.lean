/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Flip
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Based.Aut

/-!
# Automorphisms preserving a pair of lattices

For a root pairing over a commutative ring, `RootPairing.latticeStabilizer` consists of the
automorphisms that carry each of two specified ℤ-submodules of the weight and coweight spaces
onto itself. Its intersection with `RootPairing.Base.basedAut` is
`RootPairing.Base.basedAutPreservingLattices`. For a rational root pairing, these submodules
can be the character and cocharacter lattices, but they need not span the spaces.

`RootPairing.latticeStabilizer_def` and `RootPairing.Base.basedAutPreservingLattices_def`
express the subgroups as intersections of stabilizers. `RootPairing.mem_latticeStabilizer_iff` and
`RootPairing.Base.mem_basedAutPreservingLattices_iff` state the conditions using the two
forward maps. Since `g.coweightEquiv` is contravariant, the forward map on cocharacters is
`g.coweightEquiv.symm`, the weight map of `RootPairing.Equiv.autFlip P g`.
-/

public section

open Pointwise

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) (X₀ : Submodule ℤ M) (Y₀ : Submodule ℤ N)

/-- The subgroup of automorphisms preserving the specified ℤ-submodules of the weight
and coweight spaces setwise. -/
noncomputable def latticeStabilizer : Subgroup P.Aut :=
  MulAction.stabilizer P.Aut (X₀ : Set M) ⊓
    (MulAction.stabilizer P.flip.Aut (Y₀ : Set N)).comap (Equiv.autFlip P).toMonoidHom

/-- The lattice stabilizer is the intersection of the weight stabilizer with the preimage
of the coweight stabilizer under `Equiv.autFlip P`. -/
theorem latticeStabilizer_def :
    P.latticeStabilizer X₀ Y₀ =
      MulAction.stabilizer P.Aut (X₀ : Set M) ⊓
        (MulAction.stabilizer P.flip.Aut (Y₀ : Set N)).comap (Equiv.autFlip P).toMonoidHom :=
  (rfl)

/-- An automorphism belongs to the lattice stabilizer exactly when its forward maps carry
`X₀` and `Y₀` onto themselves. -/
@[simp]
theorem mem_latticeStabilizer_iff (g : P.Aut) :
    g ∈ P.latticeStabilizer X₀ Y₀ ↔
      g.weightEquiv '' (X₀ : Set M) = (X₀ : Set M) ∧
        g.coweightEquiv.symm '' (Y₀ : Set N) = (Y₀ : Set N) := by
  simp only [latticeStabilizer_def, Subgroup.mem_inf, Subgroup.mem_comap,
    MulEquiv.coe_toMonoidHom, MulAction.mem_stabilizer_iff, ← Set.image_smul,
    ← Equiv.weightHom_apply_eq_smul P, Equiv.weightHom_apply, Equiv.autFlip_smul_coweight]

namespace Base

variable {P}

/-- The subgroup of based automorphisms preserving the specified ℤ-submodules of the weight
and coweight spaces setwise. -/
noncomputable def basedAutPreservingLattices : Subgroup P.Aut :=
  b.basedAut ⊓ P.latticeStabilizer X₀ Y₀

/-- The based lattice stabilizer is the intersection of the base and lattice stabilizers. -/
theorem basedAutPreservingLattices_def :
    b.basedAutPreservingLattices X₀ Y₀ = b.basedAut ⊓ P.latticeStabilizer X₀ Y₀ :=
  (rfl)

/-- An automorphism `g` belongs to the subgroup exactly when it fixes the base `b`,
`g.weightEquiv` carries `X₀` onto itself and `g.coweightEquiv.symm` carries `Y₀` onto itself. -/
@[simp]
theorem mem_basedAutPreservingLattices_iff (g : P.Aut) :
    g ∈ b.basedAutPreservingLattices X₀ Y₀ ↔
      g ∈ b.basedAut ∧ g.weightEquiv '' (X₀ : Set M) = (X₀ : Set M) ∧
        g.coweightEquiv.symm '' (Y₀ : Set N) = (Y₀ : Set N) := by
  rw [basedAutPreservingLattices_def, Subgroup.mem_inf, mem_latticeStabilizer_iff]

end Base

end RootPairing
