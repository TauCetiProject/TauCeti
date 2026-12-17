/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# The Weyl vector under extension of scalars

Extending the scalars of a root pairing `P` over `R` to a faithful flat `R`-algebra `S`
(`RootPairing.baseChange`) keeps the index set, and a base `b` of `P` stays a base with the same
positive roots (`RootPairing.Base.isPos_baseChange_iff`). So the sum `2ρ` of the positive roots of
the extended base is `1 ⊗ 2ρ`.

The Weyl vector `ρ` needs `2` to be invertible, which fails in the character lattice of a root
datum over `ℤ`. Over `S = ℚ` it is `ρ = ½ ⊗ 2ρ`, computed from the integral sum `2ρ`.

## Main results

* `RootPairing.posRootsFinset_baseChange`: the extended base has the same positive roots.
* `RootPairing.twoWeylVector_baseChange` and `RootPairing.weylVector_baseChange`: `2ρ = 1 ⊗ 2ρ`
  and `ρ = ½ ⊗ 2ρ`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

open TensorProduct

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Algebra R S]
  [FaithfulSMul R S] [Module.Free R N] [Module.Finite R N] [Finite ι] [CharZero R] [CharZero S]
  [Module.Flat R S] (b : P.Base)

/-- The extended base has the same positive roots. -/
@[simp]
theorem posRootsFinset_baseChange :
    posRootsFinset (P.baseChange S) (b.baseChange S) = posRootsFinset P b := by
  ext i
  simp [mem_posRootsFinset, mem_posRoots]

/-- **The sum of the positive roots of the extended base** is `1 ⊗ 2ρ`. -/
@[simp]
theorem twoWeylVector_baseChange :
    twoWeylVector (P.baseChange S) (b.baseChange S) = 1 ⊗ₜ twoWeylVector P b := by
  simp [twoWeylVector_def, tmul_sum]

/-- **The Weyl vector of the extended base** is `ρ = ½ ⊗ 2ρ`. Over `S = ℚ`, this computes `ρ`
from the sum `2ρ` of the positive roots in the lattice. -/
theorem weylVector_baseChange [Invertible (2 : S)] :
    weylVector (P.baseChange S) (b.baseChange S) = ⅟(2 : S) ⊗ₜ twoWeylVector P b := by
  rw [weylVector_def, twoWeylVector_baseChange, smul_tmul', smul_eq_mul, mul_one]

end RootPairing
