/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.RootSpan

/-!
# The Weyl vector under extension of scalars

Extending the scalars of a root pairing `P` over `R` to a faithful flat `R`-algebra `S`
(`RootPairing.baseChange`) keeps the index set, and a base `b` of `P` stays a base with the same
positive roots (`RootPairing.posRootsFinset_baseChange`). So the sum `2ρ` of the positive roots of
the extended base is `1 ⊗ 2ρ`.

The Weyl vector `ρ` needs `2` to be invertible, which fails in the character lattice of a root
datum over `ℤ`. Over `S = ℚ` it is `ρ = ½ ⊗ 2ρ`, computed from the integral sum `2ρ`.

## Main results

* `RootPairing.twoWeylVector_baseChange` and `RootPairing.weylVector_baseChange`: `2ρ = 1 ⊗ 2ρ`
  and `ρ = ½ ⊗ 2ρ`.
* `RootPairing.toLinearMap_weylVector_baseChange_eq_zero_of_mem_corootKer`: if all roots vanish on
  `x`, then so does `ρ`.
* `RootPairing.coroot'_baseChange_one_tmul_add_weylVector`: `⟨1 ⊗ x + ρ, β^∨⟩ = ⟨x, β^∨⟩ + ht(β^∨)`.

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

omit [CharZero R] in
variable {P} in
/-- If all roots of the extension vanish on `x`, then so does the half-sum `ρ` of the positive
roots. -/
theorem toLinearMap_weylVector_baseChange_eq_zero_of_mem_corootKer [Module.Free R M]
    [Module.Finite R M] [Invertible (2 : S)] {x : S ⊗[R] N}
    (hx : x ∈ (P.flip.baseChange S).corootKer) :
    (P.baseChange S).toLinearMap (weylVector (P.baseChange S) (b.baseChange S)) x = 0 := by
  refine (b.baseChange S).toLinearMap_weylVector_eq_zero_of_mem_corootKer_flip
    (mem_corootKer.2 fun i ↦ ?_)
  have hroot : (P.flip.baseChange S).coroot' i = (P.baseChange S).flip.coroot' i := by
    ext y
    simp [coroot']
  rw [← hroot, mem_corootKer.1 hx i]

/-- **The values of the coroots at `1 ⊗ x + ρ`** are `⟨x, β^∨⟩ + ht(β^∨)`, where `ht(β^∨)` is the
height of the coroot `β^∨`. They lie in the image of `R`, also when `ρ` does not come from `M`. -/
theorem coroot'_baseChange_one_tmul_add_weylVector [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] [Invertible (2 : S)] (i : ι) (x : M) :
    (P.baseChange S).coroot' i (1 ⊗ₜ x + weylVector (P.baseChange S) (b.baseChange S)) =
      algebraMap R S (P.coroot' i x + (b.flip.height i : R)) := by
  rw [map_add, weylVector_baseChange, baseChange_coroot'_tmul, baseChange_coroot'_tmul,
    coroot'_twoWeylVector_eq_two_mul_height_flip, one_mul, map_mul, map_ofNat,
    invOf_mul_cancel_left, map_add]

end RootPairing
