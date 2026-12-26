/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.Lattice
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange

/-!
# The dot action under extension of scalars

Let `P` be a root pairing over `R` with a base `b` and weight space `M`, and let `S` be a faithful
flat `R`-algebra in which `2` is invertible. The Weyl vector `ρ` exists in `S ⊗ M`, and need not
exist in `M`. The dot action of the Weyl group on `M` (`RootPairing.latticeDotAction`), which is
defined without `ρ`, is the restriction to `M` of the dot action `w ⬝ x = w (x + ρ) - ρ` on `S ⊗ M`.

## Main results

* `RootPairing.weylGroupTensorEquiv_smul_one_tmul_add_weylVector`:
  `w (1 ⊗ x + ρ) = 1 ⊗ (w ⬝ x) + ρ`.
* `RootPairing.dotAction_baseChange_one_tmul`: `w ⬝ (1 ⊗ x) = 1 ⊗ (w ⬝ x)`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1, no. 10.
-/

public section

open TauCeti TensorProduct

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Algebra R S]
  [FaithfulSMul R S] [Module.Free R N] [Module.Finite R N] [Finite ι] [CharZero R] [CharZero S]
  [Module.Flat R S] [Invertible (2 : S)] (b : P.Base)

/-- **The linear action on `1 ⊗ x + ρ` is the dot action on `x`**:
`w (1 ⊗ x + ρ) = 1 ⊗ (w ⬝ x) + ρ`. -/
theorem weylGroupTensorEquiv_smul_one_tmul_add_weylVector (w : P.weylGroup) (x : M) :
    weylGroupTensorEquiv P S w • (1 ⊗ₜ x + weylVector (P.baseChange S) (b.baseChange S)) =
      1 ⊗ₜ latticeDotAction P b w x + weylVector (P.baseChange S) (b.baseChange S) := by
  have h (y : M) : (1 : S) ⊗ₜ[R] y + weylVector (P.baseChange S) (b.baseChange S) =
      ⅟(2 : S) ⊗ₜ ((2 : R) • y + twoWeylVector P b) := by
    rw [weylVector_baseChange, tmul_add, ← smul_tmul, Algebra.smul_def, map_ofNat, mul_invOf_self]
  rw [h, h, weylGroupTensorEquiv_smul_tmul, two_smul_latticeDotAction_add]

/-- **The dot action on `S ⊗ M` restricts to the dot action on `M`.** -/
@[simp]
theorem dotAction_baseChange_one_tmul (w : P.weylGroup) (x : M) :
    dotAction (P.baseChange S) (b.baseChange S) (weylGroupTensorEquiv P S w) (1 ⊗ₜ x) =
      1 ⊗ₜ latticeDotAction P b w x :=
  add_right_cancel <| (dotAction_add_weylVector ..).trans
    (P.weylGroupTensorEquiv_smul_one_tmul_add_weylVector S b w x)

end RootPairing
