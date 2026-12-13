/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SemilinearGroup.Basic
public import TauCeti.FieldTheory.Finite.RingAut
import Mathlib.GroupTheory.Index

/-!
# Order of the semilinear group

Counting the fibers of the companion homomorphism gives the order of the
semilinear group from that of the linear group. The kernel formula for
`Nat.card` also applies in infinite dimension.
-/

public section

namespace TauCeti

open semilinearGroup

/-- The order of the semilinear group of a nonzero space over a division ring is
the product of the orders of the scalar automorphism group and the linear group. -/
theorem natCard_semilinearGroup_eq_mul (K : Type*) [DivisionRing K] (V : Type*)
    [AddCommGroup V] [Module K V] [Nontrivial V] :
    Nat.card (semilinearGroup K V) = Nat.card (RingAut K) * Nat.card (V ≃ₗ[K] V) := by
  rw [← Subgroup.card_ker_mul_card_of_surjective (companion_surjective (K := K) (V := V)),
    ker_companion, mul_comm]
  congr 1
  exact Nat.card_congr ((Subgroup.subgroupOfEquivOfLe
    (range_linearToInt_le_semilinearGroup K V)).trans
      (MonoidHom.ofInjective (linearToInt_injective K V)).symm).toEquiv

/-- Over a field of order `p ^ e` the order of the semilinear group of a nonzero
space is `e` times the order of its linear group. -/
theorem natCard_semilinearGroup (K : Type*) [Field K] (V : Type*) [AddCommGroup V]
    [Module K V] [Nontrivial V] {p e : ℕ} (hp : p.Prime) (hK : Nat.card K = p ^ e) :
    Nat.card (semilinearGroup K V) = e * Nat.card (V ≃ₗ[K] V) := by
  rw [natCard_semilinearGroup_eq_mul, FiniteField.natCard_ringAut K hp hK]

end TauCeti
