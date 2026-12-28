/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Basic
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.LinearAlgebra.Matrix.Cartan.Chain
import TauCeti.LinearAlgebra.Matrix.NormTwoShell.TypeA

/-!
# Type-A chains in integral lattices

The sum of a chain pairs only with its endpoints and has norm two for a nonempty chain.
-/

public section

open Matrix

namespace TauCeti.IntegralLattice

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- A family whose Gram matrix is the Cartan matrix of type A. -/
def IsTypeAChain (M : IntegralLattice W) {m : ℕ} (β : Fin m → M) : Prop :=
  ∀ i j : Fin m, M.integralForm (β i) (β j) = CartanMatrix.A m i j

/-- A family is a type-A chain exactly when its pairings are the type-A Cartan entries. -/
@[grind =] theorem isTypeAChain_iff {M : IntegralLattice W} {m : ℕ} {β : Fin m → M} :
    IsTypeAChain M β ↔ ∀ i j : Fin m, M.integralForm (β i) (β j) = CartanMatrix.A m i j :=
  Iff.rfl

/-- A root pairs with the chain sum to give one at each endpoint and zero in the
interior. In a singleton chain the two endpoints coincide and the pairing is two. -/
theorem IsTypeAChain.integralForm_sum {M : IntegralLattice W} {m : ℕ} {β : Fin m → M}
    (hβ : IsTypeAChain M β) (k : Fin m) : M.integralForm (β k) (∑ l : Fin m, β l) =
      2 - (if k.val + 1 < m then 1 else 0) - (if 0 < k.val then 1 else 0) := by
  rw [map_sum]
  simp_rw [isTypeAChain_iff.mp hβ k, ← TauCeti.chainEntry_eq_cartanMatrix_A]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ TauCeti.chainEntry k.val j)]
  have hs := TauCeti.sum_range_chainEntry_mul k.isLt (fun _ ↦ (1 : ℤ))
  simp only [mul_one, Int.cast_id] at hs
  rw [hs]
  split_ifs <;> omega

/-- The sum has norm two for a nonempty chain and norm zero for the empty chain. -/
theorem IsTypeAChain.integralForm_sum_sum {M : IntegralLattice W} {m : ℕ} {β : Fin m → M}
    (hβ : IsTypeAChain M β) :
    M.integralForm (∑ k : Fin m, β k) (∑ k : Fin m, β k) = if m = 0 then 0 else 2 := by
  by_cases hm : m = 0
  · subst m
    simp
  · have hroot : TauCeti.typeAPairRoot m 0 (Fin.last m) = fun _ ↦ 1 := by
      funext k
      simp [TauCeti.typeAPairRoot_apply, not_le.mpr k.castSucc_lt_last]
    have hne : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ hm (congrArg Fin.val h).symm
    have h := TauCeti.typeAPairRoot_dotProduct_cartanMatrix_A_mulVec m 0 (Fin.last m) 0 (Fin.last m)
    rw [hroot] at h
    simp only [dotProduct, mulVec, mul_one, one_mul, hne, Ne.symm hne,
      ↓reduceIte] at h
    rw [map_sum]
    simp_rw [LinearMap.BilinForm.sum_left, isTypeAChain_iff.mp hβ]
    rw [Finset.sum_comm]
    simpa [hm] using h

end TauCeti.IntegralLattice
