/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.OrbitType.CycleIndex
import Mathlib.Data.FunLike.Fintype
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.LinearAlgebra.End.OrbitType.Charpoly
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Cycle indices of matrix algebras in small cases

These are checks of the cycle index `Module.End.cycleIndex` against direct counts, over a field with
`q` elements.

* For `1 × 1` matrices, and weights that are `1` at the empty partition, it is
  `∑ a, t (X - a) (1) / (q - 1)`: the matrix `a` has the single part `1` at `X - a`.
* The weights that are `0` at the nonempty partitions of `X`, and `1` otherwise, select the
  invertible endomorphisms, so the cycle index is `1`.
* With all weights `1`, the cycle index of the `2 × 2` matrices over the field with two elements is
  `16 / 6`.
-/

public section

namespace TauCeti.Examples.CycleIndex

open Module Module.End TauCeti.Polynomial

variable {K A : Type*} [Field K] [CommSemiring A] [Algebra ℚ A]

/-- For weights that are `1` at the empty partition, the cycle index of the `1 × 1` matrices is
`∑ a, t (X - a) (1) / (q - 1)`. -/
theorem cycleIndex_fin_one [Finite K] {t : MonicIrreducible K → (Σ m : ℕ, m.Partition) → A}
    (ht : ∀ f μ, μ.1 = 0 → t f μ = 1) :
    cycleIndex K (Fin 1 → K) t =
      ((Nat.card K : ℚ) - 1)⁻¹ • ∑ᶠ a : K, t (monicIrreducibleXSubC a) ⟨1, .indiscrete 1⟩ := by
  have hK : 1 ≤ Nat.card K := Nat.card_pos
  -- The endomorphisms of `K¹` are the scalars.
  let e : K ≃ End K (Fin 1 → K) :=
    (LinearEquiv.smul_id_of_finrank_eq_one (finrank_fin_fun K)).toEquiv
  have he (a : K) : e a = a • 1 := rfl
  have hGL : Nat.card (LinearMap.GeneralLinearGroup K (Fin 1 → K)) = Nat.card K - 1 := by
    rw [← Nat.card_congr Matrix.GeneralLinearGroup.toLin.toEquiv, natCard_GL]
    simp
  rw [cycleIndex_def, hGL, Nat.cast_sub hK, Nat.cast_one, ← finsum_comp_equiv e]
  congr 1
  refine finsum_congr fun a ↦ ?_
  rw [he, cycleMonomial_def, finprod_eq_single _ (monicIrreducibleXSubC a) fun f hf ↦
    ht f _ (orbitType_smul_one_fst_eq_zero a hf)]
  congr 1
  refine TauCeti.sigmaPartition_ext ?_
  rw [(eq_smul_one_iff_orbitType (a • 1) a).1 rfl, finrank_fin_fun]
  simp

open scoped Classical in
/-- The weights that vanish at the nonempty partitions of `X` select the invertible endomorphisms,
so their cycle index is `1`. -/
theorem cycleIndex_invertible {V : Type*} [AddCommGroup V] [Module K V] [Finite K]
    [FiniteDimensional K V] :
    cycleIndex K V (fun f μ ↦ if f = monicIrreducibleX K ∧ μ.1 ≠ 0 then 0 else 1 :
      MonicIrreducible K → (Σ m : ℕ, m.Partition) → A) = 1 := by
  have : Finite V := Module.finite_of_finite K
  have : Finite (End K V) := FunLike.finite _
  have h (g : End K V) : g.cycleMonomial (fun f μ ↦
      if f = monicIrreducibleX K ∧ μ.1 ≠ 0 then 0 else 1 :
        MonicIrreducible K → (Σ m : ℕ, m.Partition) → A) = if IsUnit g then 1 else 0 := by
    rw [cycleMonomial_def, finprod_eq_single _ (monicIrreducibleX K) (by simp +contextual)]
    simp only [isUnit_iff_orbitType_X, true_and, ne_eq, ite_not]
  have hsum : ∑ᶠ g : End K V, (if IsUnit g then 1 else 0 : A) =
      ∑ᶠ _ : LinearMap.GeneralLinearGroup K V, 1 := by
    rw [← finsum_comp_eq_of_injective (Units.val_injective (α := End K V)) _ fun g hg ↦
      ite_eq_right fun ⟨u, hu⟩ ↦ hg ⟨u, hu⟩]
    simp
  rw [cycleIndex_def, finsum_congr h, hsum, inv_natCard_smul_finsum_const]

/-- With all weights `1`, the cycle index of the `2 × 2` matrices over a field with two elements is
`16 / 6`. -/
example (hK : Nat.card K = 2) :
    cycleIndex K (Fin 2 → K) (fun _ _ ↦ 1 : MonicIrreducible K → (Σ m : ℕ, m.Partition) → ℚ) =
      16 / 6 := by
  rw [cycleIndex_one, ← Nat.card_congr Matrix.GeneralLinearGroup.toLin.toEquiv,
    natCard_GL_fin_two_of_card_eq_two hK, ← Nat.card_congr Matrix.toLin'.toEquiv]
  simp [Matrix, Nat.card_fun, hK]

end TauCeti.Examples.CycleIndex
