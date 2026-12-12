/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.IntegralOrder.Toral
import TauCeti.Algebra.Algebra.Subalgebra.Matrix

/-!
# Examples: toral orders of the split quadratic algebra

Let `R` be a domain with fraction field `K`, and embed the split quadratic algebra `K × K`,
written `Fin 2 → K`, diagonally into `M₂(K)`. With `O = M₂(R)` and `g = 1` the toral order is
`R × R` (`TauCeti.ToralOrderExample.mem_toralOrder_one_iff`). Translating by the unipotent unit
`g = [[1, π⁻¹], [0, 1]]` for a nonzero `π ∈ R` gives instead
`g⁻¹ diag(a, b) g = [[a, (a - b) / π], [0, b]]`, so the toral order is the congruence order
`{(a, b) ∈ R × R | a ≡ b mod π}`
(`TauCeti.ToralOrderExample.mem_toralOrder_unipotent_iff`). Thus the toral order depends on the
translate.

## References

* I. Khayutin, *Joint equidistribution of CM points*, Ann. of Math. 189 (2019), §2.4.4.
-/

public section

open Matrix

namespace TauCeti.ToralOrderExample

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- The unipotent unit `[[1, c], [0, 1]]` of `M₂(K)`, with inverse `[[1, -c], [0, 1]]`. -/
def unipotent (c : K) : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := !![1, c; 0, 1]
  inv := !![1, -c; 0, 1]
  val_inv := by simp [one_fin_two]
  inv_val := by simp [one_fin_two]

theorem val_unipotent (c : K) : (unipotent c : Matrix (Fin 2) (Fin 2) K) = !![1, c; 0, 1] := (rfl)

theorem val_inv_unipotent (c : K) :
    (↑(unipotent c)⁻¹ : Matrix (Fin 2) (Fin 2) K) = !![1, -c; 0, 1] := (rfl)

/-- With `g = 1`, the toral order of the diagonal embedding of `K × K` into `M₂(K)` and the order
`M₂(R)` is `R × R`. -/
theorem mem_toralOrder_one_iff {x : Fin 2 → K} :
    x ∈ (⊥ : Subalgebra R K).matrix.toralOrder (diagonalAlgHom R) 1 ↔
      ∀ i, x i ∈ Set.range (algebraMap R K) := by
  have h0 : ∃ y : R, algebraMap R K y = 0 := ⟨0, map_zero _⟩
  rw [Subalgebra.toralOrder_one, Subalgebra.mem_comap, diagonalAlgHom_apply]
  simp [diagonal_fin_two, Fin.forall_fin_two, Algebra.mem_bot, h0]

variable [IsFractionRing R K]

/-- **A congruence toral order.** Translating the diagonal embedding of `K × K` into `M₂(K)`
by `[[1, π⁻¹], [0, 1]]`, for a nonzero `π ∈ R`, turns the toral order of `M₂(R)` into the
congruence order `{(a, b) ∈ R × R | a ≡ b mod π}`. -/
theorem mem_toralOrder_unipotent_iff {π : R} (hπ : π ≠ 0) {x : Fin 2 → K} :
    x ∈ (⊥ : Subalgebra R K).matrix.toralOrder (diagonalAlgHom R)
        (unipotent (algebraMap R K π)⁻¹) ↔
      ∃ s t : R, x 0 = algebraMap R K s ∧ x 1 = algebraMap R K t ∧ π ∣ s - t := by
  have hπ' : algebraMap R K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ
  -- the translated element is `[[x 0, c (x 0 - x 1)], [0, x 1]]`, with `c = π⁻¹`
  have hconj (c : K) : (↑(unipotent c)⁻¹ : Matrix (Fin 2) (Fin 2) K) * diagonal x *
      (unipotent c : Matrix (Fin 2) (Fin 2) K) =
      !![x 0, c * (x 0 - x 1); 0, x 1] := by
    rw [val_inv_unipotent, val_unipotent]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal_fin_two]
    ring
  have key (c : K) :
      x ∈ (⊥ : Subalgebra R K).matrix.toralOrder (diagonalAlgHom R) (unipotent c) ↔
        x 0 ∈ Set.range (algebraMap R K) ∧ c * (x 0 - x 1) ∈ Set.range (algebraMap R K) ∧
          x 1 ∈ Set.range (algebraMap R K) := by
    rw [Subalgebra.mem_toralOrder, diagonalAlgHom_apply, hconj, Subalgebra.mem_matrix]
    simp [Fin.forall_fin_two, Algebra.mem_bot, and_assoc]
  rw [key]
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨r, hr⟩, t, ht⟩
    refine ⟨s, t, hs.symm, ht.symm, r, IsFractionRing.injective R K ?_⟩
    rw [map_sub, map_mul, hs, ht, hr]
    field_simp
  · rintro ⟨s, t, hs, ht, r, hr⟩
    refine ⟨⟨s, hs.symm⟩, ⟨r, ?_⟩, t, ht.symm⟩
    have h := congrArg (algebraMap R K) hr
    rw [map_sub, map_mul, ← hs, ← ht] at h
    rw [h]
    field_simp

end TauCeti.ToralOrderExample
