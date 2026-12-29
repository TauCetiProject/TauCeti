/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal

/-!
# Involutions of the symplectic group and the diagonal of `A * J`

For an involution `A` of `Matrix.symplecticGroup l R`, the identities `A * J * Aᵀ = J` and
`A * A = 1` give `J * Aᵀ = A * J`, so `A * J` is antisymmetric
(`SymplecticGroup.transpose_coe_mul_J_of_sq_eq_one`). Conjugating `A` by `g` acts on `A * J` by
the congruence `M ↦ g * M * gᵀ` (`SymplecticGroup.coe_conj_mul_J`), and a congruence of an
antisymmetric matrix of zero diagonal has zero diagonal (`Matrix.mul_mul_transpose_apply_self`).
Whether `A * J` has zero diagonal is therefore a conjugation invariant of involutions
(`SymplecticGroup.diag_coe_mul_J_eq_zero_iff_of_isConj`).

Antisymmetry forces `2 * (A * J) i i = 0`, so the invariant carries information only in
characteristic two, where a nonzero diagonal of `A * J` is the criterion of
Boxer–Calegari–Gee–Pilloni (Remark 5.2.8) for a complex conjugation acting by `A` to be strongly
residually odd.

## Main results

* `SymplecticGroup.transpose_coe_mul_J_of_sq_eq_one`: for an involution `A`, `A * J` is
  antisymmetric.
* `SymplecticGroup.coe_conj_mul_J`: `(g * A * g⁻¹) * J = g * (A * J) * gᵀ`.
* `SymplecticGroup.diag_coe_mul_J_eq_zero_iff_of_isConj`: for conjugate involutions `A` and `B`,
  `A * J` has zero diagonal exactly when `B * J` does.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  Remark 5.2.8.
-/

public section

open Matrix

namespace SymplecticGroup

variable {l R : Type*} [DecidableEq l] [Fintype l] [CommRing R]

/-- For an involution `A` of the symplectic group, the matrix `A * J` is antisymmetric. -/
theorem transpose_coe_mul_J_of_sq_eq_one {A : symplecticGroup l R} (hA : A ^ 2 = 1) :
    ((A : Matrix (l ⊕ l) (l ⊕ l) R) * J l R)ᵀ = -((A : Matrix (l ⊕ l) (l ⊕ l) R) * J l R) := by
  set M : Matrix (l ⊕ l) (l ⊕ l) R := (A : Matrix (l ⊕ l) (l ⊕ l) R)
  have hMM : M * M = 1 := by rw [← Submonoid.coe_mul, ← sq, hA, OneMemClass.coe_one]
  -- From `M * J * Mᵀ = J` and `M * M = 1` we get `J * Mᵀ = M * J`.
  have h : J l R * Mᵀ = M * J l R := by
    calc J l R * Mᵀ = M * M * (J l R * Mᵀ) := by rw [hMM, Matrix.one_mul]
      _ = M * (M * J l R * Mᵀ) := by simp only [Matrix.mul_assoc]
      _ = M * J l R := by rw [mem_iff.mp A.property]
  rw [transpose_mul, J_transpose, Matrix.neg_mul, h]

/-- Conjugating `A` by `g` in the symplectic group acts on `A * J` by the congruence
`M ↦ g * M * gᵀ`. -/
theorem coe_conj_mul_J (g A : symplecticGroup l R) :
    ((g * A * g⁻¹ : symplecticGroup l R) : Matrix (l ⊕ l) (l ⊕ l) R) * J l R =
      g * ((A : Matrix (l ⊕ l) (l ⊕ l) R) * J l R) * (g : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_inv]
  simp only [Matrix.mul_assoc, J_squared, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one,
    neg_neg]

/-- One direction of `SymplecticGroup.diag_coe_mul_J_eq_zero_iff_of_isConj`. -/
private theorem diag_coe_conj_mul_J_eq_zero {A : symplecticGroup l R} (hA : A ^ 2 = 1)
    (h : ((A : Matrix (l ⊕ l) (l ⊕ l) R) * J l R).diag = 0) (g : symplecticGroup l R) :
    (((g * A * g⁻¹ : symplecticGroup l R) : Matrix (l ⊕ l) (l ⊕ l) R) * J l R).diag = 0 := by
  rw [coe_conj_mul_J]
  exact funext <| mul_mul_transpose_apply_self _ (transpose_coe_mul_J_of_sq_eq_one hA)
    fun i ↦ congrFun h i

/-- **The diagonal of `A * J` is a class invariant of involutions.** For conjugate elements `A`
and `B` of the symplectic group with `A ^ 2 = 1`, the matrix `A * J` has zero diagonal exactly
when `B * J` does. The involution hypothesis is needed: in `Sp₄(𝔽₂)` the images of the
conjugate permutations `(123)(456)` and `(145)(236)` of six letters differ. -/
theorem diag_coe_mul_J_eq_zero_iff_of_isConj {A B : symplecticGroup l R} (hA : A ^ 2 = 1)
    (h : IsConj A B) :
    ((A : Matrix (l ⊕ l) (l ⊕ l) R) * J l R).diag = 0 ↔
      ((B : Matrix (l ⊕ l) (l ⊕ l) R) * J l R).diag = 0 := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  refine ⟨fun h ↦ diag_coe_conj_mul_J_eq_zero hA h g, fun h ↦ ?_⟩
  have hA' : (g * A * g⁻¹) ^ 2 = 1 := by rw [conj_pow, hA, mul_one, mul_inv_cancel]
  simpa [mul_assoc] using diag_coe_conj_mul_J_eq_zero hA' h g⁻¹

end SymplecticGroup
