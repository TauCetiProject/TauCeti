/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Reflection
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Eigenline reflections of a matrix with distinct eigenvalues

For a matrix `A` over a field `K` and a family `ρ : n → K`, the **eigenline reflection**
`Matrix.eigenlineReflection A ρ i` evaluates at `A` the Lagrange interpolation polynomial taking
`1` at `ρ i` and `-1` at `ρ j` (`j ≠ i`) when `ρ` is injective. It commutes with `A`
(`Matrix.commute_eigenlineReflection`), is equivariant under conjugation
(`Matrix.eigenlineReflection_conj`), and for injective `ρ` evaluates to
`diagonal (Pi.single i 2) - 1` on `diagonal ρ` (`Matrix.eigenlineReflection_diagonal`).

When `ρ` enumerates distinct eigenvalues of `A`, simultaneously diagonalizing `A` and its
eigenline reflections (`Matrix.exists_conj_diagonal_and_eigenlineReflection`) shows each is a
negative reflection (`Matrix.isNegReflection_eigenlineReflection`), and when `(2 : K) ≠ 0` every
negative reflection commuting with `A` equals a unique `eigenlineReflection A ρ i` with
`A * (J + 1) = ρ i • (J + 1)` (`Matrix.exists_eq_eigenlineReflection_of_commute`).

## References

* lsernau/grh-lean (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0),
  `src/Lib/Shimura/Transfer/MarkedPairs.lean`: `New.Variety.exists_conj_diagonal_markedReflection`,
  `New.Variety.isReflection_markedReflection`, and
  `New.Variety.exists_eq_markedReflection_iff_of_ratConj_eq`, generalized to arbitrary fields.
-/

public section

open Finset Polynomial

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- The **eigenline reflection** of `A` at `ρ i`: the Lagrange interpolation polynomial on `ρ`
for the indicator `j ↦ if j = i then 1 else -1`, evaluated at `A`. When `ρ` is injective, this
polynomial takes `1` at `ρ i` and `-1` at `ρ j` for `j ≠ i`. -/
noncomputable def eigenlineReflection (A : Matrix n n K) (ρ : n → K) (i : n) : Matrix n n K :=
  aeval A (Lagrange.interpolate univ ρ fun j ↦ if j = i then (1 : K) else -1)

/-- Definitional unfolding of `Matrix.eigenlineReflection`. -/
theorem eigenlineReflection_def (A : Matrix n n K) (ρ : n → K) (i : n) :
    eigenlineReflection A ρ i =
      aeval A (Lagrange.interpolate univ ρ fun j ↦ if j = i then (1 : K) else -1) := by
  rfl

/-- For injective `ρ`, `eigenlineReflection (diagonal ρ) ρ i` is the standard diagonal negative
reflection `diagonal (Pi.single i 2) - 1`. -/
@[simp]
theorem eigenlineReflection_diagonal {ρ : n → K} (hρ : Function.Injective ρ) (i : n) :
    eigenlineReflection (diagonal ρ) ρ i = diagonal (Pi.single i (2 : K)) - 1 := by
  rw [eigenlineReflection_def, aeval_diagonal, ← diagonal_one, diagonal_sub]
  congr 1; ext j
  rw [Lagrange.eval_interpolate_at_node _ hρ.injOn (mem_univ j)]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, Pi.single_eq_same]; ring
  · simp only [hji, ↓reduceIte, Pi.single_eq_of_ne hji, zero_sub]

/-- Every eigenline reflection `eigenlineReflection A ρ i` commutes with `A`. -/
theorem commute_eigenlineReflection (A : Matrix n n K) (ρ : n → K) (i : n) :
    Commute A (eigenlineReflection A ρ i) := by
  rw [eigenlineReflection_def]
  simpa only [aeval_X] using (Commute.all (X : K[X]) _).map (aeval A)

/-- Conjugating `A` by `P : GL n K` conjugates every `eigenlineReflection A ρ i` by `P`. -/
@[simp]
theorem eigenlineReflection_conj (P : GL n K) (A : Matrix n n K) (ρ : n → K) (i : n) :
    eigenlineReflection (P.val * A * (P⁻¹).val) ρ i =
      P.val * eigenlineReflection A ρ i * (P⁻¹).val := by
  have hP : P.val * A * (P⁻¹).val * P.val = P.val * A := by
    rw [Matrix.mul_assoc, Units.inv_mul, mul_one]
  rw [eigenlineReflection_def, eigenlineReflection_def,
    ← mul_one (aeval (P.val * A * (P⁻¹).val) _), ← Units.mul_inv P, ← Matrix.mul_assoc,
    aeval_mul_eq_mul_aeval hP]

/-- A matrix `A` with distinct prescribed eigenvalues `ρ : n → K` is simultaneously conjugate to
`diagonal ρ` and has each `eigenlineReflection A ρ i` conjugate to `diagonal (Pi.single i 2) - 1`.
-/
theorem exists_conj_diagonal_and_eigenlineReflection {A : Matrix n n K} {ρ : n → K}
    (hρ : Function.Injective ρ) (hA : ∀ i, A.charpoly.IsRoot (ρ i)) :
    ∃ P : GL n K, A = P.val * diagonal ρ * (P⁻¹).val ∧
      ∀ i : n, eigenlineReflection A ρ i =
        P.val * (diagonal (Pi.single i (2 : K)) - 1) * (P⁻¹).val := by
  obtain ⟨P, hP⟩ := A.exists_mul_eq_mul_diagonal_of_isRoot_charpoly hρ hA
  have hdiag : A = P.val * diagonal ρ * (P⁻¹).val := by
    rw [← hP, Matrix.mul_assoc, Units.mul_inv, mul_one]
  refine ⟨P, hdiag, fun i ↦ ?_⟩
  rw [hdiag, eigenlineReflection_conj, eigenlineReflection_diagonal hρ]

/-- When `ρ` enumerates distinct eigenvalues of `A`, every `eigenlineReflection A ρ i` is a
negative reflection. -/
theorem isNegReflection_eigenlineReflection {A : Matrix n n K} {ρ : n → K}
    (hρ : Function.Injective ρ) (hA : ∀ i, A.charpoly.IsRoot (ρ i)) (i : n) :
    IsNegReflection (eigenlineReflection A ρ i) := by
  obtain ⟨P, -, hP⟩ := exists_conj_diagonal_and_eigenlineReflection hρ hA
  rw [hP i]; exact (isNegReflection_diagonal_single_sub_one i).conj P

/-- Over a field with `(2 : K) ≠ 0`, when `ρ` enumerates distinct eigenvalues of `A`, every
negative reflection `J` commuting with `A` equals `eigenlineReflection A ρ i` for a unique `i`,
with `A * (J + 1) = ρ i • (J + 1)`. -/
theorem exists_eq_eigenlineReflection_of_commute {A : Matrix n n K} {ρ : n → K}
    (h2 : (2 : K) ≠ 0) (hρ : Function.Injective ρ) (hA : ∀ i, A.charpoly.IsRoot (ρ i))
    {J : Matrix n n K} (hJ : IsNegReflection J) (hcomm : Commute A J) :
    ∃ i : n, A * (J + 1) = ρ i • (J + 1) ∧
      ∀ j : n, J = eigenlineReflection A ρ j ↔ i = j := by
  obtain ⟨P, hdiag, -⟩ := exists_conj_diagonal_and_eigenlineReflection hρ hA
  let e := GeneralLinearGroup.innerAut P
  have hdiag' : A = e (diagonal ρ) := by rw [GeneralLinearGroup.innerAut_apply]; exact hdiag
  have hJ' : IsNegReflection (e.symm J) := by
    rwa [← isNegReflection_conj_iff P, ← GeneralLinearGroup.innerAut_apply, e.apply_symm_apply]
  have hcomm' : Commute (diagonal ρ) (e.symm J) := by
    simpa only [hdiag', e.symm_apply_apply] using hcomm.map e.symm
  obtain ⟨i, hi⟩ := hJ'.exists_eq_diagonal_single_sub_one_of_commute_diagonal h2 hρ hcomm'
  have hJeq : J = e (diagonal (Pi.single i (2 : K)) - 1) := e.symm_apply_eq.mp hi
  refine ⟨i, ?_, fun j ↦ ?_⟩
  · have hJ1 : J + 1 = e (diagonal (Pi.single i (2 : K))) := by
      rw [hJeq, map_sub, map_one, sub_add_cancel]
    have hρdiag : diagonal ρ * diagonal (Pi.single i (2 : K)) =
        ρ i • diagonal (Pi.single i (2 : K)) := by
      rw [diagonal_mul_diagonal, ← diagonal_smul]; congr 1; ext a; by_cases ha : a = i <;> simp [ha]
    rw [hdiag', hJ1, ← map_mul, hρdiag, map_smul]
  · refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by
      rw [hJeq, h, hdiag, eigenlineReflection_conj, eigenlineReflection_diagonal hρ,
        GeneralLinearGroup.innerAut_apply]⟩
    have hcancel : diagonal (Pi.single i (2 : K)) - 1 = diagonal (Pi.single j (2 : K)) - 1 :=
      e.injective <| by
        rw [← hJeq, h, hdiag, eigenlineReflection_conj, eigenlineReflection_diagonal hρ,
          GeneralLinearGroup.innerAut_apply]
    exact h2 (by
      simpa only [Pi.single_eq_same, Pi.single_eq_of_ne hne] using
        congrFun (diagonal_injective (sub_left_inj.1 hcancel)) i)

end Matrix
