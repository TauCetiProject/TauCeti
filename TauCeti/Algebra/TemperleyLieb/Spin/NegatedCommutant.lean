/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Spin.AlternatingSign
public import TauCeti.Algebra.TemperleyLieb.Spin.HighestWeight
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.Algebra.TemperleyLieb.Spin.Commutant
import TauCeti.Algebra.TemperleyLieb.Spin.Faithful

/-!
# The commutant of the conjugated action of `SL₂` at the loop value `2`

At `q = -1` the loop value of the spin model is `2`, and the cup and the cap are both the symmetric
matrix `!![0, 1; 1, 0]`. Let `J` be the diagonal matrix that acts by `diag(1, -1)` on the strands in
odd positions, counted from `0` (`TauCeti.TemperleyLieb.alternatingSign`). Over an infinite field
`K` of any characteristic, the image of this spin model on `n` strands is the commutant of the
action `g ↦ J * g^⊗n * J` of `SL₂(K)`
(`TauCeti.TemperleyLieb.range_spinRep_neg_one_eq_centralizer`). As the spin model is injective
(`TauCeti.TemperleyLieb.spinRep_injective`), the Temperley–Lieb algebra at the loop value `2` is
isomorphic to this commutant (`TauCeti.TemperleyLieb.equivCentralizerNegOne`).

Over every commutative ring, the image commutes with `J * g^⊗n * J` for every `2 × 2` matrix `g`.
If the ring has a unit `α` such that `α ^ (2 * j) - 1` is not a zero divisor for `1 ≤ j ≤ n`, then
the image consists of all the matrices that commute with `J * g^⊗n * J` for the two matrices
`g = !![1, 1; 0, 1]` and `g = diag(α, α⁻¹)`
(`TauCeti.TemperleyLieb.mem_range_spinRep_neg_one_of_commute`).

All this follows from the case `q = 1`, as the spin models at `1` and `-1` are conjugate by `J`
(`TauCeti.TemperleyLieb.mem_range_spinRep_neg_iff`).

## Main definitions

* `TauCeti.TemperleyLieb.equivCentralizerNegOne`: the isomorphism of the Temperley–Lieb algebra at
  the loop value `2` with the commutant.

## Main results

* `TauCeti.TemperleyLieb.commute_spinRep_neg_one`: at `q = -1`, the spin representation commutes
  with the conjugated Kronecker powers of all `2 × 2` matrices.
* `TauCeti.TemperleyLieb.mem_range_spinRep_neg_one_of_commute`: a sufficient condition for a matrix
  to be in the image, over a commutative ring with a unit `α` as above.
* `TauCeti.TemperleyLieb.range_spinRep_neg_one_eq_centralizer`: the commutant over infinite fields.
-/

public section

open _root_.Matrix

namespace TauCeti.TemperleyLieb

section Ring

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The conjugate of `M` by `alternatingSign` commutes with `N` exactly when `M` commutes with the
conjugate of `N`. -/
theorem commute_alternatingSign_mul_mul_iff {M N : Matrix (Fin n → Bool) (Fin n → Bool) R} :
    Commute (alternatingSign R n * M * alternatingSign R n) N ↔
      Commute M (alternatingSign R n * N * alternatingSign R n) := by
  have h (M N : Matrix (Fin n → Bool) (Fin n → Bool) R)
      (h : Commute (alternatingSign R n * M * alternatingSign R n) N) :
      Commute M (alternatingSign R n * N * alternatingSign R n) := by
    have hJ (x : Matrix (Fin n → Bool) (Fin n → Bool) R) :
        alternatingSign R n * (alternatingSign R n * x) = x := by
      rw [← mul_assoc, alternatingSign_mul_self, one_mul]
    rw [commute_iff_eq] at h ⊢
    simpa only [mul_assoc, hJ, alternatingSign_mul_self, mul_one] using
      congrArg (alternatingSign R n * · * alternatingSign R n) h
  exact ⟨h M N, fun h' ↦ (h N M h'.symm).symm⟩

variable {δ : R} (hδ : δ = -(((-1 : Rˣ) : R) + (((-1 : Rˣ)⁻¹ : Rˣ) : R)))

/-- Over any commutative ring, the spin representation at `q = -1` commutes with the Kronecker power
of every `2 × 2` matrix, conjugated by `alternatingSign`. -/
theorem commute_spinRep_neg_one (g : Matrix Bool Bool R) (x : TemperleyLieb R δ n) :
    Commute (spinRep (-1 : Rˣ) hδ x)
      (alternatingSign R n * g.kroneckerPower (Fin n) * alternatingSign R n) := by
  obtain ⟨y, hy⟩ := (AlgHom.mem_range _).1
    ((mem_range_spinRep_neg_iff 1 rfl hδ).1 (AlgHom.mem_range_self (spinRep (-1 : Rˣ) hδ) x))
  rw [← commute_alternatingSign_mul_mul_iff, ← hy]
  exact commute_spinRep_one_kroneckerPower rfl g y

/-- **A sufficient condition for the image of the spin model at `q = -1`.** Let `J` be the matrix
`alternatingSign`, and let `α` be a unit of a commutative ring `R` such that `α ^ (2 * j) - 1` is
not a zero divisor for `1 ≤ j ≤ n`. A matrix on the `n`-th tensor power of `R²` that commutes with
`J * g^⊗n * J` for the two matrices `g = !![1, 1; 0, 1]` and `g = diag(α, α⁻¹)` is the image of an
element of the Temperley–Lieb algebra. -/
theorem mem_range_spinRep_neg_one_of_commute {M : Matrix (Fin n → Bool) (Fin n → Bool) R} (α : Rˣ)
    (hα : ∀ j, 1 ≤ j → j ≤ n → (α : R) ^ (2 * j) - 1 ∈ nonZeroDivisors R)
    (hu : Commute M (alternatingSign R n *
      (unipotent : Matrix Bool Bool R).kroneckerPower (Fin n) * alternatingSign R n))
    (ht : Commute M (alternatingSign R n *
      (Matrix.diagonal fun b ↦ if b then ((α⁻¹ : Rˣ) : R) else α).kroneckerPower (Fin n) *
        alternatingSign R n)) :
    M ∈ (spinRep (n := n) (-1 : Rˣ) hδ).range :=
  (mem_range_spinRep_neg_iff 1 rfl hδ).2 (mem_range_spinRep_one_of_commute rfl α hα
    (commute_alternatingSign_mul_mul_iff.2 hu) (commute_alternatingSign_mul_mul_iff.2 ht))

end Ring

variable {K : Type*} [Field K] [Infinite K] {δ : K}
  (hδ : δ = -(((-1 : Kˣ) : K) + (((-1 : Kˣ)⁻¹ : Kˣ) : K)))

/-- **The commutant at the loop value `2`.** Over every infinite field, of any characteristic, the
image of the Temperley–Lieb algebra on `n` strands in the spin model at `q = -1` is the commutant of
the action of `SL₂(K)` on the `n`-th tensor power of `K²`, conjugated by the diagonal matrix that
acts by `diag(1, -1)` on the strands in odd positions, counted from `0`. -/
theorem range_spinRep_neg_one_eq_centralizer (n : ℕ) :
    (spinRep (n := n) (-1 : Kˣ) hδ).range =
      Subalgebra.centralizer K (Set.range fun g : Matrix.SpecialLinearGroup Bool K ↦
        alternatingSign K n * (g : Matrix Bool Bool K).kroneckerPower (Fin n) *
          alternatingSign K n) := by
  ext M
  rw [mem_range_spinRep_neg_iff 1 rfl hδ, range_spinRep_one_eq_centralizer,
    Subalgebra.mem_centralizer_iff, Subalgebra.mem_centralizer_iff, Set.forall_mem_range,
    Set.forall_mem_range]
  exact forall_congr' fun g ↦ (commute_iff_eq _ _).symm.trans
    (commute_alternatingSign_mul_mul_iff.symm.trans (commute_iff_eq _ _))

/-- **The commutant at the loop value `2` as an algebra.** Over an infinite field `K`, the
Temperley–Lieb algebra on `n` strands at the loop value `2` is isomorphic to the algebra of the
endomorphisms of the `n`-th tensor power of `K²` that commute with the action of `SL₂(K)` conjugated
by `alternatingSign`. -/
noncomputable def equivCentralizerNegOne (n : ℕ) :
    TemperleyLieb K δ n ≃ₐ[K]
      Subalgebra.centralizer K (Set.range fun g : Matrix.SpecialLinearGroup Bool K ↦
        alternatingSign K n * (g : Matrix Bool Bool K).kroneckerPower (Fin n) *
          alternatingSign K n) :=
  (AlgEquiv.ofInjective (spinRep (-1) hδ) (spinRep_injective (-1) hδ)).trans
    (Subalgebra.equivOfEq _ _ (range_spinRep_neg_one_eq_centralizer hδ n))

/-- The isomorphism with the commutant is the spin representation at `q = -1`. -/
@[simp]
theorem coe_equivCentralizerNegOne_apply {n : ℕ} (x : TemperleyLieb K δ n) :
    (equivCentralizerNegOne hδ n x : Matrix (Fin n → Bool) (Fin n → Bool) K) =
      spinRep (-1) hδ x := by
  simp [equivCentralizerNegOne]

/-- The inverse of the isomorphism with the commutant is a section of the spin representation at
`q = -1`. -/
@[simp]
theorem spinRep_equivCentralizerNegOne_symm_apply {n : ℕ}
    (M : Subalgebra.centralizer K (Set.range fun g : Matrix.SpecialLinearGroup Bool K ↦
      alternatingSign K n * (g : Matrix Bool Bool K).kroneckerPower (Fin n) *
        alternatingSign K n)) :
    spinRep (-1) hδ ((equivCentralizerNegOne hδ n).symm M) = M := by
  rw [← coe_equivCentralizerNegOne_apply, AlgEquiv.apply_symm_apply]

end TauCeti.TemperleyLieb
