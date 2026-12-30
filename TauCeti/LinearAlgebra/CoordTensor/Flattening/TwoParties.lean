/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.Flattening.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Restriction of tensors with two parties

With exactly two parties, a tensor `t` is a matrix, its flattening `t.flattening {p}` at one of the
parties. A restriction acts on this matrix by one matrix on each side, so `s` is a restriction of
`t` exactly when `s.flattening {p} = U' * t.flattening {p} * U` for some matrices `U'` and `U`. Over
a field such matrices exist exactly when the rank does not increase, so restriction is the
comparison of the matrix ranks.

With three or more parties the condition on the flattenings is only necessary: the matrices on the
two sides of the cut need not be Kronecker products over the parties.

## Main results

* `TauCeti.CoordTensor.restrictLE_iff_exists_mul_flattening_mul_eq`: with two parties, restriction
  is multiplication of the flattening on both sides, over any commutative semiring.
* `TauCeti.CoordTensor.restrictLE_iff_flatRank_singleton_le`: with two parties and over a field,
  `s` is a restriction of `t` exactly when `s.flatRank {p} ≤ t.flatRank {p}`.

## References

* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Examples 2.17 and 3.37.
-/

public section

open Matrix

namespace TauCeti.CoordTensor

variable {F ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With exactly two parties, `s` is a restriction of `t` exactly when the flattening of `s` at a
party `p` is obtained from that of `t` by multiplying with a matrix on each side. -/
theorem restrictLE_iff_exists_mul_flattening_mul_eq [CommSemiring F] (hι : Fintype.card ι = 2)
    (p : ι) {s t : CoordTensor F ι} :
    s.restrictLE t ↔ ∃ U' U, U' * t.flattening {p} * U = s.flattening {p} := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨A, hA⟩ := restrictLE_iff.1 h
    exact ⟨_, _, (flattening_eq_kroneckerPi_mul_mul_transpose {p} hA).symm⟩
  rintro ⟨U', U, h⟩
  -- There is one party on each side of the cut, so `U'` and `Uᵀ` are Kronecker products `B`, `C`.
  have h₁ : Fintype.card {q // q ∈ ({p} : Finset ι)} = 1 := by simp
  have h₂ : Fintype.card {q // q ∉ ({p} : Finset ι)} = 1 := by
    rw [Fintype.card_subtype_compl, h₁, hι]
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h₁
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h₂
  obtain ⟨B, rfl⟩ := kroneckerPi_surjective_of_unique U'
  obtain ⟨C, hC⟩ := kroneckerPi_surjective_of_unique Uᵀ
  obtain ⟨A, hA⟩ := (Equiv.piEquivPiSubtypeProd (· ∈ ({p} : Finset ι))
    fun q => Matrix (Fin (s.dim q)) (Fin (t.dim q)) F).surjective (B, C)
  simp only [Equiv.piEquivPiSubtypeProd_apply, Prod.mk.injEq] at hA
  -- The restriction `s'` of `t` by the glued family `A` has the same flattening as `s`.
  let s' : CoordTensor F ι := ⟨s.dim, kroneckerPi A *ᵥ t.coeff⟩
  have hs' : s'.flattening {p} = s.flattening {p} := by
    rw [flattening_eq_kroneckerPi_mul_mul_transpose {p} (s := s') (A := A) rfl, ← h,
      ← transpose_transpose U, ← hC, hA.1, hA.2]
  exact restrictLE_iff.2 ⟨A, funext fun x => (flattening_apply_restrict s {p} x).symm.trans
    ((congrFun₂ hs' _ _).symm.trans (flattening_apply_restrict s' {p} x))⟩

/-- **Restriction of matrices is comparison of ranks.** Over a field and with exactly two parties,
`s` is a restriction of `t` exactly when the flattening rank of `s` at a party `p`, which is its
rank as a matrix, is at most that of `t`. -/
theorem restrictLE_iff_flatRank_singleton_le [Field F] (hι : Fintype.card ι = 2) (p : ι)
    {s t : CoordTensor F ι} : s.restrictLE t ↔ s.flatRank {p} ≤ t.flatRank {p} := by
  rw [restrictLE_iff_exists_mul_flattening_mul_eq hι p, flatRank_def, flatRank_def,
    rank_le_iff_exists_mul_mul_eq]

end TauCeti.CoordTensor
