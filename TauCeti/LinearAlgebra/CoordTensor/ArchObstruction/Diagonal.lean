/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.ArchObstruction.OfMatrix

/-!
# The height inequality at a diagonal tensor

Let `H` be a local price for the trivial absolute value of a number field `K` at a width function
`W` (`TauCeti.IsLocalPrice`), and let `D_S(c)` be the diagonal tensor with diagonal
`c = (c₁, …, c_q)` on a finite set `S` of sites (`TauCeti.CoordTensor.diagonal`), with entries in
the ring of integers, not all zero. If two sites `a ≠ b` of `S` carry the whole width of `S`, that
is `W S = W {a, b}`, then `H` satisfies the height inequality at `D_S(c)` with the bound
`(1/2) log₂ r`, where `r` is the number of nonzero `c_j`
(`TauCeti.IsLocalPrice.heightInequality_diagonal`).

The proof contracts the legs at the sites of `S` other than `a` and `b` with all-ones covectors,
which turns `D_S(c)` into the diagonal matrix `diag(c)` at `a` and `b`, padded to `S`
(`TauCeti.CoordTensor.coeff_pad_diagonal_eq_kroneckerPi_mulVec`), and applies the height
inequality at a matrix (`TauCeti.IsLocalPrice.heightInequality_ofMatrix`):

* the contraction does not change the value of `H`, because `H(D_S(c)) = W S · log₂ r` and
  `H(diag(c)) = W {a, b} · log₂ r` (`TauCeti.IsLocalPrice.apply_diagonal_of_trivial`,
  `TauCeti.IsLocalPrice.apply_ofMatrix_of_trivial`), and the two widths agree;
* it does not raise the archimedean size, since the nonzero coordinates of the contracted tensor
  are coordinates of `D_S(c)`
  (`TauCeti.CoordTensor.exists_injective_coeff_pad_diagonal_eq_comp`, `TauCeti.arch_comp_le`);
* its matrices have entries `0` and `1`, so the height inequality passes along it
  (`TauCeti.IsFlexiblePrice.heightInequality_of_trivial_of_coeff_eq_kroneckerPi_mulVec`), as does
  padding (`TauCeti.HeightInequality.pad`).

The archimedean obstruction at a diagonal tensor is not proved here: contracting with all-ones
covectors multiplies the error at an infinite place by a factor that grows with the power, so it
needs covectors of signs chosen for each power, and the obstruction at a matrix with an error
allowed to grow by a constant factor.

## Main results

* `TauCeti.IsLocalPrice.heightInequality_diagonal`: for a local price for the trivial absolute
  value of a number field, the height inequality at a nonzero integral diagonal tensor whose width
  is carried by two of its sites, with the bound `(1/2) log₂ r`.
-/

public section

namespace TauCeti

open CoordTensor NumberField Real

variable {K X : Type*} [Field K] [NumberField K] [DecidableEq K] [DecidableEq X]
  {W : Finset X → ℝ} {H : (S : Finset X) → CoordTensor K S → WithBot ℝ} {S : Finset X} {a b : X}

namespace IsLocalPrice

/-- **The height inequality at a diagonal tensor.** Let `H` be a local price for the trivial
absolute value of a number field at a width function `W`, let `S` be a finite set of sites with
two sites `a ≠ b` carrying its whole width, `W S = W {a, b}`, and let `c` be a nonzero diagonal
with entries in the ring of integers. Then `H` satisfies the height inequality at the diagonal
tensor `D_S(c)` with the bound `(1/2) log₂ r`, where `r` is the number of nonzero entries of `c`:
for every finite set `s` of finite places, all reals `β_v` and every `δ > 0`, if for infinitely
many `k` and every `v ∈ s` the power `D_S(c)^⊗k` is within `2^(k β_v)` at `v`, entrywise, of some
tensor `Z_v` with `H(Z_v) ≤ k (H(D_S(c)) - δ)`, then
`∑_(v ∈ s) β_v + arch D_S(c) ≥ (1/2) log₂ r`. -/
theorem heightInequality_diagonal (hH : IsLocalPrice AbsoluteValue.trivial W H) (hab : a ≠ b)
    (hsub : ({a, b} : Finset X) ⊆ S) (hW : W S = W {a, b}) {q : ℕ} {c : Fin q → K} (hc0 : c ≠ 0)
    (hci : ∀ j, IsIntegral ℤ (c j)) :
    HeightInequality H S (diagonal (fun _ => q) c)
      (1 / 2 * logb 2 (Finset.univ.filter fun j => c j ≠ 0).card) := by
  have ha : a ∈ S := hsub (by simp)
  -- The diagonal matrix of `c`, as a tensor at the two sites `a` and `b`.
  have hMi (i j : Fin q) : IsIntegral ℤ (Matrix.diagonal c i j) := by
    rw [Matrix.diagonal_apply]
    split_ifs
    exacts [hci i, isIntegral_zero]
  have hM0 : Matrix.diagonal c ≠ 0 := Matrix.diagonal_eq_zero.not.2 hc0
  have hrank : (Matrix.diagonal c).rank = (Finset.univ.filter fun j => c j ≠ 0).card := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
  have hdim : (ofMatrix hab (Matrix.diagonal c)).dim = fun _ => q :=
    funext fun s => by simp [dim_ofMatrix]
  -- The diagonal matrix of `c` at the two sites is the diagonal tensor of `c` on `{a, b}`.
  have hVdiag : ofMatrix hab (Matrix.diagonal c) = diagonal (fun _ => q) c := by
    rw [ofMatrix_eq_diagonal hab (Matrix.isRectDiag_iff_isDiag.2 (Matrix.isDiag_diagonal c)), hdim,
      Matrix.rectDiag_eq_diag, Matrix.diag_diagonal]
  -- The height inequality at the matrix, padded from the two sites to `S`.
  have hpad : HeightInequality H S (pad hsub (diagonal (fun _ => q) c))
      (1 / 2 * logb 2 (Finset.univ.filter fun j => c j ≠ 0).card) := by
    rw [← hVdiag, ← hrank]
    exact (hH.heightInequality_ofMatrix hab _ hMi hM0).pad hsub
      (hH.toIsFlexiblePrice.map_pad hsub)
  -- Contracting the legs at the sites of `S` other than `a` and `b` with all-ones covectors.
  refine hH.toIsFlexiblePrice.heightInequality_of_trivial_of_coeff_eq_kroneckerPi_mulVec
    (A := fun s : S => Matrix.of fun i j =>
      if (s : X) ∈ ({a, b} : Finset X) → (i : ℕ) = (j : ℕ) then (1 : K) else 0)
    (fun s i j => ?_) (coeff_pad_diagonal_eq_kroneckerPi_mulVec hsub c) ?_ ?_ hpad
  · simp only [Matrix.of_apply]
    split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  · -- The two values agree: both widths are `W {a, b}` and both ranks are `r`.
    refine le_of_eq (Eq.symm ?_)
    rw [hH.toIsFlexiblePrice.map_pad, ← hVdiag, hH.apply_ofMatrix_of_trivial hab hM0, hrank,
      hH.apply_diagonal_of_trivial ⟨a, ha⟩ _ hc0 fun j _ _ => j.isLt, hW]
  · -- The nonzero coordinates of the contraction are coordinates of the diagonal tensor.
    have h0 : (pad hsub (diagonal (fun _ => q) c)).coeff ≠ 0 := by
      rwa [Ne, coeff_pad_eq_zero_iff, ← hVdiag, coeff_ofMatrix_eq_zero_iff]
    obtain ⟨e, he, hcoeff⟩ := exists_injective_coeff_pad_diagonal_eq_comp hsub ⟨a, by simp⟩ c
    rw [hcoeff] at h0 ⊢
    exact arch_comp_le he h0

end IsLocalPrice

end TauCeti
