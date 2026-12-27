/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Twisted.Step
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.Polynomial.MonicDivisor

/-!
# Commutation of discrete Schlesinger steps

For `q : Kˣ`, `L : (Matrix n n K)ˣ` and a tuple `X : Fin d → Matrix n n K` of linear factors,
the elementary discrete Schlesinger steps `Units.schlesingerStep q L i` of
`TauCeti.LinearAlgebra.Matrix.LinearFactor.Twisted.Step` move the factor of slot `i` of the twisted
sequence forward by one period, scaling its spectrum by `q⁻¹`. This file proves that two such
steps commute: `T_j (T_i X) = T_i (T_j X)` whenever `X` has separated orbits and all four steps
involved are admissible (`Units.schlesingerStep_comm`). This is the commutation of the
transformations `T_i` underlying the action of `ℤ^d` by discrete Schlesinger transformations.

Along the way, the characteristic polynomial of every entry of the twisted sequence of `T_i X` is
read off from `X` (`Units.charpoly_twistedSeq_schlesingerStep`), and the step equation is extended
from one period to windows of any number of periods (`Units.twistedProd_schlesingerStep_add_mul`).

## Implementation notes

Let `i < j`, `X' = T_i X`, `Y = T_j X'`, `X'' = T_j X` and `Z = T_i X''`. The product of the
twisted window of `X` of length `3d` starting at `j - 2d` factors in two ways. Via `X'` and `Y` it
is `A_Y * M_Y * R_Y`, where `M_Y` is the window of `Y` of length `d` at `j + 1 - d`. Via `X''` and
`Z` it is `A_Z * M_Z * R_Z`, where `M_Z` is the window of `Z` at the same place. Separated orbits
make every characteristic polynomial occurring in `R_Z` coprime to every one in `A_Y * M_Y`, and
those of `M_Z` coprime to those of `A_Y`. Uniqueness of monic right divisors
(`Matrix.eq_and_eq_of_mul_eq_mul_of_isCoprime`), applied first to `R` and then to `M`, gives
`M_Y = M_Z`. Since `Y` and `Z` have the same characteristic polynomials slot by slot, uniqueness
of factorizations with prescribed coprime spectra gives `Y = Z`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Introduction (7q), §4(a)–(c) and Theorem 4.9.
-/

public section

open Polynomial Matrix TauCeti

namespace Units

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- The entry of the twisted sequence of `T_i X` at `k d + r` has the characteristic polynomial of
the entry of the twisted sequence of `X` at the same place, except in slot `i`, where it is the
entry one period earlier. -/
theorem charpoly_twistedSeq_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) (k : ℤ) (r : Fin d) :
    (twistedSeq q L (schlesingerStep q L i X) (k * d + r)).charpoly =
      (twistedSeq q L X ((if r = i then k - 1 else k) * d + r)).charpoly := by
  rw [add_comm (k * (d : ℤ)), twistedSeq_add_mul, twistedSeq_coe_fin, charpoly_twistMatrix,
    charpoly_smul_congr (charpoly_schlesingerStep q L i h r), add_comm _ (r : ℤ),
    twistedSeq_add_mul, twistedSeq_coe_fin, charpoly_twistMatrix]
  split_ifs
  · rw [smul_smul, ← Units.val_mul, ← zpow_sub_one]
  · rfl

/-- The step equation of `T_i` extends to twisted windows of `m` periods translated by `k`
periods: the window of `T_i X` at `i + 1 - d + k d` has the same product as that of `X` at
`i - d + k d`. -/
theorem twistedProd_schlesingerStep_add_mul (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) (k : ℤ) (m : ℕ) :
    twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d + k * d) (m * d) =
      twistedProd q L X ((i : ℤ) - d + k * d) (m * d) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hstep : twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d + (k + m) * d) d =
        twistedProd q L X ((i : ℤ) - d + (k + m) * d) d := by
      rw [twistedProd_add_mul, twistedProd_add_mul q L X, twistedProd_schlesingerStep q L i h]
    rw [Nat.succ_mul, twistedProd_add, twistedProd_add, ih k,
      show (i : ℤ) + 1 - d + k * d + ((m * d : ℕ) : ℤ) = (i : ℤ) + 1 - d + (k + m) * d by
        push_cast; ring,
      show (i : ℤ) - d + k * d + ((m * d : ℕ) : ℤ) = (i : ℤ) - d + (k + m) * d by push_cast; ring,
      hstep]

/-! ### The commutation theorem -/

/-- The position whose entry in the twisted sequence of `X` has the characteristic polynomial of
the entry at `t` of the twisted sequence of `T_c X`, for `-3d ≤ t < 2d`: positions in slot `c`
move back one period. -/
private def stepSource (d : ℕ) (c t : ℤ) : ℤ :=
  if t = c - 3 * d ∨ t = c - 2 * d ∨ t = c - d ∨ t = c ∨ t = c + d then t - d else t

private lemma stepSource_le (d : ℕ) (c t : ℤ) :
    stepSource d c t ≤ t ∧ t - d ≤ stepSource d c t := by
  unfold stepSource
  split_ifs <;> omega

private lemma charpoly_twistedSeq_schlesingerStep_eq_stepSource {q : Kˣ} {L : (Matrix n n K)ˣ}
    {i : Fin d} {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) {t : ℤ}
    (ht₁ : -3 * (d : ℤ) ≤ t) (ht₂ : t < 2 * d) :
    (twistedSeq q L (schlesingerStep q L i X) t).charpoly =
      (twistedSeq q L X (stepSource d i t)).charpoly := by
  obtain ⟨⟨k, r⟩, rfl⟩ := (Int.divModEquiv d).symm.surjective t
  simp only [Int.divModEquiv_symm_apply] at ht₁ ht₂ ⊢
  rw [charpoly_twistedSeq_schlesingerStep q L i h]
  have hd : (0 : ℤ) < d := by have := NeZero.pos d; omega
  have hr : ((r : ℕ) : ℤ) < d := by have := r.isLt; omega
  have : (0 : ℤ) ≤ ((r : ℕ) : ℤ) := by omega
  have hi : ((i : ℕ) : ℤ) < d := by have := i.isLt; omega
  have hk₁ : -4 < k := by nlinarith
  have hk₂ : k < 2 := by nlinarith
  have hri : r = i ↔ ((r : ℕ) : ℤ) = ((i : ℕ) : ℤ) := by rw [Fin.ext_iff]; omega
  unfold stepSource
  congr 2
  interval_cases k <;> split_ifs <;> simp only [hri] at * <;> omega

private lemma isCoprime_det_twistedProd {q : Kˣ} {L : (Matrix n n K)ˣ}
    {X Y₁ Y₂ : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X) {s₁ s₂ : ℤ → ℤ}
    {a₁ a₂ : ℤ} {m₁ m₂ : ℕ}
    (h₁ : ∀ t, a₁ ≤ t → t < a₁ + m₁ →
      (twistedSeq q L Y₁ t).charpoly = (twistedSeq q L X (s₁ t)).charpoly)
    (h₂ : ∀ t, a₂ ≤ t → t < a₂ + m₂ →
      (twistedSeq q L Y₂ t).charpoly = (twistedSeq q L X (s₂ t)).charpoly)
    (hne : ∀ t₁ t₂, a₁ ≤ t₁ → t₁ < a₁ + m₁ → a₂ ≤ t₂ → t₂ < a₂ + m₂ → s₁ t₁ ≠ s₂ t₂) :
    IsCoprime (twistedProd q L Y₁ a₁ m₁).det (twistedProd q L Y₂ a₂ m₂).det := by
  rw [twistedProd_def, twistedProd_def, det_charmatrixProd, det_charmatrixProd]
  refine IsCoprime.prod_left fun r₁ _ ↦ IsCoprime.prod_right fun r₂ _ ↦ ?_
  have := r₁.isLt
  have := r₂.isLt
  rw [twistedWindow_apply, twistedWindow_apply, h₁ _ (by omega) (by omega),
    h₂ _ (by omega) (by omega)]
  exact hsep.pairwise_twistedSeq L (hne _ _ (by omega) (by omega) (by omega) (by omega))

private lemma twistedProd_add_of_eq (q : Kˣ) (L : (Matrix n n K)ˣ) {Y : Fin d → Matrix n n K}
    {a b : ℤ} {m m₁ m₂ : ℕ} (hm : m = m₁ + m₂) (hb : a + m₁ = b) :
    twistedProd q L Y a m = twistedProd q L Y a m₁ * twistedProd q L Y b m₂ := by
  subst hm hb
  exact twistedProd_add q L Y a m₁ m₂

/-- The window of length `3d` at `j - 2d` factored through `X' = T_i X` and `Y = T_j X'`. -/
private lemma twistedProd_eq_mul_schlesingerStep_schlesingerStep {q : Kˣ}
    {L : (Matrix n n K)ˣ} {X : Fin d → Matrix n n K} {i j : Fin d} {u w : ℕ}
    (hu : (j : ℕ) = i + 1 + u) (hw : d = j + 1 + w) (hi : CanSchlesingerStep q L i X)
    (hij : CanSchlesingerStep q L j (schlesingerStep q L i X)) :
    twistedProd q L X ((j : ℤ) - 2 * d) (3 * d) =
      twistedProd q L X ((j : ℤ) - 2 * d) (i + w + 1) *
        twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) u *
        twistedProd q L (schlesingerStep q L j (schlesingerStep q L i X)) ((j : ℤ) + 1 - d) d *
        (twistedProd q L (schlesingerStep q L i X) j (i + w + 2) *
          twistedProd q L X ((i : ℤ) + d) (u + 1)) := by
  have h2 := twistedProd_schlesingerStep_add_mul q L i hi 0 2
  simp only [zero_mul, add_zero] at h2
  rw [twistedProd_add_of_eq q L (Y := X) (a := (j : ℤ) - 2 * d) (m := 3 * d)
      (m₁ := i + w + 1 + 2 * d) (m₂ := u + 1) (b := (i : ℤ) + d) (by omega) (by push_cast; omega),
    twistedProd_add_of_eq q L (Y := X) (a := (j : ℤ) - 2 * d) (m := i + w + 1 + 2 * d)
      (m₁ := i + w + 1) (m₂ := 2 * d) (b := (i : ℤ) - d) (by omega) (by push_cast; omega),
    ← h2,
    twistedProd_add_of_eq q L (Y := schlesingerStep q L i X) (a := (i : ℤ) + 1 - d) (m := 2 * d)
      (m₁ := u + d) (m₂ := i + w + 2) (b := (j : ℤ)) (by omega) (by push_cast; omega),
    twistedProd_add_of_eq q L (Y := schlesingerStep q L i X) (a := (i : ℤ) + 1 - d) (m := u + d)
      (m₁ := u) (m₂ := d) (b := (j : ℤ) - d) (by omega) (by omega),
    ← twistedProd_schlesingerStep q L j hij]
  simp only [mul_assoc]

/-- The window of length `3d` at `j - 2d` factored through `X'' = T_j X` and `Z = T_i X''`. -/
private lemma twistedProd_eq_mul_schlesingerStep_schlesingerStep' {q : Kˣ}
    {L : (Matrix n n K)ˣ} {X : Fin d → Matrix n n K} {i j : Fin d} {u w : ℕ}
    (hu : (j : ℕ) = i + 1 + u) (hw : d = j + 1 + w) (hj : CanSchlesingerStep q L j X)
    (hji : CanSchlesingerStep q L i (schlesingerStep q L j X)) :
    twistedProd q L X ((j : ℤ) - 2 * d) (3 * d) =
      twistedProd q L (schlesingerStep q L j X) ((j : ℤ) + 1 - 2 * d) (i + w) *
        twistedProd q L (schlesingerStep q L i (schlesingerStep q L j X)) ((i : ℤ) + 1 - d)
          (u + 1) *
        twistedProd q L (schlesingerStep q L i (schlesingerStep q L j X)) ((j : ℤ) + 1 - d) d *
        (twistedProd q L (schlesingerStep q L i (schlesingerStep q L j X)) ((j : ℤ) + 1)
            (i + w + 1) *
          twistedProd q L (schlesingerStep q L j X) ((i : ℤ) + d) (u + 2)) := by
  have h3 := twistedProd_schlesingerStep_add_mul q L j hj (-1) 3
  rw [show (j : ℤ) + 1 - d + (-1) * d = (j : ℤ) + 1 - 2 * d by ring,
    show (j : ℤ) - d + (-1) * d = (j : ℤ) - 2 * d by ring] at h3
  have h2 := twistedProd_schlesingerStep_add_mul q L i hji 0 2
  simp only [zero_mul, add_zero] at h2
  rw [← h3,
    twistedProd_add_of_eq q L (Y := schlesingerStep q L j X) (a := (j : ℤ) + 1 - 2 * d)
      (m := 3 * d) (m₁ := i + w + 2 * d) (m₂ := u + 2) (b := (i : ℤ) + d) (by omega)
      (by push_cast; omega),
    twistedProd_add_of_eq q L (Y := schlesingerStep q L j X) (a := (j : ℤ) + 1 - 2 * d)
      (m := i + w + 2 * d) (m₁ := i + w) (m₂ := 2 * d) (b := (i : ℤ) - d) (by omega)
      (by push_cast; omega),
    ← h2,
    twistedProd_add_of_eq q L (Y := schlesingerStep q L i (schlesingerStep q L j X))
      (a := (i : ℤ) + 1 - d) (m := 2 * d) (m₁ := u + 1 + d) (m₂ := i + w + 1) (b := (j : ℤ) + 1)
      (by omega) (by push_cast; omega),
    twistedProd_add_of_eq q L (Y := schlesingerStep q L i (schlesingerStep q L j X))
      (a := (i : ℤ) + 1 - d) (m := u + 1 + d) (m₁ := u + 1) (m₂ := d) (b := (j : ℤ) + 1 - d)
      (by omega) (by push_cast; omega)]
  simp only [mul_assoc]

/-- Characteristic polynomials of the twisted sequences of `T_i X`, `T_j (T_i X)`, `T_j X` and
`T_i (T_j X)` in terms of that of `X`, on the range of positions used below. -/
private lemma charpoly_twistedSeq_schlesingerStep_schlesingerStep {q : Kˣ}
    {L : (Matrix n n K)ˣ} {X : Fin d → Matrix n n K} {i j : Fin d}
    (hi : CanSchlesingerStep q L i X) (hij : CanSchlesingerStep q L j (schlesingerStep q L i X))
    {t : ℤ} (ht₁ : -2 * (d : ℤ) ≤ t) (ht₂ : t < 2 * d) :
    (twistedSeq q L (schlesingerStep q L j (schlesingerStep q L i X)) t).charpoly =
      (twistedSeq q L X (stepSource d i (stepSource d j t))).charpoly := by
  have := stepSource_le d j t
  rw [charpoly_twistedSeq_schlesingerStep_eq_stepSource hij (by omega) ht₂,
    charpoly_twistedSeq_schlesingerStep_eq_stepSource hi (by omega) (by omega)]

/-- For `i < j`, the cofactor through `T_i` and `T_j (T_i X)` and the right factor through `T_j`
and `T_i (T_j X)` have coprime determinants. -/
private lemma isCoprime_det_right {q : Kˣ} {L : (Matrix n n K)ˣ} {X : Fin d → Matrix n n K}
    {i j : Fin d} {u w : ℕ} (hu : (j : ℕ) = i + 1 + u) (hw : d = j + 1 + w)
    (hsep : HasSeparatedOrbits q X) (hi : CanSchlesingerStep q L i X)
    (hj : CanSchlesingerStep q L j X) (hij : CanSchlesingerStep q L j (schlesingerStep q L i X))
    (hji : CanSchlesingerStep q L i (schlesingerStep q L j X)) :
    IsCoprime
      (twistedProd q L (schlesingerStep q L i (schlesingerStep q L j X)) ((j : ℤ) + 1)
          (i + w + 1) *
        twistedProd q L (schlesingerStep q L j X) ((i : ℤ) + d) (u + 2)).det
      (twistedProd q L X ((j : ℤ) - 2 * d) (i + w + 1) *
        twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) u *
        twistedProd q L (schlesingerStep q L j (schlesingerStep q L i X)) ((j : ℤ) + 1 - d)
          d).det := by
  have hX (t : ℤ) (_ : (j : ℤ) - 2 * d ≤ t) (_ : t < (j : ℤ) - 2 * d + (i + w + 1 : ℕ)) :
      (twistedSeq q L X t).charpoly = (twistedSeq q L X t).charpoly := rfl
  have hX' (t : ℤ) (_ : (i : ℤ) + 1 - d ≤ t) (_ : t < (i : ℤ) + 1 - d + (u : ℕ)) :=
    charpoly_twistedSeq_schlesingerStep_eq_stepSource hi (t := t) (by omega) (by omega)
  have hX'' (t : ℤ) (_ : (i : ℤ) + d ≤ t) (_ : t < (i : ℤ) + d + (u + 2 : ℕ)) :=
    charpoly_twistedSeq_schlesingerStep_eq_stepSource hj (t := t) (by omega) (by omega)
  have hY (t : ℤ) (_ : (j : ℤ) + 1 - d ≤ t) (_ : t < (j : ℤ) + 1 - d + (d : ℕ)) :=
    charpoly_twistedSeq_schlesingerStep_schlesingerStep hi hij (t := t) (by omega) (by omega)
  have hZ (t : ℤ) (_ : (j : ℤ) + 1 ≤ t) (_ : t < (j : ℤ) + 1 + (i + w + 1 : ℕ)) :=
    charpoly_twistedSeq_schlesingerStep_schlesingerStep hj hji (t := t) (by omega) (by omega)
  simp only [det_mul]
  refine IsCoprime.mul_left
    (IsCoprime.mul_right (IsCoprime.mul_right (isCoprime_det_twistedProd hsep hZ hX ?_)
      (isCoprime_det_twistedProd hsep hZ hX' ?_)) (isCoprime_det_twistedProd hsep hZ hY ?_))
    (IsCoprime.mul_right (IsCoprime.mul_right (isCoprime_det_twistedProd hsep hX'' hX ?_)
      (isCoprime_det_twistedProd hsep hX'' hX' ?_)) (isCoprime_det_twistedProd hsep hX'' hY ?_)) <;>
  · intro t₁ t₂ _ _ _ _
    unfold stepSource
    split_ifs <;> omega

/-- For `i < j`, the window of `T_i (T_j X)` of length `d` at `j + 1 - d` and the left factor
through `T_i` have coprime determinants. -/
private lemma isCoprime_det_middle {q : Kˣ} {L : (Matrix n n K)ˣ} {X : Fin d → Matrix n n K}
    {i j : Fin d} {u w : ℕ} (hu : (j : ℕ) = i + 1 + u) (hw : d = j + 1 + w)
    (hsep : HasSeparatedOrbits q X) (hi : CanSchlesingerStep q L i X)
    (hj : CanSchlesingerStep q L j X)
    (hji : CanSchlesingerStep q L i (schlesingerStep q L j X)) :
    IsCoprime
      (twistedProd q L (schlesingerStep q L i (schlesingerStep q L j X)) ((j : ℤ) + 1 - d) d).det
      (twistedProd q L X ((j : ℤ) - 2 * d) (i + w + 1) *
        twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) u).det := by
  have hX (t : ℤ) (_ : (j : ℤ) - 2 * d ≤ t) (_ : t < (j : ℤ) - 2 * d + (i + w + 1 : ℕ)) :
      (twistedSeq q L X t).charpoly = (twistedSeq q L X t).charpoly := rfl
  have hX' (t : ℤ) (_ : (i : ℤ) + 1 - d ≤ t) (_ : t < (i : ℤ) + 1 - d + (u : ℕ)) :=
    charpoly_twistedSeq_schlesingerStep_eq_stepSource hi (t := t) (by omega) (by omega)
  have hZ (t : ℤ) (_ : (j : ℤ) + 1 - d ≤ t) (_ : t < (j : ℤ) + 1 - d + (d : ℕ)) :=
    charpoly_twistedSeq_schlesingerStep_schlesingerStep hj hji (t := t) (by omega) (by omega)
  rw [det_mul]
  refine IsCoprime.mul_right (isCoprime_det_twistedProd hsep hZ hX ?_)
    (isCoprime_det_twistedProd hsep hZ hX' ?_) <;>
  · intro t₁ t₂ _ _ _ _
    unfold stepSource
    split_ifs <;> omega

/-- `T_j (T_i X)` and `T_i (T_j X)` have the same characteristic polynomials slot by slot. -/
private lemma charpoly_schlesingerStep_schlesingerStep_eq {q : Kˣ} {L : (Matrix n n K)ˣ}
    {X : Fin d → Matrix n n K} {i j : Fin d} (hne : i ≠ j) (hi : CanSchlesingerStep q L i X)
    (hj : CanSchlesingerStep q L j X) (hij : CanSchlesingerStep q L j (schlesingerStep q L i X))
    (hji : CanSchlesingerStep q L i (schlesingerStep q L j X)) (k : Fin d) :
    (schlesingerStep q L j (schlesingerStep q L i X) k).charpoly =
      (schlesingerStep q L i (schlesingerStep q L j X) k).charpoly := by
  rw [charpoly_schlesingerStep q L j hij k, charpoly_schlesingerStep q L i hji k]
  split_ifs with hkj hki hki
  · exact absurd (hki.symm.trans hkj) hne
  · rw [charpoly_smul_congr (charpoly_schlesingerStep q L i hi k),
      charpoly_schlesingerStep q L j hj k]
    simp [hkj, hne.symm]
  · rw [charpoly_schlesingerStep q L i hi k,
      charpoly_smul_congr (charpoly_schlesingerStep q L j hj k)]
    simp [hki, hne]
  · rw [charpoly_schlesingerStep q L i hi k, charpoly_schlesingerStep q L j hj k]
    simp [hki, hkj]

/-- `Units.schlesingerStep_comm` for `i < j`. -/
private lemma schlesingerStep_comm_of_lt {q : Kˣ} {L : (Matrix n n K)ˣ}
    {X : Fin d → Matrix n n K} {i j : Fin d} (hlt : i < j) (hsep : HasSeparatedOrbits q X)
    (hi : CanSchlesingerStep q L i X) (hj : CanSchlesingerStep q L j X)
    (hij : CanSchlesingerStep q L j (schlesingerStep q L i X))
    (hji : CanSchlesingerStep q L i (schlesingerStep q L j X)) :
    schlesingerStep q L j (schlesingerStep q L i X) =
      schlesingerStep q L i (schlesingerStep q L j X) := by
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  have : (i : ℕ) < j := hlt
  obtain ⟨u, hu⟩ : ∃ u, (j : ℕ) = i + 1 + u := ⟨j - i - 1, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, d = j + 1 + w := ⟨d - j - 1, by have := j.isLt; omega⟩
  have hmonic (Y : Fin d → Matrix n n K) (a : ℤ) (m : ℕ) :
      (matPolyEquiv (twistedProd q L Y a m)).Monic := by
    rw [twistedProd_def]
    exact monic_matPolyEquiv_charmatrixProd _
  have hdeg (Y : Fin d → Matrix n n K) (a : ℤ) (m : ℕ) :
      (matPolyEquiv (twistedProd q L Y a m)).natDegree = m := by
    rw [twistedProd_def]
    exact natDegree_matPolyEquiv_charmatrixProd _
  have hdeg₂ (Y₁ Y₂ : Fin d → Matrix n n K) (a₁ a₂ : ℤ) (m₁ m₂ : ℕ) :
      (matPolyEquiv (twistedProd q L Y₁ a₁ m₁ * twistedProd q L Y₂ a₂ m₂)).natDegree =
        m₁ + m₂ := by
    rw [map_mul, (hmonic Y₁ a₁ m₁).natDegree_mul (hmonic Y₂ a₂ m₂), hdeg, hdeg]
  -- The window of `X` of length `3d` at `j - 2d` factored through `T_i` and through `T_j`.
  have hpath := (twistedProd_eq_mul_schlesingerStep_schlesingerStep hu hw hi hij).symm.trans
    (twistedProd_eq_mul_schlesingerStep_schlesingerStep' hu hw hj hji)
  -- The right factors agree, and then so do the middle windows.
  obtain ⟨-, hAM⟩ := eq_and_eq_of_mul_eq_mul_of_isCoprime hpath
    (by rw [map_mul]; exact (hmonic _ _ _).mul (hmonic _ _ _))
    (by rw [map_mul]; exact (hmonic _ _ _).mul (hmonic _ _ _)) (by rw [hdeg₂, hdeg₂]; omega)
    (isCoprime_det_right hu hw hsep hi hj hij hji)
  obtain ⟨hM, -⟩ := eq_and_eq_of_mul_eq_mul_of_isCoprime hAM (hmonic _ _ _) (hmonic _ _ _)
    (by rw [hdeg, hdeg]) (isCoprime_det_middle hu hw hsep hi hj hji)
  exact eq_of_twistedProd_eq hM
    (charpoly_schlesingerStep_schlesingerStep_eq hlt.ne hi hj hij hji)
    (((hsep.schlesingerStep hi).schlesingerStep hij).pairwise_twistedWindow L _ _)

/-- **Commutation of discrete Schlesinger steps.** If `X` has separated orbits and the steps
`T_i`, `T_j` are admissible at `X` and the second steps are admissible at `T_i X` and `T_j X`,
then `T_j (T_i X) = T_i (T_j X)`. -/
theorem schlesingerStep_comm {q : Kˣ} {L : (Matrix n n K)ˣ} {X : Fin d → Matrix n n K}
    {i j : Fin d} (hsep : HasSeparatedOrbits q X) (hi : CanSchlesingerStep q L i X)
    (hj : CanSchlesingerStep q L j X) (hij : CanSchlesingerStep q L j (schlesingerStep q L i X))
    (hji : CanSchlesingerStep q L i (schlesingerStep q L j X)) :
    schlesingerStep q L j (schlesingerStep q L i X) =
      schlesingerStep q L i (schlesingerStep q L j X) := by
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact schlesingerStep_comm_of_lt hlt hsep hi hj hij hji
  · rfl
  · exact (schlesingerStep_comm_of_lt hlt hsep hj hi hji hij).symm

end Units
