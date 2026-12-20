/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Reorder
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul

/-!
# Twisted sequences and elementary discrete Schlesinger steps

Given `q : Rˣ`, `L : (Matrix n n R)ˣ`, and `X : Fin d → Matrix n n R`, the twisted sequence
`TauCeti.twistedSeq q L X : ℤ → Matrix n n R` extends `X` by `Q_{t + d} = q L Q_t L⁻¹`
(`TauCeti.twistMatrix`). The semigroup automorphism `TauCeti.twistPoly` sends `charmatrixProd` of a
window to `charmatrixProd` of the shifted window.

Applying `List.wordFactorSwap` along `TauCeti.shiftWord d = List.finRange (d - 1)` (or its reverse)
defines the elementary discrete Schlesinger steps `TauCeti.schlesingerStep` and
`TauCeti.schlesingerStepInv` with polynomial rational-map presentations
`TauCeti.schlesingerStepPresentation` and `TauCeti.schlesingerStepInvPresentation`. We prove the
step equation, characteristic polynomial shift, uniqueness, invertibility, non-vacuity on diagonal
tuples with separated `q^ℤ`-orbits (`TauCeti.HasSeparatedOrbits`), and the simultaneous shift
identity `T_{d - 1} ∘ ⋯ ∘ T_0 = twistMatrix q⁻¹ L⁻¹`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Introduction (7q), §4(a)–(c), Proposition 4.8.
-/

public section

open Polynomial Matrix TauCeti.BraidGroup

namespace TauCeti

section Twist
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The matrix twist `M ↦ q • (L * M * L⁻¹)` defining quasi-periodicity of the twisted sequence. -/
def twistMatrix (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) : Matrix n n R :=
  (q : R) • ((L : Matrix n n R) * M * (↑L⁻¹ : Matrix n n R))

@[simp] theorem twistMatrix_one (M : Matrix n n R) : twistMatrix 1 1 M = M := by
  simp [twistMatrix]

@[simp] theorem twistMatrix_twistMatrix (q₁ q₂ : Rˣ) (L₁ L₂ : (Matrix n n R)ˣ) (M : Matrix n n R) :
    twistMatrix q₁ L₁ (twistMatrix q₂ L₂ M) = twistMatrix (q₁ * q₂) (L₁ * L₂) M := by
  simp [twistMatrix, smul_smul, mul_assoc]

theorem twistMatrix_inv_twistMatrix (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) :
    twistMatrix q⁻¹ L⁻¹ (twistMatrix q L M) = M := by simp

theorem twistMatrix_twistMatrix_inv (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) :
    twistMatrix q L (twistMatrix q⁻¹ L⁻¹ M) = M := by simp

@[simp] theorem charpoly_twistMatrix (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) :
    (twistMatrix q L M).charpoly = ((q : R) • M).charpoly := by
  rw [twistMatrix, show (q : R) • ((L : Matrix n n R) * M * (↑L⁻¹ : Matrix n n R)) =
    (L : Matrix n n R) * ((q : R) • M) * (↑L⁻¹ : Matrix n n R) by simp,
    Matrix.coe_units_inv, Matrix.charpoly_units_conj]

/-- The semigroup automorphism `P(z) ↦ q^m L P(q⁻¹ z) L⁻¹` on degree-`m` matrix polynomials. -/
noncomputable def twistPoly (q : Rˣ) (L : (Matrix n n R)ˣ) (m : ℕ)
    (P : Matrix n n R[X]) : Matrix n n R[X] :=
  ((q : R) ^ m) • ((L : Matrix n n R).map C *
    P.map (Polynomial.compRingHom (C ((q⁻¹ : Rˣ) : R) * Polynomial.X)) *
    (↑L⁻¹ : Matrix n n R).map C)

theorem twistPoly_charmatrixProd {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) :
    twistPoly q L d (charmatrixProd X) = charmatrixProd (fun i ↦ twistMatrix q L (X i)) :=
  charmatrixProd_map_comp_C_mul_X q L X

private lemma map_C_mul_inv (L : (Matrix n n R)ˣ) :
    (L : Matrix n n R).map C * (↑L⁻¹ : Matrix n n R).map C = 1 := by
  rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one C (map_zero C) (map_one C)]

private lemma map_C_inv_mul (L : (Matrix n n R)ˣ) :
    (↑L⁻¹ : Matrix n n R).map C * (L : Matrix n n R).map C = 1 := by
  rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one C (map_zero C) (map_one C)]

theorem charmatrix_mul_map_C_L (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) :
    (L : Matrix n n R).map C * (twistMatrix q⁻¹ L⁻¹ M).charmatrix =
      (((q⁻¹ : Rˣ) : R) • M).charmatrix * (L : Matrix n n R).map C := by
  have h := Matrix.charmatrix_units_conj L⁻¹ (((q⁻¹ : Rˣ) : R) • M)
  rw [inv_inv] at h
  calc (L : Matrix n n R).map C * (twistMatrix q⁻¹ L⁻¹ M).charmatrix
      = (L : Matrix n n R).map C *
          ((↑L⁻¹ : Matrix n n R) * (((q⁻¹ : Rˣ) : R) • M) * (L : Matrix n n R)).charmatrix := by
        simp [twistMatrix]
    _ = ((L : Matrix n n R).map C * (↑L⁻¹ : Matrix n n R).map C) *
          (((q⁻¹ : Rˣ) : R) • M).charmatrix * (L : Matrix n n R).map C := by
        rw [h]; simp only [mul_assoc]
    _ = (((q⁻¹ : Rˣ) : R) • M).charmatrix * (L : Matrix n n R).map C := by
        rw [map_C_mul_inv, one_mul]

theorem charmatrixProd_twistMatrix_mul_map_C {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) :
    (L : Matrix n n R).map C * charmatrixProd (fun i ↦ twistMatrix q⁻¹ L⁻¹ (X i)) =
      charmatrixProd (fun i ↦ ((q⁻¹ : Rˣ) : R) • X i) * (L : Matrix n n R).map C := by
  induction d with
  | zero => simp [charmatrixProd_zero]
  | succ d ih =>
    rw [charmatrixProd_succ, charmatrixProd_succ, ← mul_assoc, charmatrix_mul_map_C_L, mul_assoc,
      mul_assoc]
    exact congrArg ((((q⁻¹ : Rˣ) : R) • X 0).charmatrix * ·) (ih (fun i ↦ X i.succ))

end Twist

section TwistedSeq
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- The infinite quasi-periodic sequence `Q : ℤ → Matrix n n R` with `Q_{t + d} = q L Q_t L⁻¹`. -/
def twistedSeq (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t : ℤ) :
    Matrix n n R :=
  twistMatrix (q ^ (t / (d : ℤ))) (L ^ (t / (d : ℤ)))
    (X ⟨(t % (d : ℤ)).toNat, by
      have hd : (0 : ℤ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      have := Int.emod_nonneg t hd.ne'; have := Int.emod_lt_of_pos t hd; omega⟩)

theorem twistedSeq_add_mul (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t k : ℤ) :
    twistedSeq q L X (t + k * d) = twistMatrix (q ^ k) (L ^ k) (twistedSeq q L X t) := by
  have hd : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [twistedSeq, Int.add_mul_ediv_right _ _ hd, Int.add_mul_emod_self_right,
    twistMatrix_twistMatrix, ← zpow_add, add_comm k (t / (d : ℤ))]

@[simp] theorem twistedSeq_coe_fin (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (i : Fin d) : twistedSeq q L X i = X i := by
  have hdiv : (i.val : ℤ) / (d : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.isLt)
  have hmod : (i.val : ℤ) % (d : ℤ) = i.val :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.isLt)
  simp only [twistedSeq, hdiv, zpow_zero, twistMatrix_one]; congr 1; ext; simp [hmod]

theorem twistedSeq_sub_nat (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t : ℤ) :
    twistedSeq q L X (t - d) = twistMatrix q⁻¹ L⁻¹ (twistedSeq q L X t) := by
  have h := twistedSeq_add_mul q L X t (-1)
  rw [show t + (-1 : ℤ) * d = t - d by ring, zpow_neg_one, zpow_neg_one] at h; exact h

theorem twistedSeq_add_nat (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t : ℤ) :
    twistedSeq q L X (t + d) = twistMatrix q L (twistedSeq q L X t) := by
  simpa using twistedSeq_add_mul q L X t 1

/-- A length-`m` contiguous window of `twistedSeq`. -/
def twistedWindow (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (a : ℤ) (m : ℕ) :
    Fin m → Matrix n n R := fun r ↦ twistedSeq q L X (a + r)

/-- Ordered product of monic linear factors over a length-`m` window of `twistedSeq`. -/
noncomputable def twistedProd (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a : ℤ) (m : ℕ) : Matrix n n R[X] := charmatrixProd (twistedWindow q L X a m)

theorem twistedProd_add (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a : ℤ) (m₁ m₂ : ℕ) :
    twistedProd q L X a (m₁ + m₂) = twistedProd q L X a m₁ * twistedProd q L X (a + m₁) m₂ := by
  rw [twistedProd, twistedProd, twistedProd, ← charmatrixProd_append]; congr 1; funext r
  refine Fin.addCases (fun _ ↦ by simp [Fin.append_left, twistedWindow])
    (fun _ ↦ by simp [Fin.append_right, twistedWindow, add_assoc]) r

theorem twistedProd_add_mul (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a k : ℤ) (m : ℕ) :
    twistedProd q L X (a + k * d) m = twistPoly (q ^ k) (L ^ k) m (twistedProd q L X a m) := by
  simp only [twistedProd, twistPoly_charmatrixProd]; congr 1; funext r
  rw [twistedWindow, twistedWindow, show a + k * d + r = (a + r) + k * d by ring,
    twistedSeq_add_mul]

/-- Explicit step-equation form of `L * twistedProd q L X (k - d) d` for any `k ≤ d`. -/
theorem map_C_mul_twistedProd_sub_nat (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) (k : ℕ) (hk : k ≤ d) :
    (L : Matrix n n R).map C * twistedProd q L X ((k : ℤ) - d) d =
      charmatrixProd (fun r : Fin (d - k) ↦ ((q⁻¹ : Rˣ) : R) • X ⟨k + r.val, by omega⟩) *
        (L : Matrix n n R).map C * charmatrixProd (fun r : Fin k ↦ X ⟨r.val, by omega⟩) := by
  have heq : twistedProd q L X ((k : ℤ) - d) d =
      twistedProd q L X ((k : ℤ) - d) (d - k) * twistedProd q L X 0 k := by
    have h := twistedProd_add q L X ((k : ℤ) - d) (d - k) k
    rwa [show d - k + k = d by omega, show (k : ℤ) - d + (d - k : ℕ) = 0 by omega] at h
  rw [heq, ← mul_assoc]
  have hl : twistedProd q L X ((k : ℤ) - d) (d - k) =
      charmatrixProd (fun r : Fin (d - k) ↦ twistMatrix q⁻¹ L⁻¹ (X ⟨k + r.val, by omega⟩)) := by
    unfold twistedProd; congr 1; funext r; simp only [twistedWindow]
    rw [show (k : ℤ) - d + r = ((k + r.val : ℕ) : ℤ) - d by push_cast; ring,
      twistedSeq_sub_nat, twistedSeq_coe_fin q L X ⟨k + r.val, by omega⟩]
  have hr : twistedProd q L X 0 k = charmatrixProd (fun r : Fin k ↦ X ⟨r.val, by omega⟩) := by
    unfold twistedProd; congr 1; funext r; simp only [twistedWindow, zero_add]
    exact twistedSeq_coe_fin q L X ⟨r.val, by omega⟩
  rw [hl, hr, charmatrixProd_twistMatrix_mul_map_C]

/-- Polynomial presentation (with denominator `1`) applying slotwise twists and reindexing. -/
noncomputable def twistedReindexPresentation (q : Rˣ) (L : (Matrix n n R)ˣ)
    (p : Fin d → ℤ) (e : Fin d → Fin d) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R where
  denom := 1
  num := fun ⟨k, a, b⟩ ↦
    let φ : R →+* MvPolynomial (Fin d × n × n) R := MvPolynomial.C
    φ ((q ^ p k : Rˣ) : R) *
      ((((L ^ p k : (Matrix n n R)ˣ) : Matrix n n R).map φ *
        coordMatrix (Fin d) n n R (e k) *
        ((↑((L ^ p k)⁻¹) : Matrix n n R)).map φ) a b)

omit [NeZero d] in
@[simp] theorem dom_twistedReindexPresentation {K : Type*} [Field K] (q : Kˣ)
    (L : (Matrix n n K)ˣ) (p : Fin d → ℤ) (e : Fin d → Fin d) :
    (twistedReindexPresentation q L p e).dom = Set.univ := by
  ext x; simp [RationalMapPresentation.mem_dom_iff, twistedReindexPresentation]

omit [NeZero d] in
theorem eval_twistedReindexPresentation {K : Type*} [Field K] (q : Kˣ)
    (L : (Matrix n n K)ˣ) (p : Fin d → ℤ) (e : Fin d → Fin d) (X : Fin d → Matrix n n K) :
    (twistedReindexPresentation q L p e).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (fun k ↦ twistMatrix (q ^ p k) (L ^ p k) (X (e k))) := by
  ext ⟨k, a, b⟩
  let φ : K →+* MvPolynomial (Fin d × n × n) K := MvPolynomial.C
  simp only [RationalMapPresentation.eval_apply, twistedReindexPresentation, map_one, div_one,
    matrixTupleCoords_apply, twistMatrix, Matrix.smul_apply, smul_eq_mul, map_mul,
    MvPolynomial.eval_C]
  have hmat :
      ((((L ^ p k : (Matrix n n K)ˣ) : Matrix n n K).map φ *
          coordMatrix (Fin d) n n K (e k) *
          ((↑((L ^ p k)⁻¹) : Matrix n n K)).map φ).map
          (MvPolynomial.eval (matrixTupleCoords (Fin d) n n K X))) =
        ((L ^ p k : (Matrix n n K)ˣ) : Matrix n n K) * X (e k) *
          (↑((L ^ p k)⁻¹) : Matrix n n K) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_eval_coordMatrix]
    congr 1; · congr 1; ext r s; simp [φ]
    · ext r s; simp [φ]
  have hev := congrFun (congrFun hmat a) b
  rw [Matrix.map_apply] at hev
  exact congrArg (((q ^ p k : Kˣ) : K) * ·) hev

end TwistedSeq

section ShiftWord

/-- The cyclic shift word `[0, 1, ..., d - 2]` moving index `0` to `d - 1` by adjacent swaps. -/
def shiftWord (d : ℕ) : List (Fin (d - 1)) := List.finRange (d - 1)

private theorem wordProd_shiftWord_aux (d m : ℕ) (hm : m < d) (k : Fin d) :
    (permCoxeterSystem d).wordProd ((List.finRange m).map fun j ↦ ⟨j.val, by omega⟩) k =
      if h : k.val < m then ⟨k.val + 1, by omega⟩
      else if k.val = m then ⟨0, Nat.zero_lt_of_lt hm⟩ else k := by
  induction m generalizing k with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, CoxeterSystem.wordProd_nil, Equiv.Perm.one_apply,
      Nat.not_lt_zero, ↓reduceDIte]
    split_ifs with h
    · exact Fin.ext h
    · rfl
  | succ m ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map,
      CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, permCoxeterSystem_simple,
      Equiv.Perm.mul_apply,
      show (fun j : Fin (m + 1) ↦ (⟨j.val, by omega⟩ : Fin (d - 1))) ∘ Fin.castSucc =
        fun j : Fin m ↦ ⟨j.val, by omega⟩ from rfl,
      ih (by omega), transposition_eq_swap]
    have h1 : (strand ⟨(Fin.last m).val, by omega⟩ : Fin d) = ⟨m, by omega⟩ := Fin.ext (by simp)
    have h2 : (strandSucc ⟨(Fin.last m).val, by omega⟩ : Fin d) = ⟨m + 1, by omega⟩ :=
      Fin.ext (by simp)
    rw [h1, h2]
    by_cases hkm : k.val = m
    · rw [show k = ⟨m, by omega⟩ from Fin.ext hkm]; simp
    · by_cases hk1 : k.val = m + 1
      · rw [show k = ⟨m + 1, by omega⟩ from Fin.ext hk1]; simp
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hkm (congrArg Fin.val h))
          (fun h ↦ hk1 (congrArg Fin.val h))]
        by_cases hlt : k.val < m
        · rw [dite_eq_left hlt, dite_eq_left (Nat.lt_succ_of_lt hlt)]
        · rw [dite_eq_right hlt, dite_eq_right (by omega), ite_eq_right hkm, ite_eq_right hk1]

theorem wordProd_shiftWord {d : ℕ} [NeZero d] (k : Fin d) :
    (permCoxeterSystem d).wordProd (shiftWord d) k =
      if h : k.val + 1 < d then ⟨k.val + 1, h⟩ else ⟨0, NeZero.pos d⟩ := by
  have hd := NeZero.pos d
  have heq : shiftWord d = (List.finRange (d - 1)).map (fun j ↦ ⟨j.val, j.isLt⟩) := by
    simp [shiftWord]
  rw [heq, wordProd_shiftWord_aux d (d - 1) (by omega) k]
  by_cases h : k.val + 1 < d
  · rw [dite_eq_left h, dite_eq_left (by omega)]
  · rw [dite_eq_right h, dite_eq_right (by omega), ite_eq_left (by omega)]

end ShiftWord

section WindowReindex
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- Twist exponent reading `twistedWindow q L X a d k` from `X` for `-(d : ℤ) ≤ a ≤ 0`. -/
def winPow (a : ℤ) (k : Fin d) : ℤ := if a + k.val < 0 then -1 else 0
/-- Index reading `twistedWindow q L X a d k` from `X` for `-(d : ℤ) ≤ a ≤ 0`. -/
def winIdx (a : ℤ) (ha₁ : -(d : ℤ) ≤ a) (ha₂ : a ≤ 0) (k : Fin d) : Fin d :=
  ⟨(a + k.val + if a + k.val < 0 then (d : ℤ) else 0).toNat, by split_ifs <;> omega⟩
/-- Twist exponent recovering `X j` from `U = twistedWindow q L X a d`. -/
def unwinPow (a : ℤ) (j : Fin d) : ℤ := if (j.val : ℤ) < a + d then 0 else 1
/-- Index recovering `X j` from `U = twistedWindow q L X a d`. -/
def unwinIdx (a : ℤ) (ha₁ : -(d : ℤ) ≤ a) (ha₂ : a ≤ 0) (j : Fin d) : Fin d :=
  ⟨((j.val : ℤ) - a - if (j.val : ℤ) < a + d then 0 else (d : ℤ)).toNat, by split_ifs <;> omega⟩

theorem twistedWindow_eq_reindex (q : Rˣ) (L : (Matrix n n R)ˣ)
    {a : ℤ} (ha₁ : -(d : ℤ) ≤ a) (ha₂ : a ≤ 0) (X : Fin d → Matrix n n R) :
    twistedWindow q L X a d =
      fun k ↦ twistMatrix (q ^ winPow a k) (L ^ winPow a k) (X (winIdx a ha₁ ha₂ k)) := by
  funext k; simp only [twistedWindow, winPow]
  by_cases h : a + k.val < 0
  · let j : Fin d := ⟨(a + k.val + d).toNat, by omega⟩
    have hidx : winIdx a ha₁ ha₂ k = j := Fin.ext (by simp [winIdx, j, h])
    rw [hidx, ite_eq_left h, zpow_neg_one, zpow_neg_one,
      show a + k.val = (j.val : ℤ) - d by dsimp [j]; omega,
      twistedSeq_sub_nat, twistedSeq_coe_fin]
  · let j : Fin d := ⟨(a + k.val).toNat, by omega⟩
    have hidx : winIdx a ha₁ ha₂ k = j := Fin.ext (by simp [winIdx, j, h])
    rw [hidx, ite_eq_right h, zpow_zero, zpow_zero, twistMatrix_one,
      show a + k.val = (j.val : ℤ) by dsimp [j]; omega, twistedSeq_coe_fin]

/-- Reconstruct a tuple `X` whose window at offset `a ∈ [-d, 0]` equals `U`. -/
def untwistWindow (q : Rˣ) (L : (Matrix n n R)ˣ) {a : ℤ} (ha₁ : -(d : ℤ) ≤ a) (ha₂ : a ≤ 0)
    (U : Fin d → Matrix n n R) : Fin d → Matrix n n R :=
  fun j ↦ twistMatrix (q ^ unwinPow a j) (L ^ unwinPow a j) (U (unwinIdx a ha₁ ha₂ j))

theorem twistedWindow_untwistWindow (q : Rˣ) (L : (Matrix n n R)ˣ)
    {a : ℤ} (ha₁ : -(d : ℤ) ≤ a) (ha₂ : a ≤ 0) (U : Fin d → Matrix n n R) :
    twistedWindow q L (untwistWindow q L ha₁ ha₂ U) a d = U := by
  funext k; simp only [twistedWindow]
  by_cases h : a + k.val < 0
  · let j : Fin d := ⟨(a + k.val + d).toNat, by omega⟩
    have hj : ¬ (j.val : ℤ) < a + d := by dsimp [j]; omega
    rw [show a + k.val = (j.val : ℤ) - d by dsimp [j]; omega,
      twistedSeq_sub_nat, twistedSeq_coe_fin]
    simp only [untwistWindow, unwinPow, hj, ↓reduceIte, zpow_one, twistMatrix_inv_twistMatrix]
    congr 1; ext; dsimp [unwinIdx, j]; omega
  · let j : Fin d := ⟨(a + k.val).toNat, by omega⟩
    have hj : (j.val : ℤ) < a + d := by dsimp [j]; omega
    rw [show a + k.val = (j.val : ℤ) by dsimp [j]; omega, twistedSeq_coe_fin]
    simp only [untwistWindow, unwinPow, hj, ↓reduceIte, zpow_zero, twistMatrix_one]
    congr 1; ext; dsimp [unwinIdx, j]; omega

/-- A tuple `X` is uniquely determined by its length-`d` window at any offset `a ∈ [-d, 0]`. -/
theorem eq_of_twistedWindow_eq (q : Rˣ) (L : (Matrix n n R)ˣ)
    {a : ℤ} (ha₁ : -(d : ℤ) ≤ a) (ha₂ : a ≤ 0) {X Y : Fin d → Matrix n n R}
    (h : twistedWindow q L X a d = twistedWindow q L Y a d) : X = Y := by
  funext j; have hk := congrFun h (unwinIdx a ha₁ ha₂ j); simp only [twistedWindow] at hk
  by_cases hj : (j.val : ℤ) < a + d
  · rw [show a + (unwinIdx a ha₁ ha₂ j).val = j.val by dsimp [unwinIdx]; simp [hj]; omega,
      twistedSeq_coe_fin, twistedSeq_coe_fin] at hk; exact hk
  · rw [show a + (unwinIdx a ha₁ ha₂ j).val = (j.val : ℤ) - d by
        dsimp [unwinIdx]; simp [hj]; omega,
      twistedSeq_sub_nat, twistedSeq_sub_nat, twistedSeq_coe_fin, twistedSeq_coe_fin] at hk
    simpa using congrArg (twistMatrix q L) hk

end WindowReindex

section SchlesingerStep
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

omit [NeZero d] in
private lemma step_bounds (i : Fin d) :
    -(d : ℤ) ≤ (i : ℤ) - d ∧ (i : ℤ) - d ≤ 0 ∧
    -(d : ℤ) ≤ (i : ℤ) + 1 - d ∧ (i : ℤ) + 1 - d ≤ 0 := by omega

private noncomputable def windowStepPresentation (q : Kˣ) (L : (Matrix n n K)ˣ)
    (a b : ℤ) (ha₁ : -(d : ℤ) ≤ a) (ha₂ : a ≤ 0) (hb₁ : -(d : ℤ) ≤ b) (hb₂ : b ≤ 0)
    (ω : List (Fin (d - 1))) : RationalMapPresentation (Fin d × n × n) (Fin d × n × n) K :=
  (twistedReindexPresentation q L (unwinPow b) (unwinIdx b hb₁ hb₂)).comp
    ((wordFactorSwapPresentation d n K ω).comp
      (twistedReindexPresentation q L (winPow a) (winIdx a ha₁ ha₂)))

private lemma mem_dom_windowStepPresentation_iff (q : Kˣ) (L : (Matrix n n K)ˣ)
    {a b : ℤ} (ha₁ : -(d : ℤ) ≤ a) (ha₂ : a ≤ 0) (hb₁ : -(d : ℤ) ≤ b) (hb₂ : b ≤ 0)
    (ω : List (Fin (d - 1))) (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (windowStepPresentation q L a b ha₁ ha₂ hb₁ hb₂ ω).dom ↔
      List.CanWordFactorSwap ω (twistedWindow q L X a d) := by
  simp only [windowStepPresentation, RationalMapPresentation.mem_dom_comp_iff,
    dom_twistedReindexPresentation, Set.mem_univ, true_and, and_true,
    eval_twistedReindexPresentation, ← twistedWindow_eq_reindex,
    List.mem_dom_wordFactorSwapPresentation_iff]

private lemma eval_windowStepPresentation (q : Kˣ) (L : (Matrix n n K)ˣ)
    {a b : ℤ} (ha₁ : -(d : ℤ) ≤ a) (ha₂ : a ≤ 0) (hb₁ : -(d : ℤ) ≤ b) (hb₂ : b ≤ 0)
    (ω : List (Fin (d - 1))) {X : Fin d → Matrix n n K}
    (h : List.CanWordFactorSwap ω (twistedWindow q L X a d)) :
    (windowStepPresentation q L a b ha₁ ha₂ hb₁ hb₂ ω).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (untwistWindow q L hb₁ hb₂
        (List.wordFactorSwap ω (twistedWindow q L X a d))) := by
  have hm : matrixTupleCoords (Fin d) n n K X ∈
      ((wordFactorSwapPresentation d n K ω).comp
        (twistedReindexPresentation q L (winPow a) (winIdx a ha₁ ha₂))).dom := by
    simp only [RationalMapPresentation.mem_dom_comp_iff, dom_twistedReindexPresentation,
      Set.mem_univ, true_and, eval_twistedReindexPresentation, ← twistedWindow_eq_reindex,
      List.mem_dom_wordFactorSwapPresentation_iff]; exact h
  rw [windowStepPresentation, RationalMapPresentation.eval_comp _ _ hm,
    RationalMapPresentation.eval_comp _ _ (by simp), eval_twistedReindexPresentation,
    ← twistedWindow_eq_reindex, List.eval_wordFactorSwapPresentation _ h,
    eval_twistedReindexPresentation]; rfl

/-- Domain condition for the forward Schlesinger step `T_i`. -/
def CanSchlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Prop :=
  List.CanWordFactorSwap (shiftWord d) (twistedWindow q L X ((i : ℤ) - d) d)

/-- The forward discrete Schlesinger step `T_i`. -/
noncomputable def schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  untwistWindow q L (step_bounds i).2.2.1 (step_bounds i).2.2.2
    (List.wordFactorSwap (shiftWord d) (twistedWindow q L X ((i : ℤ) - d) d))

/-- Polynomial presentation of the forward Schlesinger step `T_i`. -/
noncomputable def schlesingerStepPresentation (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) K :=
  windowStepPresentation q L ((i : ℤ) - d) ((i : ℤ) + 1 - d)
    (step_bounds i).1 (step_bounds i).2.1 (step_bounds i).2.2.1 (step_bounds i).2.2.2 (shiftWord d)

/-- Domain condition for the backward Schlesinger step `T_i⁻¹`. -/
def CanSchlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Prop :=
  List.CanWordFactorSwap (shiftWord d).reverse (twistedWindow q L X ((i : ℤ) + 1 - d) d)

/-- The backward discrete Schlesinger step `T_i⁻¹`. -/
noncomputable def schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  untwistWindow q L (step_bounds i).1 (step_bounds i).2.1
    (List.wordFactorSwap (shiftWord d).reverse (twistedWindow q L X ((i : ℤ) + 1 - d) d))

/-- Polynomial presentation of the backward Schlesinger step `T_i⁻¹`. -/
noncomputable def schlesingerStepInvPresentation (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) K :=
  windowStepPresentation q L ((i : ℤ) + 1 - d) ((i : ℤ) - d)
    (step_bounds i).2.2.1 (step_bounds i).2.2.2 (step_bounds i).1 (step_bounds i).2.1
    (shiftWord d).reverse

@[simp] theorem mem_dom_schlesingerStepPresentation_iff (q : Kˣ) (L : (Matrix n n K)ˣ)
    (i : Fin d) (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (schlesingerStepPresentation q L i).dom ↔
      CanSchlesingerStep q L i X :=
  mem_dom_windowStepPresentation_iff q L _ _ _ _ _ X

theorem eval_schlesingerStepPresentation (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    (schlesingerStepPresentation q L i).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (schlesingerStep q L i X) :=
  eval_windowStepPresentation q L _ _ _ _ _ h

@[simp] theorem mem_dom_schlesingerStepInvPresentation_iff (q : Kˣ) (L : (Matrix n n K)ˣ)
    (i : Fin d) (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (schlesingerStepInvPresentation q L i).dom ↔
      CanSchlesingerStepInv q L i X :=
  mem_dom_windowStepPresentation_iff q L _ _ _ _ _ X

theorem eval_schlesingerStepInvPresentation (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) :
    (schlesingerStepInvPresentation q L i).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (schlesingerStepInv q L i X) :=
  eval_windowStepPresentation q L _ _ _ _ _ h

theorem twistedWindow_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) :
    twistedWindow q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) d =
      List.wordFactorSwap (shiftWord d) (twistedWindow q L X ((i : ℤ) - d) d) :=
  twistedWindow_untwistWindow q L (step_bounds i).2.2.1 (step_bounds i).2.2.2 _

theorem twistedWindow_schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) :
    twistedWindow q L (schlesingerStepInv q L i X) ((i : ℤ) - d) d =
      List.wordFactorSwap (shiftWord d).reverse (twistedWindow q L X ((i : ℤ) + 1 - d) d) :=
  twistedWindow_untwistWindow q L (step_bounds i).1 (step_bounds i).2.1 _

/-- On `CanSchlesingerStep q L i X`, the twisted product over `[i + 1 - d, i]` equals the
original twisted product over `[i - d, i - 1]`. -/
theorem twistedProd_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) d =
      twistedProd q L X ((i : ℤ) - d) d := by
  rw [twistedProd, twistedWindow_schlesingerStep, List.charmatrixProd_wordFactorSwap h, twistedProd]

/-- The explicit step equation for `T_i` with `L` in the middle. -/
theorem schlesingerStep_eq (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    charmatrixProd (fun r : Fin (d - i.val) ↦ ((q⁻¹ : Kˣ) : K) • X ⟨i.val + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin i.val ↦ X ⟨r.val, by omega⟩) =
    charmatrixProd (fun r : Fin (d - (i.val + 1)) ↦
      ((q⁻¹ : Kˣ) : K) • schlesingerStep q L i X ⟨i.val + 1 + r.val, by omega⟩) *
      (L : Matrix n n K).map C *
      charmatrixProd (fun r : Fin (i.val + 1) ↦ schlesingerStep q L i X ⟨r.val, by omega⟩) := by
  rw [← map_C_mul_twistedProd_sub_nat q L X i.val (Nat.le_of_lt i.isLt),
    ← map_C_mul_twistedProd_sub_nat q L (schlesingerStep q L i X) (i.val + 1) i.isLt]
  congr 1; simpa only [Nat.cast_add, Nat.cast_one] using (twistedProd_schlesingerStep q L i h).symm

private lemma charpoly_smul_congr {A B : Matrix n n K} (h : A.charpoly = B.charpoly) (c : K) :
    (c • A).charpoly = (c • B).charpoly := by
  rw [Matrix.charpoly_smul_eq_scaleRoots, Matrix.charpoly_smul_eq_scaleRoots, h]

private lemma scaleRoots_cancel (q : Kˣ) {A B : Matrix n n K}
    (h : (((q⁻¹ : Kˣ) : K) • A).charpoly = (((q⁻¹ : Kˣ) : K) • B).charpoly) :
    A.charpoly = B.charpoly := by
  ext m; have hm := congrArg (fun p : K[X] ↦ p.coeff m) h
  simp only [Matrix.charpoly_smul_eq_scaleRoots, coeff_scaleRoots, charpoly_natDegree_eq_dim] at hm
  exact mul_right_cancel₀ (pow_ne_zero _ (Units.ne_zero q⁻¹)) hm

/-- Characteristic polynomial shift of `T_i`: index `i` is scaled by `q⁻¹`, all others fixed. -/
theorem charpoly_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) (j : Fin d) :
    (schlesingerStep q L i X j).charpoly =
      (if j = i then ((q⁻¹ : Kˣ) : K) • X j else X j).charpoly := by
  have hw (k : Fin d) :
      (twistedSeq q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d + k)).charpoly =
      (twistedSeq q L X ((i : ℤ) - d + (permCoxeterSystem d).wordProd (shiftWord d) k)).charpoly :=
    by
      have := List.charpoly_wordFactorSwap h k
      rwa [← twistedWindow_schlesingerStep q L i X] at this
  by_cases hj : i.val < j.val
  · have h1 := hw ⟨j.val - i.val - 1, by omega⟩
    rw [wordProd_shiftWord, dite_eq_left (by dsimp; omega),
      show (i : ℤ) + 1 - d + ((j.val - i.val - 1 : ℕ) : ℤ) = (j.val : ℤ) - d by omega,
      show (i : ℤ) - d + ((j.val - i.val - 1 + 1 : ℕ) : ℤ) = (j.val : ℤ) - d by omega,
      twistedSeq_sub_nat, twistedSeq_sub_nat, twistedSeq_coe_fin, twistedSeq_coe_fin,
      charpoly_twistMatrix, charpoly_twistMatrix] at h1
    rw [ite_eq_right (fun he ↦ by subst he; omega)]; exact scaleRoots_cancel q h1
  · have h1 := hw ⟨j.val + d - i.val - 1, by omega⟩; rw [wordProd_shiftWord] at h1
    by_cases hji : j = i
    · subst hji; rw [dite_eq_right (by dsimp; omega),
        show (j : ℤ) + 1 - d + ((j.val + d - j.val - 1 : ℕ) : ℤ) = j.val by omega,
        show (j : ℤ) - d + (0 : ℕ) = (j.val : ℤ) - d by omega,
        twistedSeq_coe_fin, twistedSeq_sub_nat, twistedSeq_coe_fin, charpoly_twistMatrix] at h1
      simpa using h1
    · rw [dite_eq_left (by dsimp; omega),
        show (i : ℤ) + 1 - d + ((j.val + d - i.val - 1 : ℕ) : ℤ) = j.val by omega,
        show (i : ℤ) - d + ((j.val + d - i.val - 1 + 1 : ℕ) : ℤ) = j.val by omega,
        twistedSeq_coe_fin, twistedSeq_coe_fin] at h1
      simpa [hji] using h1

theorem canSchlesingerStepInv_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    CanSchlesingerStepInv q L i (schlesingerStep q L i X) := by
  rw [CanSchlesingerStepInv, twistedWindow_schlesingerStep]; exact List.canWordFactorSwap_reverse h

theorem schlesingerStepInv_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    schlesingerStepInv q L i (schlesingerStep q L i X) = X := by
  refine eq_of_twistedWindow_eq q L (step_bounds i).1 (step_bounds i).2.1 ?_
  rw [twistedWindow_schlesingerStepInv, twistedWindow_schlesingerStep,
    List.wordFactorSwap_reverse_wordFactorSwap h]

theorem canSchlesingerStep_schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) :
    CanSchlesingerStep q L i (schlesingerStepInv q L i X) := by
  rw [CanSchlesingerStep, twistedWindow_schlesingerStepInv]
  simpa only [List.reverse_reverse] using List.canWordFactorSwap_reverse h

theorem schlesingerStep_schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) :
    schlesingerStep q L i (schlesingerStepInv q L i X) = X := by
  refine eq_of_twistedWindow_eq q L (step_bounds i).2.2.1 (step_bounds i).2.2.2 ?_
  rw [twistedWindow_schlesingerStep, twistedWindow_schlesingerStepInv]
  simpa only [List.reverse_reverse] using List.wordFactorSwap_reverse_wordFactorSwap h

/-- Characteristic polynomial shift of `T_i⁻¹`: index `i` is scaled by `q`, all others fixed. -/
theorem charpoly_schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) (j : Fin d) :
    (schlesingerStepInv q L i X j).charpoly =
      (if j = i then (q : K) • X j else X j).charpoly := by
  have h1 := charpoly_schlesingerStep q L i (canSchlesingerStep_schlesingerStepInv q L i h) j
  rw [schlesingerStep_schlesingerStepInv q L i h] at h1
  by_cases hji : j = i
  · rw [ite_eq_left hji] at h1 ⊢
    have := charpoly_smul_congr h1 (q : K)
    rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul] at this
    exact this.symm
  · rw [ite_eq_right hji] at h1 ⊢; exact h1.symm

/-- A diagonal tuple with disjoint shifted spectra lies in `CanSchlesingerStep q 1 i`. -/
theorem canSchlesingerStep_diagonal (q : Kˣ) (i : Fin d) {a : Fin d → n → K}
    (h : ∀ r s α β (m : ℤ), ((q ^ m : Kˣ) : K) * a r α = a s β → r = s ∧ m = 0) :
    CanSchlesingerStep q 1 i (fun r ↦ diagonal (a r)) := by
  rw [CanSchlesingerStep, twistedWindow_eq_reindex q 1 (step_bounds i).1 (step_bounds i).2.1]
  have hdiag : (fun k ↦ twistMatrix (q ^ winPow ((i : ℤ) - d) k)
      ((1 : (Matrix n n K)ˣ) ^ winPow ((i : ℤ) - d) k)
      (diagonal (a (winIdx ((i : ℤ) - d) (step_bounds i).1 (step_bounds i).2.1 k)))) =
      fun k ↦ diagonal fun α ↦ ((q ^ winPow ((i : ℤ) - d) k : Kˣ) : K) *
        a (winIdx ((i : ℤ) - d) (step_bounds i).1 (step_bounds i).2.1 k) α := by
    funext k; ext α β; by_cases hab : α = β <;> simp [twistMatrix, hab, diagonal_apply_ne]
  rw [hdiag]; refine List.canWordFactorSwap_diagonal _ fun k₁ k₂ hk α β heq ↦ ?_
  have hmul : ((q ^ (-winPow ((i : ℤ) - d) k₂) : Kˣ) : K) *
      (((q ^ winPow ((i : ℤ) - d) k₁ : Kˣ) : K) *
        a (winIdx ((i : ℤ) - d) (step_bounds i).1 (step_bounds i).2.1 k₁) α) =
      ((q ^ (-winPow ((i : ℤ) - d) k₂) : Kˣ) : K) *
      (((q ^ winPow ((i : ℤ) - d) k₂ : Kˣ) : K) *
        a (winIdx ((i : ℤ) - d) (step_bounds i).1 (step_bounds i).2.1 k₂) β) := congrArg _ heq
  rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_mul,
    show -winPow ((i : ℤ) - d) k₂ + winPow ((i : ℤ) - d) k₁ =
      winPow ((i : ℤ) - d) k₁ - winPow ((i : ℤ) - d) k₂ by ring] at hmul
  have hv := congrArg Fin.val (h _ _ α β _ hmul).1
  apply hk; ext; dsimp [winIdx] at hv; split_ifs at hv <;> omega

end SchlesingerStep

section OrbitsAndCommutation
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- Pairwise coprimality of characteristic polynomials across all `q^ℤ`-shifts and slots. -/
def HasSeparatedOrbits (q : Rˣ) (X : Fin d → Matrix n n R) : Prop :=
  Pairwise fun (p₁ p₂ : Fin d × ℤ) ↦
    IsCoprime (((q ^ p₁.2 : Rˣ) : R) • X p₁.1).charpoly
      (((q ^ p₂.2 : Rˣ) : R) • X p₂.1).charpoly

omit [NeZero d] in
/-- A diagonal tuple whose entries lie in distinct `q^ℤ`-orbits satisfies `HasSeparatedOrbits`. -/
theorem hasSeparatedOrbits_diagonal {K : Type*} [Field K] (q : Kˣ) {a : Fin d → n → K}
    (h : ∀ i j α β (m : ℤ), ((q ^ m : Kˣ) : K) * a i α = a j β → i = j ∧ m = 0) :
    HasSeparatedOrbits q (fun i ↦ diagonal (a i)) := by
  intro ⟨i₁, m₁⟩ ⟨i₂, m₂⟩ hne
  have hsm (i : Fin d) (m : ℤ) : (((q ^ m : Kˣ) : K) • diagonal (a i)).charpoly =
      ∏ α : n, (Polynomial.X - C (((q ^ m : Kˣ) : K) * a i α)) := by
    rw [show ((q ^ m : Kˣ) : K) • diagonal (a i) =
      diagonal fun α ↦ ((q ^ m : Kˣ) : K) * a i α by ext α β; simp [Matrix.diagonal_apply],
      charpoly_diagonal]
  rw [hsm, hsm]
  refine IsCoprime.prod_left fun α _ ↦ IsCoprime.prod_right fun β _ ↦
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ ?_))
  have hmul : ((q ^ (-m₂) : Kˣ) : K) * (((q ^ m₁ : Kˣ) : K) * a i₁ α) =
      ((q ^ (-m₂) : Kˣ) : K) * (((q ^ m₂ : Kˣ) : K) * a i₂ β) := congrArg _ heq
  rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_mul, show -m₂ + m₁ = m₁ - m₂ by ring] at hmul
  obtain ⟨rfl, hm⟩ := h i₁ i₂ α β (m₁ - m₂) hmul
  exact hne (Prod.ext rfl (sub_eq_zero.mp hm))

variable {K : Type*} [Field K]

omit [NeZero d] in
private lemma hasSeparatedOrbits_of_shift {q : Kˣ} {X Y : Fin d → Matrix n n K}
    (hsep : HasSeparatedOrbits q X) (i : Fin d) (s : ℤ)
    (hch : ∀ j, (Y j).charpoly = (if j = i then ((q ^ s : Kˣ) : K) • X j else X j).charpoly) :
    HasSeparatedOrbits q Y := by
  intro p₁ p₂ hne
  let e (p : Fin d × ℤ) : Fin d × ℤ := (p.1, if p.1 = i then p.2 + s else p.2)
  have hchar (p : Fin d × ℤ) : (((q ^ p.2 : Kˣ) : K) • Y p.1).charpoly =
      (((q ^ (e p).2 : Kˣ) : K) • X (e p).1).charpoly := by
    rw [charpoly_smul_congr (hch p.1)]; dsimp only [e]
    by_cases hp : p.1 = i
    · simp only [hp, ↓reduceIte, smul_smul, ← Units.val_mul, ← zpow_add]
    · simp [hp]
  rw [hchar, hchar]
  have hne' : e p₁ ≠ e p₂ := fun he ↦ by
    dsimp only [e] at he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    rw [h1] at h2
    exact hne (Prod.ext h1 (by split_ifs at h2 <;> omega))
  exact hsep hne'

theorem HasSeparatedOrbits.schlesingerStep {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerStep q L i X) : HasSeparatedOrbits q (TauCeti.schlesingerStep q L i X) :=
  hasSeparatedOrbits_of_shift hsep i (-1)
    (by simpa [zpow_neg_one] using charpoly_schlesingerStep q L i hcan)

theorem HasSeparatedOrbits.schlesingerStepInv {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerStepInv q L i X) :
    HasSeparatedOrbits q (TauCeti.schlesingerStepInv q L i X) :=
  hasSeparatedOrbits_of_shift hsep i 1
    (by simpa [zpow_one] using charpoly_schlesingerStepInv q L i hcan)

/-- Uniqueness of the forward Schlesinger step from its step equation and shifted spectra. -/
theorem schlesingerStep_unique {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {X Y : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerStep q L i X)
    (heq : charmatrixProd
        (fun r : Fin (d - i.val) ↦ ((q⁻¹ : Kˣ) : K) • X ⟨i.val + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin i.val ↦ X ⟨r.val, by omega⟩) =
      charmatrixProd (fun r : Fin (d - (i.val + 1)) ↦
        ((q⁻¹ : Kˣ) : K) • Y ⟨i.val + 1 + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin (i.val + 1) ↦ Y ⟨r.val, by omega⟩))
    (hchar : ∀ j, (Y j).charpoly = (if j = i then ((q⁻¹ : Kˣ) : K) • X j else X j).charpoly) :
    Y = schlesingerStep q L i X := by
  have hprod : twistedProd q L Y ((i : ℤ) + 1 - d) d =
      twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) d := by
    have hL : (L : Matrix n n K).map C * twistedProd q L Y ((i : ℤ) + 1 - d) d =
        (L : Matrix n n K).map C * twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) d :=
      by
        have h1 := map_C_mul_twistedProd_sub_nat q L Y (i.val + 1) i.isLt
        have h2 := map_C_mul_twistedProd_sub_nat q L (schlesingerStep q L i X) (i.val + 1) i.isLt
        simp only [Nat.cast_add, Nat.cast_one] at h1 h2
        rw [h1, ← heq, schlesingerStep_eq q L i hcan, ← h2]
    simpa only [← mul_assoc, map_C_inv_mul, one_mul] using
      congrArg ((↑L⁻¹ : Matrix n n K).map C * ·) hL
  refine eq_of_twistedWindow_eq q L (step_bounds i).2.2.1 (step_bounds i).2.2.2 ?_
  refine eq_of_charmatrixProd_eq hprod (fun k ↦ ?_) (fun k₁ k₂ hk ↦ ?_)
  · rw [twistedWindow_eq_reindex q L (step_bounds i).2.2.1 (step_bounds i).2.2.2,
      twistedWindow_eq_reindex q L (step_bounds i).2.2.1 (step_bounds i).2.2.2]
    simp only [charpoly_twistMatrix]
    exact charpoly_smul_congr ((hchar _).trans (charpoly_schlesingerStep q L i hcan _).symm) _
  · rw [twistedWindow_eq_reindex q L (step_bounds i).2.2.1 (step_bounds i).2.2.2]
    simp only [charpoly_twistMatrix]
    let jOf (k : Fin d) := winIdx ((i : ℤ) + 1 - d) (step_bounds i).2.2.1 (step_bounds i).2.2.2 k
    let p (k : Fin d) : Fin d × ℤ :=
      (jOf k, winPow ((i : ℤ) + 1 - d) k + if jOf k = i then -1 else 0)
    have he (k : Fin d) :
        (((q ^ winPow ((i : ℤ) + 1 - d) k : Kˣ) : K) • Y (jOf k)).charpoly =
        (((q ^ (p k).2 : Kˣ) : K) • X (p k).1).charpoly := by
      rw [charpoly_smul_congr (hchar (jOf k))]; dsimp only [p]
      by_cases hji : jOf k = i
      · simp only [hji, ↓reduceIte, smul_smul, ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
      · simp [hji]
    rw [he k₁, he k₂]; refine hsep fun heq' ↦ hk ?_
    have hv := congrArg Fin.val (congrArg Prod.fst heq')
    dsimp [p, jOf, winIdx] at hv; ext; split_ifs at hv <;> omega

private lemma charmatrixProd_eq_one_of_eq_zero {m : ℕ} (hm : m = 0) (Y : Fin m → Matrix n n K) :
    charmatrixProd Y = 1 := by
  subst hm; exact charmatrixProd_zero Y

/-- Sequential application of `T_0, T_1, ..., T_{k - 1}`. -/
noncomputable def schlesingerStepPrefix (q : Kˣ) (L : (Matrix n n K)ˣ)
    (X : Fin d → Matrix n n K) : (k : ℕ) → k ≤ d → Fin d → Matrix n n K
  | 0, _ => X
  | k + 1, hk =>
    schlesingerStep q L ⟨k, hk⟩ (schlesingerStepPrefix q L X k (Nat.le_of_succ_le hk))

/-- Simultaneous shift identity: applying `T_0, ..., T_{d - 1}` transforms `X` into
`fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j)`. -/
theorem schlesingerStepPrefix_self_eq_twistMatrix {q : Kˣ} {L : (Matrix n n K)ˣ}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : ∀ (k : ℕ) (hk : k < d),
      CanSchlesingerStep q L ⟨k, hk⟩ (schlesingerStepPrefix q L X k (Nat.le_of_lt hk))) :
    schlesingerStepPrefix q L X d le_rfl = fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j) := by
  have hinv : ∀ (k : ℕ) (hk : k ≤ d),
      (∀ j : Fin d, (schlesingerStepPrefix q L X k hk j).charpoly =
        (if j.val < k then ((q⁻¹ : Kˣ) : K) • X j else X j).charpoly) ∧
      (charmatrixProd (fun r : Fin d ↦ ((q⁻¹ : Kˣ) : K) • X r) * (L : Matrix n n K).map C =
        charmatrixProd (fun r : Fin (d - k) ↦
            ((q⁻¹ : Kˣ) : K) • schlesingerStepPrefix q L X k hk ⟨k + r.val, by omega⟩) *
          (L : Matrix n n K).map C *
          charmatrixProd (fun r : Fin k ↦ schlesingerStepPrefix q L X k hk ⟨r.val, by omega⟩)) := by
    intro k hk; induction k with
    | zero => exact ⟨fun j ↦ by simp [schlesingerStepPrefix], by simp [schlesingerStepPrefix]⟩
    | succ k ih =>
      obtain ⟨hch, hprod⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨fun j ↦ ?_, hprod.trans (schlesingerStep_eq q L ⟨k, hk⟩ (hcan k hk))⟩
      rw [schlesingerStepPrefix, charpoly_schlesingerStep q L ⟨k, hk⟩ (hcan k hk) j]
      by_cases hjk : j.val = k
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk; subst hjeq
        simp only [↓reduceIte, charpoly_smul_congr (hch ⟨k, hk⟩), Nat.lt_irrefl,
          Nat.lt_succ_self]
      · rw [ite_eq_right (fun h ↦ hjk (congrArg Fin.val h)), hch j]
        by_cases hlt : j.val < k
        · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  obtain ⟨hch, hprod⟩ := hinv d le_rfl
  rw [charmatrixProd_eq_one_of_eq_zero (Nat.sub_self d), one_mul] at hprod
  have hcprod : charmatrixProd (schlesingerStepPrefix q L X d le_rfl) =
      charmatrixProd (fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j)) := by
    have hL : (L : Matrix n n K).map C * charmatrixProd (fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j)) =
        (L : Matrix n n K).map C * charmatrixProd (schlesingerStepPrefix q L X d le_rfl) := by
      rw [charmatrixProd_twistMatrix_mul_map_C]; exact hprod
    simpa only [← mul_assoc, map_C_inv_mul, one_mul] using
      congrArg ((↑L⁻¹ : Matrix n n K).map C * ·) hL.symm
  refine eq_of_charmatrixProd_eq hcprod (fun j ↦ by simpa [j.isLt] using hch j) (fun j₁ j₂ hj ↦ ?_)
  dsimp only
  rw [hch j₁, hch j₂]; simp only [j₁.isLt, j₂.isLt, ↓reduceIte]
  simpa [zpow_neg_one] using hsep (show (j₁, (-1 : ℤ)) ≠ (j₂, (-1 : ℤ)) by simp [hj])

end OrbitsAndCommutation

end TauCeti
