/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.SpherePacking
public import TauCeti.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import TauCeti.InformationTheory.Coding.Tetracode

/-!
# Hamming codes

Over a finite field `F` with `q` elements and for any redundancy `r : ℕ`, the projective space
`ℙ F (Fin r → F)` has `n = 1 + q + ⋯ + q^(r - 1)` points (`Projectivization.card_of_finrank`),
each represented by the nonzero vector `p.rep : Fin r → F` (`Projectivization.rep`).

The `q`-ary *Hamming code* `TauCeti.hammingCode F r` is the linear code with coordinate type
`ℙ F (Fin r → F)` checked by the `r × n` matrix `TauCeti.hammingParityCheckMatrix F r` whose
columns are `p.rep`, so a word `x` belongs to `hammingCode F r` if and only if
`∑ p, x p • p.rep = 0`. Because these columns represent distinct lines through the origin, no
nonzero codeword has weight `1` or `2`, and for `r ≥ 2` the code has minimum distance `3` and
dimension `n - r`. Together with the sphere-packing bound
(`TauCeti.natCard_mul_hammingBallVolume_eq_iff_of_lt_hammingMinDist`), this shows that every
Hamming code is perfect of radius `1`.

## Main definitions

* `TauCeti.hammingParityCheckMatrix F r`: the `r × n` matrix whose columns are `p.rep` for
  `p : ℙ F (Fin r → F)`.
* `TauCeti.hammingCode F r`: the `q`-ary Hamming code of redundancy `r`.

## Main results

* `TauCeti.rank_hammingParityCheckMatrix`: the parity-check matrix has rank `r`.
* `TauCeti.finrank_hammingCode_add`: `Module.finrank F (hammingCode F r) + r = n`.
* `TauCeti.finrank_hammingCode`: `Module.finrank F (hammingCode F r) = n - r`.
* `TauCeti.natCard_hammingCode`: `Nat.card (hammingCode F r) = Nat.card F ^ (n - r)`.
* `TauCeti.hammingCode_eq_bot_of_le_one`: for `r ≤ 1`, `hammingCode F r = ⊥`.
* `TauCeti.three_le_hammingNorm_of_mem_hammingCode`: every nonzero codeword of `hammingCode F r` has
  weight at least `3`.
* `TauCeti.hammingMinDist_hammingCode`: for `2 ≤ r`, the minimum distance is `3`.
* `TauCeti.isPerfect_hammingCode`: every Hamming code is perfect of radius `1`.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Definition 2.4.1,
  Proposition 2.4.2, and Exercise 2.21.
-/

public section

namespace TauCeti

open scoped LinearAlgebra.Projectivization

section Code

/-- The parity-check matrix of the `q`-ary Hamming code of redundancy `r`: its columns are the
Mathlib projective representatives `p.rep` for `p : ℙ F (Fin r → F)`. -/
noncomputable def hammingParityCheckMatrix (F : Type*) [DivisionRing F] (r : ℕ) :
    Matrix (Fin r) (ℙ F (Fin r → F)) F :=
  Matrix.of fun i p ↦ p.rep i

/-- The `(i, p)` entry of `hammingParityCheckMatrix F r` is the `i`-th coordinate of `p.rep`. -/
@[simp]
theorem hammingParityCheckMatrix_apply (F : Type*) [DivisionRing F] {r : ℕ}
    (i : Fin r) (p : ℙ F (Fin r → F)) :
    hammingParityCheckMatrix F r i p = p.rep i := (rfl)

/-- The parity-check matrix of the Hamming code has full row rank `r`. -/
@[simp]
theorem rank_hammingParityCheckMatrix (F : Type*) [DivisionRing F] (r : ℕ) :
    (hammingParityCheckMatrix F r).rank = r := by
  classical
  apply le_antisymm
  · simpa using (hammingParityCheckMatrix F r).rank_le_card_height
  · rw [← Matrix.finrank_span_range_col]
    have htop : Submodule.span F (Set.range (hammingParityCheckMatrix F r).col) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun F (Fin r)).span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [Pi.basisFun_apply]
      have hne : (Pi.single i (1 : F) : Fin r → F) ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
      let p : ℙ F (Fin r → F) := Projectivization.mk F (Pi.single i 1) hne
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (Pi.single i 1) hne
      have hcol : (hammingParityCheckMatrix F r).col p = p.rep :=
        funext fun j ↦ by rw [Matrix.col_apply, hammingParityCheckMatrix_apply]
      have hv : (Pi.single i (1 : F) : Fin r → F) =
          (a⁻¹ : Fˣ) • (hammingParityCheckMatrix F r).col p := by
        rw [hcol, ← ha, smul_smul, inv_mul_cancel, one_smul]
      rw [hv]
      exact Submodule.smul_mem _ (a⁻¹ : Fˣ).val (Submodule.subset_span (Set.mem_range_self p))
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

variable (F : Type*) [Field F]

/-- The `q`-ary Hamming code of redundancy `r`, defined as the code checked by the matrix whose
columns are the projective representatives `p.rep` for `p : ℙ F (Fin r → F)`. -/
noncomputable def hammingCode (r : ℕ) [Fintype (ℙ F (Fin r → F))] :
    LinearCode F (ℙ F (Fin r → F)) :=
  (hammingParityCheckMatrix F r).checkedBy

variable {F}

/-- The Hamming code is the code checked by `hammingParityCheckMatrix F r`. -/
theorem hammingCode_def (r : ℕ) [Fintype (ℙ F (Fin r → F))] :
    hammingCode F r = (hammingParityCheckMatrix F r).checkedBy := (rfl)

/-- A word belongs to `hammingCode F r` if and only if the weighted sum of the projective
representatives vanishes: `∑ p, x p • p.rep = 0`. -/
@[simp]
theorem mem_hammingCode_iff {r : ℕ} [Fintype (ℙ F (Fin r → F))]
    {x : ℙ F (Fin r → F) → F} :
    x ∈ hammingCode F r ↔ ∑ p : ℙ F (Fin r → F), x p • p.rep = 0 := by
  rw [hammingCode_def, Matrix.mem_checkedBy_iff]
  simp only [funext_iff, Matrix.mulVec, dotProduct, hammingParityCheckMatrix_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm]

/-- The dimension of the Hamming code is `n - r`. -/
@[simp]
theorem finrank_hammingCode (r : ℕ) [Fintype (ℙ F (Fin r → F))] :
    Module.finrank F (hammingCode F r) = Nat.card (ℙ F (Fin r → F)) - r := by
  rw [hammingCode_def, Matrix.finrank_checkedBy, rank_hammingParityCheckMatrix,
    Nat.card_eq_fintype_card]

/-- The dimension of the Hamming code plus `r` equals its length. -/
theorem finrank_hammingCode_add (r : ℕ) [Fintype (ℙ F (Fin r → F))] :
    Module.finrank F (hammingCode F r) + r = Nat.card (ℙ F (Fin r → F)) := by
  have hle := (hammingParityCheckMatrix F r).rank_le_card_width
  rw [rank_hammingParityCheckMatrix, ← Nat.card_eq_fintype_card] at hle
  rw [finrank_hammingCode]
  omega

/-- For `r ≤ 1`, the `q`-ary Hamming code of redundancy `r` is the zero code `⊥`. -/
theorem hammingCode_eq_bot_of_le_one {r : ℕ} [Fintype (ℙ F (Fin r → F))] (hr : r ≤ 1) :
    hammingCode F r = ⊥ := by
  refine Submodule.finrank_eq_zero.mp ?_
  rw [finrank_hammingCode, Projectivization.card_of_rank_le_one (by simp; omega),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.sub_self]

/-- A `q`-ary Hamming code of redundancy `r` has `q ^ (n - r)` words, where
`n = Nat.card (ℙ F (Fin r → F))`. -/
@[simp↓]
theorem natCard_hammingCode (r : ℕ) [Fintype (ℙ F (Fin r → F))] :
    Nat.card (hammingCode F r) = Nat.card F ^ (Nat.card (ℙ F (Fin r → F)) - r) := by
  by_cases hr : 2 ≤ r
  · have : Finite F := Projectivization.finite_of_finite_of_two_le_finrank
      (V := Fin r → F) (by simpa using hr)
    rw [Module.natCard_eq_pow_finrank (K := F), finrank_hammingCode]
  · have hcard : Nat.card (ℙ F (Fin r → F)) = r := by
      rw [Projectivization.card_of_rank_le_one (by simp; omega),
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [hcard, Nat.sub_self, pow_zero, hammingCode_eq_bot_of_le_one (by omega)]
    exact Nat.card_unique

/-- Every nonzero word of a Hamming code has weight at least `3`. -/
theorem three_le_hammingNorm_of_mem_hammingCode {r : ℕ} [Fintype (ℙ F (Fin r → F))]
    [DecidableEq F] {x : ℙ F (Fin r → F) → F} (hx : x ∈ hammingCode F r) (hx0 : x ≠ 0) :
    3 ≤ hammingNorm x := by
  classical
  rw [mem_hammingCode_iff] at hx
  set s : Finset (ℙ F (Fin r → F)) := Finset.univ.filter fun p ↦ x p ≠ 0
  have hsum : ∑ p ∈ s, x p • p.rep = 0 := by
    rw [← hx]
    refine Finset.sum_subset (Finset.subset_univ s) fun p _ hp ↦ ?_
    have hxp : x p = 0 := by simpa [s] using hp
    simp [hxp]
  by_contra! hlt
  have hpos : 1 ≤ s.card := by
    simpa only [s, hammingNorm, Nat.succ_le_iff] using hammingNorm_pos_iff.mpr hx0
  have hcards : s.card ≤ 2 := by simpa only [s, hammingNorm, Nat.lt_succ_iff] using hlt
  interval_cases hs : s.card
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hs
    rw [hp, Finset.sum_singleton] at hsum
    have hps : p ∈ s := by rw [hp]; exact Finset.mem_singleton_self p
    have hxp : x p ≠ 0 := (Finset.mem_filter.mp hps).2
    exact p.rep_ne_zero ((smul_eq_zero_iff_right hxp).mp hsum)
  · obtain ⟨p, q, hpq, hpqset⟩ := Finset.card_eq_two.mp hs
    rw [hpqset, Finset.sum_pair hpq, add_eq_zero_iff_eq_neg, ← neg_smul] at hsum
    have hps : p ∈ s := by rw [hpqset]; exact Finset.mem_insert_self p {q}
    have hxp : x p ≠ 0 := (Finset.mem_filter.mp hps).2
    have hsmul : (-(x p)⁻¹ * x q) • q.rep = p.rep := by
      have h := congrArg ((x p)⁻¹ • ·) hsum
      simpa only [smul_smul, inv_mul_cancel₀ hxp, one_smul, mul_neg, neg_mul] using h.symm
    have hmk : Projectivization.mk F p.rep p.rep_ne_zero =
        Projectivization.mk F q.rep q.rep_ne_zero :=
      (Projectivization.mk_eq_mk_iff' F p.rep q.rep p.rep_ne_zero q.rep_ne_zero).mpr
        ⟨-(x p)⁻¹ * x q, hsmul⟩
    rw [Projectivization.mk_rep, Projectivization.mk_rep] at hmk
    exact hpq hmk

private lemma exists_mem_hammingCode_hammingNorm_eq_three {r : ℕ} [Fintype (ℙ F (Fin r → F))]
    [DecidableEq F] (hr : 2 ≤ r) : ∃ x ∈ hammingCode F r, hammingNorm x = 3 := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let v₀ : Fin r → F := Pi.single i₀ 1
  let v₁ : Fin r → F := Pi.single i₁ 1
  let v₀₁ : Fin r → F := v₀ + v₁
  have hv₀ : v₀ ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
  have hv₁ : v₁ ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
  have hv₀₁ : v₀₁ ≠ 0 := fun h ↦ by simpa [v₀₁, v₀, v₁, hi01] using congrFun h i₀
  let p₀ := Projectivization.mk F v₀ hv₀
  let p₁ := Projectivization.mk F v₁ hv₁
  let p₀₁ := Projectivization.mk F v₀₁ hv₀₁
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
    simpa [v₀, v₁, hi01] using congrFun hc i₀
  have hp001 : p₀ ≠ p₀₁ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
    have h0 : c = 1 := by simpa [v₀₁, v₀, v₁, hi01] using congrFun hc i₀
    have h1 : c = 0 := by simpa [v₀₁, v₀, v₁, hi01.symm] using congrFun hc i₁
    exact one_ne_zero (h0.symm.trans h1)
  have hp101 : p₁ ≠ p₀₁ := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
    have h0 : c = 0 := by simpa [v₀₁, v₀, v₁, hi01] using congrFun hc i₀
    have h1 : c = 1 := by simpa [v₀₁, v₀, v₁, hi01.symm] using congrFun hc i₁
    exact one_ne_zero (h1.symm.trans h0)
  obtain ⟨a₀, ha₀⟩ := Projectivization.exists_smul_eq_mk_rep F v₀ hv₀
  obtain ⟨a₁, ha₁⟩ := Projectivization.exists_smul_eq_mk_rep F v₁ hv₁
  obtain ⟨a₀₁, ha₀₁⟩ := Projectivization.exists_smul_eq_mk_rep F v₀₁ hv₀₁
  let x : ℙ F (Fin r → F) → F :=
    Pi.single p₀ (a₀⁻¹ : Fˣ).val + Pi.single p₁ (a₁⁻¹ : Fˣ).val - Pi.single p₀₁ (a₀₁⁻¹ : Fˣ).val
  have hxmem : x ∈ hammingCode F r := by
    have hterm {v : Fin r → F} {hv : v ≠ 0} {a : Fˣ}
        (h : a • v = (Projectivization.mk F v hv).rep) : (a⁻¹ : Fˣ).val •
        (Projectivization.mk F v hv).rep = v := by rw [← h, ← Units.smul_def, inv_smul_smul]
    rw [mem_hammingCode_iff]
    simp only [x, Pi.sub_apply, Pi.add_apply, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [hterm ha₀, hterm ha₁, hterm ha₀₁, sub_self]
  have hxsupp : (Finset.univ.filter fun p ↦ x p ≠ 0) = {p₀, p₁, p₀₁} := by
    ext p
    simp only [x, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Pi.sub_apply, Pi.add_apply, Pi.single_apply]
    by_cases h0 : p = p₀ <;> by_cases h1 : p = p₁ <;> by_cases h01 : p = p₀₁ <;>
      simp [h0, h1, h01, hp01, hp001, hp101, hp01.symm, hp001.symm, hp101.symm, Units.ne_zero]
  exact ⟨x, hxmem, by rw [hammingNorm, hxsupp]; simp [hp01, hp001, hp101]⟩

/-- For `2 ≤ r`, the Hamming code contains a word of weight `3`, so its minimum distance is `3`. -/
@[simp]
theorem hammingMinDist_hammingCode {r : ℕ} [Fintype (ℙ F (Fin r → F))] [DecidableEq F]
    (hr : 2 ≤ r) :
    Set.hammingMinDist (hammingCode F r : Set (ℙ F (Fin r → F) → F)) = 3 := by
  obtain ⟨x, hxmem, hxnorm⟩ := exists_mem_hammingCode_hammingNorm_eq_three (F := F) hr
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hxnorm
  have hbot : (hammingCode F r).toAddSubgroup ≠ ⊥ := fun h ↦
    hx0 (AddSubgroup.mem_bot.mp (h ▸ hxmem))
  refine le_antisymm ?_ ?_
  · exact (Set.hammingMinDist_le_hammingNorm (hammingCode F r).zero_mem hxmem hx0).trans_eq hxnorm
  · exact (Set.le_hammingMinDist_iff_hammingNorm hbot).mpr fun y hy hy0 ↦
      three_le_hammingNorm_of_mem_hammingCode hy hy0

/-- Every `q`-ary Hamming code is perfect of radius `1`, for every `r : ℕ`. -/
@[simp]
theorem isPerfect_hammingCode (F : Type*) [Field F] (r : ℕ) [Fintype (ℙ F (Fin r → F))]
    [DecidableEq F] :
    Set.IsPerfect (hammingCode F r : Set (ℙ F (Fin r → F) → F)) 1 := by
  by_cases hr : 2 ≤ r
  · have : Finite F := Projectivization.finite_of_finite_of_two_le_finrank
      (V := Fin r → F) (by simpa using hr)
    have hvol : (Nat.card F).hammingBallVolume (Fintype.card (ℙ F (Fin r → F))) 1 =
        Nat.card F ^ r := by
      rw [Nat.hammingBallVolume_one, ← Nat.card_eq_fintype_card, add_comm,
        ← Projectivization.card' F (Fin r → F), Nat.card_fun, Nat.card_fin]
    have hle : r ≤ Nat.card (ℙ F (Fin r → F)) := by
      have := finrank_hammingCode_add (F := F) r
      omega
    have hcard : Nat.card (hammingCode F r) *
        (Nat.card F).hammingBallVolume (Fintype.card (ℙ F (Fin r → F))) 1 =
        Nat.card F ^ Fintype.card (ℙ F (Fin r → F)) := by
      rw [natCard_hammingCode, hvol, ← pow_add, Nat.sub_add_cancel hle,
        Nat.card_eq_fintype_card (α := ℙ F (Fin r → F))]
    rw [← natCard_mul_hammingBallVolume_eq_iff_of_lt_hammingMinDist
      (by rw [hammingMinDist_hammingCode hr]; omega)]
    exact hcard
  · have hlen : Nat.card (ℙ F (Fin r → F)) = r := by
      rw [Projectivization.card_of_rank_le_one (by simp; omega),
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hbot : hammingCode F r = ⊥ := hammingCode_eq_bot_of_le_one (F := F) (by omega)
    rw [Set.isPerfect_def]
    intro y
    refine ⟨0, ⟨by simp [hbot], ?_⟩, fun c ⟨hc, _⟩ ↦ by simpa [hbot] using hc⟩
    have hle1 : Fintype.card (ℙ F (Fin r → F)) ≤ 1 := by
      rw [← Nat.card_eq_fintype_card, hlen]
      omega
    exact (Finset.card_le_univ _).trans hle1

end Code

/-! ### Checks -/

section Checks

/-- The binary Hamming code with `r = 3` has parameters `[7, 4, 3]` and `16 · 8 = 128`. -/
example :
    Nat.card (ℙ (ZMod 2) (Fin 3 → ZMod 2)) = 7 ∧
      Module.finrank (ZMod 2) (hammingCode (ZMod 2) 3) = 4 ∧
      Set.hammingMinDist
        (hammingCode (ZMod 2) 3 : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2) → ZMod 2)) = 3 ∧
      Nat.card (hammingCode (ZMod 2) 3) *
          (Nat.card (ZMod 2)).hammingBallVolume
            (Fintype.card (ℙ (ZMod 2) (Fin 3 → ZMod 2))) 1 = 128 ∧
      Set.IsPerfect
        (hammingCode (ZMod 2) 3 : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2) → ZMod 2)) 1 := by
  have hcard : Nat.card (ℙ (ZMod 2) (Fin 3 → ZMod 2)) = 7 := by
    rw [Projectivization.card_of_finrank (ZMod 2) (Fin 3 → ZMod 2) (n := 3) (by simp),
      Nat.card_zmod]
    decide
  have hdim : Module.finrank (ZMod 2) (hammingCode (ZMod 2) 3) = 4 := by
    rw [finrank_hammingCode, hcard]
  have hvol : (Nat.card (ZMod 2)).hammingBallVolume
      (Fintype.card (ℙ (ZMod 2) (Fin 3 → ZMod 2))) 1 = 8 := by
    rw [← Nat.card_eq_fintype_card, hcard, Nat.card_zmod, Nat.hammingBallVolume_one]
  have hcode : Nat.card (hammingCode (ZMod 2) 3) = 16 := by
    rw [natCard_hammingCode, hcard, Nat.card_zmod]
    decide
  exact ⟨hcard, hdim, hammingMinDist_hammingCode (F := ZMod 2) (by decide), by rw [hcode, hvol],
    isPerfect_hammingCode (ZMod 2) 3⟩

/-- The ternary Hamming code with `r = 2` has parameters `[4, 2, 3]` (matching `TauCeti.tetracode`)
and `9 · 9 = 81`. -/
example :
    Nat.card (ℙ (ZMod 3) (Fin 2 → ZMod 3)) = 4 ∧
      Module.finrank (ZMod 3) (hammingCode (ZMod 3) 2) = 2 ∧
      Set.hammingMinDist
        (hammingCode (ZMod 3) 2 : Set (ℙ (ZMod 3) (Fin 2 → ZMod 3) → ZMod 3)) = 3 ∧
      Set.hammingMinDist (tetracode : Set (Fin 4 → ZMod 3)) = 3 ∧
      Nat.card (hammingCode (ZMod 3) 2) *
          (Nat.card (ZMod 3)).hammingBallVolume
            (Fintype.card (ℙ (ZMod 3) (Fin 2 → ZMod 3))) 1 = 81 ∧
      Set.IsPerfect
        (hammingCode (ZMod 3) 2 : Set (ℙ (ZMod 3) (Fin 2 → ZMod 3) → ZMod 3)) 1 := by
  have hcard : Nat.card (ℙ (ZMod 3) (Fin 2 → ZMod 3)) = 4 := by
    rw [Projectivization.card_of_finrank (ZMod 3) (Fin 2 → ZMod 3) (n := 2) (by simp),
      Nat.card_zmod]
    decide
  have hdim : Module.finrank (ZMod 3) (hammingCode (ZMod 3) 2) = 2 := by
    rw [finrank_hammingCode, hcard]
  have hvol : (Nat.card (ZMod 3)).hammingBallVolume
      (Fintype.card (ℙ (ZMod 3) (Fin 2 → ZMod 3))) 1 = 9 := by
    rw [← Nat.card_eq_fintype_card, hcard, Nat.card_zmod, Nat.hammingBallVolume_one]
  have hcode : Nat.card (hammingCode (ZMod 3) 2) = 9 := by
    rw [natCard_hammingCode, hcard, Nat.card_zmod]
    decide
  exact ⟨hcard, hdim, hammingMinDist_hammingCode (F := ZMod 3) (by decide),
    hammingMinDist_tetracode, by rw [hcode, hvol], isPerfect_hammingCode (ZMod 3) 2⟩

/-- Taking all nonzero vectors of `Fin 2 → ZMod 3` as columns drops the minimum distance to `2`:
the two proportional columns `v` and `2 v` support a word of weight `2`. -/
example :
    let cols : Fin 8 → (Fin 2 → ZMod 3) :=
      ![![1, 0], ![2, 0], ![0, 1], ![0, 2], ![1, 1], ![2, 2], ![1, 2], ![2, 1]]
    let H : Matrix (Fin 2) (Fin 8) (ZMod 3) := Matrix.of fun i j ↦ cols j i
    Set.hammingMinDist (H.checkedBy : Set (Fin 8 → ZMod 3)) = 2 := by
  intro cols H
  have hcol0 : ∀ j : Fin 8, cols j ≠ 0 := by decide
  let x : Fin 8 → ZMod 3 := Pi.single 0 1 + Pi.single 1 1
  have hxmem : x ∈ H.checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    decide
  have hxnorm : hammingNorm x = 2 := by decide
  have hx0 : x ≠ 0 := by decide
  have hle : Set.hammingMinDist (H.checkedBy : Set (Fin 8 → ZMod 3)) ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm H.checkedBy.zero_mem hxmem hx0).trans_eq hxnorm
  have hbot : H.checkedBy.toAddSubgroup ≠ ⊥ := fun h ↦ hx0 (AddSubgroup.mem_bot.mp (h ▸ hxmem))
  have hge : 2 ≤ Set.hammingMinDist (H.checkedBy : Set (Fin 8 → ZMod 3)) := by
    refine (Set.le_hammingMinDist_iff_hammingNorm hbot).mpr fun y hy hy0 ↦ ?_
    rw [Submodule.mem_toAddSubgroup, Matrix.mem_checkedBy_iff] at hy
    set s := Finset.univ.filter fun v ↦ y v ≠ 0
    by_contra! hlt
    have hpos : 0 < hammingNorm y := hammingNorm_pos_iff.mpr hy0
    have hs : s.card = 1 := by
      simp only [s, hammingNorm] at hpos hlt ⊢
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hs
    have hvs : v ∈ s := by rw [hv]; exact Finset.mem_singleton_self v
    have hyv : y v ≠ 0 := (Finset.mem_filter.mp hvs).2
    apply hcol0 v
    ext i
    have hi := congrFun hy i
    simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, Pi.zero_apply] at hi
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun w _ hw ↦ by
      have hzw : y w = 0 := by simpa [s] using hw
      simp [hzw]), hv, Finset.sum_singleton, mul_eq_zero] at hi
    exact hi.resolve_right hyv
  omega

/-- For `r = 1`, there is one projective point, the code is zero (with minimum distance `0`), and
it is perfect of radius `1`. -/
example (F : Type*) [Field F] [Fintype (ℙ F (Fin 1 → F))] [DecidableEq F] :
    Nat.card (ℙ F (Fin 1 → F)) = 1 ∧
      Module.finrank F (hammingCode F 1) = 0 ∧
      Set.hammingMinDist (hammingCode F 1 : Set (ℙ F (Fin 1 → F) → F)) = 0 ∧
      Set.IsPerfect (hammingCode F 1 : Set (ℙ F (Fin 1 → F) → F)) 1 := by
  have hcard : Nat.card (ℙ F (Fin 1 → F)) = 1 :=
    Projectivization.card_of_finrank_one (by simp)
  have hdim : Module.finrank F (hammingCode F 1) = 0 := by
    rw [finrank_hammingCode, hcard]
  have hbot : hammingCode F 1 = ⊥ := hammingCode_eq_bot_of_le_one le_rfl
  exact ⟨hcard, hdim, by rw [hbot]; simp, isPerfect_hammingCode F 1⟩

/-- For `r = 0`, the projective space is empty and the code is perfect of radius `1`. -/
example (F : Type*) [Field F] [DecidableEq F] :
    IsEmpty (ℙ F (Fin 0 → F)) ∧
      Set.IsPerfect (hammingCode F 0 : Set (ℙ F (Fin 0 → F) → F)) 1 :=
  ⟨inferInstance, isPerfect_hammingCode F 0⟩

end Checks

end TauCeti
