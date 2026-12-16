/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.QuasiCartan.Basic

import TauCeti.Combinatorics.SimpleGraph.Cohomology.Holonomy

/-!
# Quasi-Cartan companions on acyclic diagrams

Let `A` be a quasi-Cartan companion of an integer matrix `B` with respect to positive weights `s`.
When the diagram graph `diagramGraph B.cartanCompanion` is acyclic, the signs of the off-diagonal
entries of `A` are a coboundary on that graph, so `A` is diagonally conjugate to `B.cartanCompanion`
by a matrix of signs. In particular `A` and `B.cartanCompanion` have the same determinant.

## Main results

* `Matrix.IsQuasiCartanCompanion.exists_apply_eq_mul_cartanCompanion_mul_of_isAcyclic`: on an
  acyclic diagram, every quasi-Cartan companion with positive weights is entrywise diagonally
  sign-conjugate to the Cartan companion.
* `Matrix.IsQuasiCartanCompanion.det_eq_det_cartanCompanion_of_isAcyclic`: consequently, the two
  have the same determinant.

## References

* M. Barot, C. Geiss, and A. Zelevinsky, *Cluster algebras of finite type and positive
  symmetrizable matrices*, J. London Math. Soc. (2) 73 (2006), 545–564.
-/

public section

open TauCeti

namespace Matrix.IsQuasiCartanCompanion

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ} {A : Matrix K K ℤ}

private theorem exists_sign_mul_eq_of_isAcyclic (hs : ∀ i, 0 < s i)
    (hA : B.IsQuasiCartanCompanion s A)
    (hacyc : (diagramGraph B.cartanCompanion).IsAcyclic) :
    ∃ ε : K → ℤˣ, ∀ ⦃i j : K⦄, i ≠ j → B i j ≠ 0 →
      (ε i : ℤ) * (ε j : ℤ) = if 0 < A i j then -1 else 1 := by
  let G := diagramGraph B.cartanCompanion
  let σ : G.Dart → ℤˣ := fun d ↦ if 0 < A d.fst d.snd then -1 else 1
  have hσ : σ ∈ G.oneCochains ℤˣ := SimpleGraph.mem_oneCochains_iff.mpr fun d ↦ by
    have hpos : 0 < A d.snd d.fst ↔ 0 < A d.fst d.snd := by
      rw [← Int.sign_eq_one_iff_pos, ← Int.sign_eq_one_iff_pos, hA.sign_symm hs]
    simp [σ, hpos]
  obtain ⟨ε, hε⟩ := SimpleGraph.FirstCohomology.mk_eq_one_iff.mp
    (hacyc.firstCohomology_mk_eq_one ⟨σ, hσ⟩)
  refine ⟨ε, fun i j hij hBij ↦ ?_⟩
  have hBji : B j i ≠ 0 :=
    (hA.apply_eq_zero_iff hij.symm).not.mp <|
      (hA.apply_eq_zero_iff_symm hs).not.mp <|
        (hA.apply_eq_zero_iff hij).not.mpr hBij
  have hadj : G.Adj i j := by
    simp [G, diagramGraph_adj, hij, hBij, hBji]
  have hval : ε j / ε i = σ ⟨(i, j), hadj⟩ := by
    simpa only [SimpleGraph.coboundary_apply] using
      congrArg (fun c : G.oneCochains ℤˣ ↦ (c : G.Dart → ℤˣ) ⟨(i, j), hadj⟩) hε
  have hmul : ε i * ε j = σ ⟨(i, j), hadj⟩ := by
    rwa [div_eq_mul_inv, Int.units_inv_eq_self, mul_comm] at hval
  rw [← Units.val_mul, hmul]
  dsimp only [σ]
  split_ifs <;> simp only [Units.val_neg, Units.val_one]

/-- When the diagram of `B` is acyclic, every quasi-Cartan companion `A` of `B` with respect to
positive weights `s` is entrywise diagonally sign-conjugate to `B.cartanCompanion`. -/
theorem exists_apply_eq_mul_cartanCompanion_mul_of_isAcyclic (hs : ∀ i, 0 < s i)
    (hA : B.IsQuasiCartanCompanion s A)
    (hacyc : (diagramGraph B.cartanCompanion).IsAcyclic) :
    ∃ ε : K → ℤˣ, ∀ i j, A i j = (ε i : ℤ) * B.cartanCompanion i j * (ε j : ℤ) := by
  obtain ⟨ε, hε⟩ := exists_sign_mul_eq_of_isAcyclic hs hA hacyc
  refine ⟨ε, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [hA.diag i, B.cartanCompanion_apply_self i]
    calc (2 : ℤ) = (ε i : ℤ) * (ε i : ℤ) * 2 := by rw [Int.units_coe_mul_self (ε i), one_mul]
      _ = (ε i : ℤ) * 2 * (ε i : ℤ) := by ring
  · by_cases hBij : B i j = 0
    · rw [(hA.apply_eq_zero_iff hij).mpr hBij, B.cartanCompanion_apply_of_ne hij, hBij]
      simp
    · have hprod : (ε i : ℤ) * (ε j : ℤ) = if 0 < A i j then -1 else 1 := hε hij hBij
      have habs : |A i j| = -B.cartanCompanion i j := by
        rw [hA.abs_offDiag i j hij, B.cartanCompanion_apply_of_ne hij, neg_neg]
      have hAne : A i j ≠ 0 := (hA.apply_eq_zero_iff hij).not.mpr hBij
      calc A i j = (if 0 < A i j then -1 else 1) * (-|A i j|) := by
            rcases lt_trichotomy (A i j) 0 with hneg | hz | hpos
            · simp [not_lt.mpr hneg.le, abs_of_neg hneg]
            · exact absurd hz hAne
            · simp [hpos, abs_of_pos hpos]
        _ = ((ε i : ℤ) * (ε j : ℤ)) * B.cartanCompanion i j := by rw [hprod, habs, neg_neg]
        _ = (ε i : ℤ) * B.cartanCompanion i j * (ε j : ℤ) := by ring

/-- When the diagram of `B` is acyclic, every quasi-Cartan companion of `B` with respect to positive
weights `s` has the same determinant as `B.cartanCompanion`. -/
theorem det_eq_det_cartanCompanion_of_isAcyclic [Fintype K] (hs : ∀ i, 0 < s i)
    (hA : B.IsQuasiCartanCompanion s A)
    (hacyc : (diagramGraph B.cartanCompanion).IsAcyclic) :
    A.det = B.cartanCompanion.det := by
  obtain ⟨ε, hε⟩ := hA.exists_apply_eq_mul_cartanCompanion_mul_of_isAcyclic hs hacyc
  let D : Matrix K K ℤ := Matrix.diagonal fun i ↦ (ε i : ℤ)
  have hmat : A = D * B.cartanCompanion * D := by
    ext i j
    simp [D, hε i j, mul_assoc]
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ Int.units_coe_mul_self (ε i))
  rw [hmat, Matrix.det_mul_right_comm, hDD, one_mul]

end Matrix.IsQuasiCartanCompanion
