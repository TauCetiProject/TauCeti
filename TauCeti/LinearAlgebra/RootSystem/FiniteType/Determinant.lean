/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
public import TauCeti.LinearAlgebra.RootSystem.LacingNumber

import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical

/-!
# Determinants and invariants of standard Dynkin types

This file collects two shared properties of the standard Cartan matrices
`TauCeti.DynkinType.cartanMatrix`:

* every `TauCeti.DynkinType` has a finite-type Cartan matrix
  (`TauCeti.DynkinType.isFiniteType_cartanMatrix`);
* the determinant of `t.cartanMatrix` for each family (`A`, `B`, `C`, `D`, `E₆`, `E₇`, `E₈`,
  `F₄`, `G₂`).

Combining rank, lacing number, determinant, and the multiplicity of root length `2` yields
`TauCeti.DynkinType.eq_of_valid_of_det_eq_of_rootLength_eq`: two valid Dynkin types with the same
rank, matching root-length profiles, and equal Cartan determinants must coincide. This distinguishes
`Bₙ` from `Cₙ` (`n ≥ 3`) via root lengths and `Aₙ` from `Dₙ` and `Eₙ` via determinants.

## Main results

* `TauCeti.DynkinType.isFiniteType_cartanMatrix`: `t.cartanMatrix` is of finite type for every
  `t : DynkinType`.
* `TauCeti.DynkinType.det_cartanMatrix_A`, `…_B`, `…_C`, `…_D`, `…_E6`, `…_E7`, `…_E8`, `…_F4`,
  `…_G2`: determinants of standard Cartan matrices.
* `TauCeti.DynkinType.eq_of_valid_of_det_eq_of_rootLength_eq`: rank, determinant, and root lengths
  uniquely determine a valid `DynkinType`.
-/

public section

namespace TauCeti.DynkinType

/-- Every `DynkinType` has a Cartan matrix of finite type. -/
theorem isFiniteType_cartanMatrix (t : DynkinType) : IsFiniteType t.cartanMatrix := by
  cases t with
  | A n => rw [cartanMatrix_A]; exact isFiniteType_cartanMatrix_A n
  | B n => rw [cartanMatrix_B]; exact isFiniteType_cartanMatrix_B n
  | C n => rw [cartanMatrix_C]; exact isFiniteType_cartanMatrix_C n
  | D n => rw [cartanMatrix_D]; exact isFiniteType_cartanMatrix_D n
  | E6 => exact isFiniteType_cartanMatrix_E6
  | E7 => exact isFiniteType_cartanMatrix_E7
  | E8 => exact isFiniteType_cartanMatrix_E8
  | F4 => exact isFiniteType_cartanMatrix_F4
  | G2 => exact isFiniteType_cartanMatrix_G2

/-- The Cartan matrix of type `Aₙ` has determinant `n + 1` for every rank `n`. -/
theorem det_cartanMatrix_A (n : ℕ) : (A n).cartanMatrix.det = (n : ℤ) + 1 := by
  rw [cartanMatrix_A]; exact CartanMatrix.A_det n

/-- The Cartan matrix of type `Bₙ` has determinant `2` for every rank `n ≥ 1`. -/
theorem det_cartanMatrix_B {n : ℕ} (hn : 0 < n) : (B n).cartanMatrix.det = 2 := by
  rw [cartanMatrix_B]; exact CartanMatrix.B_det hn

/-- The Cartan matrix of type `Cₙ` has determinant `2` for every rank `n ≥ 1`. -/
theorem det_cartanMatrix_C {n : ℕ} (hn : 0 < n) : (C n).cartanMatrix.det = 2 := by
  rw [cartanMatrix_C]; exact CartanMatrix.C_det hn

/-- The Cartan matrix of type `Dₙ` has determinant `4` for every rank `n ≥ 2`. -/
theorem det_cartanMatrix_D {n : ℕ} (hn : 2 ≤ n) : (D n).cartanMatrix.det = 4 := by
  rw [cartanMatrix_D]; exact CartanMatrix.D_det hn

/-- The Cartan matrix of type `E₆` has determinant `3`. -/
theorem det_cartanMatrix_E6 : E6.cartanMatrix.det = 3 := by
  rw [cartanMatrix_E6]; exact CartanMatrix.E₆_det

/-- The Cartan matrix of type `E₇` has determinant `2`. -/
theorem det_cartanMatrix_E7 : E7.cartanMatrix.det = 2 := by
  rw [cartanMatrix_E7]; exact CartanMatrix.E₇_det

/-- The Cartan matrix of type `E₈` has determinant `1`. -/
theorem det_cartanMatrix_E8 : E8.cartanMatrix.det = 1 := by
  rw [cartanMatrix_E8]; exact CartanMatrix.E₈_det

/-- The Cartan matrix of type `F₄` has determinant `1`. -/
theorem det_cartanMatrix_F4 : F4.cartanMatrix.det = 1 := by
  rw [cartanMatrix_F4]; exact CartanMatrix.F₄_det

/-- The Cartan matrix of type `G₂` has determinant `1`. -/
theorem det_cartanMatrix_G2 : G2.cartanMatrix.det = 1 := by
  rw [cartanMatrix_G2]
  exact (Matrix.det_transpose CartanMatrix.G₂).trans CartanMatrix.G₂_det

private theorem card_filter_rootLength_eq_two_B {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun i : Fin (B n).rank ↦ (B n).rootLength i = 2).card = n - 1 := by
  have hsub : (Finset.univ.filter fun i : Fin (B n).rank ↦ (B n).rootLength i = 2) =
      Finset.univ.erase ⟨n - 1, by simp only [rank_B]; omega⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
      rootLength_B]
    split_ifs with h <;> simp_all [rank_B] <;> omega
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, rank_B]

private theorem card_filter_rootLength_eq_two_C {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun i : Fin (C n).rank ↦ (C n).rootLength i = 2).card = 1 := by
  have hsub : (Finset.univ.filter fun i : Fin (C n).rank ↦ (C n).rootLength i = 2) =
      {⟨n - 1, by simp only [rank_C]; omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      rootLength_C]
    split_ifs with h <;> simp_all [rank_C] <;> omega
  rw [hsub, Finset.card_singleton]

private theorem card_filter_rootLength_eq_two_F4 :
    (Finset.univ.filter fun i : Fin F4.rank ↦ F4.rootLength i = 2).card = 2 := by
  rw [rootLength_F4]
  decide

private theorem key_of_isSimplyLaced {t : DynkinType} (ht : t.Valid) (hs : t.IsSimplyLaced)
    {r : ℕ} (hr : t.rank = r) {d : ℤ} (hd : t.cartanMatrix.det = d) :
    (t = .A r ∧ d = (r : ℤ) + 1) ∨
      (t = .D r ∧ d = 4 ∧ 4 ≤ r) ∨
      (t = .E6 ∧ r = 6 ∧ d = 3) ∨
      (t = .E7 ∧ r = 7 ∧ d = 2) ∨
      (t = .E8 ∧ r = 8 ∧ d = 1) := by
  subst hr hd
  cases t with
  | A n => exact Or.inl ⟨rfl, det_cartanMatrix_A n⟩
  | D n =>
    have hn : 4 ≤ n := valid_D.mp ht
    exact Or.inr (Or.inl ⟨rfl, det_cartanMatrix_D (by omega), hn⟩)
  | E6 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, det_cartanMatrix_E6⟩))
  | E7 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, det_cartanMatrix_E7⟩)))
  | E8 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, det_cartanMatrix_E8⟩)))
  | B _ | C _ | F4 | G2 => simp at hs

private theorem eq_of_valid_of_isSimplyLaced {t₁ t₂ : DynkinType}
    (ht₁ : t₁.Valid) (ht₂ : t₂.Valid) (hs₁ : t₁.IsSimplyLaced) (hs₂ : t₂.IsSimplyLaced)
    (hrank : t₁.rank = t₂.rank) (hdet : t₁.cartanMatrix.det = t₂.cartanMatrix.det) :
    t₁ = t₂ := by
  rcases key_of_isSimplyLaced ht₁ hs₁ rfl rfl with
      ⟨h₁, hd₁⟩ | ⟨h₁, hd₁, hr₁⟩ | ⟨h₁, hr₁, hd₁⟩ | ⟨h₁, hr₁, hd₁⟩ | ⟨h₁, hr₁, hd₁⟩ <;>
    rcases key_of_isSimplyLaced ht₂ hs₂ hrank.symm hdet.symm with
      ⟨h₂, hd₂⟩ | ⟨h₂, hd₂, hr₂⟩ | ⟨h₂, hr₂, hd₂⟩ | ⟨h₂, hr₂, hd₂⟩ | ⟨h₂, hr₂, hd₂⟩ <;>
    rw [h₁, h₂]
  all_goals omega

private theorem key_of_lacingNumber_eq_two {t : DynkinType} (ht : t.Valid)
    (hl : t.lacingNumber = 2) {r : ℕ} (hr : t.rank = r) {d : ℤ} (hd : t.cartanMatrix.det = d)
    {c₂ : ℕ} (hc₂ : (Finset.univ.filter fun i ↦ t.rootLength i = 2).card = c₂) :
    (t = .B r ∧ d = 2 ∧ c₂ = r - 1 ∧ 2 ≤ r) ∨
      (t = .C r ∧ d = 2 ∧ c₂ = 1 ∧ 3 ≤ r) ∨
      (t = .F4 ∧ r = 4 ∧ d = 1) := by
  subst hr hd hc₂
  cases t with
  | B n =>
    have hn : 2 ≤ n := valid_B.mp ht
    exact Or.inl ⟨rfl, det_cartanMatrix_B (by omega), card_filter_rootLength_eq_two_B (by omega),
      hn⟩
  | C n =>
    have hn : 3 ≤ n := valid_C.mp ht
    exact Or.inr (Or.inl ⟨rfl, det_cartanMatrix_C (by omega),
      card_filter_rootLength_eq_two_C (by omega), hn⟩)
  | F4 => exact Or.inr (Or.inr ⟨rfl, rfl, det_cartanMatrix_F4⟩)
  | A _ | D _ | E6 | E7 | E8 | G2 => simp at hl

private theorem eq_of_valid_of_lacingNumber_eq_two {t₁ t₂ : DynkinType}
    (ht₁ : t₁.Valid) (ht₂ : t₂.Valid) (hl₁ : t₁.lacingNumber = 2) (hl₂ : t₂.lacingNumber = 2)
    (hrank : t₁.rank = t₂.rank) (hdet : t₁.cartanMatrix.det = t₂.cartanMatrix.det)
    (hcard2 : (Finset.univ.filter fun i ↦ t₁.rootLength i = 2).card =
      (Finset.univ.filter fun j ↦ t₂.rootLength j = 2).card) :
    t₁ = t₂ := by
  rcases key_of_lacingNumber_eq_two ht₁ hl₁ rfl rfl rfl with
      ⟨h₁, hd₁, hc₁, _hr₁⟩ | ⟨h₁, hd₁, hc₁, _hr₁⟩ | ⟨h₁, _hr₁, hd₁⟩ <;>
    rcases key_of_lacingNumber_eq_two ht₂ hl₂ hrank.symm hdet.symm hcard2.symm with
      ⟨h₂, hd₂, hc₂, _hr₂⟩ | ⟨h₂, hd₂, hc₂, _hr₂⟩ | ⟨h₂, _hr₂, hd₂⟩ <;>
    rw [h₁, h₂]
  all_goals omega

/-- **Uniqueness from rank, Cartan determinant, and root lengths.** Two valid Dynkin types having
the same rank, equal Cartan matrix determinants, and matching root-length profiles are equal.
In particular, this separates `Bₙ` from `Cₙ` (`n ≥ 3`) and `Aₙ` from `Dₙ`, `E₆`, `E₇`, `E₈`. -/
theorem eq_of_valid_of_det_eq_of_rootLength_eq {t₁ t₂ : DynkinType}
    (ht₁ : t₁.Valid) (ht₂ : t₂.Valid) (e : Fin t₁.rank ≃ Fin t₂.rank)
    (hdet : t₁.cartanMatrix.det = t₂.cartanMatrix.det)
    (hlen : ∀ i, t₁.rootLength i = t₂.rootLength (e i)) :
    t₁ = t₂ := by
  have hrank : t₁.rank = t₂.rank := by simpa using Fintype.card_congr e
  have hrange : Set.range t₁.rootLength = Set.range t₂.rootLength := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨e i, (hlen i).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, by simp [hlen]⟩
  rw [range_rootLength ht₁, range_rootLength ht₂] at hrange
  have hlacing : t₁.lacingNumber = t₂.lacingNumber := by
    by_cases h1 : t₁.lacingNumber = 1
    · have hmem : t₂.lacingNumber ∈ ({1, t₁.lacingNumber} : Set ℤ) := by
        rw [hrange]; simp
      simp only [h1, Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hmem
      exact h1.trans hmem.symm
    · have hmem : t₁.lacingNumber ∈ ({1, t₂.lacingNumber} : Set ℤ) := by
        rw [← hrange]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      exact hmem.resolve_left h1
  have hcard2 : (Finset.univ.filter fun i ↦ t₁.rootLength i = 2).card =
      (Finset.univ.filter fun j ↦ t₂.rootLength j = 2).card := by
    refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hlen i, hi]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hlen, e.apply_symm_apply, hj]
  have hl_cases : t₁.lacingNumber = 1 ∨ t₁.lacingNumber = 2 ∨ t₁.lacingNumber = 3 := by
    cases t₁ <;> simp
  rcases hl_cases with hl | hl | hl
  · exact eq_of_valid_of_isSimplyLaced ht₁ ht₂
      (lacingNumber_eq_one_iff.mp hl) (lacingNumber_eq_one_iff.mp (hlacing.symm.trans hl))
      hrank hdet
  · exact eq_of_valid_of_lacingNumber_eq_two ht₁ ht₂ hl (hlacing.symm.trans hl) hrank hdet hcard2
  · have hl2 : t₂.lacingNumber = 3 := hlacing.symm.trans hl
    cases t₁ <;> cases t₂ <;> simp_all

end TauCeti.DynkinType
