/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
public import TauCeti.LinearAlgebra.RootSystem.LacingNumber

import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical

/-!
# Determinants and invariants of standard Dynkin types

Combining rank, lacing number, the determinant of the standard Cartan matrix
`TauCeti.DynkinType.cartanMatrix` (computed family by family in `CartanMatrix`), and the
multiplicity of root length `2` yields
`TauCeti.DynkinType.eq_of_valid_of_det_eq_of_rootLength_eq`: two valid Dynkin types with the same
rank, matching root-length profiles, and equal Cartan determinants must coincide. This distinguishes
`Bₙ` from `Cₙ` (`n ≥ 3`) via root lengths and `Aₙ` from `Dₙ` and `Eₙ` via determinants.

## Main results

* `TauCeti.DynkinType.eq_of_valid_of_det_eq_of_rootLength_eq`: rank, determinant, and root lengths
  uniquely determine a valid `DynkinType`.
-/

public section

namespace TauCeti.DynkinType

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
  | A n => exact Or.inl ⟨rfl, by rw [cartanMatrix_A]; exact CartanMatrix.A_det n⟩
  | D n =>
    have hn : 4 ≤ n := valid_D.mp ht
    exact Or.inr (Or.inl ⟨rfl, by rw [cartanMatrix_D]; exact CartanMatrix.D_det (by omega),
      hn⟩)
  | E6 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by
      rw [cartanMatrix_E6]; exact CartanMatrix.E₆_det⟩))
  | E7 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by
      rw [cartanMatrix_E7]; exact CartanMatrix.E₇_det⟩)))
  | E8 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by
      rw [cartanMatrix_E8]; exact CartanMatrix.E₈_det⟩)))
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
    exact Or.inl ⟨rfl, by rw [cartanMatrix_B]; exact CartanMatrix.B_det (by omega),
      card_filter_rootLength_eq_two_B (by omega), hn⟩
  | C n =>
    have hn : 3 ≤ n := valid_C.mp ht
    exact Or.inr (Or.inl ⟨rfl, by rw [cartanMatrix_C]; exact CartanMatrix.C_det (by omega),
      card_filter_rootLength_eq_two_C (by omega), hn⟩)
  | F4 => exact Or.inr (Or.inr ⟨rfl, rfl, by
      rw [cartanMatrix_F4]; exact CartanMatrix.F₄_det⟩)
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
    rw [show t₁.rootLength = t₂.rootLength ∘ e from funext hlen, e.surjective.range_comp]
  rw [range_rootLength ht₁, range_rootLength ht₂, Set.pair_eq_pair_iff] at hrange
  have hlacing : t₁.lacingNumber = t₂.lacingNumber := by
    rcases hrange with ⟨-, h⟩ | ⟨h₁, h₂⟩
    exacts [h, h₂.trans h₁]
  have hcard2 : (Finset.univ.filter fun i ↦ t₁.rootLength i = 2).card =
      (Finset.univ.filter fun j ↦ t₂.rootLength j = 2).card := by
    rw [← Function.occCount_eq_card_filter, ← Function.occCount_eq_card_filter]
    exact le_antisymm (Function.occCount_le_of_comp e.toEmbedding (fun i ↦ (hlen i).symm) 2)
      (Function.occCount_le_of_comp e.symm.toEmbedding (fun j ↦ by simp [hlen]) 2)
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
