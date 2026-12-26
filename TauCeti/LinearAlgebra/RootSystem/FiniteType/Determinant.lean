/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fintype.Fiber.Basic
public import TauCeti.LinearAlgebra.RootSystem.LacingNumber

import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Gram.Spanning
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced

/-!
# Determinants and invariants of standard Dynkin types

Combining rank, the determinant of the standard Cartan matrix `TauCeti.DynkinType.cartanMatrix`
(computed family by family in `CartanMatrix`), and the multiplicity of root length `2` yields
`TauCeti.DynkinType.eq_of_valid_of_rank_eq_of_det_eq_of_occCount_eq`: two valid Dynkin types with
the same rank, equal Cartan determinants, and the same number of simple roots of length `2` must
coincide. This distinguishes `Bₙ` from `Cₙ` (`n ≥ 3`) via root lengths and `Aₙ` from `Dₙ` and `Eₙ`
via determinants.

## Main results

* `TauCeti.DynkinType.eq_of_valid_of_rank_eq_of_det_eq_of_occCount_eq`: rank, determinant, and the
  number of simple roots of length `2` uniquely determine a valid `DynkinType`.
* `TauCeti.DynkinType.eq_of_gram_eq`: the Gram matrix of lattice generators determines a valid
  simply-laced type.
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

private theorem occCount_rootLength_two_pos_iff {t : DynkinType} (ht : t.Valid) :
    0 < Function.occCount t.rootLength 2 ↔ t.lacingNumber = 2 := by
  rw [Function.occCount_pos, ← Set.mem_range, range_rootLength ht, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  omega

/-- **Uniqueness from rank, Cartan determinant, and long roots.** Two valid Dynkin types having
the same rank, equal Cartan matrix determinants, and the same number of simple roots of length `2`
are equal. In particular, this separates `Bₙ` from `Cₙ` (`n ≥ 3`) and `Aₙ` from `Dₙ`, `E₆`, `E₇`,
`E₈`. -/
theorem eq_of_valid_of_rank_eq_of_det_eq_of_occCount_eq {t₁ t₂ : DynkinType}
    (ht₁ : t₁.Valid) (ht₂ : t₂.Valid) (hrank : t₁.rank = t₂.rank)
    (hdet : t₁.cartanMatrix.det = t₂.cartanMatrix.det)
    (hocc : Function.occCount t₁.rootLength 2 = Function.occCount t₂.rootLength 2) :
    t₁ = t₂ := by
  have hlacing : t₁.lacingNumber = 2 ↔ t₂.lacingNumber = 2 := by
    rw [← occCount_rootLength_two_pos_iff ht₁, ← occCount_rootLength_two_pos_iff ht₂, hocc]
  have hcard2 : (Finset.univ.filter fun i ↦ t₁.rootLength i = 2).card =
      (Finset.univ.filter fun j ↦ t₂.rootLength j = 2).card := by
    rw [← Function.occCount_eq_card_filter, ← Function.occCount_eq_card_filter, hocc]
  -- A simply-laced type of rank `2` is `A₂`, whose determinant `3` differs from that of `G₂`.
  have hG2 {t : DynkinType} (ht : t.Valid) (hs : t.IsSimplyLaced) (hrank : t.rank = G2.rank)
      (hdet : t.cartanMatrix.det = G2.cartanMatrix.det) : False := by
    -- `Matrix.det_transpose` cannot be rewritten at `hdet` directly: after `cartanMatrix_G2` the
    -- determinant still carries the `Fintype (Fin G2.rank)` instance.
    replace hdet : t.cartanMatrix.det = 1 := by
      rw [hdet, cartanMatrix_G2]
      exact (Matrix.det_transpose _).trans CartanMatrix.G₂_det
    rcases key_of_isSimplyLaced ht hs hrank hdet with
      ⟨-, hd⟩ | ⟨-, hd, -⟩ | ⟨-, hr, -⟩ | ⟨-, hr, -⟩ | ⟨-, hr, -⟩
    · simp at hd
    · simp at hd
    all_goals simp at hr
  have hl_cases (t : DynkinType) :
      t.lacingNumber = 1 ∨ t.lacingNumber = 2 ∨ t.lacingNumber = 3 := by
    cases t <;> simp
  have hG2_of (t : DynkinType) (hl : t.lacingNumber = 3) : t = G2 := by
    cases t <;> simp_all
  rcases hl_cases t₁ with hl₁ | hl₁ | hl₁ <;> rcases hl_cases t₂ with hl₂ | hl₂ | hl₂
  · exact eq_of_valid_of_isSimplyLaced ht₁ ht₂ (lacingNumber_eq_one_iff.mp hl₁)
      (lacingNumber_eq_one_iff.mp hl₂) hrank hdet
  · have := hlacing.mpr hl₂; omega
  · obtain rfl := hG2_of t₂ hl₂
    exact (hG2 ht₁ (lacingNumber_eq_one_iff.mp hl₁) hrank hdet).elim
  · have := hlacing.mp hl₁; omega
  · exact eq_of_valid_of_lacingNumber_eq_two ht₁ ht₂ hl₁ hl₂ hrank hdet hcard2
  · have := hlacing.mp hl₁; omega
  · obtain rfl := hG2_of t₁ hl₁
    exact (hG2 ht₂ (lacingNumber_eq_one_iff.mp hl₂) hrank.symm hdet.symm).elim
  · have := hlacing.mpr hl₂; omega
  · rw [hG2_of t₁ hl₁, hG2_of t₂ hl₂]

open Matrix Set Submodule in
/-- The pairings of an integrally spanning family determine the valid simply-laced type,
even if the generators are dependent. -/
theorem eq_of_gram_eq {ι : Type*} {t u : DynkinType} (ht : t.Valid)
    (hu : u.Valid) (hst : t.IsSimplyLaced) (hsu : u.IsSimplyLaced)
    {f : ι → Fin t.rank → ℤ} {g : ι → Fin u.rank → ℤ}
    (hf : span ℤ (range f) = ⊤) (hg : span ℤ (range g) = ⊤)
    (heq : ∀ i j, f i ⬝ᵥ t.cartanMatrix *ᵥ f j = g i ⬝ᵥ u.cartanMatrix *ᵥ g j) :
    t = u := by
  have h := (posDef_map_intCast_iff.mp hst.posDef_map_intCast_cartanMatrix)
  have h' := (posDef_map_intCast_iff.mp hsu.posDef_map_intCast_cartanMatrix)
  obtain ⟨hr, hd⟩ := h.card_eq_and_det_eq_of_gram_eq (F := (Matrix.of f)ᵀ)
    (G := (Matrix.of g)ᵀ) h' (by rwa [col_transpose, row_of]) (by rwa [col_transpose, row_of])
    (by ext i j; simpa only [conjTranspose_mul_mul_apply, star_trivial, col_transpose, row_of]
      using heq i j)
  refine eq_of_valid_of_rank_eq_of_det_eq_of_occCount_eq ht hu (by simpa using hr) hd ?_
  simp [rootLength_eq_one_of_isSimplyLaced hst,
    rootLength_eq_one_of_isSimplyLaced hsu]

end TauCeti.DynkinType
