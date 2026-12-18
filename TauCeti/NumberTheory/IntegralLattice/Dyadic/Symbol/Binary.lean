/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.Prod
public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.JordanSplitting
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# The `2`-adic symbol of a diagonal binary form

The simplest forms over `ℤ_[2]` whose Conway–Sloane `2`-adic symbols show sign walking and oddity
fusion are the diagonal binary forms `⟨c⟩ ⊕ ⟨d⟩`, the orthogonal sums of the rank-one forms
`Matrix.toBilin' !![c]` on `Fin 1 → ℤ_[2]`. When `c = 2 ^ k * a` and `d = 2 ^ l * b` with `a`, `b`
units, the two summands are the constituents of scales `2 ^ k` and `2 ^ l` of a Jordan splitting
(`TauCeti.isJordanSplitting_prod_toBilin'`). For `k ≠ l` its symbol is `(2 ^ k)_a^{χ₈(a)}
(2 ^ l)_b^{χ₈(b)}`: rank one and type I at the scales `2 ^ k` and `2 ^ l`, with sign `χ₈(a)` and
oddity `a` modulo `8` at the first, `χ₈(b)` and `b` at the second, and nothing elsewhere.

## Main results

* `TauCeti.isSymm_prod_toBilin'`: the form `⟨c⟩ ⊕ ⟨d⟩` is symmetric.
* `TauCeti.isJordanSplitting_prod_toBilin'`: its diagonal Jordan splitting.
* `TauCeti.twoAdicSymbol_ranks_prod_toBilin'`, `TauCeti.twoAdicSymbol_typeI_prod_toBilin'`,
  `TauCeti.twoAdicSymbol_sign_prod_toBilin'`, `TauCeti.twoAdicSymbol_oddity_prod_toBilin'`: the
  ranks, types, signs and oddities of its symbol.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
-/

public section

open Module ZMod

namespace TauCeti

/-- The orthogonal sum `⟨c⟩ ⊕ ⟨d⟩` of two rank-one forms is symmetric. -/
theorem isSymm_prod_toBilin' {R : Type*} [CommRing R] (c d : R) :
    ((Matrix.toBilin' !![c]).prod (Matrix.toBilin' !![d])).IsSymm :=
  LinearMap.BilinForm.isSymm_prod_iff.mpr
    ⟨Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isDiag_of_subsingleton _).isSymm,
      Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isDiag_of_subsingleton _).isSymm⟩

/-- **The diagonal Jordan splitting of `⟨2 ^ k * a⟩ ⊕ ⟨2 ^ l * b⟩`.** For units `a` and `b`, the
two summands are the constituents of scales `2 ^ k` and `2 ^ l` of a Jordan splitting. -/
theorem isJordanSplitting_prod_toBilin' {a b c d : ℤ_[2]} (ha : IsUnit a) (hb : IsUnit b)
    {k l : ℕ} (hc : c = 2 ^ k * a) (hd : d = 2 ^ l * b) :
    ((Matrix.toBilin' !![c]).prod (Matrix.toBilin' !![d])).IsJordanSplitting 2
      fun i ↦ Submodule.prod (if i = k then ⊤ else ⊥) (if i = l then ⊤ else ⊥) := by
  subst hc hd
  exact (LinearMap.BilinForm.isModular_toBilin'_mul ha).isJordanSplitting.prod
    (LinearMap.BilinForm.isModular_toBilin'_mul hb).isJordanSplitting

/-- The rank of `⊤` or `⊥` in `ℤ_[2]¹`. -/
private theorem finrank_ite (p : Prop) [Decidable p] :
    finrank ℤ_[2] ↥(if p then (⊤ : Submodule ℤ_[2] (Fin 1 → ℤ_[2])) else ⊥) =
      if p then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp, finrank_top, Module.finrank_fin_fun]
  · rw [ite_eq_right hp, ite_eq_right hp, finrank_bot]

/-- The rank of the constituent of scale `2 ^ i` of the diagonal splitting. -/
private theorem finrank_prod_ite (k l i : ℕ) :
    finrank ℤ_[2] ↥(Submodule.prod (if i = k then (⊤ : Submodule ℤ_[2] (Fin 1 → ℤ_[2])) else ⊥)
      (if i = l then (⊤ : Submodule ℤ_[2] (Fin 1 → ℤ_[2])) else ⊥)) =
      (Finsupp.single k 1 + Finsupp.single l 1 : ℕ →₀ ℕ) i := by
  rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_ite, finrank_ite]
  simp only [add_apply, Finsupp.single_apply]

section Binary

variable {a b c d : ℤ_[2]} {k l : ℕ}
  (h : ((Matrix.toBilin' !![c]).prod (Matrix.toBilin' !![d])).IsJordanSplitting 2
    fun i ↦ Submodule.prod (if i = k then ⊤ else ⊥) (if i = l then ⊤ else ⊥))
  (hB : ((Matrix.toBilin' !![c]).prod (Matrix.toBilin' !![d])).IsSymm)

/-- The diagonal splitting of `⟨c⟩ ⊕ ⟨d⟩` has rank one at the scales `2 ^ k` and `2 ^ l`. -/
theorem twoAdicSymbol_ranks_prod_toBilin' :
    (h.twoAdicSymbol hB).ranks = Finsupp.single k 1 + Finsupp.single l 1 := by
  ext i
  rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_toDyadicJordanProfile,
    LinearMap.BilinForm.IsJordanSplitting.dyadicJordanProfile_ranks,
    LinearMap.BilinForm.IsJordanSplitting.ranks_apply, finrank_prod_ite]

/-- For `c = 2 ^ k * a` and `d = 2 ^ l * b` with units `a` and `b`, the diagonal splitting of
`⟨c⟩ ⊕ ⟨d⟩` is of type I exactly at the scales `2 ^ k` and `2 ^ l`. -/
theorem twoAdicSymbol_typeI_prod_toBilin' (ha : IsUnit a) (hb : IsUnit b) (hc : c = 2 ^ k * a)
    (hd : d = 2 ^ l * b) : (h.twoAdicSymbol hB).typeI = {k, l} := by
  ext i
  rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_toDyadicJordanProfile,
    LinearMap.BilinForm.IsJordanSplitting.mem_dyadicJordanProfile_typeI_iff_exists]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, hxx⟩
    by_contra hne
    rw [not_or] at hne
    simp [hne.1, hne.2] at hx
    simp [hx] at hxx
  · rintro (rfl | rfl)
    · refine ⟨(fun _ ↦ 1, 0), by simp, ?_⟩
      simpa [Matrix.toBilin'_apply', hc] using PadicInt.not_two_pow_succ_dvd_two_pow_mul ha i
    · refine ⟨(0, fun _ ↦ 1), by simp, ?_⟩
      simpa [Matrix.toBilin'_apply', hd] using PadicInt.not_two_pow_succ_dvd_two_pow_mul hb i

/-- For `c = 2 ^ k * a` and `d = 2 ^ l * b` with units `a` and `b` and `k ≠ l`, the diagonal
splitting of `⟨c⟩ ⊕ ⟨d⟩` has oddity `a` at scale `2 ^ k`, `b` at scale `2 ^ l`, and `0`
elsewhere. -/
theorem twoAdicSymbol_oddity_prod_toBilin' (hkl : k ≠ l) (ha : IsUnit a) (hb : IsUnit b)
    (hc : c = 2 ^ k * a) (hd : d = 2 ^ l * b) (i : ℕ) :
    (h.twoAdicSymbol hB).oddity i =
      if i = k then PadicInt.toZModPow 3 a else if i = l then PadicInt.toZModPow 3 b else 0 := by
  rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_oddity]
  split_ifs with hik hil
  · subst hik
    exact h.constituentOddity_eq_of_apply_self hB (by rw [finrank_prod_ite]; simp [Ne.symm hkl])
      (v := (fun _ ↦ 1, 0)) (by simp) ha (by simp [Matrix.toBilin'_apply', hc])
  · subst hil
    exact h.constituentOddity_eq_of_apply_self hB (by rw [finrank_prod_ite]; simp [hik])
      (v := (0, fun _ ↦ 1)) (by simp) hb (by simp [Matrix.toBilin'_apply', hd])
  · exact h.constituentOddity_of_eq_bot hB (by simp [hik, hil])

/-- For `c = 2 ^ k * a` and `d = 2 ^ l * b` with units `a` and `b` and `k ≠ l`, the diagonal
splitting of `⟨c⟩ ⊕ ⟨d⟩` has sign `χ₈(a)` at scale `2 ^ k`, `χ₈(b)` at scale `2 ^ l`, and `+1`
elsewhere. The sign is encoded as `true` for `-1`. -/
theorem twoAdicSymbol_sign_prod_toBilin' (hkl : k ≠ l) (ha : IsUnit a) (hb : IsUnit b)
    (hc : c = 2 ^ k * a) (hd : d = 2 ^ l * b) (i : ℕ) :
    (h.twoAdicSymbol hB).sign i =
      decide (i = k ∧ χ₈ (PadicInt.toZModPow 3 a) = -1 ∨
        i = l ∧ χ₈ (PadicInt.toZModPow 3 b) = -1) := by
  rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_sign, Bool.eq_iff_iff,
    LinearMap.BilinForm.IsJordanSplitting.constituentSignBool_eq_true_iff, decide_eq_true_iff]
  rcases eq_or_ne i k with rfl | hik
  · rw [h.constituentSign_eq_of_apply_self hB (by rw [finrank_prod_ite]; simp [Ne.symm hkl])
      (v := (fun _ ↦ 1, 0)) (by simp) ha (by simp [Matrix.toBilin'_apply', hc])]
    simp [hkl]
  · rcases eq_or_ne i l with rfl | hil
    · rw [h.constituentSign_eq_of_apply_self hB (by rw [finrank_prod_ite]; simp [hik])
        (v := (0, fun _ ↦ 1)) (by simp) hb (by simp [Matrix.toBilin'_apply', hd])]
      simp [hik]
    · rw [h.constituentSign_of_eq_bot (by simp [hik, hil])]
      simp [hik, hil]

end Binary

end TauCeti
