/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Hermitian matrices whose square is a scalar

A Hermitian matrix `A` with `A * A = c • 1` has only the eigenvalues `±√c`. If moreover `A` has
trace `0` and `c ≠ 0`, the two eigenvalues have the same multiplicity, half the size of the
matrix.

## Main results

* `Matrix.IsHermitian.eigenvalues₀_sq_eq_of_mul_self_eq_smul_one`: every eigenvalue of `A` has
  square `c`.
* `Matrix.IsHermitian.map_eigenvalues₀_eq_replicate_add_replicate_of_mul_self_eq_smul_one`: for
  trace `0` and `c ≠ 0`, the multiset of the sorted eigenvalues is `card n / 2` copies of `√c`
  and `card n / 2` copies of `-√c`.
-/

public section

open Finset

namespace Matrix.IsHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- If a Hermitian matrix `A` satisfies `A * A = c • 1` for a real `c`, then every eigenvalue of
`A` has square `c`. -/
theorem eigenvalues₀_sq_eq_of_mul_self_eq_smul_one (hA : A.IsHermitian) {c : ℝ}
    (h : A * A = c • (1 : Matrix n n 𝕜)) (j : Fin (Fintype.card n)) :
    hA.eigenvalues₀ j ^ 2 = c := by
  obtain ⟨u, hu⟩ := hA.exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  have hv : (⇑(u j) : n → 𝕜) ≠ 0 := fun h0 ↦
    u.orthonormal.ne_zero j (by ext i; exact congrFun h0 i)
  have h1 : (A * A) *ᵥ ⇑(u j) = ((hA.eigenvalues₀ j : 𝕜) * (hA.eigenvalues₀ j : 𝕜)) • ⇑(u j) := by
    rw [← mulVec_mulVec, hu j, mulVec_smul, hu j, smul_smul]
  rw [h, smul_mulVec, one_mulVec, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at h1
  have h2 := smul_left_injective 𝕜 hv h1
  rw [sq]
  exact_mod_cast h2.symm

/-- A Hermitian matrix `A` of trace `0` with `A * A = c • 1`, `c ≠ 0`, has the eigenvalues `√c`
and `-√c`, each with multiplicity half the size of the matrix: the multiset of its sorted
eigenvalues consists of `card n / 2` copies of each. (For `c = 0` the matrix is `0` and the
statement fails in odd size.) -/
theorem map_eigenvalues₀_eq_replicate_add_replicate_of_mul_self_eq_smul_one (hA : A.IsHermitian)
    {c : ℝ} (hc : c ≠ 0) (h : A * A = c • (1 : Matrix n n 𝕜)) (htr : A.trace = 0) :
    Multiset.map hA.eigenvalues₀ univ.val =
      Multiset.replicate (Fintype.card n / 2) √c +
        Multiset.replicate (Fintype.card n / 2) (-√c) := by
  cases isEmpty_or_nonempty n with
  | inl _ => simp
  | inr _ =>
    have hsq := hA.eigenvalues₀_sq_eq_of_mul_self_eq_smul_one h
    have hcpos : 0 < c := by
      have j : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
      exact lt_of_le_of_ne ((sq_nonneg _).trans_eq (hsq j)) hc.symm
    have hs : 0 < √c := Real.sqrt_pos.2 hcpos
    set m := Multiset.map hA.eigenvalues₀ univ.val with hm
    have hmem : ∀ x ∈ Multiset.filter (fun x ↦ ¬ x = √c) m, x = -√c := fun x hx ↦ by
      obtain ⟨hx, hne⟩ := Multiset.mem_filter.1 hx
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
      have habs : |hA.eigenvalues₀ j| = √c := by rw [← Real.sqrt_sq_eq_abs, hsq j]
      exact ((abs_eq hs.le).1 habs).resolve_left hne
    have hsplit : m = Multiset.replicate (m.count √c) √c +
        Multiset.replicate (Multiset.card (Multiset.filter (fun x ↦ ¬ x = √c) m)) (-√c) := by
      conv_lhs => rw [← Multiset.filter_add_not (· = √c) m]
      rw [Multiset.filter_eq']
      exact congrArg _ (Multiset.eq_replicate_card.2 hmem)
    set p := m.count √c
    set q := Multiset.card (Multiset.filter (fun x ↦ ¬ x = √c) m)
    have hcard : p + q = Fintype.card n := by
      have := congrArg Multiset.card hsplit
      simpa [hm] using this.symm
    have hsum : (p : ℝ) * √c + q * (-√c) = 0 := by
      have := congrArg Multiset.sum hsplit
      rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, nsmul_eq_mul,
        nsmul_eq_mul] at this
      rw [← this, hm, ← Finset.sum_eq_multiset_sum, hA.sum_eigenvalues₀_eq_re_trace, htr,
        map_zero]
    have hpq : p = q := by
      have : ((p : ℝ) - q) * √c = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_right hs.ne'
      exact_mod_cast sub_eq_zero.1 this
    have hp : Fintype.card n / 2 = p := by omega
    rw [hsplit, ← hpq, hp]

end Matrix.IsHermitian
