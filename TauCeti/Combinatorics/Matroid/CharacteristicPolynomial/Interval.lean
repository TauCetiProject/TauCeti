/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
public import TauCeti.Combinatorics.Matroid.Flat.Interval
import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Flats
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# Characteristic polynomials of interval minors

For flats `F ≤ G` of a finite matroid `M`, the characteristic polynomial of the interval minor
`(M ↾ G) ／ F` is a sum over the interval `[F, G]` of the lattice of flats of `M`, weighted by the
Möbius values `μ(F, H)` (`Matroid.characteristicPolynomial_restrict_contract_eq_sum`). It follows
that the characteristic polynomial of a loopless matroid depends only on its lattice of flats
(`Matroid.characteristicPolynomial_eq_of_orderIso`).

Reversing the characteristic polynomials of the lower intervals `[E, F]` gives an inverse to the
family of characteristic polynomials: for flats `E ≤ G`,
`∑ F ∈ [E, G], t ^ (r(F) - r(E)) χ_[E, F](t⁻¹) χ_[F, G](t)` is `1` if `E = G` and `0` otherwise
(`Matroid.sum_reflect_characteristicPolynomial_mul`). For a loopless matroid of positive rank this
is the relation `∑ F, t ^ r(F) χ_{M ↾ F}(t⁻¹) χ_{M ／ F}(t) = 0`
(`Matroid.sum_reflect_characteristicPolynomial_restrict_mul_contract`), on which the recursive
construction of Kazhdan–Lusztig polynomials of matroids rests.

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:1412.7408v2, Lemma 2.1.
-/

public section

open Finset Polynomial

namespace Matroid

variable {α β : Type*} {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite]

/-- The degree of the characteristic polynomial is at most the rank. -/
theorem natDegree_characteristicPolynomial_le (M : Matroid α) [M.Finite] :
    M.characteristicPolynomial.natDegree ≤ M.eRank.toNat := by
  rw [characteristicPolynomial_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun A _ ↦ ?_
  rw [← C_1, ← C_neg, ← C_pow]
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

/-- The characteristic polynomial of a loopless matroid depends only on its lattice of flats. -/
theorem characteristicPolynomial_eq_of_orderIso [M.Loopless] [N.Loopless]
    (e : M.Flat ≃o N.Flat) : M.characteristicPolynomial = N.characteristicPolynomial := by
  classical
  rw [characteristicPolynomial_eq_sum_flats, characteristicPolynomial_eq_sum_flats]
  refine sum_equiv e.toEquiv (by simp) fun F _ ↦ ?_
  rw [RelIso.coe_fn_toEquiv, Flat.eRk_orderIso_apply, Flat.eRank_eq_of_orderIso e,
    ← map_bot e, e.mu_map]

/-- The characteristic polynomial of the interval minor `(M ↾ G) ／ F` is the sum over the flats
`H` between `F` and `G` of the terms `μ(F, H) X ^ (r(G) - r(H))`. -/
theorem characteristicPolynomial_restrict_contract_eq_sum [DecidableEq M.Flat] {F G : M.Flat}
    (hFG : F ≤ G) :
    ((M ↾ (G : Set α)) ／ (F : Set α)).characteristicPolynomial =
      ∑ H ∈ Icc F G,
        C (IncidenceAlgebra.mu ℤ F H) * X ^ ((M.eRk G).toNat - (M.eRk H).toNat) := by
  classical
  have : ((M ↾ (G : Set α)) ／ (F : Set α)).Loopless :=
    (G.isFlat.isFlat_restrict_iff.2 ⟨F.isFlat, hFG⟩).contract_loopless
  have hF : M.eRk F ≠ ⊤ := eRk_ne_top_iff.2 (M.isRkFinite_set _)
  let e := Flat.iccOrderIso hFG
  have hbot : e ⟨F, le_rfl, hFG⟩ = ⊥ :=
    e.map_bot' (fun x ↦ x.property.1) fun _ ↦ bot_le
  rw [characteristicPolynomial_eq_sum_flats]
  refine (sum_bij' (fun H hH ↦ e ⟨H, mem_Icc.1 hH⟩) (fun X _ ↦ (e.symm X : M.Flat))
    (by simp) (fun X _ ↦ mem_Icc.2 (e.symm X).property) (by simp) (by simp) fun H hH ↦ ?_).symm
  have hH' := Flat.eRk_iccOrderIso_add_eRk hFG ⟨H, mem_Icc.1 hH⟩
  rw [← hbot, e.mu_map, IncidenceAlgebra.mu_subtype, ← Flat.eRank_restrict_contract_add_eRk hFG,
    ← hH', ENat.toNat_add ((eRank_ne_top_iff _).2 inferInstance) hF,
    ENat.toNat_add (eRk_ne_top_iff.2 (isRkFinite_set _ _)) hF, Nat.add_sub_add_right]

/-- The reversal of the characteristic polynomial of the interval minor `(M ↾ G) ／ F` in its
rank is the sum over the flats `H` between `F` and `G` of the terms `μ(F, H) X ^ (r(H) - r(F))`. -/
private theorem reflect_characteristicPolynomial_restrict_contract [DecidableEq M.Flat]
    {F G : M.Flat} (hFG : F ≤ G) :
    ((M ↾ (G : Set α)) ／ (F : Set α)).characteristicPolynomial.reflect
        ((M.eRk G).toNat - (M.eRk F).toNat) =
      ∑ H ∈ Icc F G,
        C (IncidenceAlgebra.mu ℤ F H) * X ^ ((M.eRk H).toNat - (M.eRk F).toNat) := by
  rw [characteristicPolynomial_restrict_contract_eq_sum hFG]
  ext k
  simp only [coeff_reflect, finsetSum_coeff]
  refine sum_congr rfl fun H hH ↦ ?_
  rw [← coeff_reflect, reflect_C_mul_X_pow]
  have h₁ := M.toNat_eRk_mono (mem_Icc.1 hH).1
  have h₂ := M.toNat_eRk_mono (mem_Icc.1 hH).2
  rw [revAt_le (by omega), show (M.eRk G).toNat - (M.eRk F).toNat -
    ((M.eRk G).toNat - (M.eRk H).toNat) = (M.eRk H).toNat - (M.eRk F).toNat by omega]

/-- The characteristic polynomials of the interval minors on `[E, F]`, reversed in their ranks,
are inverse to the characteristic polynomials of the interval minors on `[F, G]`: the sum of the
products over the flats `F` between `E` and `G` is `1` if `E = G` and `0` otherwise. -/
theorem sum_reflect_characteristicPolynomial_mul [DecidableEq M.Flat] (E G : M.Flat) :
    ∑ F ∈ Icc E G,
      ((M ↾ (F : Set α)) ／ (E : Set α)).characteristicPolynomial.reflect
          ((M.eRk F).toNat - (M.eRk E).toNat) *
        ((M ↾ (G : Set α)) ／ (F : Set α)).characteristicPolynomial =
      if E = G then 1 else 0 := by
  let r (F : M.Flat) : ℕ := (M.eRk F).toNat
  let μ (F H : M.Flat) : ℤ := IncidenceAlgebra.mu ℤ F H
  calc
    _ = ∑ F ∈ Icc E G, ∑ A ∈ Icc E F, ∑ B ∈ Icc F G,
          C (μ E A) * X ^ (r A - r E) * (C (μ F B) * X ^ (r G - r B)) := by
      refine sum_congr rfl fun F hF ↦ ?_
      rw [reflect_characteristicPolynomial_restrict_contract (mem_Icc.1 hF).1,
        characteristicPolynomial_restrict_contract_eq_sum (mem_Icc.1 hF).2, sum_mul_sum]
    _ = ∑ A ∈ Icc E G, ∑ B ∈ Icc A G, ∑ F ∈ Icc A B,
          C (μ E A) * X ^ (r A - r E) * (C (μ F B) * X ^ (r G - r B)) := by
      rw [sum_comm' (t' := Icc E G) (s' := fun A ↦ Icc A G)]
      · refine sum_congr rfl fun A _ ↦ sum_comm' fun F B ↦ ?_
        simp only [mem_Icc]
        exact ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, h.1.1.trans h.2.1, h.2.2⟩,
          fun h ↦ ⟨⟨h.1.1, h.1.2.trans h.2.2⟩, h.1.2, h.2.2⟩⟩
      · intro F A
        simp only [mem_Icc]
        exact ⟨fun h ↦ ⟨⟨h.2.2, h.1.2⟩, h.2.1, h.2.2.trans h.1.2⟩,
          fun h ↦ ⟨⟨h.2.1.trans h.1.1, h.1.2⟩, h.2.1, h.1.1⟩⟩
    _ = ∑ A ∈ Icc E G, C (μ E A) * X ^ (r G - r E) := by
      refine sum_congr rfl fun A hA ↦ ?_
      have h₁ : r E ≤ r A := M.toNat_eRk_mono (mem_Icc.1 hA).1
      have h₂ : r A ≤ r G := M.toNat_eRk_mono (mem_Icc.1 hA).2
      -- The inner sum over `F` is the Möbius relation on `[A, B]`, so only `B = A` survives.
      simp only [← mul_sum, ← sum_mul, ← map_sum, μ, IncidenceAlgebra.sum_Icc_mu_left]
      rw [sum_eq_single_of_mem A (left_mem_Icc.2 (mem_Icc.1 hA).2) fun B _ hB ↦ by
        simp [hB.symm]]
      rw [ite_eq_left rfl, C_1, one_mul, mul_assoc, ← pow_add]
      congr 2
      omega
    _ = if E = G then 1 else 0 := by
      rw [← sum_mul, ← map_sum, IncidenceAlgebra.sum_Icc_mu_right]
      split_ifs with h
      · simp [h]
      · simp

/-- For a finite loopless matroid `M`, the sum over the flats `F` of the characteristic polynomial
of `M ↾ F`, reversed in its rank, times the characteristic polynomial of `M ／ F` is `1` in rank
zero and `0` in positive rank. -/
theorem sum_reflect_characteristicPolynomial_restrict_mul_contract (M : Matroid α) [M.Finite]
    [M.Loopless] :
    ∑ F ∈ Icc (⊥ : M.Flat) ⊤,
      (M ↾ (F : Set α)).characteristicPolynomial.reflect (M.eRk F).toNat *
        (M ／ (F : Set α)).characteristicPolynomial = if M.eRank = 0 then 1 else 0 := by
  classical
  have h : (⊥ : M.Flat) = ⊤ ↔ M.eRank = 0 := by
    rw [eq_comm, ← Flat.eRk_eq_zero_iff, Flat.coe_top, eRk_ground]
  simpa [h] using sum_reflect_characteristicPolynomial_mul (⊥ : M.Flat) ⊤

end Matroid
