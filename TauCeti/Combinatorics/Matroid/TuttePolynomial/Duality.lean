/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import TauCeti.Combinatorics.Matroid.TuttePolynomial

/-!
# Duality of the Tutte polynomial

Taking the dual of a finite matroid exchanges the two variables of its Tutte polynomial.
In the rank sum, the dual summand at a subset corresponds to the original summand at its
complement in the ground set, with rank deficiency and nullity interchanged.

## References

* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, arXiv:1409.2562,
  Proposition 7.6.2 (1).
-/

public section

open Finset MvPolynomial

namespace Matroid

/-- The Tutte polynomial of the dual matroid is `T_M(y, x)`. -/
theorem tuttePolynomial_dual {α : Type*} (M : Matroid α) [M.Finite] :
    M✶.tuttePolynomial = rename (Equiv.swap (0 : Fin 2) 1) M.tuttePolynomial := by
  classical
  let s := M.ground_finite.toFinset
  have hs : M✶.ground_finite.toFinset = s := Set.Finite.toFinset_inj.mpr M.dual_ground
  rw [M✶.tuttePolynomial_eq_sum, M.tuttePolynomial_eq_sum, hs, map_sum]
  have hMem (A : Finset α) : s \ A ∈ s.powerset := mem_powerset.mpr sdiff_subset
  have hInv (A : Finset α) (hA : A ∈ s.powerset) : s \ (s \ A) = A :=
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp hA)
  refine sum_nbij' (s \ ·) (s \ ·) (fun A _ ↦ hMem A) (fun A _ ↦ hMem A) hInv hInv ?_
  intro A hA
  have hAs : A ⊆ s := mem_powerset.mp hA
  have hsE : (s : Set α) = M.E := M.ground_finite.coe_toFinset
  have hAE : (A : Set α) ⊆ M.E := hsE ▸ coe_subset.mpr hAs
  have hCompl : ((s \ A : Finset α) : Set α) = M.E \ (A : Set α) := by
    rw [coe_sdiff, hsE]
  -- Compare both rank identities in ℕ, where the cardinalities are finite.
  have hRank := congrArg ENat.toNat M.eRank_add_eRank_dual
  have hDual := congrArg ENat.toNat (M.eRk_dual_add_eRank A hAE)
  have hRankNeTop := (M.eRank_ne_top_iff).mpr inferInstance
  have hDualRankNeTop := (M✶.eRank_ne_top_iff).mpr inferInstance
  rw [← hsE, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_add hRankNeTop hDualRankNeTop,
    ENat.toNat_natCast] at hRank
  rw [← hCompl, Set.encard_coe_eq_coe_finsetCard,
    ENat.toNat_add (M✶.isRkFinite_set _).eRk_lt_top.ne hRankNeTop,
    ENat.toNat_add (M.isRkFinite_set _).eRk_lt_top.ne (ENat.natCast_ne_top _),
    ENat.toNat_natCast] at hDual
  have hCard := card_sdiff_add_card_eq_card hAs
  have hNullity : #A - (M✶.eRk A).toNat = M.eRank.toNat - (M.eRk (s \ A : Finset α)).toNat := by
    omega
  have hCorank : M✶.eRank.toNat - (M✶.eRk A).toNat = #(s \ A) -
      (M.eRk (s \ A : Finset α)).toNat := by
    omega
  simp only [hNullity, hCorank, map_mul, map_pow, map_sub, map_one, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

end Matroid
