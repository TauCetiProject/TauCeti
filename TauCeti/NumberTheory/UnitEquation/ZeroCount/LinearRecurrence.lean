/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LinearRecurrence.Nondegenerate
public import TauCeti.NumberTheory.UnitEquation.ZeroCount

import TauCeti.Algebra.LinearRecurrence.ClosedForm

/-!
# Uniform bounds for zeros of simple linear recurrences

For a recurrence of order `d` with separable characteristic polynomial and nonzero constant
term, the Evertse–Schlickewei–Schmidt bound for exponential sums gives a bound of
`⌊exp ((6d)^(3d))⌋₊` on the number of residue classes needed to describe the natural-index zero
set. Modulus zero represents a singleton. If the recurrence is nondegenerate and the solution
is nonzero, the same expression bounds the number of zeros.

The arithmetic input to both results is the explicit unit-equation subspace cover over the
algebraic closure of `ℚ`. The closed form over the algebraic closure of the coefficient field
allows the characteristic polynomial to be nonsplit over the coefficient field itself.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie
  in a multiplicative group*, Ann. of Math. 155 (2002), 807–836, Theorem 1.2 and §5.
-/

public section

open Finset Polynomial Real TauCeti

namespace LinearRecurrence

variable {K : Type*} [Field K] [CharZero K] {E : LinearRecurrence K} {u : ℕ → K}

/-- The active terms in the closed form of a nonzero simple recurrence solution, using
integer powers so that its natural-index zeros can be read from a zero set over `ℤ`. -/
private theorem exists_active_roots (hu : E.IsSolution u) (hu0 : u ≠ 0)
    (hsep : E.charPoly.Separable) (h0 : E.charPoly.coeff 0 ≠ 0) :
    ∃ (s : Finset (AlgebraicClosure K)) (a : s → AlgebraicClosure K)
      (α : s → (AlgebraicClosure K)ˣ), s.Nonempty ∧ s.card ≤ E.order ∧
      (∀ i : s, (α i : AlgebraicClosure K) = i ∧ i.val ∈ E.charPoly.rootSet (AlgebraicClosure K)) ∧
      (∀ i, a i ≠ 0) ∧
      ∀ n : ℕ, algebraMap K (AlgebraicClosure K) (u n) =
        ∑ i, a i * (α i : AlgebraicClosure K) ^ (n : ℤ) := by
  classical
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let E' := E.map f
  have hc : E'.charPoly = E.charPoly.map f := E.charPoly_map f
  have h0' : E'.charPoly.coeff 0 ≠ 0 := by simpa [hc] using h0
  have hsep' : E'.charPoly.Separable := hc ▸ hsep.map (f := f)
  obtain ⟨P, hP, hsum⟩ := E'.exists_eq_sum_eval_mul_pow (IsAlgClosed.splits _) h0' (hu.map f)
  let s := E'.charPoly.roots.toFinset.filter fun i ↦ (P i).coeff 0 ≠ 0
  have hsroot (i : s) : i.val ∈ E'.charPoly.roots :=
    Multiset.mem_toFinset.mp (mem_filter.mp i.property).1
  have hconst (i : L) (hi : i ∈ E'.charPoly.roots) : P i = C ((P i).coeff 0) :=
    eq_C_of_degree_le_zero <| Nat.WithBot.lt_one_iff_le_zero.mp <|
      (hP i hi).trans_le (Nat.cast_le.mpr (rootMultiplicity_le_one_of_separable hsep' i))
  have hsum' (n : ℕ) : f (u n) = ∑ i ∈ s, (P i).coeff 0 * i ^ n := by
    calc
      _ = ∑ i ∈ E'.charPoly.roots.toFinset, (P i).eval (n : L) * i ^ n := hsum n
      _ = ∑ i ∈ E'.charPoly.roots.toFinset, (P i).coeff 0 * i ^ n := by
        refine sum_congr rfl fun i hi ↦ ?_
        congr 1
        simpa only [← hconst i (Multiset.mem_toFinset.mp hi)] using
          (eval_C (x := (n : L)) (a := (P i).coeff 0))
      _ = _ := (sum_filter_of_ne fun i _ hi ↦ left_ne_zero_of_mul hi).symm
  have hs : s.Nonempty := by
    by_contra! he
    apply hu0
    funext n
    apply f.injective
    simpa only [he, sum_empty, Pi.zero_apply, map_zero]
      using hsum' n
  let α (i : s) : Lˣ :=
    Units.mk0 i (ne_zero_of_dvd_ne_zero h0' (isRoot_of_mem_roots (hsroot i)).dvd_coeff_zero)
  refine ⟨s, fun i ↦ (P i).coeff 0, α, hs, ?_, fun i ↦ ⟨Units.val_mk0 _, ?_⟩,
    fun i ↦ (mem_filter.mp i.property).2, fun n ↦ ?_⟩
  · calc
      s.card ≤ E'.charPoly.roots.toFinset.card := card_filter_le _ _
      _ ≤ E'.charPoly.natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
      _ = E.order := by
        rw [← E'.finrank_solSpace_eq_natDegree_charPoly, finrank_solSpace, map_order]
  · rw [rootSet_def, aroots_def, ← hc]
    exact mem_coe.mpr (Multiset.mem_toFinset.mpr (hsroot i))
  · rw [hsum' n]
    simpa only [α, Units.val_mk0, zpow_natCast] using
      (sum_coe_sort s (fun i : L ↦ (P i).coeff 0 * i ^ n)).symm

/-- Increasing the order from the number of active terms preserves the zero bound. -/
private theorem floor_exp_zero_bound_mono {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    ⌊exp ((6 * m : ℝ) ^ (3 * m))⌋₊ ≤ ⌊exp ((6 * d : ℝ) ^ (3 * d))⌋₊ := by
  apply Nat.floor_mono
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd' : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hbase : (6 * m : ℝ) ≤ 6 * d := by linarith
  refine exp_le_exp.mpr ((pow_le_pow_left₀ (by positivity) hbase _).trans ?_)
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 3 hmd)

/-- Given the explicit unit-equation subspace cover over the algebraic closure of `ℚ`, the
zero set of a nondegenerate recurrence solution with separable characteristic polynomial has
at most `⌊exp ((6d)^(3d))⌋₊` elements, where `d` is the order and the solution is nonzero. -/
theorem IsNondegenerate.encard_setOf_eq_zero_le_floor_exp_of_subspaceCover
    (hnd : E.IsNondegenerate) (hsep : E.charPoly.Separable) (hu : E.IsSolution u) (hu0 : u ≠ 0)
    (hcover : IsUnitEquationCoverBound (AlgebraicClosure ℚ)
      fun m r ↦ ⌊exp ((5 * m : ℝ) ^ (3 * m) * (r + 1))⌋₊) :
    {n : ℕ | u n = 0}.encard ≤ ⌊exp ((6 * E.order : ℝ) ^ (3 * E.order))⌋₊ := by
  obtain ⟨s, a, α, hs, hd, hα, ha, hsum⟩ := exists_active_roots hu hu0 hsep hnd.coeff_zero_ne_zero
  let : Nonempty s := hs.coe_sort
  have hratio (i j : s) (hij : i ≠ j) : ¬IsOfFinOrder (α i / α j) := by
    intro h
    apply hnd.not_isOfFinOrder_div_of_mem_rootSet (hα i).2 (hα j).2 (Subtype.val_injective.ne hij)
    simpa only [Units.val_div_eq_div_val, (hα i).1, (hα j).1] using Units.isOfFinOrder_val.mpr h
  have hbound := encard_setOf_sum_mul_zpow_eq_zero_le_floor_exp_of_subspaceCover hcover ha hratio
  have hcast : Set.MapsTo (fun n : ℕ ↦ (n : ℤ)) {n | u n = 0}
      {k | ∑ i, a i * (α i : AlgebraicClosure K) ^ k = 0} := by
    intro n hn
    rw [Set.mem_ofPred_eq, ← hsum, hn, map_zero]
  have hm : 1 ≤ s.card := hs.card_pos
  exact (Set.encard_le_encard_of_injOn hcast Int.ofNat_injective.injOn).trans
    (hbound.trans (Nat.cast_le.mpr (by simpa using floor_exp_zero_bound_mono hm hd)))

/-- Given the explicit unit-equation subspace cover over the algebraic closure of `ℚ`, the
natural-index zero set of a recurrence solution with separable characteristic polynomial
and nonzero constant term is a union of at most `⌊exp ((6d)^(3d))⌋₊` residue classes, where
`d` is the order. A residue class of modulus zero denotes a singleton. -/
theorem IsSolution.exists_finset_setOf_eq_zero_eq_biUnion_modEq_of_subspaceCover
    (hu : E.IsSolution u) (hsep : E.charPoly.Separable) (h0 : E.charPoly.coeff 0 ≠ 0)
    (hcover : IsUnitEquationCoverBound (AlgebraicClosure ℚ)
      fun m r ↦ ⌊exp ((5 * m : ℝ) ^ (3 * m) * (r + 1))⌋₊) :
    ∃ T : Finset (ℕ × ℕ), T.card ≤ ⌊exp ((6 * E.order : ℝ) ^ (3 * E.order))⌋₊ ∧
      {n : ℕ | u n = 0} = ⋃ p ∈ (T : Set (ℕ × ℕ)), {n : ℕ | n ≡ p.1 [MOD p.2]} := by
  classical
  by_cases hu0 : u = 0
  · subst u
    refine ⟨{(0, 1)}, ?_, by simp [Nat.ModEq, Nat.mod_one]⟩
    simp
  obtain ⟨s, a, α, hs, hd, -, ha, hsum⟩ := exists_active_roots hu hu0 hsep h0
  let : Nonempty s := hs.coe_sort
  obtain ⟨T, hT, hzero⟩ := exists_setOf_sum_mul_zpow_eq_zero_eq_biUnion_modEq_of_subspaceCover
    hcover ha α
  have hfinite := Set.finite_of_encard_le_coe hT
  have hsize : hfinite.toFinset.card ≤ ⌊exp ((6 * E.order : ℝ) ^ (3 * E.order))⌋₊ := by
    rw [hfinite.encard_eq_coe_toFinset_card, Nat.cast_le] at hT
    exact hT.trans (by simpa using floor_exp_zero_bound_mono hs.card_pos hd)
  -- Reducing each representative modulo its modulus gives a natural representative whenever
  -- the class meets the naturals. The filter discards negative singletons.
  let rep (p : ℤ × ℕ) : ℕ × ℕ := ((p.1 % (p.2 : ℤ)).toNat, p.2)
  refine ⟨(hfinite.toFinset.filter fun p ↦ 0 ≤ p.1 % (p.2 : ℤ)).image rep,
    (card_image_le.trans (card_filter_le _ _)).trans hsize, ?_⟩
  ext n
  have hn : u n = 0 ↔ (n : ℤ) ∈ ⋃ p ∈ T, {k : ℤ | k ≡ p.1 [ZMOD p.2]} := by
    rw [← hzero, Set.mem_ofPred_eq, ← hsum,
      map_eq_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective]
  simp only [Set.mem_ofPred_eq, hn, Set.mem_iUnion, Finset.mem_coe, mem_image, mem_filter,
    hfinite.mem_toFinset, exists_prop]
  constructor
  · rintro ⟨p, hp, hnp⟩
    have hnonneg : 0 ≤ p.1 % (p.2 : ℤ) := by
      rw [← hnp.eq]
      by_cases hd : p.2 = 0
      · simp [hd]
      · exact Int.emod_nonneg _ (by exact_mod_cast hd)
    refine ⟨rep p, ⟨p, ⟨hp, hnonneg⟩, rfl⟩, Int.natCast_modEq_iff.mp ?_⟩
    simpa only [rep, Int.toNat_of_nonneg hnonneg] using hnp.trans (Int.mod_modEq _ _).symm
  · rintro ⟨_, ⟨p, ⟨hp, hnonneg⟩, rfl⟩, hnp⟩
    refine ⟨p, hp, ?_⟩
    have hnp' : (n : ℤ) ≡ p.1 % (p.2 : ℤ) [ZMOD p.2] := by
      simpa only [rep, Int.toNat_of_nonneg hnonneg] using Int.natCast_modEq_iff.mpr hnp
    exact hnp'.trans (Int.mod_modEq _ _)

end LinearRecurrence
