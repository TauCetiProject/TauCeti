/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LinearRecurrence.Nondegenerate
public import TauCeti.NumberTheory.UnitEquation.ZeroCount

import TauCeti.Algebra.LinearRecurrence.ClosedForm
import TauCeti.NumberTheory.UnitEquation.SkolemMahlerLech

/-!
# Quantitative zero sets of simple linear recurrences

The unit-equation bound for exponential sums gives an explicit bound on the number of
residue classes needed to describe the zeros of a solution of a simple linear recurrence.
This includes singletons, represented by modulus zero. For nonzero solutions of nondegenerate
recurrences, every class in the cover is a singleton and the same bound counts the zeros.

Both bounds assume the explicit unit-equation subspace cover over the algebraic closure
of the rationals.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables
  which lie in a multiplicative group*, Annals of Mathematics 155 (2002), Theorem 1.2 and §5.
-/

public section

open Finset Polynomial Real TauCeti

namespace LinearRecurrence

variable {K : Type*} [Field K] [CharZero K] {E : LinearRecurrence K} {u : ℕ → K}

/-- The natural-number zeros of a nonzero simple recurrence solution are exactly the natural
indices in a bounded union of integer residue classes. -/
private theorem IsSolution.exists_int_zero_cover (hu : E.IsSolution u) (hu0 : u ≠ 0)
    (hsep : E.charPoly.Separable) (h0 : E.charPoly.coeff 0 ≠ 0)
    (hcover : IsUnitEquationCoverBound (AlgebraicClosure ℚ)
      fun m s ↦ ⌊exp ((5 * m : ℝ) ^ (3 * m) * (s + 1))⌋₊) :
    ∃ T : Finset (ℤ × ℕ), T.card ≤ ⌊exp ((6 * E.order : ℝ) ^ (3 * E.order))⌋₊ ∧
      ∀ n : ℕ, u n = 0 ↔ ∃ p ∈ T, (n : ℤ) ≡ p.1 [ZMOD p.2] := by
  classical
  let L := AlgebraicClosure K
  let f := algebraMap K L
  obtain ⟨a, α, -, heq⟩ := hu.exists_eq_sum_mul_zpow (L := L) (IsAlgClosed.splits _) hsep h0
  have ha : a ≠ 0 := by
    intro h
    apply hu0
    funext n
    apply f.injective
    simpa [h, map_zero] using heq n
  let I := {i : E.charPoly.rootSet L // a i ≠ 0}
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have : Nonempty I := ⟨⟨i, hi⟩⟩
  have hsum (n : ℕ) : f (u n) = ∑ i : I, a i * (α i : L) ^ (n : ℤ) := by
    rw [heq n, ← sum_subtype (univ.filter fun i ↦ a i ≠ 0) (by simp)
      (fun i ↦ a i * (α i : L) ^ (n : ℤ))]
    exact (sum_filter_of_ne fun _ _ ↦ left_ne_zero_of_mul).symm
  obtain ⟨T, hT, hzero⟩ := exists_setOf_sum_mul_zpow_eq_zero_eq_biUnion_modEq_of_subspaceCover
    hcover (fun i : I ↦ i.property) (fun i : I ↦ α i)
  have hfin := Set.finite_of_encard_le_coe hT
  have hcard : Fintype.card I ≤ E.order := (Fintype.card_subtype_le _).trans (by
    rw [Set.fintypeCard_eq_ncard, ← natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]
    exact ncard_rootSet_le _ _)
  have horder : 1 ≤ (E.order : ℝ) := by
    exact_mod_cast Fintype.card_pos.trans_le hcard
  refine ⟨hfin.toFinset, ?_, fun n ↦ ?_⟩
  · rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_le] at hT
    refine hT.trans (Nat.floor_mono (exp_le_exp.mpr ?_))
    calc
      (6 * Fintype.card I : ℝ) ^ (3 * Fintype.card I) ≤
          (6 * E.order : ℝ) ^ (3 * Fintype.card I) := by gcongr
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by gcongr)
  · simp_rw [hfin.mem_toFinset]
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, ← hsum n, map_eq_zero f] using
      Set.ext_iff.mp hzero (n : ℤ)

/-- Given the explicit unit-equation cover over the algebraic closure of the rationals,
the natural-number zero set of a solution of a recurrence of order `d` with separable
characteristic polynomial and nonzero constant term is a union of at most
`⌊exp ((6d)^(3d))⌋₊` residue classes. Modulus zero designates a singleton. -/
theorem IsSolution.exists_finset_setOf_eq_zero_eq_biUnion_modEq_of_subspaceCover
    (hu : E.IsSolution u) (hsep : E.charPoly.Separable) (h0 : E.charPoly.coeff 0 ≠ 0)
    (hcover : IsUnitEquationCoverBound (AlgebraicClosure ℚ)
      fun m s ↦ ⌊exp ((5 * m : ℝ) ^ (3 * m) * (s + 1))⌋₊) :
    ∃ T : Finset (ℕ × ℕ), T.card ≤ ⌊exp ((6 * E.order : ℝ) ^ (3 * E.order))⌋₊ ∧
      {n : ℕ | u n = 0} = ⋃ p ∈ T, {n : ℕ | n ≡ p.1 [MOD p.2]} := by
  classical
  by_cases hu0 : u = 0
  · refine ⟨{(0, 1)}, ?_, ?_⟩
    · simp only [card_singleton]
      exact Nat.le_floor (by
        rw [Nat.cast_one]
        exact Real.one_le_exp (by positivity))
    · ext n
      simp [hu0, Nat.ModEq, Nat.mod_one]
  obtain ⟨T, hT, hzero⟩ := hu.exists_int_zero_cover hu0 hsep h0 hcover
  -- Discard classes missing the natural numbers, then choose a natural representative of each.
  let S := T.filter fun p ↦ ∃ n : ℕ, (n : ℤ) ≡ p.1 [ZMOD p.2]
  let representative (p : S) : ℕ := (mem_filter.mp p.property).2.choose
  have hrep (p : S) : (representative p : ℤ) ≡ p.val.1 [ZMOD p.val.2] :=
    (mem_filter.mp p.property).2.choose_spec
  let f (p : S) : ℕ × ℕ := (representative p, p.val.2)
  refine ⟨S.attach.image f, card_image_le.trans ?_, ?_⟩
  · rw [card_attach]
    exact (card_filter_le _ _).trans hT
  · ext n
    simp only [Set.mem_ofPred_eq, hzero, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, hp, hn⟩
      let q : S := ⟨p, mem_filter.mpr ⟨hp, n, hn⟩⟩
      exact ⟨f q, mem_image_of_mem f (mem_attach S q),
        Int.natCast_modEq_iff.mp (hn.trans (hrep q).symm)⟩
    · rintro ⟨p, hp, hn⟩
      obtain ⟨q, -, rfl⟩ := mem_image.mp hp
      exact ⟨q.val, (mem_filter.mp q.property).1, (Int.natCast_modEq_iff.mpr hn).trans (hrep q)⟩

/-- Given the explicit unit-equation cover over the algebraic closure of the rationals,
a nonzero solution of a nondegenerate recurrence of order `d` with separable characteristic
polynomial has at most `⌊exp ((6d)^(3d))⌋₊` zeros. -/
theorem IsNondegenerate.encard_setOf_eq_zero_le_floor_exp_of_subspaceCover
    (hnd : E.IsNondegenerate) (hu : E.IsSolution u) (hu0 : u ≠ 0)
    (hsep : E.charPoly.Separable)
    (hcover : IsUnitEquationCoverBound (AlgebraicClosure ℚ)
      fun m s ↦ ⌊exp ((5 * m : ℝ) ^ (3 * m) * (s + 1))⌋₊) :
    {n : ℕ | u n = 0}.encard ≤ ⌊exp ((6 * E.order : ℝ) ^ (3 * E.order))⌋₊ := by
  obtain ⟨T, hT, heq⟩ :=
    hu.exists_finset_setOf_eq_zero_eq_biUnion_modEq_of_subspaceCover hsep
      hnd.coeff_zero_ne_zero hcover
  have hfinite : {n : ℕ | u n = 0}.Finite := by
    apply hnd.finite_setOf_eq_zero <;> assumption
  obtain ⟨M, hM⟩ := hfinite.bddAbove
  -- A residue class with positive modulus contains an index beyond the upper bound on zeros.
  have hmod (p : ℕ × ℕ) (hp : p ∈ T) : p.2 = 0 := by
    by_contra hpos
    let n := p.1 + (M + 1) * p.2
    have hn : n ≡ p.1 [MOD p.2] :=
      Nat.modEq_add_mul_modulus_iff.mp Nat.ModEq.rfl
    have hz : n ∈ {n : ℕ | u n = 0} := by
      rw [heq]
      exact Set.mem_biUnion hp hn
    have hlt : M < n := calc
      M < M + 1 := Nat.lt_succ_self _
      _ ≤ (M + 1) * p.2 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hpos)
      _ ≤ n := Nat.le_add_left _ _
    exact (not_lt_of_ge (hM hz)) hlt
  have hsub : {n : ℕ | u n = 0} ⊆ Prod.fst '' (T : Set (ℕ × ℕ)) := by
    rw [heq]
    refine Set.iUnion₂_subset fun p hp n hn ↦ ⟨p, hp, ?_⟩
    exact (Nat.modEq_zero_iff.mp ((hmod p hp) ▸ hn)).symm
  refine (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans ?_)
  simpa only [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] using hT

end LinearRecurrence
