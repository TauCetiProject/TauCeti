/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Mixed

import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Integral Weil numbers

Being a Weil `q`-number and being an algebraic integer are independent conditions: `2⁻¹` is a Weil
`2`-number of weight `-2` that is not integral, and `2` is an algebraic integer that is a Weil
`3`-number of no weight. This file proves how the two interact. Let `α` be a Weil `q`-number of
weight `n`.

* The constant coefficient of the minimal polynomial of `α` over `ℚ`, which up to sign is the
  norm of `α` from `ℚ(α)` to `ℚ`, has absolute value `q ^ (n d / 2)` with `d` the degree of `α`.
* If `α` is an algebraic integer, this coefficient is a nonzero integer, so `n ≥ 0`.
* If `α` is an algebraic integer of weight `0`, all its complex conjugates have absolute value `1`,
  so `α` is a root of unity by Kronecker's theorem. Conversely, roots of unity are integral Weil
  numbers of weight `0` relative to every `q > 1`.

For an endomorphism whose characteristic roots are algebraic integers this says that all weights
are nonnegative. This is the numerical input of Deligne's observation that an integral mixed sheaf
has punctual weights `≥ 0`, which is how integrality bounds weights from below.

The file closes with the example `(3 + 4 i) / 5`, a Weil number of weight `0` that is not a root
of unity: integrality cannot be dropped from Kronecker's theorem.

## Main results

* `TauCeti.IsWeilNumber.abs_coeff_zero_minpoly`: the constant coefficient of the minimal
  polynomial of a Weil `q`-number of weight `n` and degree `d` has absolute value `q ^ (n d / 2)`.
* `TauCeti.IsWeilNumber.nonneg_of_isIntegral`: an algebraic integer that is a Weil number has
  nonnegative weight.
* `TauCeti.weilWeight_nonneg_of_isIntegral`: the weight of an algebraic integer is nonnegative.
* `TauCeti.IsWeilNumber.isOfFinOrder_of_isIntegral`: an algebraic integer that is a Weil number of
  weight `0` is a root of unity.
* `TauCeti.isOfFinOrder_iff_isWeilNumber_zero_and_isIntegral`: for `1 < q`, the roots of unity are
  exactly the integral Weil `q`-numbers of weight `0`.
* `TauCeti.nonneg_of_mem_weightMultiset_of_isIntegral`, `TauCeti.IsPure.nonneg_of_isIntegral`: an
  endomorphism whose characteristic roots are algebraic integers has nonnegative weights.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, Remarque (1.2.14) and
  §3.3, (3.3.2).
* L. Kronecker, *Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten*, J. Reine Angew.
  Math. 53 (1857).
-/

public section

open Module Polynomial

open scoped IntermediateField

namespace TauCeti

variable {K : Type*} [Field K] [Algebra ℚ K] {q : ℝ} {n : ℤ} {α : K}

namespace IsWeilNumber

/-- The constant coefficient of the minimal polynomial over `ℚ` of a Weil `q`-number `α` of weight
`n` has absolute value `q ^ (n d / 2)`, where `d` is the degree of `α`. Up to sign this coefficient
is the norm of `α` from `ℚ(α)` to `ℚ`, the product of the complex conjugates of `α`. -/
theorem abs_coeff_zero_minpoly (h : IsWeilNumber q n α) :
    |((minpoly ℚ α).coeff 0 : ℝ)| = q ^ ((n * (minpoly ℚ α).natDegree : ℝ) / 2) := by
  have hm : (minpoly ℚ α).Monic := minpoly.monic h.isIntegral
  have hroots : ((minpoly ℚ α).aroots ℂ).map (‖·‖) =
      Multiset.replicate (minpoly ℚ α).natDegree (q ^ ((n : ℝ) / 2)) := by
    refine Multiset.eq_replicate.mpr ⟨?_, ?_⟩
    · rw [Multiset.card_map, IsAlgClosed.card_aroots_eq_natDegree]
    · simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun z hz ↦ h.norm_eq_of_mem_aroots hz
  -- The constant coefficient, read in `ℂ`.
  have hcoeff : |((minpoly ℚ α).coeff 0 : ℝ)| =
      ‖((minpoly ℚ α).map (algebraMap ℚ ℂ)).coeff 0‖ := by
    simp [coeff_map]
  -- The constant coefficient of a monic split polynomial is, up to sign, the product of its roots.
  have hprod : ‖((minpoly ℚ α).map (algebraMap ℚ ℂ)).coeff 0‖ =
      (((minpoly ℚ α).aroots ℂ).map (‖·‖)).prod := by
    rw [(IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (hm.map _), norm_mul,
      Multiset.norm_prod, aroots_def]
    simp
  rw [hcoeff, hprod, hroots, Multiset.prod_replicate, ← Real.rpow_mul_natCast h.pos.le]
  congr 1
  ring

/-- **Integral Weil numbers have nonnegative weight.** An algebraic integer that is a Weil
`q`-number of weight `n` has `0 ≤ n`. -/
theorem nonneg_of_isIntegral (h : IsWeilNumber q n α) (hα : IsIntegral ℤ α) : 0 ≤ n := by
  -- The constant coefficient of the minimal polynomial is a nonzero integer of absolute value
  -- `q ^ (n d / 2)`, with `q > 1` and `d ≥ 1`.
  set d := (minpoly ℚ α).natDegree
  have hd : 0 < d := minpoly.natDegree_pos h.isIntegral
  -- The constant coefficient is the image of the integer constant coefficient over `ℤ`.
  have hc : (minpoly ℚ α).coeff 0 = (minpoly ℤ α).coeff 0 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα, coeff_map, eq_intCast]
  have hc₀ : (minpoly ℤ α).coeff 0 ≠ 0 := by
    have := minpoly.coeff_zero_ne_zero h.isIntegral h.ne_zero
    rw [hc] at this
    exact_mod_cast this
  have hle : (1 : ℝ) ≤ q ^ ((n * d : ℝ) / 2) := by
    rw [← h.abs_coeff_zero_minpoly, hc, Rat.cast_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc₀
  rw [← Real.rpow_zero q, Real.rpow_le_rpow_left_iff h.one_lt] at hle
  have : (0 : ℝ) ≤ n := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith
  exact_mod_cast this

/-- **Kronecker's theorem for Weil numbers.** An algebraic integer that is a Weil `q`-number of
weight `0`, so that all its complex conjugates have absolute value `1`, is a root of unity. -/
theorem isOfFinOrder_of_isIntegral (h : IsWeilNumber q 0 α) (hα : IsIntegral ℤ α) :
    IsOfFinOrder α := by
  -- Work in the number field `ℚ(α)`, generated by `a`.
  let a := IntermediateField.AdjoinSimple.gen ℚ α
  have ha : IntermediateField.val ℚ⟮α⟯ a = α := IntermediateField.AdjoinSimple.coe_gen ℚ α
  -- `convert` identifies the two `ℚ`-algebra structures on `ℚ⟮α⟯`.
  have : NumberField ℚ⟮α⟯ :=
    { to_finiteDimensional := by
        convert IntermediateField.adjoin.finiteDimensional h.isIntegral
        exact Subsingleton.elim _ _ }
  rw [← ha, isWeilNumber_map_iff] at h
  have haℤ : IsIntegral ℤ a :=
    (isIntegral_int_map_iff (IntermediateField.val ℚ⟮α⟯) Subtype.val_injective).1 (ha.symm ▸ hα)
  obtain ⟨k, hk, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one ℚ⟮α⟯ ℂ haℤ
    fun φ ↦ by simp [h.norm_apply_eq φ]
  rw [← ha]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [← map_pow, hpow, map_one]⟩

end IsWeilNumber

/-- For `1 < q`, the roots of unity are exactly the algebraic integers that are Weil `q`-numbers of
weight `0`. Neither condition on the right can be dropped: `(3 + 4 i) / 5` is a Weil number of
weight `0` that is not integral (see the example at the end of this file), and `2` is an algebraic
integer that is a Weil `4`-number of weight `1`. -/
theorem isOfFinOrder_iff_isWeilNumber_zero_and_isIntegral (hq : 1 < q) :
    IsOfFinOrder α ↔ IsWeilNumber q 0 α ∧ IsIntegral ℤ α := by
  refine ⟨fun h ↦ ⟨?_, h.isIntegral⟩, fun h ↦ h.1.isOfFinOrder_of_isIntegral h.2⟩
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isWeilNumber_of_pow_eq_one hq hk.ne' hpow

/-- The weight `TauCeti.weilWeight q α` of an algebraic integer is nonnegative. This holds also
when `α` is a Weil `q`-number of no weight, whose weight is `0` by convention. -/
theorem weilWeight_nonneg_of_isIntegral (hα : IsIntegral ℤ α) : 0 ≤ weilWeight q α := by
  by_cases h : ∃ n : ℤ, IsWeilNumber q n α
  · obtain ⟨n, hn⟩ := h
    rw [hn.weilWeight_eq]
    exact hn.nonneg_of_isIntegral hα
  · rw [weilWeight_eq_zero_of_not_exists h]

/-! ### Endomorphisms with integral characteristic roots -/

section Endomorphism

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {F : End K V}
  {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]

/-- If every root of the characteristic polynomial of `F` in an algebraically closed field `Ω` is
an algebraic integer, every weight of `F` is nonnegative. -/
theorem nonneg_of_mem_weightMultiset_of_isIntegral
    (hF : ∀ α ∈ F.charpoly.aroots Ω, IsIntegral ℤ α) (hn : n ∈ weightMultiset q F) : 0 ≤ n := by
  -- `Ω` has characteristic zero, as it contains `K`; its `ℚ`-algebra structure is unique.
  have : CharZero K := algebraRat.charZero K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
  rw [weightMultiset_eq_map_aroots Ω, Multiset.mem_map] at hn
  obtain ⟨α, hα, rfl⟩ := hn
  exact weilWeight_nonneg_of_isIntegral (hF α hα)

/-- An endomorphism of a nonzero space that is pure of weight `n` and whose characteristic roots in
an algebraically closed field `Ω` are algebraic integers has `n ≥ 0`. -/
theorem IsPure.nonneg_of_isIntegral [Nontrivial V] (h : IsPure q n F)
    (hF : ∀ α ∈ F.charpoly.aroots Ω, IsIntegral ℤ α) : 0 ≤ n := by
  -- As above, `Ω` has characteristic zero and a unique `ℚ`-algebra structure.
  have : CharZero K := algebraRat.charZero K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
  obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.mp
    ((F.card_aroots_charpoly Ω).symm ▸ finrank_pos)
  exact (h.isWeilNumber_of_mem_aroots hα).nonneg_of_isIntegral (hF α hα)

end Endomorphism

/-! ### Example -/

/-- The complex number `(3 + 4 i) / 5` is a Weil `q`-number of weight `0` for every `q > 1`, but
not a root of unity: it is not an algebraic integer, since its trace `6 / 5` is not an integer. So
the integrality hypothesis of `TauCeti.IsWeilNumber.isOfFinOrder_of_isIntegral` cannot be
dropped. -/
example (hq : 1 < q) :
    IsWeilNumber q 0 ((3 + 4 * Complex.I) / 5) ∧ ¬IsOfFinOrder ((3 + 4 * Complex.I) / 5) := by
  set z : ℂ := (3 + 4 * Complex.I) / 5
  have hz : z ^ 2 - ((6 / 5 : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ) = 0 := by
    apply Complex.ext <;> simp [z, sq] <;> norm_num
  refine ⟨IsWeilNumber.of_aeval_eq_zero (P := X ^ 2 - C (6 / 5 : ℚ) * X + 1) hq ?_ ?_ ?_, ?_⟩
  · intro h0
    simpa using congrArg (eval 0) h0
  · simpa [z] using hz
  · intro w hw
    rw [mem_aroots] at hw
    have hw' : w ^ 2 - ((6 / 5 : ℝ) : ℂ) * w + ((1 : ℝ) : ℂ) = 0 := by simpa using hw.2
    rw [norm_eq_sqrt_of_sq_sub_mul_add_eq_zero (q := 1) (by norm_num) hw']
    simp
  · intro hfin
    have hint : IsIntegral ℤ z := hfin.isIntegral
    -- The trace `z + conj z = 6 / 5` would be an algebraic integer.
    have htr : IsIntegral ℤ (algebraMap ℚ ℂ (6 / 5)) := by
      have hconj : IsIntegral ℤ ((starRingEnd ℂ) z) :=
        (isIntegral_int_map_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 hint
      convert hint.add hconj using 1
      apply Complex.ext <;> simp [z, map_ofNat] <;> norm_num
    rw [isIntegral_int_map_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective,
      IsIntegrallyClosed.isIntegral_iff] at htr
    obtain ⟨y, hy⟩ := htr
    rw [eq_intCast] at hy
    have h0 : (1 : ℚ) < y := by rw [hy]; norm_num
    have h1 : (y : ℚ) < 2 := by rw [hy]; norm_num
    have : (1 : ℤ) < y ∧ y < 2 := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    omega

end TauCeti
