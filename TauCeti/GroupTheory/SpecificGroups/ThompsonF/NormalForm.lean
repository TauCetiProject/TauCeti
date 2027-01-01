/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Generators
public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Relations
import TauCeti.GroupTheory.SpecificGroups.ThompsonF.EndpointSlope
import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Generation

/-!
# The normal form of elements of Thompson's group `F`

Every element of Thompson's group `F` is
`x 0 ^ b₀ * ⋯ * x n ^ bₙ * (x n)⁻¹ ^ aₙ * ⋯ * (x 0)⁻¹ ^ a₀` for exponents `aᵢ, bᵢ` such that,
whenever `aᵢ` and `bᵢ` are both nonzero, `aᵢ₊₁` or `bᵢ₊₁` is nonzero. We prove that these *normal*
exponents are unique.

Existence holds for every sequence that satisfies the relations between the generators. For
uniqueness we use the shift, whose image consists of the elements that are the identity on
`[0, 1/2]`. The product of the factors of index at least `1` is in the image of the shift, so the
slope at `0` determines `a₀ - b₀`, and normality excludes that two normal expressions have different
`b₀`: otherwise `x 0 ^ d * f * (x 0)⁻¹ ^ d` would be in the image of the shift for some `d > 0` and
some `f` in the image of the shift with normal exponents of index at least `1`, not both zero at the
index `1`. But then `f` is in the image of the square of the shift, and one concludes by induction.

## Main results

* `TauCeti.ThompsonF.existsUnique_isNormal`: every element of `F` is
  `prodPow x b * (prodPow x a)⁻¹` for exactly one pair of normal exponents `(b, a)`.
* `TauCeti.ThompsonF.existsUnique_normalForm`: the same statement for elements other than `1`,
  with products over `0, …, n`, where exactly one of `aₙ` and `bₙ` is nonzero.
* `TauCeti.ThompsonF.SatisfiesRelations.injective_of_map_eq_x`: a homomorphism to `F` that sends a
  generating sequence satisfying the relations to the generators `x n` is injective.

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, Corollary-Definition 2.7.
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), Exercises 19–25.
-/

public section

open Multiplicative

namespace TauCeti

namespace ThompsonF

/-- The generators of Thompson's group `F` satisfy its relations. -/
theorem satisfiesRelations_x : SatisfiesRelations x :=
  satisfiesRelations_iff.2 fun _ _ hkn ↦ inv_x_mul_x_mul_x hkn

/-! ### Uniqueness of the normal form -/

/-- The first factors of an expression by the generators; the others give a shift. -/
private theorem prodPow_x_mul_inv_eq (b a : ℕ →₀ ℕ) :
    prodPow x b * (prodPow x a)⁻¹ =
      x 0 ^ b 0 * shift (prodPow x b.natTail * (prodPow x a.natTail)⁻¹) * (x 0 ^ a 0)⁻¹ := by
  rw [prodPow_eq_pow_mul x b, prodPow_eq_pow_mul x a, map_mul, map_inv, map_prodPow, map_prodPow]
  simp [mul_assoc]

/-- The slope at `0` of `x 0 ^ k * shift f * (x 0 ^ l)⁻¹` is `2 ^ (l - k)`. -/
private theorem logSlopeZero_pow_mul_shift_mul (f : ThompsonF) (k l : ℕ) :
    logSlopeZero (x 0 ^ k * shift f * (x 0 ^ l)⁻¹) = ofAdd ((l : ℤ) - k) := by
  simp only [map_mul, map_pow, map_inv, logSlopeZero_shift, logSlopeZero_x_zero, mul_one,
    ← ofAdd_nsmul, ← ofAdd_neg, ← ofAdd_add]
  simp [sub_eq_neg_add]

/-- The slope at `0` of `x 0 ^ b 0 * x 1 ^ b 1 * ⋯ * (x 0 ^ a 0 * x 1 ^ a 1 * ⋯)⁻¹` is
`2 ^ (a 0 - b 0)`. -/
private theorem logSlopeZero_prodPow_mul_inv (b a : ℕ →₀ ℕ) :
    logSlopeZero (prodPow x b * (prodPow x a)⁻¹) = ofAdd ((a 0 : ℤ) - b 0) := by
  rw [prodPow_x_mul_inv_eq, logSlopeZero_pow_mul_shift_mul]

/-- Conjugating a shift by `x 0 ^ n` shifts it `n` more times. -/
private theorem inv_x_zero_pow_mul_shift_mul (f : ThompsonF) (n : ℕ) :
    (x 0 ^ n)⁻¹ * shift f * x 0 ^ n = shift (shift^[n] f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← inv_x_zero_mul_shift_mul_x_zero, ← ih, pow_succ]
    group

/-- If an element with normal exponents is a shift, then the exponents of `x 0` vanish. -/
private theorem IsNormal.eq_zero_of_mem_range_shift {b a : ℕ →₀ ℕ} (hba : IsNormal b a)
    (h : prodPow x b * (prodPow x a)⁻¹ ∈ shift.range) : b 0 = 0 ∧ a 0 = 0 := by
  have hslope {b a : ℕ →₀ ℕ} (h : prodPow x b * (prodPow x a)⁻¹ ∈ shift.range) : a 0 = b 0 := by
    obtain ⟨g, hg⟩ := h
    have := congrArg logSlopeZero hg
    rw [logSlopeZero_shift, logSlopeZero_prodPow_mul_inv, ← ofAdd_zero,
      ofAdd.injective.eq_iff] at this
    omega
  suffices b 0 = 0 from ⟨this, (hslope h).trans this⟩
  obtain ⟨n, hn⟩ := b.exists_forall_le_eq_zero
  induction n generalizing b a with
  | zero => exact hn 0 le_rfl
  | succ n ih =>
    have hab := hslope h
    obtain ⟨g, hg⟩ := h
    rw [prodPow_x_mul_inv_eq] at hg
    rw [isNormal_iff_natTail] at hba
    by_contra hb
    -- The remaining factors form a shift as well, so the exponents of `x 1` vanish.
    have hmem : prodPow x b.natTail * (prodPow x a.natTail)⁻¹ ∈ shift.range := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hb
      refine ⟨shift^[m] g, shift_injective ?_⟩
      rw [← Function.iterate_succ_apply' shift, ← hm,
        ← inv_x_zero_pow_mul_shift_mul, hg, hab]
      group
    have hb₁ := ih hba.2 hmem fun i hi ↦ by simpa using hn (i + 1) (by omega)
    have ha₁ := (hslope hmem).trans hb₁
    simp only [Finsupp.natTail_apply, Nat.zero_add] at hb₁ ha₁
    exact (hba.1 hb (hab ▸ hb)).elim (· hb₁) (· ha₁)

/-- Equal expressions with normal exponents have the same exponents of `x 0`. -/
private theorem IsNormal.apply_zero_eq {b a b' a' : ℕ →₀ ℕ} (h : IsNormal b a)
    (h' : IsNormal b' a')
    (heq : prodPow x b * (prodPow x a)⁻¹ = prodPow x b' * (prodPow x a')⁻¹) :
    b 0 = b' 0 ∧ a 0 = a' 0 := by
  wlog hle : b 0 ≤ b' 0 generalizing b a b' a'
  · exact (this h' h heq.symm (le_of_not_ge hle)).imp Eq.symm Eq.symm
  have h₀ := congrArg logSlopeZero heq
  rw [logSlopeZero_prodPow_mul_inv, logSlopeZero_prodPow_mul_inv, ofAdd.injective.eq_iff] at h₀
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hd' : a' 0 = a 0 + d := by omega
  -- After cancelling powers of `x 0`, the left side is a shift and the right side is normal, with
  -- exponents `d` and `d` of `x 0`.
  have hce : IsNormal (.natCons d b'.natTail) (.natCons d a'.natTail) := by
    rw [isNormal_iff_natTail] at h'
    refine isNormal_natCons.2 ⟨fun _ _ ↦ ?_, h'.2⟩
    simpa using h'.1 (by omega) (by omega)
  have := (hce.eq_zero_of_mem_range_shift ⟨prodPow x b.natTail * (prodPow x a.natTail)⁻¹, ?_⟩).1
  · rw [Finsupp.natCons_zero] at this
    omega
  · rw [prodPow_x_mul_inv_eq (.natCons _ _)]
    simp only [Finsupp.natCons_zero, Finsupp.natTail_natCons]
    rw [prodPow_x_mul_inv_eq b, prodPow_x_mul_inv_eq b', hd, hd', pow_add, pow_add] at heq
    rw [mul_assoc, ← eq_inv_mul_iff_mul_eq] at heq
    rw [← mul_left_inj (x 0 ^ a 0)⁻¹, heq]
    group

/-- **Uniqueness of the normal form.** If two expressions by the generators `x n` of Thompson's
group `F` with normal exponents are equal, then they have the same exponents. -/
theorem IsNormal.eq_and_eq {b a b' a' : ℕ →₀ ℕ} (h : IsNormal b a) (h' : IsNormal b' a')
    (heq : prodPow x b * (prodPow x a)⁻¹ = prodPow x b' * (prodPow x a')⁻¹) :
    b = b' ∧ a = a' := by
  suffices ∀ i, b i = b' i ∧ a i = a' i from
    ⟨Finsupp.ext fun i ↦ (this i).1, Finsupp.ext fun i ↦ (this i).2⟩
  intro i
  have h₀ := h.apply_zero_eq h' heq
  induction i generalizing b a b' a' with
  | zero => exact h₀
  | succ i ih =>
    have htail : prodPow x b.natTail * (prodPow x a.natTail)⁻¹ =
        prodPow x b'.natTail * (prodPow x a'.natTail)⁻¹ := by
      rw [prodPow_x_mul_inv_eq b, prodPow_x_mul_inv_eq b', h₀.1, h₀.2] at heq
      exact shift_injective (mul_left_cancel (mul_right_cancel heq))
    have ht := (isNormal_iff_natTail.1 h).2
    have ht' := (isNormal_iff_natTail.1 h').2
    simpa using ih ht ht' htail (ht.apply_zero_eq ht' htail)

/-- **The normal form.** Every element of Thompson's group `F` is
`x 0 ^ b 0 * x 1 ^ b 1 * ⋯ * (x 0 ^ a 0 * x 1 ^ a 1 * ⋯)⁻¹` for exactly one pair `(b, a)` of
finitely supported exponents such that, whenever `b i` and `a i` are both nonzero, `b (i + 1)` or
`a (i + 1)` is nonzero. -/
theorem existsUnique_isNormal (f : ThompsonF) :
    ∃! p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ), IsNormal p.1 p.2 ∧ prodPow x p.1 * (prodPow x p.2)⁻¹ = f := by
  obtain ⟨b, a, hba, h⟩ := satisfiesRelations_x.exists_isNormal_of_mem_closure (g := f)
    (closure_range_x_eq_top ▸ Subgroup.mem_top f)
  refine ⟨(b, a), ⟨hba, h⟩, fun q hq ↦ ?_⟩
  exact Prod.ext_iff.2 (hq.1.eq_and_eq hba (hq.2.trans h.symm))

/-- An expression with normal exponents is the identity only if all exponents vanish. -/
theorem IsNormal.prodPow_mul_inv_eq_one_iff {b a : ℕ →₀ ℕ} (h : IsNormal b a) :
    prodPow x b * (prodPow x a)⁻¹ = 1 ↔ b = 0 ∧ a = 0 :=
  ⟨fun h₁ ↦ h.eq_and_eq (isNormal_zero_left 0) (by simpa using h₁), by rintro ⟨rfl, rfl⟩; simp⟩

/-- A homomorphism to Thompson's group `F` is injective if it sends a generating sequence that
satisfies the relations of `F` to the generators `x n`. -/
theorem SatisfiesRelations.injective_of_map_eq_x {G : Type*} [Group G] {y : ℕ → G}
    (hy : SatisfiesRelations y) (hgen : Subgroup.closure (Set.range y) = ⊤) (φ : G →* ThompsonF)
    (hφ : ∀ n, φ (y n) = x n) : Function.Injective φ := by
  refine (injective_iff_map_eq_one φ).2 fun g hg ↦ ?_
  obtain ⟨b, a, hba, rfl⟩ := hy.exists_isNormal_of_mem_closure (hgen ▸ Subgroup.mem_top g)
  rw [map_mul, map_inv, map_prodPow, map_prodPow, funext hφ, hba.prodPow_mul_inv_eq_one_iff] at hg
  simp [hg.1, hg.2]

/-- **The normal form of a nontrivial element.** Every element of Thompson's group `F` other than
`1` is `x 0 ^ b 0 * ⋯ * x n ^ b n * (x n)⁻¹ ^ a n * ⋯ * (x 0)⁻¹ ^ a 0` in exactly one way such that
exactly one of `b n` and `a n` is nonzero and, whenever `b i` and `a i` are both nonzero,
`b (i + 1)` or `a (i + 1)` is nonzero. Here `b` and `a` are functions on `ℕ` that vanish after
`n`. -/
theorem existsUnique_normalForm {f : ThompsonF} (hf : f ≠ 1) :
    ∃! p : ℕ × (ℕ →₀ ℕ) × (ℕ →₀ ℕ), (∀ i, p.1 < i → p.2.1 i = 0 ∧ p.2.2 i = 0) ∧
      Xor (p.2.1 p.1 ≠ 0) (p.2.2 p.1 ≠ 0) ∧ IsNormal p.2.1 p.2.2 ∧
      ((List.range (p.1 + 1)).map fun i ↦ x i ^ p.2.1 i).prod *
        ((List.range (p.1 + 1)).reverse.map fun i ↦ (x i)⁻¹ ^ p.2.2 i).prod = f := by
  have hprod {n : ℕ} {b a : ℕ →₀ ℕ} (h : ∀ i, n < i → b i = 0 ∧ a i = 0) :
      ((List.range (n + 1)).map fun i ↦ x i ^ b i).prod *
        ((List.range (n + 1)).reverse.map fun i ↦ (x i)⁻¹ ^ a i).prod =
          prodPow x b * (prodPow x a)⁻¹ := by
    rw [prodPow_eq_prod_range x fun i hi ↦ (h i hi).1,
      prodPow_eq_prod_range x fun i hi ↦ (h i hi).2, List.prod_inv_reverse, List.map_reverse,
      List.map_map]
    simp [Function.comp_def]
  obtain ⟨⟨b, a⟩, ⟨hba, h⟩, huniq⟩ := existsUnique_isNormal f
  dsimp only at hba h
  have hne : (b.support ∪ a.support).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.union_eq_empty, Finsupp.support_eq_empty,
      Finsupp.support_eq_empty, ← hba.prodPow_mul_inv_eq_one_iff, h]
    exact hf
  have hvan (i : ℕ) (hi : (b.support ∪ a.support).max' hne < i) : b i = 0 ∧ a i = 0 := by
    simpa using fun h ↦ hi.not_ge (Finset.le_max' _ i h)
  have hmax := Finset.max'_mem _ hne
  set n := (b.support ∪ a.support).max' hne
  simp only [Finset.mem_union, Finsupp.mem_support_iff] at hmax
  refine ⟨(n, b, a), ⟨hvan, ?_, hba, (hprod hvan).trans h⟩, ?_⟩
  · have := isNormal_iff.1 hba n
    have := hvan (n + 1) n.lt_succ_self
    simp only [xor_iff_or_and_not_and]
    tauto
  · rintro ⟨m, c, d⟩ ⟨hvan', hxor, hcd, h'⟩
    dsimp only at hvan' hxor hcd h'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (huniq (c, d) ⟨hcd, (hprod hvan').symm.trans h'⟩)
    have hmn : m = n := by
      by_contra hmn
      rcases Nat.lt_or_gt_of_ne hmn with hlt | hlt
      · have := hvan' n hlt
        tauto
      · have := hvan m hlt
        simp [this.1, this.2] at hxor
    rw [hmn]

end ThompsonF

end TauCeti
