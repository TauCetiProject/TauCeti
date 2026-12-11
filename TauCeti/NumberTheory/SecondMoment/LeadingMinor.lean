/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SingularMinor
import TauCeti.Algebra.Order.BigOperators.Sum.Union

/-!
# Mass bounds for vanishing leading minors in the second moment

For a matrix representation over a finite field, consider the matrices of pairings between a
fixed frame and the translates of another frame. Under a nonnegative weight of positive type,
small stabilizer masses for the column and dual row actions give a small mass for the elements
at which any proper leading principal minor of the pairing matrix vanishes. This allows one
to discard the complement of the locus where all those minors are invertible before estimating
a second moment.

The bounds are those of `New.Filling.sum_leadingMinor_eq_zero_le` and
`New.Filling.sum_not_isOpenElement_le` in [grh-lean, MomentBounds.lean][source]. The proof uses
the singular-minor inequality on each truncated pair of frames, and needs only one place to
bound the locus where the test fails at every place.

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace TauCeti.SecondMoment

private theorem one_le_of_card_le_pow_eleven {F : Type*} [Nonempty F] [Fintype F] {b : ℝ}
    (h : (Fintype.card F : ℝ) ≤ b ^ 11) : 1 ≤ b := by
  have hq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  exact (Odd.pow_le_pow (by decide : Odd 11)).mp (by simpa only [one_pow] using hq.trans h)

/-- The elements where the leading principal minor of order `l` vanishes carry at most
`3 / b^10` of the total mass. This assumes a field size between `b^10` and `b^11`, the rank
budget `hr`, and a nonnegative weight `Θ` of positive type (witnessed by `hu`). For every
nonzero coefficient vector `v`, each of the column and dual row stabilizers in `hcol` and
`hrow` must carry at most `1 / b^(6*k)` of the total mass.
The rank budget `hr` holds when `Fintype.card ι = k + 2*n - 1` and `44*n ≤ k`. -/
theorem sum_det_submatrix_castLE_eq_zero_le {G F ι H : Type*} [Group G] [Fintype G]
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n k l : ℕ} (π : G →* GL ι F) (A B : Matrix ι (Fin n) F)
    (hl : l ≤ n) (hr : 11 * (2 * l + Fintype.card ι) ≤ 12 * k) {b : ℝ}
    (hq₁ : b ^ 10 ≤ Fintype.card F) (hq₂ : (Fintype.card F : ℝ) ≤ b ^ 11)
    {Θ : G → ℝ} (hΘ : ∀ s, 0 ≤ Θ s) {u : G → H}
    (hu : ∀ a c, ⟪u a, u c⟫_ℂ = Θ (a⁻¹ * c))
    (hcol : ∀ v, v ≠ 0 → ∑ s with (π s : Matrix ι ι F) *ᵥ (A *ᵥ v) = A *ᵥ v,
      Θ s ≤ (∑ s, Θ s) / b ^ (6 * k))
    (hrow : ∀ v, v ≠ 0 → ∑ s with (B *ᵥ v) ᵥ* (π s : Matrix ι ι F) = B *ᵥ v,
      Θ s ≤ (∑ s, Θ s) / b ^ (6 * k)) :
    ∑ s with ((Bᵀ * (π s : Matrix ι ι F) * A).submatrix
        (Fin.castLE hl) (Fin.castLE hl)).det = 0, Θ s ≤ (3 / b ^ 10) * ∑ s, Θ s := by
  classical
  have hm : 0 ≤ ∑ s, Θ s := sum_nonneg fun s _ ↦ hΘ s
  have hb : 1 ≤ b := one_le_of_card_le_pow_eleven hq₂
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have h := PositiveType.card_mul_sum_det_submatrix_eq_zero_le π A B
    ⟨Fin.castLE hl, Fin.castLE_injective hl⟩ hΘ hu (div_nonneg hm (by positivity)) hcol hrow
  simp only [Function.Embedding.coeFn_mk, Fintype.card_fin] at h
  -- Squaring reduces the field-size estimate to the natural-number rank budget.
  have herr : (Fintype.card F : ℝ) ^ l * √((Fintype.card F : ℝ) ^ Fintype.card ι) ≤
      b ^ (6 * k) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    calc
      _ = (Fintype.card F : ℝ) ^ (2 * l + Fintype.card ι) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      _ ≤ (b ^ 11) ^ (2 * l + Fintype.card ι) := pow_le_pow_left₀ (Nat.cast_nonneg _) hq₂ _
      _ = b ^ (11 * (2 * l + Fintype.card ι)) := (pow_mul _ _ _).symm
      _ ≤ b ^ (12 * k) := pow_le_pow_right₀ hb hr
      _ = (b ^ (6 * k)) ^ 2 := by ring
  have hterm := mul_le_mul_of_nonneg_right herr (div_nonneg hm (by positivity : 0 ≤ b ^ (6 * k)))
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hbpos.ne')] at hterm
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hbpos 10), mul_comm]
  exact (mul_le_mul_of_nonneg_right hq₁ (sum_nonneg fun s _ ↦ hΘ s)).trans (by linarith)

/-- The elements with at least one vanishing proper leading principal minor carry at most
`b⁻⁴` of the total mass. As in `sum_det_submatrix_castLE_eq_zero_le`, assume the field-size
range, a nonnegative weight of positive type, and both stabilizer mass bounds for every
nonzero coefficient vector. Here the rank budget `hr` is imposed at order `n`, and
`3n ≤ b^6` bounds the sum over the proper minors.
By nonnegativity the same bound holds on any subset of these elements, in particular the
reductions failing the open test at every chosen place. -/
theorem sum_exists_det_submatrix_castLE_eq_zero_le {G F ι H : Type*} [Group G] [Fintype G]
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n k : ℕ} (π : G →* GL ι F) (A B : Matrix ι (Fin n) F)
    (hr : 11 * (2 * n + Fintype.card ι) ≤ 12 * k) {b : ℝ} (hn : 3 * (n : ℝ) ≤ b ^ 6)
    (hq₁ : b ^ 10 ≤ Fintype.card F) (hq₂ : (Fintype.card F : ℝ) ≤ b ^ 11)
    {Θ : G → ℝ} (hΘ : ∀ s, 0 ≤ Θ s) {u : G → H}
    (hu : ∀ a c, ⟪u a, u c⟫_ℂ = Θ (a⁻¹ * c))
    (hcol : ∀ v, v ≠ 0 → ∑ s with (π s : Matrix ι ι F) *ᵥ (A *ᵥ v) = A *ᵥ v,
      Θ s ≤ (∑ s, Θ s) / b ^ (6 * k))
    (hrow : ∀ v, v ≠ 0 → ∑ s with (B *ᵥ v) ᵥ* (π s : Matrix ι ι F) = B *ᵥ v,
      Θ s ≤ (∑ s, Θ s) / b ^ (6 * k)) :
    ∑ s with (∃ l : Fin n, ((Bᵀ * (π s : Matrix ι ι F) * A).submatrix
      (Fin.castLE l.isLt.le) (Fin.castLE l.isLt.le)).det = 0), Θ s ≤ (∑ s, Θ s) / b ^ 4 := by
  classical
  let Z (s : G) := Bᵀ * (π s : Matrix ι ι F) * A
  let bad (l : Fin n) := univ.filter fun s : G ↦
    ((Z s).submatrix (Fin.castLE l.isLt.le) (Fin.castLE l.isLt.le)).det = 0
  have hbpos : 0 < b := zero_lt_one.trans_le (one_le_of_card_le_pow_eleven hq₂)
  have hcoeff : (n : ℝ) * (3 / b ^ 10) ≤ 1 / b ^ 4 := by
    calc
      _ = (3 * (n : ℝ)) / b ^ 10 := by ring
      _ ≤ b ^ 6 / b ^ 10 := div_le_div_of_nonneg_right hn (pow_nonneg hbpos.le _)
      _ = _ := by field_simp
  simpa only [bad, Z, Finset.mem_filter, Finset.mem_univ, true_and] using (calc
    ∑ s ∈ univ.filter (fun s : G ↦ ∃ l : Fin n, s ∈ bad l), Θ s
        ≤ ∑ l : Fin n, ∑ s ∈ bad l, Θ s := by
          have hbad : univ.filter (fun s : G ↦ ∃ l : Fin n, s ∈ bad l) = univ.sup bad := by
            ext s
            simp
          rw [hbad]
          exact Finset.apply_sup_le_sum (f := fun t : Finset G ↦ ∑ s ∈ t, Θ s) sum_empty
            (fun {_ _} ↦ Finset.sum_union_le fun s _ ↦ hΘ s) univ
    _ ≤ ∑ _l : Fin n, (3 / b ^ 10) * ∑ s, Θ s := by
          refine sum_le_sum fun l _ ↦ sum_det_submatrix_castLE_eq_zero_le π A B l.isLt.le ?_
            hq₁ hq₂ hΘ hu hcol hrow
          omega
    _ = ((n : ℝ) * (3 / b ^ 10)) * ∑ s, Θ s := by simp [mul_assoc]
    _ ≤ (∑ s, Θ s) / b ^ 4 := by
          simpa only [one_div_mul_eq_div] using
            mul_le_mul_of_nonneg_right hcoeff (sum_nonneg fun s _ ↦ hΘ s))

end TauCeti.SecondMoment
