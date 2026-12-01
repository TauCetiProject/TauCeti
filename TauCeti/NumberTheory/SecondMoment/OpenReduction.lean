/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SingularMinor

/-!
# The mass of non-open frame reductions

The second moment of translated Bessel periods is a nonnegative function of positive type.
At a chosen split place, a reduction is open if the proper leading principal minors of the
matrix of pairings of the two frames are all nonzero. We bound the mass of reductions failing
this test using bounds for stabilisers of vectors in the two frames (one in the dual action).
Being non-open at every chosen place in particular forces failure at this one place.
The rank budget holds, for example, when the ambient rank is at most `k + 2 * n` and
`44 * n ≤ k`, where `n` is the frame length.

The estimates are from `New.Filling.sum_leadingMinor_eq_zero_le` and
`New.Filling.sum_not_isOpenElement_le` in `New/Spanning/Unfolding/MomentBounds.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`. The finite-field input is
`TauCeti.PositiveType.card_mul_sum_det_submatrix_eq_zero_le`.
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace TauCeti.PositiveType

variable {G F ι H : Type*} [Group G] [Fintype G] [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- At scale `b`, the mass on which the leading minor of order `l < n` is singular is at most
`3 / b^10` times the total mass. Here `b^10 ≤ #F ≤ b^11`, and the rank budget
`11 * (2 * l + #ι) ≤ 12 * k` pays for the finite-field factor using the stabiliser share
`(b ^ (6 * k))⁻¹`. -/
theorem sum_leading_minor_eq_zero_le {n : ℕ} (π : G →* GL ι F) (A₀ A₁ : Matrix ι (Fin n) F)
    (l : Fin n) {Θ : G → ℝ} (hΘ : ∀ s, 0 ≤ Θ s) {u : G → H}
    (hu : ∀ a c, ⟪u a, u c⟫_ℂ = Θ (a⁻¹ * c)) {b : ℝ} {k : ℕ}
    (hq₀ : b ^ 10 ≤ Fintype.card F) (hq₁ : (Fintype.card F : ℝ) ≤ b ^ 11)
    (hrank : 11 * (2 * (l : ℕ) + Fintype.card ι) ≤ 12 * k)
    (hfix₀ : ∀ v : Fin n → F, v ≠ 0 →
      ∑ s with (π s : Matrix ι ι F) *ᵥ (A₀ *ᵥ v) = A₀ *ᵥ v, Θ s ≤
        (b ^ (6 * k))⁻¹ * ∑ s, Θ s)
    (hfix₁ : ∀ v : Fin n → F, v ≠ 0 →
      ∑ s with (A₁ *ᵥ v) ᵥ* (π s : Matrix ι ι F) = A₁ *ᵥ v, Θ s ≤
        (b ^ (6 * k))⁻¹ * ∑ s, Θ s) :
    ∑ s with ((A₁ᵀ * (π s : Matrix ι ι F) * A₀).submatrix
        (Fin.castLE l.isLt.le) (Fin.castLE l.isLt.le)).det = 0, Θ s ≤ 3 / b ^ 10 * ∑ s, Θ s := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hodd : Odd (11 : ℕ) := by decide
  have hb₀ : 0 < b := hodd.pow_pos_iff.mp ((zero_lt_one.trans hq).trans_le hq₁)
  have hb : 1 ≤ b := le_of_pow_le_pow_left₀ (n := 11) (by decide) hb₀.le
    (by simpa using hq.le.trans hq₁)
  have hM : 0 ≤ ∑ s, Θ s := sum_nonneg fun s _ ↦ hΘ s
  have hfactor : (Fintype.card F : ℝ) ^ (l : ℕ) * √((Fintype.card F : ℝ) ^ Fintype.card ι) ≤
      b ^ (6 * k) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      _ = (Fintype.card F : ℝ) ^ (2 * (l : ℕ) + Fintype.card ι) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (l : ℕ) 2, ← pow_add]
      _ ≤ (b ^ 11) ^ (2 * (l : ℕ) + Fintype.card ι) := by gcongr
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hb (by omega)
  have hminor := card_mul_sum_det_submatrix_eq_zero_le π A₀ A₁ (Fin.castLEEmb l.isLt.le)
    hΘ hu (Y := (b ^ (6 * k))⁻¹ * ∑ s, Θ s) (by positivity) hfix₀ hfix₁
  simp only [Fintype.card_fin, Fin.coe_castLEEmb] at hminor
  have hcost : b ^ (6 * k) * ((b ^ (6 * k))⁻¹ * ∑ s, Θ s) = ∑ s, Θ s := by
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hcost_le := mul_le_mul_of_nonneg_right hfactor
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg hb₀.le (6 * k))) hM)
  rw [hcost] at hcost_le
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb₀ _), mul_comm]
  exact (mul_le_mul_of_nonneg_right hq₀ (sum_nonneg fun s _ ↦ hΘ s)).trans
    (hminor.trans (by linarith only [hcost_le]))

open scoped Classical in
/-- A set of reductions each having a singular proper leading minor at the chosen place has
mass at most `b⁻⁴` times the total, provided `3n ≤ b^6`. This applies in particular to
the reductions that are not open at any place, or any subset of them. -/
theorem sum_le_of_exists_leading_minor_eq_zero {n : ℕ} (π : G →* GL ι F)
    (A₀ A₁ : Matrix ι (Fin n) F) {Θ : G → ℝ} (hΘ : ∀ s, 0 ≤ Θ s) {u : G → H}
    (hu : ∀ a c, ⟪u a, u c⟫_ℂ = Θ (a⁻¹ * c)) {b : ℝ} {k : ℕ}
    (hn : 3 * (n : ℝ) ≤ b ^ 6)
    (hq₀ : b ^ 10 ≤ Fintype.card F) (hq₁ : (Fintype.card F : ℝ) ≤ b ^ 11)
    (hrank : 11 * (2 * n + Fintype.card ι) ≤ 12 * k)
    (hfix₀ : ∀ v : Fin n → F, v ≠ 0 →
      ∑ s with (π s : Matrix ι ι F) *ᵥ (A₀ *ᵥ v) = A₀ *ᵥ v, Θ s ≤
        (b ^ (6 * k))⁻¹ * ∑ s, Θ s)
    (hfix₁ : ∀ v : Fin n → F, v ≠ 0 →
      ∑ s with (A₁ *ᵥ v) ᵥ* (π s : Matrix ι ι F) = A₁ *ᵥ v, Θ s ≤
        (b ^ (6 * k))⁻¹ * ∑ s, Θ s)
    (B : Finset G) (hB : ∀ s ∈ B, ∃ l : Fin n, ((A₁ᵀ * (π s : Matrix ι ι F) * A₀).submatrix
        (Fin.castLE l.isLt.le) (Fin.castLE l.isLt.le)).det = 0) :
    ∑ s ∈ B, Θ s ≤ (b ^ 4)⁻¹ * ∑ s, Θ s := by
  let bad (l : Fin n) (s : G) : Prop := ((A₁ᵀ * (π s : Matrix ι ι F) * A₀).submatrix
    (Fin.castLE l.isLt.le) (Fin.castLE l.isLt.le)).det = 0
  have hminor (l : Fin n) : ∑ s with bad l s, Θ s ≤ 3 / b ^ 10 * ∑ s, Θ s :=
    sum_leading_minor_eq_zero_le π A₀ A₁ l hΘ hu hq₀ hq₁ (by omega) hfix₀ hfix₁
  -- Charge every bad reduction at least once, even when several minors vanish.
  have hcover : ∑ s ∈ B, Θ s ≤ ∑ l : Fin n, ∑ s with bad l s, Θ s := by
    simp only [sum_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ s ∈ B, ∑ l : Fin n, if bad l s then Θ s else 0 := by
        refine sum_le_sum fun s hs ↦ ?_
        obtain ⟨l, hl⟩ := hB s hs
        have hl' : bad l s := hl
        simpa only [ite_eq_left hl'] using
          (single_le_sum (f := fun l ↦ if bad l s then Θ s else 0)
            (fun _ _ ↦ ite_nonneg (hΘ s) le_rfl) (mem_univ l))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ B)
        (fun s _ _ ↦ sum_nonneg fun _ _ ↦ ite_nonneg (hΘ s) le_rfl)
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hodd : Odd (11 : ℕ) := by decide
  have hb₀ := hodd.pow_pos_iff.mp (hq.trans_le hq₁)
  have hsmall : (n : ℝ) * (3 / b ^ 10) ≤ (b ^ 4)⁻¹ := by
    calc
      _ = (3 * (n : ℝ)) / b ^ 10 := by ring
      _ ≤ b ^ 6 / b ^ 10 := div_le_div_of_nonneg_right hn (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ ∑ l : Fin n, ∑ s with bad l s, Θ s := hcover
    _ ≤ ∑ _l : Fin n, 3 / b ^ 10 * ∑ s, Θ s := sum_le_sum fun l _ ↦ hminor l
    _ = (n * (3 / b ^ 10)) * ∑ s, Θ s := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (sum_nonneg fun s _ ↦ hΘ s)

end TauCeti.PositiveType
