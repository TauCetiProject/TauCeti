/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Round
import TauCeti.Data.Rat.Cast.Order

/-!
# Irrationality from small integer linear forms

For a rational number `r`, every nonzero value of `x - r y` at integer arguments has absolute
value at least `1 / r.den`. Thus arbitrarily small nonzero errors certify irrationality.
The same separation bound forces simultaneous approximations to a finite family of rationals
to be exact once all the errors are sufficiently small. For irrational `θ`,
`Irrational.eventually_forall_lt_of_abs_mul_sub_le` shows that sufficiently small errors
`|q θ - p|` force positive denominators to exceed any prescribed bound.

## References

* J.-H. Evertse, *Diophantine Approximation* (2019), Chapter 1, Lemma 1.9, p. 6.
-/

public section

open Filter Topology

/-- For an irrational number, sufficiently small linear errors force every positive
denominator to exceed `N`. -/
theorem Irrational.eventually_forall_lt_of_abs_mul_sub_le {θ : ℝ} (hθ : Irrational θ) (N : ℕ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q : ℕ, 0 < q → ∀ p : ℤ, |(q : ℝ) * θ - p| ≤ ε → N < q := by
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k ∈ Finset.Icc 1 N,
      ε < |k * θ - round (k * θ)| := by
    refine (eventually_all_finset _).mpr fun k hk ↦ gt_mem_nhds ?_
    exact abs_pos.mpr <| sub_ne_zero.mpr <|
      (hθ.natCast_mul (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)).ne_int _
  refine hsmall.mono fun ε hε q hq p hp ↦ ?_
  by_contra! h
  exact (hε q (Finset.mem_Icc.mpr ⟨hq, h⟩)).not_ge ((round_le _ p).trans hp)

/-- **Irrationality criterion.** If the errors `|x - α y|` of integer approximations tend to
zero and are frequently nonzero, then `α` is irrational. In particular this applies to
positive denominators with `x / y ≠ α`. -/
theorem TauCeti.irrational_of_tendsto_abs_sub_mul {ι : Type*} {l : Filter ι} {α : ℝ}
    {x y : ι → ℤ} (h : Tendsto (fun i ↦ |(x i : ℝ) - α * y i|) l (𝓝 0))
    (hne : ∃ᶠ i in l, (x i : ℝ) ≠ α * y i) : Irrational α := by
  by_contra hrat
  obtain ⟨r, rfl⟩ := exists_rat_of_not_irrational hrat
  have hpos : 0 < (r.den : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr r.den_pos)
  obtain ⟨i, hi, hlt⟩ := (hne.and_eventually (h.eventually (gt_mem_nhds hpos))).exists
  exact hlt.not_ge (r.inv_den_le_abs_sub_mul hi)
