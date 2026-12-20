/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.InnerProductSpace.Resolvent
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.InnerProductSpace.FejerMonotone

/-!
# Weak convergence of the proximal-point algorithm

Let `Γ ⊆ E × E` be a maximal monotone set in a real Hilbert space, with a zero, that is, a point `z`
with `(z, 0) ∈ Γ`. The proximal-point algorithm iterates the resolvents of `Γ`,
`x (n + 1) = J_{γₙΓ} (x n)`. If `∑ γₙ² = ∞`, then `x` converges weakly to a zero of `Γ`.

Each step moves `x n` by `γₙ uₙ` with `uₙ ∈ Γ (x (n + 1))`. The squared distance to a zero drops by
at least `γₙ² ‖uₙ‖²`, so these numbers are summable, and since `∑ γₙ² = ∞`, some `uₙ` is as small
as we like. The least norm of the elements of `Γ (x n)` does not increase along the iteration, so
the weak limits of subsequences are zeros of `Γ`, because the graph of a maximal monotone operator
is closed for the weak topology in the first and the norm topology in the second variable.

## Main results

* `TauCeti.proximalPoint_weakTendsto`: the proximal-point algorithm converges weakly to a zero.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Theorem 23.41(i), p. 406.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Γ : Set (E × E)} {γ : ℝ}

/-- A step of the proximal-point algorithm with parameter `γ ≥ 0` either leaves the point `a`
unchanged, or goes from `a` to a point `b` with `a = b + γ u` for some `u ∈ Γ b`. In the second
case `γ > 0`, or `u = 0` and `b` is the only zero of `Γ`. The second alternative with `γ = 0`
comes from the convention `0⁻¹ = 0` in the definition of the resolvent. -/
private theorem resolvent_step (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ) (hγ : 0 ≤ γ) (a : E) :
    resolvent Γ γ a = a ∨ (0 < γ ∧ (resolvent Γ γ a, γ⁻¹ • (a - resolvent Γ γ a)) ∈ Γ) ∨
      ((resolvent Γ γ a, 0) ∈ Γ ∧ ∀ z, (z, (0 : E)) ∈ Γ → z = resolvent Γ γ a) := by
  rcases hγ.eq_or_lt with rfl | hγ
  · by_cases h : ∃! x, (x, (0 : ℝ)⁻¹ • (a - x)) ∈ Γ
    · refine .inr (.inr ⟨by simpa using resolvent_mem h, fun z hz ↦ ?_⟩)
      exact (resolvent_eq_of_existsUnique h (by simpa using hz)).symm
    · exact .inl (resolvent_eq_self h)
  · exact .inr (.inl ⟨hγ, resolvent_mem ((resolvent_spec hΓ hγ).1 a)⟩)

/-- The squared distance to a zero drops by at least the squared length of the step. -/
private theorem norm_resolvent_sub_sq_add_le (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ)
    (hγ : 0 ≤ γ) (a : E) {z : E} (hz : (z, (0 : E)) ∈ Γ) :
    ‖resolvent Γ γ a - z‖ ^ 2 + ‖a - resolvent Γ γ a‖ ^ 2 ≤ ‖a - z‖ ^ 2 := by
  rcases resolvent_step hΓ hγ a with h | ⟨hγ, h⟩ | ⟨-, h⟩
  · simp [h]
  · set b := resolvent Γ γ a
    have hmono := hΓ.prop.nonneg h hz
    rw [innerₗ_apply_apply, sub_zero, inner_smul_right] at hmono
    have hnonneg : 0 ≤ ⟪b - z, a - b⟫ := nonneg_of_mul_nonneg_right hmono (inv_pos.2 hγ)
    have hsplit := norm_add_sq_real (b - z) (a - b)
    rw [sub_add_sub_comm, add_comm b a, add_sub_add_right_eq_sub] at hsplit
    linarith
  · simp [h z hz]

/-- If some `w ∈ Γ a` has norm at most `r`, the same holds at the next point of the proximal-point
algorithm. -/
private theorem exists_mem_norm_le_resolvent (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ)
    (hγ : 0 ≤ γ) {a : E} {r : ℝ} (h : ∃ w, (a, w) ∈ Γ ∧ ‖w‖ ≤ r) :
    ∃ w, (resolvent Γ γ a, w) ∈ Γ ∧ ‖w‖ ≤ r := by
  obtain ⟨w, hw, hwr⟩ := h
  rcases resolvent_step hΓ hγ a with h | ⟨hγ, h⟩ | ⟨h, -⟩
  · exact ⟨w, h.symm ▸ hw, hwr⟩
  · refine ⟨_, h, le_trans ?_ hwr⟩
    set u := γ⁻¹ • (a - resolvent Γ γ a) with hu
    -- Monotonicity at `(a, w)` and `(b, u)`, where `a - b = γ u`, gives `‖u‖² ≤ ⟪u, w⟫`.
    have hmono := hΓ.prop.nonneg hw h
    have hab : a - resolvent Γ γ a = γ • u := by rw [hu, smul_inv_smul₀ hγ.ne']
    rw [innerₗ_apply_apply, hab, real_inner_smul_left, mul_nonneg_iff_of_pos_left hγ,
      inner_sub_right, real_inner_self_eq_norm_sq] at hmono
    have hcs := real_inner_le_norm u w
    by_contra! hlt
    nlinarith [norm_nonneg w]
  · exact ⟨0, h, norm_zero.trans_le ((norm_nonneg w).trans hwr)⟩

/-- **The proximal-point algorithm converges weakly** (Bauschke–Combettes, Theorem 23.41(i)). Let
`Γ` be a maximal monotone set in a real Hilbert space with a zero, and let `γ n ≥ 0` with
`∑ γ n ^ 2` divergent. Then the sequence `x (n + 1) = J_{γₙΓ} (x n)` converges weakly to a zero of
`Γ`. The classical statement has `γ n > 0`; for `γ n = 0` the step is given by the convention
`0⁻¹ = 0` in the definition of the resolvent. -/
theorem proximalPoint_weakTendsto (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ)
    (hzer : ∃ z, (z, (0 : E)) ∈ Γ) {γ : ℕ → ℝ} (hγ : ∀ n, 0 ≤ γ n)
    (hdiv : ¬ Summable fun n ↦ γ n ^ 2) {x : ℕ → E}
    (hx : ∀ n, x (n + 1) = resolvent Γ (γ n) (x n)) :
    ∃ z, (z, (0 : E)) ∈ Γ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  have hstep {c : E} (hc : (c, (0 : E)) ∈ Γ) (n : ℕ) :
      ‖x (n + 1) - c‖ ^ 2 + ‖x n - x (n + 1)‖ ^ 2 ≤ ‖x n - c‖ ^ 2 :=
    hx n ▸ norm_resolvent_sub_sq_add_le hΓ (hγ n) (x n) hc
  have hfej (c : E) (hc : (c, (0 : E)) ∈ Γ) (n : ℕ) : ‖x (n + 1) - c‖ ≤ ‖x n - c‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [hstep hc n])
  obtain ⟨p, hp⟩ := hzer
  -- The squared lengths of the steps are summable.
  have hsum : Summable fun n ↦ ‖x n - x (n + 1)‖ ^ 2 := by
    refine summable_of_sum_range_le (c := ‖x 0 - p‖ ^ 2) (fun n ↦ sq_nonneg _) fun n ↦ ?_
    calc ∑ k ∈ Finset.range n, ‖x k - x (k + 1)‖ ^ 2
        ≤ ∑ k ∈ Finset.range n, (‖x k - p‖ ^ 2 - ‖x (k + 1) - p‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by linarith [hstep hp k]
      _ = ‖x 0 - p‖ ^ 2 - ‖x n - p‖ ^ 2 := Finset.sum_range_sub' (fun k ↦ ‖x k - p‖ ^ 2) n
      _ ≤ ‖x 0 - p‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  -- Eventually `Γ (x n)` contains elements of norm at most `ε`.
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ w, (x n, w) ∈ Γ ∧ ‖w‖ ≤ ε := by
    obtain ⟨n, hn⟩ : ∃ n, ‖x n - x (n + 1)‖ < γ n * ε := by
      by_contra! h
      refine hdiv ((summable_mul_right_iff (pow_pos hε 2).ne').1 <|
        Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (hγ n) hε.le) (h n) 2
    have hpos : 0 < γ n := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hn) hε.le
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    induction m, hm using Nat.le_induction with
    | base =>
      refine ⟨_, hx n ▸ resolvent_mem ((resolvent_spec hΓ hpos).1 (x n)), ?_⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos]
      exact hn.le
    | succ m _ ih => exact hx m ▸ exists_mem_norm_le_resolvent hΓ (hγ m) ih
  refine exists_weakTendsto_of_fejer (C := {z | (z, (0 : E)) ∈ Γ}) ⟨p, hp⟩ hfej fun φ z hφ hz ↦ ?_
  refine mem_of_tendsto_toWeakSpace_of_frequently_exists_mem hΓ hz (R := ‖x 0 - p‖ + ‖p‖)
    (.of_forall fun n ↦ ?_) fun ε hε ↦ ?_
  · calc ‖x (φ n)‖ ≤ ‖x (φ n) - p‖ + ‖p‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖x 0 - p‖ + ‖p‖ := by
        gcongr
        exact antitone_nat_of_succ_le (f := fun n ↦ ‖x n - p‖) (hfej p hp) (Nat.zero_le _)
  · refine ((hφ.tendsto_atTop.eventually (hsmall (ε / 2) (half_pos hε))).mono ?_).frequently
    rintro n ⟨w, hw, hwε⟩
    exact ⟨w, hw, by rw [sub_zero]; linarith⟩

end TauCeti
