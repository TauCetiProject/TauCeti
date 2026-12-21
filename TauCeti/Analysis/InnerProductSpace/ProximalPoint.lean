/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Resolvent
import TauCeti.Analysis.InnerProductSpace.FejerMonotone
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The proximal-point algorithm

Let `Γ ⊆ E × E` be a maximal monotone set in a real Hilbert space with a zero, that is a point
`z` with `(z, 0) ∈ Γ`. The proximal-point algorithm with step sizes `γ n > 0` iterates the
resolvents, `x (n + 1) = J_{γ n Γ} (x n)`, written `resolvent Γ (γ n) (x n)`. When `∑ γ n ^ 2`
diverges, the iterates converge weakly to a zero of `Γ` (`TauCeti.proximalPoint_weakTendsto`).
For the subdifferential of a convex function the resolvent is the proximal map, and the algorithm
is proximal minimization.

Weak convergence of `x` to `z` is convergence of `toWeakSpace ℝ E ∘ x` to `toWeakSpace ℝ E z` in
Mathlib's weak topology `WeakSpace ℝ E`. Strong convergence fails in general in infinite
dimension.

The scaled steps `u n = (γ n)⁻¹ • (x n - x (n + 1))` satisfy `(x (n + 1), u n) ∈ Γ`. Firm
nonexpansiveness of the resolvents makes the iterates Fejér monotone with respect to the zeros of
`Γ`, with `∑ γ n ^ 2 * ‖u n‖ ^ 2` finite, and monotonicity of `Γ` makes `‖u n‖` nonincreasing.
Hence `u n → 0`, and the weak–strong closedness of maximal monotone sets
(`TauCeti.mem_of_maximal_isMonotoneSet_of_tendsto`) puts every weak sequential cluster point of
the iterates among the zeros of `Γ`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Theorem 23.41(i), p. 406.
* R. T. Rockafellar, Monotone operators and the proximal point algorithm, *SIAM J. Control
  Optim.* 14 (1976), 877–898.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Γ : Set (E × E)}

/-- If `(y, v)` and `(y', v')` lie in a monotone set and `y - y' = γ • v'` with `γ > 0`, then
`‖v'‖ ≤ ‖v‖`: along the proximal-point iteration the scaled steps do not grow in norm. -/
private theorem norm_le_of_sub_eq_smul (hΓ : IsMonotoneSet (innerₗ E) Γ) {y y' v v' : E}
    {γ : ℝ} (hγ : 0 < γ) (h : (y, v) ∈ Γ) (h' : (y', v') ∈ Γ) (hy : y - y' = γ • v') :
    ‖v'‖ ≤ ‖v‖ := by
  have hmono := hΓ.nonneg h h'
  simp only [innerₗ_apply_apply, hy, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq] at hmono
  -- Monotonicity gives `‖v'‖ ^ 2 ≤ ⟪v', v⟫ ≤ ‖v'‖ * ‖v‖`.
  have hle : ‖v'‖ ^ 2 ≤ ‖v'‖ * ‖v‖ :=
    (sub_nonneg.1 (nonneg_of_mul_nonneg_right (by rwa [mul_sub]) hγ)).trans
      (real_inner_le_norm v' v)
  nlinarith [norm_nonneg v', norm_nonneg v]

variable [CompleteSpace E]

/-- Each proximal-point step `x (n + 1) = J_{γ n Γ} (x n)` puts
`(x (n + 1), (γ n)⁻¹ • (x n - x (n + 1)))` in `Γ`. -/
private theorem proximalPoint_mem (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ) {γ : ℕ → ℝ}
    (hγ : ∀ n, 0 < γ n) {x : ℕ → E} (hx : ∀ n, x (n + 1) = resolvent Γ (γ n) (x n)) (n : ℕ) :
    (x (n + 1), (γ n)⁻¹ • (x n - x (n + 1))) ∈ Γ := by
  rw [hx n]
  exact resolvent_mem ((resolvent_spec hΓ (hγ n)).1 (x n))

/-- The proximal-point iterates are Fejér monotone with respect to the zeros of `Γ`, and when
`∑ γ n ^ 2` diverges the scaled steps `(γ n)⁻¹ • (x n - x (n + 1))` tend to zero. -/
private theorem proximalPoint_fejer_tendsto (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ)
    (hzer : ∃ z, (z, (0 : E)) ∈ Γ) {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n)
    (hdiv : ¬ Summable fun n ↦ γ n ^ 2) {x : ℕ → E}
    (hx : ∀ n, x (n + 1) = resolvent Γ (γ n) (x n)) :
    (∀ p, (p, (0 : E)) ∈ Γ → ∀ n, ‖x (n + 1) - p‖ ≤ ‖x n - p‖) ∧
      Tendsto (fun n ↦ (γ n)⁻¹ • (x n - x (n + 1))) atTop (𝓝 0) := by
  set u : ℕ → E := fun n ↦ (γ n)⁻¹ • (x n - x (n + 1)) with hu
  have hmem (n : ℕ) : (x (n + 1), u n) ∈ Γ := proximalPoint_mem hΓ hγ hx n
  have hstep (n : ℕ) : x n - x (n + 1) = γ n • u n := by
    simp only [hu, smul_smul, mul_inv_cancel₀ (hγ n).ne', one_smul]
  -- Firm nonexpansiveness at `x n` and at a zero `p`, which the resolvent fixes.
  have hfirm {p : E} (hp : (p, (0 : E)) ∈ Γ) (n : ℕ) :
      ‖x (n + 1) - p‖ ^ 2 + γ n ^ 2 * ‖u n‖ ^ 2 ≤ ‖x n - p‖ ^ 2 := by
    have hJp : resolvent Γ (γ n) p = p := hΓ.prop.resolvent_eq (hγ n) (by simpa using hp)
    have h := FirmlyNonexpansiveOn.iff_norm_sub_sq_add_le.1 (resolvent_spec hΓ (hγ n)).2 (x n)
      (mem_univ _) p (mem_univ _)
    rwa [hJp, ← hx n, sub_self, sub_zero, hstep n, norm_smul, mul_pow,
      Real.norm_of_nonneg (hγ n).le] at h
  refine ⟨fun p hp n ↦ (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_,
    ?_⟩
  · nlinarith [hfirm hp n]
  -- The weighted squared steps are summable, by telescoping at one zero.
  obtain ⟨p, hp⟩ := hzer
  have hsum : Summable fun n ↦ γ n ^ 2 * ‖u n‖ ^ 2 := by
    refine summable_of_sum_range_le (c := ‖x 0 - p‖ ^ 2) (fun n ↦ by positivity) fun n ↦ ?_
    calc ∑ k ∈ Finset.range n, γ k ^ 2 * ‖u k‖ ^ 2
        ≤ ∑ k ∈ Finset.range n, (‖x k - p‖ ^ 2 - ‖x (k + 1) - p‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by linarith [hfirm hp k]
      _ = ‖x 0 - p‖ ^ 2 - ‖x n - p‖ ^ 2 := Finset.sum_range_sub' (fun k ↦ ‖x k - p‖ ^ 2) n
      _ ≤ ‖x 0 - p‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  -- The scaled steps decrease in norm, so they tend to zero.
  have hanti : Antitone fun n ↦ ‖u n‖ ^ 2 := antitone_nat_of_succ_le fun n ↦
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_of_sub_eq_smul hΓ.prop (hγ (n + 1)) (hmem n) (hmem (n + 1)) (hstep (n + 1))) 2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using (hanti.tendsto_zero_of_summable_mul hsum hdiv).sqrt

/-- **The proximal-point algorithm** (Bauschke–Combettes, Theorem 23.41(i)). Let `Γ` be a
maximal monotone set in a real Hilbert space with a zero, and let `γ n > 0` with `∑ γ n ^ 2`
divergent. Then the iterates `x (n + 1) = J_{γ n Γ} (x n)` of the resolvents converge weakly to
a zero of `Γ`. -/
theorem proximalPoint_weakTendsto (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ)
    (hzer : ∃ z, (z, (0 : E)) ∈ Γ) {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n)
    (hdiv : ¬ Summable fun n ↦ γ n ^ 2) {x : ℕ → E}
    (hx : ∀ n, x (n + 1) = resolvent Γ (γ n) (x n)) :
    ∃ z, (z, (0 : E)) ∈ Γ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  obtain ⟨hfej, hu⟩ := proximalPoint_fejer_tendsto hΓ hzer hγ hdiv hx
  -- A weak limit of `x (φ n)` is also one of `x (φ (n + 1))`, which follows the resolvent step
  -- from `x (φ (n + 1) - 1)`; the scaled steps tend to zero, so the limit is a zero of `Γ`.
  have hclu (φ : ℕ → ℕ) (z : E) (hφ : StrictMono φ)
      (hz : Tendsto (fun n ↦ toWeakSpace ℝ E (x (φ n))) atTop (𝓝 (toWeakSpace ℝ E z))) :
      z ∈ {p | (p, (0 : E)) ∈ Γ} := by
    have hle (n : ℕ) : n + 1 ≤ φ (n + 1) := hφ.id_le (n + 1)
    have hidx (n : ℕ) : φ (n + 1) - 1 + 1 = φ (n + 1) := by have := hle n; omega
    have hψ : Tendsto (fun n ↦ φ (n + 1) - 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by have := hle n; omega⟩
    refine mem_of_maximal_isMonotoneSet_of_tendsto hΓ (x := fun n ↦ x (φ (n + 1)))
      (fun n ↦ ?_) ((tendsto_add_atTop_iff_nat 1).2 hz) (hu.comp hψ)
    simpa only [Function.comp_apply, hidx] using proximalPoint_mem hΓ hγ hx (φ (n + 1) - 1)
  obtain ⟨p, hp⟩ := hzer
  exact exists_weakTendsto_of_fejer (C := {p | (p, (0 : E)) ∈ Γ}) ⟨p, hp⟩ hfej hclu

end TauCeti
