/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Bounded-input bounded-output stability of discrete convolution

A convolution system on an additive group `G` sends an input `x : G → 𝕜` to the output
`h ⋆ x`, `(h ⋆ x) n = ∑' a, h a * x (-a + n)`, for an impulse response `h : G → 𝕜`. It is
**stable** in the bounded-input bounded-output sense when every bounded input gives a convolution
that exists at every point and is bounded. This file proves that, over `ℝ` or `ℂ`, this happens
exactly when `h` is absolutely summable, and that the largest gain `‖(h ⋆ x) n‖` over the inputs
bounded by `1` is then `∑' n, ‖h n‖`.

The condition that the convolution exists cannot be dropped: `h ⋆ x` is a `tsum`, which is `0`
when the family is not summable. For `h` constantly `1` on `ℤ` and any bounded `x`, every value
`(h ⋆ x) n` is either `∑' b, x b` or this junk value `0`, so it is bounded although `h` is not
absolutely summable.

The extremal input is `x m = conj (h (-m)) / ‖h (-m)‖` (and `0` where `h (-m) = 0`), bounded by
`1`: the family whose sum is `(h ⋆ x) 0` is `a ↦ ‖h a‖`.

## Main statements

* `DiscreteConvolution.norm_addRingConvolution_apply_le_mul_tsum`: over a normed ring, if `h` is
  absolutely summable and `‖x m‖ ≤ C` for every `m`, then `‖(h ⋆ x) n‖ ≤ C * ∑' a, ‖h a‖`.
* `DiscreteConvolution.memℓp_infty_addRingConvolution`: convolution with an absolutely summable
  family preserves boundedness.
* `DiscreteConvolution.summable_norm_iff_bounded_convolution`: **bounded-input bounded-output
  stability**. Over `ℝ` or `ℂ`, `h` is absolutely summable if and only if, for every bounded
  `x`, the convolution `h ⋆ x` exists at every point and is bounded.
* `DiscreteConvolution.isGreatest_norm_addRingConvolution`: for absolutely summable `h`, the
  greatest value of `‖(h ⋆ x) n‖` over `n` and the inputs `x` bounded by `1` is `∑' n, ‖h n‖`.

## References

* M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*, Cambridge
  University Press, 2014, Theorem 3.8, p. 208 (version 1.1 of May 2014).
-/

public section

open scoped ENNReal DiscreteConvolution ComplexConjugate

namespace DiscreteConvolution

variable {G : Type*} [AddGroup G]

section NormedRing

/-- If `h` is absolutely summable and `‖x m‖ ≤ C` for every `m`, then every value of the
convolution `h ⋆ x` has norm at most `C * ∑' a, ‖h a‖`. -/
theorem norm_addRingConvolution_apply_le_mul_tsum {R : Type*} [NonUnitalSeminormedRing R]
    {h x : G → R} (hh : Summable fun a ↦ ‖h a‖) {C : ℝ} (hx : ∀ m, ‖x m‖ ≤ C) (n : G) :
    ‖(h ⋆ᵣ₊ x) n‖ ≤ C * ∑' a, ‖h a‖ := by
  rw [addRingConvolution_eq_tsum_neg_add, mul_comm, ← tsum_mul_right]
  exact tsum_of_norm_bounded (hh.mul_right C).hasSum fun a ↦
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hx _) (norm_nonneg _))

/-- Convolution with an absolutely summable family sends bounded families to bounded families. -/
theorem memℓp_infty_addRingConvolution {R : Type*} [NonUnitalNormedRing R] {h x : G → R}
    (hh : Summable fun a ↦ ‖h a‖) (hx : Memℓp x ∞) : Memℓp (h ⋆ᵣ₊ x) ∞ := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.1 hx
  exact memℓp_infty ⟨C * ∑' a, ‖h a‖, by
    rintro _ ⟨n, rfl⟩
    exact norm_addRingConvolution_apply_le_mul_tsum hh (fun m ↦ hC (Set.mem_range_self m)) n⟩

end NormedRing

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The input `m ↦ conj (h (-m)) / ‖h (-m)‖` that makes the family whose sum is `(h ⋆ x) 0` equal
to `a ↦ ‖h a‖`. It vanishes where `h (-m) = 0`. -/
private noncomputable def extremalInput (h : G → 𝕜) (m : G) : 𝕜 :=
  conj (h (-m)) / (‖h (-m)‖ : 𝕜)

private theorem norm_extremalInput_le_one (h : G → 𝕜) (m : G) : ‖extremalInput h m‖ ≤ 1 := by
  rw [extremalInput, norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_norm]
  exact div_self_le_one _

private theorem mul_extremalInput_neg (h : G → 𝕜) (a : G) :
    h a * extremalInput h (-a) = (‖h a‖ : 𝕜) := by
  rw [extremalInput, neg_neg, ← mul_div_assoc, RCLike.mul_conj, sq, mul_self_div_self]

/-- **Bounded-input bounded-output stability.** Over `ℝ` or `ℂ`, a family `h` on an additive
group is absolutely summable if and only if, for every bounded `x`, the convolution `h ⋆ x` exists
at every point and is bounded. -/
theorem summable_norm_iff_bounded_convolution {h : G → 𝕜} :
    (Summable fun n ↦ ‖h n‖) ↔
      ∀ x : G → 𝕜, Memℓp x ∞ → AddConvolutionExists (.mul ℕ 𝕜) h x ∧ Memℓp (h ⋆ᵣ₊ x) ∞ := by
  refine ⟨fun hh x hx ↦ ⟨fun n ↦ ?_, memℓp_infty_addRingConvolution hh hx⟩, fun H ↦ ?_⟩
  · have h1 : Memℓp h 1 := (memℓp_gen_iff (by simp)).2 (by simpa using hh)
    have := addConvolutionExists_of_memℓp' (ContinuousLinearMap.mul 𝕜 𝕜) h1 hx n
    -- Through `ContinuousLinearMap.mul` and through `LinearMap.mul` the summands are `h a * x b`.
    simpa [AddConvolutionExistsAt] using this
  · -- Test with the extremal input, bounded by `1`, at the point `0`.
    have hx : Memℓp (extremalInput h) ∞ :=
      memℓp_infty ⟨1, by rintro _ ⟨m, rfl⟩; exact norm_extremalInput_le_one h m⟩
    have hs : AddConvolutionExistsAt (.mul ℕ 𝕜) h (extremalInput h) 0 := (H _ hx).1 0
    -- The fibre of addition at `0` contains the pairs `(a, -a)`.
    let i : G → addFiber (0 : G) := fun a ↦ ⟨(a, -a), mem_addFiber.2 (add_neg_cancel a)⟩
    have hi : Function.Injective i := fun a b hab ↦ congrArg (fun ab ↦ ab.val.1) hab
    have := hs.comp_injective hi
    simp only [Function.comp_def, i, LinearMap.mul_apply', mul_extremalInput_neg] at this
    exact (RCLike.summable_ofReal 𝕜).1 this

/-- **The gain of a stable convolution system.** For an absolutely summable `h`, the greatest
value of `‖(h ⋆ x) n‖` over the points `n` and the inputs `x` bounded by `1` is `∑' n, ‖h n‖`. -/
theorem isGreatest_norm_addRingConvolution {h : G → 𝕜} (hh : Summable fun n ↦ ‖h n‖) :
    IsGreatest {r | ∃ (x : G → 𝕜) (n : G), (∀ m, ‖x m‖ ≤ 1) ∧ ‖(h ⋆ᵣ₊ x) n‖ = r}
      (∑' n, ‖h n‖) := by
  refine ⟨⟨extremalInput h, 0, norm_extremalInput_le_one h, ?_⟩, ?_⟩
  · simp only [addRingConvolution_eq_tsum_neg_add, add_zero, mul_extremalInput_neg,
      ← RCLike.ofReal_tsum, RCLike.norm_ofReal]
    exact abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)
  · rintro _ ⟨x, n, hx, rfl⟩
    simpa using norm_addRingConvolution_apply_le_mul_tsum hh hx n

end RCLike

end DiscreteConvolution
