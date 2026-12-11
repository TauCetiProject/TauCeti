/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Convolution by a step law on `ℓ²` of a group

For a real function `f` on a type, `l2Norm f = √(∑' x, f x ^ 2)` is its `ℓ²` norm (it is `0` when
`f` is not square summable, since the `tsum` is then `0`). For a summable `μ` on a group `G`,
convolution by `μ` maps square-summable functions to square-summable functions; if `μ` is
nonnegative with sum `m`, then `‖μ ⋆ᵣ f‖₂ ≤ m ‖f‖₂`, and if `μ` is symmetric (`μ g⁻¹ = μ g`),
then it is symmetric for the `ℓ²` pairing: `⟨μ ⋆ᵣ f, h⟩ = ⟨f, μ ⋆ᵣ h⟩`.

## Main definitions

* `TauCeti.l2Norm f`: the `ℓ²` norm `√(∑' x, f x ^ 2)` of a real function.

## Main results

* `TauCeti.summable_sq_ringConvolution`: for summable `μ` and square-summable `f`, `μ ⋆ᵣ f` is
  square summable.
* `TauCeti.l2Norm_ringConvolution_le`: for nonnegative `μ` with sum `m`, `‖μ ⋆ᵣ f‖₂ ≤ m ‖f‖₂`.
* `TauCeti.tsum_ringConvolution_mul_eq_tsum_mul_ringConvolution`: for summable symmetric `μ`,
  `∑' x, (μ ⋆ᵣ f) x * h x = ∑' x, f x * (μ ⋆ᵣ h) x`.
* `TauCeti.returnProb_two_mul_eq_sq_l2Norm`: for symmetric `μ`, `p_{2n} = ‖μ^{*n}‖₂²`.

## Implementation notes

Write `(μ ⋆ᵣ f) x = ∑' s, μ s * f (s⁻¹ * x)`. The double family
`(x, s) ↦ |μ s| * f (s⁻¹ * x) ^ 2` has nonnegative terms, and summing over `x` first gives
`(∑' s, |μ s|) ‖f‖₂²`; the weighted Cauchy–Schwarz inequality
`sq_tsum_mul_le_tsum_mul_tsum_mul_sq` bounds `(μ ⋆ᵣ f) x ^ 2` by `∑' s, |μ s|` times its sum
over `s`. For the pairing, the family `(x, s) ↦ μ s * f (s⁻¹ * x) * h x` is absolutely summable
by `2 |a b| ≤ a ^ 2 + b ^ 2`, and the
substitution `(x, s) ↦ (s⁻¹ * x, s⁻¹)` with `μ s⁻¹ = μ s` exchanges the two sides.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.2, pp. 183–185.
-/

public section

open DiscreteConvolution

namespace TauCeti

/-- The `ℓ²` norm `√(∑' x, f x ^ 2)` of a real function `f`. It is `0` if `f` is not square
summable. -/
noncomputable def l2Norm {α : Type*} (f : α → ℝ) : ℝ := √(∑' x, f x ^ 2)

/-- The defining formula of `l2Norm`. -/
theorem l2Norm_def {α : Type*} (f : α → ℝ) : l2Norm f = √(∑' x, f x ^ 2) := (rfl)

/-- The `ℓ²` norm is nonnegative. -/
theorem l2Norm_nonneg {α : Type*} (f : α → ℝ) : 0 ≤ l2Norm f := by
  rw [l2Norm_def]
  exact Real.sqrt_nonneg _

/-- The square of the `ℓ²` norm is the sum of the squares (both sides are `0` when the squares are
not summable). -/
theorem sq_l2Norm {α : Type*} (f : α → ℝ) : l2Norm f ^ 2 = ∑' x, f x ^ 2 := by
  rw [l2Norm_def]
  exact Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

variable {G : Type*} [Group G] {μ f h : G → ℝ}

/-- For summable `μ` and square-summable `f`, the double family `(x, s) ↦ μ s * f (s⁻¹ * x) ^ 2`
is summable, with iterated sum `(∑' s, μ s) * ∑' x, f x ^ 2`. -/
private theorem summable_and_tsum_mul_sq_inv_mul (hμ : Summable μ)
    (hf : Summable fun x ↦ f x ^ 2) :
    Summable (fun p : G × G ↦ μ p.2 * f (p.2⁻¹ * p.1) ^ 2) ∧
      ∑' x, ∑' s, μ s * f (s⁻¹ * x) ^ 2 = (∑' s, μ s) * ∑' x, f x ^ 2 := by
  have hrow (ν : G → ℝ) (s : G) : Summable fun x ↦ ν s * f (s⁻¹ * x) ^ 2 :=
    (hf.comp_injective (mul_right_injective s⁻¹)).mul_left (ν s)
  have hrow_eq (ν : G → ℝ) (s : G) : ∑' x, ν s * f (s⁻¹ * x) ^ 2 = ν s * ∑' x, f x ^ 2 := by
    rw [tsum_mul_left]
    exact congrArg (ν s * ·) ((Equiv.mulLeft s⁻¹).tsum_eq fun y ↦ f y ^ 2)
  -- The family with `|μ|` in place of `μ` has nonnegative terms and dominates it.
  have hA_row : Summable fun s ↦ ∑' x, |μ s| * f (s⁻¹ * x) ^ 2 := by
    simpa only [hrow_eq fun s ↦ |μ s|] using hμ.abs.mul_right (∑' x, f x ^ 2)
  have hA : Summable fun q : G × G ↦ |μ q.1| * f (q.1⁻¹ * q.2) ^ 2 :=
    (summable_prod_of_nonneg fun q ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)).2
      ⟨hrow fun s ↦ |μ s|, hA_row⟩
  have hS : Summable fun q : G × G ↦ μ q.1 * f (q.1⁻¹ * q.2) ^ 2 := by
    refine hA.of_norm_bounded fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f (q.1⁻¹ * q.2)))]
  refine ⟨hS.prod_symm, ?_⟩
  rw [hS.tsum_comm' (hrow μ) fun x ↦ hS.prod_symm.prod_factor x]
  simp only [hrow_eq μ, tsum_mul_right]

/-- Weighted Cauchy–Schwarz at a point:
`(μ ⋆ᵣ f) x ^ 2 ≤ (∑' s, |μ s|) * ∑' s, |μ s| * f (s⁻¹ * x) ^ 2`. -/
private theorem sq_ringConvolution_apply_le (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2)
    (x : G) : (μ ⋆ᵣ f) x ^ 2 ≤ (∑' s, |μ s|) * ∑' s, |μ s| * f (s⁻¹ * x) ^ 2 := by
  have hrow : Summable fun s ↦ |μ s| * |f (s⁻¹ * x)| ^ 2 := by
    simpa only [sq_abs] using
      (summable_and_tsum_mul_sq_inv_mul hμ.abs hf).1.prod_factor x
  have habs := hμ.abs.mul_of_summable_mul_sq hrow
  rw [ringConvolution_eq_tsum_inv_mul, ← sq_abs]
  calc |∑' s, μ s * f (s⁻¹ * x)| ^ 2 ≤ (∑' s, |μ s| * |f (s⁻¹ * x)|) ^ 2 := by
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        simpa only [Real.norm_eq_abs, abs_mul] using
          norm_tsum_le_tsum_norm (f := fun s ↦ μ s * f (s⁻¹ * x)) (by simpa only
            [Real.norm_eq_abs, abs_mul] using habs)
    _ ≤ _ := by
        simpa only [sq_abs] using
          sq_tsum_mul_le_tsum_mul_tsum_mul_sq (fun _ ↦ abs_nonneg _) hμ.abs hrow

/-- For summable `μ`, convolution by `μ` maps square-summable functions to square-summable
functions. -/
theorem summable_sq_ringConvolution (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2) :
    Summable fun x ↦ (μ ⋆ᵣ f) x ^ 2 :=
  ((summable_and_tsum_mul_sq_inv_mul hμ.abs hf).1.prod.mul_left
    (∑' s, |μ s|)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) (sq_ringConvolution_apply_le hμ hf)

/-- For nonnegative `μ` with sum `m` and square-summable `f`, `‖μ ⋆ᵣ f‖₂ ≤ m ‖f‖₂`. -/
theorem l2Norm_ringConvolution_le {m : ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : HasSum μ m)
    (hf : Summable fun x ↦ f x ^ 2) : l2Norm (μ ⋆ᵣ f) ≤ m * l2Norm f := by
  have hm : 0 ≤ m := hμ.nonneg h0
  obtain ⟨hS, hS_eq⟩ := summable_and_tsum_mul_sq_inv_mul hμ.summable hf
  rw [l2Norm_def, l2Norm_def, ← Real.sqrt_sq hm, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have habs (s : G) : |μ s| = μ s := abs_of_nonneg (h0 s)
  calc ∑' x, (μ ⋆ᵣ f) x ^ 2 ≤ ∑' x, (∑' s, μ s) * ∑' s, μ s * f (s⁻¹ * x) ^ 2 := by
        refine (summable_sq_ringConvolution hμ.summable hf).tsum_le_tsum (fun x ↦ ?_)
          (hS.prod.mul_left _)
        simpa only [habs] using sq_ringConvolution_apply_le hμ.summable hf x
    _ = m ^ 2 * ∑' x, f x ^ 2 := by
        rw [tsum_mul_left, hS_eq, hμ.tsum_eq]
        ring

/-- For summable symmetric `μ` (`μ g⁻¹ = μ g`), convolution by `μ` is symmetric for the `ℓ²`
pairing of square-summable functions: `⟨μ ⋆ᵣ f, h⟩ = ⟨f, μ ⋆ᵣ h⟩`. -/
theorem tsum_ringConvolution_mul_eq_tsum_mul_ringConvolution (hμ : Summable μ)
    (hs : ∀ g, μ g⁻¹ = μ g) (hf : Summable fun x ↦ f x ^ 2) (hh : Summable fun x ↦ h x ^ 2) :
    ∑' x, (μ ⋆ᵣ f) x * h x = ∑' x, f x * (μ ⋆ᵣ h) x := by
  set E : G × G → ℝ := fun p ↦ μ p.2 * f (p.2⁻¹ * p.1) * h p.1 with hE_def
  -- `|E|` is dominated by `|μ s| * f (s⁻¹ * x) ^ 2 + h x ^ 2 * |μ s|`.
  have hE : Summable E := by
    refine ((summable_and_tsum_mul_sq_inv_mul hμ.abs hf).1.add
      (hh.mul_of_nonneg hμ.abs (fun _ ↦ sq_nonneg _) fun _ ↦ abs_nonneg _)).of_norm_bounded
      fun p ↦ ?_
    rw [hE_def, Real.norm_eq_abs, abs_mul, abs_mul]
    nlinarith [abs_nonneg (μ p.2),
      mul_nonneg (abs_nonneg (μ p.2)) (sq_nonneg (|f (p.2⁻¹ * p.1)| - |h p.1|)),
      sq_abs (f (p.2⁻¹ * p.1)), sq_abs (h p.1)]
  -- The substitution `(x, s) ↦ (s⁻¹ * x, s⁻¹)` is an involution of `G × G`.
  let e : Equiv.Perm (G × G) :=
    Function.Involutive.toPerm (fun p ↦ (p.2⁻¹ * p.1, p.2⁻¹)) fun p ↦ by simp
  have he_apply (p : G × G) : e p = (p.2⁻¹ * p.1, p.2⁻¹) :=
    congrFun (Function.Involutive.coe_toPerm _) p
  have he : Summable fun p ↦ E (e p) := e.summable_iff.2 hE
  calc ∑' x, (μ ⋆ᵣ f) x * h x = ∑' p, E p := by
        rw [hE.tsum_prod' hE.prod_factor]
        refine tsum_congr fun x ↦ ?_
        rw [ringConvolution_eq_tsum_inv_mul, ← tsum_mul_right]
    _ = ∑' p, E (e p) := (e.tsum_eq E).symm
    _ = ∑' x, f x * (μ ⋆ᵣ h) x := by
        rw [he.tsum_prod' he.prod_factor]
        refine tsum_congr fun y ↦ ?_
        rw [ringConvolution_eq_tsum_inv_mul, ← tsum_mul_left]
        refine tsum_congr fun t ↦ ?_
        simp only [hE_def, he_apply, inv_inv, mul_inv_cancel_left, hs]
        ring

/-- For summable symmetric `μ`, the return probability at time `2 n` is the squared
`ℓ²` norm of the `n`-th convolution power: `p_{2n} = ‖μ^{*n}‖₂²`. -/
theorem returnProb_two_mul_eq_sq_l2Norm (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (n : ℕ) :
    returnProb μ (2 * n) = l2Norm (convPow μ n) ^ 2 := by
  rw [sq_l2Norm, returnProb_two_mul hμ hs]

end TauCeti
