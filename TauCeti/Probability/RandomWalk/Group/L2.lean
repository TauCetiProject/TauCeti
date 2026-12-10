/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Probability.RandomWalk.Group.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The `ℓ²` norm and convolution by a summable step distribution

The walk operator of a step distribution `μ` on a group `G` is convolution `f ↦ μ ⋆ᵣ f`, with
`(μ ⋆ᵣ f) x = ∑' s, μ s * f (s⁻¹ * x)`. This file studies it on real functions with summable
squares, for the `ℓ²` norm `TauCeti.l2Norm f = √(∑' x, f x ^ 2)`:

* `TauCeti.abs_tsum_mul_le_l2Norm_mul_l2Norm`: the Cauchy–Schwarz inequality
  `|∑' x, f x * g x| ≤ ‖f‖₂ ‖g‖₂`;
* `TauCeti.summable_sq_ringConvolution` and `TauCeti.l2Norm_ringConvolution_le`: for summable `μ`,
  `μ ⋆ᵣ f` again has summable squares and `‖μ ⋆ᵣ f‖₂ ≤ (∑' s, |μ s|) ‖f‖₂`; for nonnegative `μ` with
  sum `m` this reads `‖μ ⋆ᵣ f‖₂ ≤ m ‖f‖₂` (`TauCeti.l2Norm_ringConvolution_le_of_hasSum`);
* `TauCeti.tsum_ringConvolution_mul_eq_tsum_mul_ringConvolution`: for summable `μ` with
  `μ g⁻¹ = μ g`, convolution by `μ` is symmetric for the pairing `∑' x, f x * h x`.

For the convolution powers of a summable symmetric `μ`, the pairing of `μ^{*j}` and `μ^{*n}` is the
return probability `p_{j+n}` (`TauCeti.tsum_convPow_mul_convPow`), so `‖μ^{*n}‖₂ = √p_{2n}`
(`TauCeti.l2Norm_convPow`), and the Cauchy–Schwarz inequality gives
`p_{j+n}² ≤ p_{2j} p_{2n}` (`TauCeti.sq_returnProb_add_le`). With `j = n` and `n + 2` in place of
`j` and `n`, this says that the ratios `p_{2n+2} / p_{2n}` increase: it is the log-convexity from
which the convergence of `p_{2n}^(1/(2n))` to the spectral radius follows.

The bound on `‖μ ⋆ᵣ f‖₂` is proved as in the source: Cauchy–Schwarz for the weights `|μ s|` gives
`(μ ⋆ᵣ f) x ^ 2 ≤ (∑' s, |μ s|) ∑' s, |μ s| f (s⁻¹ x) ^ 2`, and summing over `x` and exchanging
the sums of nonnegative terms gives the claim. Its additive analogue for `ℝ≥0∞`-valued functions
is `DiscreteConvolution.tsum_addRingConvolution_sq_le'`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.1 and the proof of Proposition 6.6.
-/

public section

open DiscreteConvolution
open scoped DiscreteConvolution

namespace TauCeti

section L2Norm

variable {ι : Type*}

/-- The `ℓ²` norm `‖f‖₂ = √(∑' x, f x ^ 2)` of a real function. If the squares of `f` are not
summable, the sum is `0` by convention and so is `l2Norm f`; the statements about it assume summable
squares. For such `f` it is the norm of `f` in Mathlib's space `ℓ²(ι, ℝ)`
(`TauCeti.l2Norm_coe_lp`). -/
noncomputable def l2Norm (f : ι → ℝ) : ℝ :=
  √(∑' x, f x ^ 2)

theorem l2Norm_def (f : ι → ℝ) : l2Norm f = √(∑' x, f x ^ 2) :=
  (rfl)

theorem l2Norm_nonneg (f : ι → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

@[simp]
theorem sq_l2Norm (f : ι → ℝ) : l2Norm f ^ 2 = ∑' x, f x ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- The `ℓ²` norm of an element of Mathlib's space `ℓ²(ι, ℝ)` is its norm there. -/
theorem l2Norm_coe_lp (f : lp (fun _ : ι ↦ ℝ) 2) : l2Norm ⇑f = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp), l2Norm_def, Real.sqrt_eq_rpow]
  simp

/-- Reindexing a function by a bijection does not change its `ℓ²` norm. -/
theorem l2Norm_comp_equiv {κ : Type*} (f : ι → ℝ) (e : κ ≃ ι) : l2Norm (f ∘ e) = l2Norm f := by
  simp only [l2Norm_def, Function.comp_apply, e.tsum_eq fun x ↦ f x ^ 2]

/-- Each value of a function with summable squares is bounded by its `ℓ²` norm. -/
theorem abs_le_l2Norm {f : ι → ℝ} (hf : Summable fun x ↦ f x ^ 2) (x : ι) : |f x| ≤ l2Norm f := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hf.le_tsum x fun _ _ ↦ sq_nonneg _)

/-- **The Cauchy–Schwarz inequality** for real functions with summable squares:
`|∑' x, f x * g x| ≤ ‖f‖₂ ‖g‖₂`. -/
theorem abs_tsum_mul_le_l2Norm_mul_l2Norm {f g : ι → ℝ} (hf : Summable fun x ↦ f x ^ 2)
    (hg : Summable fun x ↦ g x ^ 2) : |∑' x, f x * g x| ≤ l2Norm f * l2Norm g := by
  -- This is the Cauchy–Schwarz inequality in the Hilbert space `ℓ²(ι, ℝ)`.
  have hmem {u : ι → ℝ} (hu : Summable fun x ↦ u x ^ 2) : Memℓp u 2 :=
    memℓp_gen (by simpa using hu)
  have h := abs_real_inner_le_norm (⟨f, hmem hf⟩ : lp (fun _ : ι ↦ ℝ) 2) ⟨g, hmem hg⟩
  rw [lp.inner_eq_tsum, ← l2Norm_coe_lp, ← l2Norm_coe_lp] at h
  simpa [Real.inner_apply, mul_comm] using h

end L2Norm

section Group

variable {G : Type*} [Group G] {μ f h : G → ℝ}

/-- For summable `μ` and `g`, the family `(s, x) ↦ μ s * g (s⁻¹ * x)` on `G × G`, whose sums over
`s` are the values of `μ ⋆ᵣ g`, is summable. -/
private theorem summable_mul_apply_inv_mul (hμ : Summable μ) {g : G → ℝ} (hg : Summable g) :
    Summable fun p : G × G ↦ μ p.1 * g (p.1⁻¹ * p.2) := by
  have h := summable_mul_of_summable_norm (f := μ) (g := g) (by simpa using hμ.abs)
    (by simpa using hg.abs)
  exact (Equiv.prodShear (Equiv.refl G) fun s ↦ Equiv.mulLeft s⁻¹).summable_iff.2 h

/-- For summable `μ` and `f` with summable squares, the functions
`x ↦ ∑' s, |μ s| * f (s⁻¹ * x) ^ 2` have total sum `(∑' s, |μ s|) * ∑' y, f y ^ 2`. -/
private theorem hasSum_tsum_abs_mul_sq (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2) :
    HasSum (fun x ↦ ∑' s, |μ s| * f (s⁻¹ * x) ^ 2) ((∑' s, |μ s|) * ∑' y, f y ^ 2) := by
  have hF := summable_mul_apply_inv_mul hμ.abs hf
  have hcol (s : G) : ∑' x, |μ s| * f (s⁻¹ * x) ^ 2 = |μ s| * ∑' y, f y ^ 2 := by
    rw [tsum_mul_left]
    simpa using congrArg (|μ s| * ·) ((Equiv.mulLeft s⁻¹).tsum_eq fun y ↦ f y ^ 2)
  have hsum : Summable fun x ↦ ∑' s, |μ s| * f (s⁻¹ * x) ^ 2 := by
    simpa using hF.prod_symm.prod
  -- Exchange the two sums of the summable family on `G × G`.
  rw [hsum.hasSum_iff, Summable.tsum_comm (f := fun s x ↦ |μ s| * f (s⁻¹ * x) ^ 2) hF,
    tsum_congr hcol, tsum_mul_right]

/-- Cauchy–Schwarz for the weights `|μ s|`:
`(μ ⋆ᵣ f) x ^ 2 ≤ (∑' s, |μ s|) * ∑' s, |μ s| * f (s⁻¹ * x) ^ 2`. -/
private theorem sq_ringConvolution_apply_le (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2)
    (x : G) : (μ ⋆ᵣ f) x ^ 2 ≤ (∑' s, |μ s|) * ∑' s, |μ s| * f (s⁻¹ * x) ^ 2 := by
  have hu : Summable fun s ↦ √|μ s| ^ 2 := by simpa using hμ.abs
  have hv : Summable fun s ↦ (√|μ s| * |f (s⁻¹ * x)|) ^ 2 := by
    simpa [mul_pow] using hμ.abs.mul_of_abs_le (C := l2Norm f ^ 2) fun s ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_l2Norm hf (s⁻¹ * x)) 2
  have habs : |(μ ⋆ᵣ f) x| ≤ ∑' s, √|μ s| * (√|μ s| * |f (s⁻¹ * x)|) := by
    have hsum : Summable fun s ↦ |μ s| * |f (s⁻¹ * x)| :=
      hμ.abs.mul_of_abs_le fun s ↦ by simpa using abs_le_l2Norm hf (s⁻¹ * x)
    rw [ringConvolution_eq_tsum_inv_mul]
    refine (norm_tsum_le_tsum_norm (f := fun s ↦ μ s * f (s⁻¹ * x))
      (by simpa [abs_mul] using hsum)).trans_eq ?_
    refine tsum_congr fun s ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), Real.norm_eq_abs, abs_mul]
  have hCS := (abs_le_abs_of_nonneg (abs_nonneg _) habs).trans
    (abs_tsum_mul_le_l2Norm_mul_l2Norm hu hv)
  rw [abs_abs] at hCS
  calc (μ ⋆ᵣ f) x ^ 2 = |(μ ⋆ᵣ f) x| ^ 2 := (sq_abs _).symm
    _ ≤ (l2Norm (fun s ↦ √|μ s|) * l2Norm fun s ↦ √|μ s| * |f (s⁻¹ * x)|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hCS 2
    _ = (∑' s, |μ s|) * ∑' s, |μ s| * f (s⁻¹ * x) ^ 2 := by
        simp [mul_pow]

/-- For summable `μ` and `f` with summable squares, `μ ⋆ᵣ f` has summable squares. -/
theorem summable_sq_ringConvolution (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2) :
    Summable fun x ↦ (μ ⋆ᵣ f) x ^ 2 :=
  ((hasSum_tsum_abs_mul_sq hμ hf).summable.mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (sq_ringConvolution_apply_le hμ hf)

/-- **Convolution by a summable function is bounded on `ℓ²`**:
`‖μ ⋆ᵣ f‖₂ ≤ (∑' s, |μ s|) ‖f‖₂` for summable `μ` and `f` with summable squares. -/
theorem l2Norm_ringConvolution_le (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2) :
    l2Norm (μ ⋆ᵣ f) ≤ (∑' s, |μ s|) * l2Norm f := by
  have hm : 0 ≤ ∑' s, |μ s| := tsum_nonneg fun _ ↦ abs_nonneg _
  have hle : ∑' x, (μ ⋆ᵣ f) x ^ 2 ≤ (∑' s, |μ s|) ^ 2 * ∑' y, f y ^ 2 := by
    refine ((summable_sq_ringConvolution hμ hf).tsum_le_tsum (sq_ringConvolution_apply_le hμ hf)
      ((hasSum_tsum_abs_mul_sq hμ hf).summable.mul_left _)).trans_eq ?_
    rw [tsum_mul_left, (hasSum_tsum_abs_mul_sq hμ hf).tsum_eq, sq, mul_assoc]
  rw [l2Norm_def, l2Norm_def, ← Real.sqrt_sq hm, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hle

/-- **Convolution by a nonnegative function with sum `m` is bounded on `ℓ²` by `m`**:
`‖μ ⋆ᵣ f‖₂ ≤ m ‖f‖₂` for `f` with summable squares. -/
theorem l2Norm_ringConvolution_le_of_hasSum {m : ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : HasSum μ m)
    (hf : Summable fun x ↦ f x ^ 2) : l2Norm (μ ⋆ᵣ f) ≤ m * l2Norm f := by
  simpa [abs_of_nonneg, h0, hμ.tsum_eq] using l2Norm_ringConvolution_le hμ.summable hf

/-- **Convolution by a symmetric function is symmetric on `ℓ²`**: for summable `μ` with
`μ g⁻¹ = μ g` and `f`, `h` with summable squares,
`∑' x, (μ ⋆ᵣ f) x * h x = ∑' x, f x * (μ ⋆ᵣ h) x`. -/
theorem tsum_ringConvolution_mul_eq_tsum_mul_ringConvolution (hμ : Summable μ)
    (hs : ∀ g, μ g⁻¹ = μ g) (hf : Summable fun x ↦ f x ^ 2) (hh : Summable fun x ↦ h x ^ 2) :
    ∑' x, (μ ⋆ᵣ f) x * h x = ∑' x, f x * (μ ⋆ᵣ h) x := by
  -- The double family is absolutely summable, since `2 |f a| |h b| ≤ f a ^ 2 + h b ^ 2`.
  have hK : Summable fun p : G × G ↦ μ p.1 * f (p.1⁻¹ * p.2) * h p.2 := by
    refine Summable.of_norm_bounded (g := fun p : G × G ↦
      |μ p.1| * f (p.1⁻¹ * p.2) ^ 2 / 2 + |μ p.1| * h p.2 ^ 2 / 2)
      (((summable_mul_apply_inv_mul hμ.abs hf).div_const 2).add
        ((summable_mul_of_summable_norm (f := fun s ↦ |μ s|) (g := fun y ↦ h y ^ 2)
          (by simpa using hμ.abs) (by simpa using hh)).div_const 2)) fun p ↦ ?_
    have h2 : |f (p.1⁻¹ * p.2)| * |h p.2| ≤ (f (p.1⁻¹ * p.2) ^ 2 + h p.2 ^ 2) / 2 := by
      nlinarith [sq_nonneg (|f (p.1⁻¹ * p.2)| - |h p.2|), sq_abs (f (p.1⁻¹ * p.2)),
        sq_abs (h p.2)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    calc |μ p.1| * (|f (p.1⁻¹ * p.2)| * |h p.2|)
        ≤ |μ p.1| * ((f (p.1⁻¹ * p.2) ^ 2 + h p.2 ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = _ := by ring
  -- The substitution `(s, x) = (t⁻¹, t⁻¹ * y)` turns it into `(t, y) ↦ μ t * h (t⁻¹ * y) * f y`.
  set e : G × G ≃ G × G := Equiv.prodShear (Equiv.inv G) fun t ↦ Equiv.mulLeft t⁻¹
  have he (q : G × G) : μ (e q).1 * f ((e q).1⁻¹ * (e q).2) * h (e q).2 =
      μ q.1 * h (q.1⁻¹ * q.2) * f q.2 := by
    simp [e, hs, mul_right_comm]
  have hKe : Summable fun q : G × G ↦ μ q.1 * h (q.1⁻¹ * q.2) * f q.2 :=
    (e.summable_iff.2 hK).congr he
  calc ∑' x, (μ ⋆ᵣ f) x * h x = ∑' p : G × G, μ p.1 * f (p.1⁻¹ * p.2) * h p.2 := by
        rw [hK.tsum_prod, ← Summable.tsum_comm (f := fun s x ↦ μ s * f (s⁻¹ * x) * h x) hK]
        simp_rw [ringConvolution_eq_tsum_inv_mul, ← tsum_mul_right]
    _ = ∑' q : G × G, μ q.1 * h (q.1⁻¹ * q.2) * f q.2 := by
        rw [← e.tsum_eq]
        exact tsum_congr he
    _ = ∑' x, f x * (μ ⋆ᵣ h) x := by
        rw [hKe.tsum_prod, ← Summable.tsum_comm (f := fun t y ↦ μ t * h (t⁻¹ * y) * f y) hKe]
        simp_rw [ringConvolution_eq_tsum_inv_mul, ← tsum_mul_left]
        exact tsum_congr fun x ↦ tsum_congr fun t ↦ by ring

/-! ### Convolution powers -/

/-- For summable symmetric `μ`, the pairing of the convolution powers `μ^{*j}` and `μ^{*n}` is the
return probability `p_{j+n}`. -/
theorem tsum_convPow_mul_convPow (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (j n : ℕ) :
    ∑' g, convPow μ j g * convPow μ n g = returnProb μ (j + n) := by
  rw [returnProb_def, convPow_add hμ, ringConvolution_eq_tsum_inv_mul]
  simp [convPow_apply_inv hμ hs]

/-- For summable symmetric `μ`, `‖μ^{*n}‖₂ = √p_{2n}`. -/
theorem l2Norm_convPow (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (n : ℕ) :
    l2Norm (convPow μ n) = √(returnProb μ (2 * n)) := by
  rw [l2Norm_def, returnProb_two_mul hμ hs]

/-- For summable symmetric `μ`, the return probabilities satisfy `p_{j+n}² ≤ p_{2j} p_{2n}`, by
the Cauchy–Schwarz inequality for `μ^{*j}` and `μ^{*n}`. -/
theorem sq_returnProb_add_le (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (j n : ℕ) :
    returnProb μ (j + n) ^ 2 ≤ returnProb μ (2 * j) * returnProb μ (2 * n) := by
  have h := abs_tsum_mul_le_l2Norm_mul_l2Norm (hμ.convPow j).sq (hμ.convPow n).sq
  rw [tsum_convPow_mul_convPow hμ hs] at h
  calc returnProb μ (j + n) ^ 2 = |returnProb μ (j + n)| ^ 2 := (sq_abs _).symm
    _ ≤ (l2Norm (convPow μ j) * l2Norm (convPow μ n)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = returnProb μ (2 * j) * returnProb μ (2 * n) := by
        rw [mul_pow, sq_l2Norm, sq_l2Norm, returnProb_two_mul hμ hs, returnProb_two_mul hμ hs]

end Group

end TauCeti
