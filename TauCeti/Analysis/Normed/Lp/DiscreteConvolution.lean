/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
public import TauCeti.Analysis.Normed.Lp.L2Norm
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.WeightedSum
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Young's inequality and weighted `ℓ²` estimates for discrete convolution

This file proves the basic `ℓᵖ` estimates for Mathlib's discrete convolution
`DiscreteConvolution.addConvolution`, and the resulting **bilinear
convolution estimate for weighted `ℓ²` spaces**: for `s > 1 / 2`, convolution through a continuous
bilinear map `L : E →L E' →L F` sends a pair of sequences `a : ℤ → E`, `b : ℤ → E'` with
`∑ₙ ((1 + |n|) ^ s ‖a n‖)² < ∞` and `∑ₙ ((1 + |n|) ^ s ‖b n‖)² < ∞` to a sequence `ℤ → F` with
the same property, with an explicit bound. Through Fourier coefficients these are the Sobolev
spaces `H^s` of the circle, and convolution of coefficients is multiplication of functions, so
taking `E = E' = F` and `L` the multiplication gives the coefficient form of the statement that
`H^s` of the circle is an algebra for `s > 1 / 2`.

All estimates are first proved for unconditional sums in `ℝ≥0∞`, where they need no summability
hypotheses, and then transferred to real sums.

## Main statements

* `DiscreteConvolution.convolutionExists_of_memℓp`: on a right-cancellative monoid, the
  convolution of a bounded family with a summable one exists; and
  `DiscreteConvolution.convolutionExists_of_memℓp'`: on a left-cancellative one, the convolution
  of a summable family with a bounded one exists. The additive versions are
  `DiscreteConvolution.addConvolutionExists_of_memℓp` and
  `DiscreteConvolution.addConvolutionExists_of_memℓp'`.
* `DiscreteConvolution.enorm_addConvolution_le`: on an additive monoid,
  `‖(f ⋆ g) x‖ₑ ≤ ‖L‖ₑ (‖f‖ₑ ⋆ ‖g‖ₑ) x`.
* `DiscreteConvolution.tsum_ringConvolution_sq_le` and
  `DiscreteConvolution.tsum_ringConvolution_sq_le'`, with additive versions
  `DiscreteConvolution.tsum_addRingConvolution_sq_le` and
  `DiscreteConvolution.tsum_addRingConvolution_sq_le'`: **Young's inequality**
  `‖f ⋆ g‖₂ ≤ ‖g‖₁ ‖f‖₂` and `‖f ⋆ g‖₂ ≤ ‖f‖₁ ‖g‖₂` for `ℝ≥0∞`-valued families on a group, in
  squared form, and `DiscreteConvolution.tsum_addRingConvolution_sq_rpow_le'`, the second with
  square roots.
* `DiscreteConvolution.convolutionExists_of_summable_of_summable_sq`: on a left-cancellative
  monoid, the convolution of a summable real family with a square-summable one exists.
* `DiscreteConvolution.summable_ringConvolution_sq`,
  `DiscreteConvolution.tsum_ringConvolution_sq_le_real` and
  `DiscreteConvolution.l2Norm_ringConvolution_le`: for real families on a group, with `μ`
  summable and `f` square summable, `μ ⋆ᵣ f` is square summable and
  `‖μ ⋆ᵣ f‖₂ ≤ (∑' s, |μ s|) ‖f‖₂`; `DiscreteConvolution.l2Norm_ringConvolution_le_of_nonneg`
  is the case of nonnegative `μ` with sum `m`;
  `DiscreteConvolution.l2Norm_ringConvolution_le_of_summable_right` is the other orientation,
  `‖f ⋆ᵣ μ‖₂ ≤ (∑' s, |μ s|) ‖f‖₂`.
* `DiscreteConvolution.l2Norm_ringConvolution_le_of_forall_finsupp`: a bound
  `‖μ ⋆ᵣ f‖₂ ≤ r ‖f‖₂` on the finitely supported `f` extends to every square-summable `f`.
* `DiscreteConvolution.tsum_ringConvolution_mul_eq_tsum_mul_tsum`: for summable `μ` and
  square-summable `f` and `h`, `∑' x, (μ ⋆ᵣ f) x * h x = ∑' s, μ s * ∑' x, f (s⁻¹ * x) * h x`.
* `DiscreteConvolution.tsum_ringConvolution_mul_eq_tsum_mul_ringConvolution`: for summable
  symmetric `μ` (`μ g⁻¹ = μ g`), convolution by `μ` is symmetric for the `ℓ²` pairing,
  `∑' x, (μ ⋆ᵣ f) x * h x = ∑' x, f x * (μ ⋆ᵣ h) x`.
* `DiscreteConvolution.l2Norm_ringConvolution_le_of_forall_abs_tsum_mul_le`: for summable
  symmetric `μ`, a bound `|⟨μ ⋆ᵣ φ, φ⟩| ≤ c ‖φ‖₂²` on the finitely supported `φ` gives
  `‖μ ⋆ᵣ f‖₂ ≤ c ‖f‖₂` on `ℓ²`.
* `DiscreteConvolution.mul_sum_le_addRingConvolution`: a weighted sum of almost orthogonal pieces
  is dominated by a convolution with a kernel supported near the origin.
* `DiscreteConvolution.tsum_sq_mul_addRingConvolution_le`: the weighted (tame) estimate
  `‖ω (f ⋆ g)‖₂² ≤ 2 c² (‖g‖₁² ‖ω f‖₂² + ‖f‖₁² ‖ω g‖₂²)` for a weight with
  `ω (x + y) ≤ c (ω x + ω y)`.
* `DiscreteConvolution.tsum_sq_one_add_norm_rpow_mul_enorm_addConvolution_le`: the weighted `ℓ²`
  bilinear convolution estimate with weights `(1 + ‖x‖) ^ s`, in `ℝ≥0∞`.
* `DiscreteConvolution.tsum_sq_one_add_abs_rpow_mul_norm_addConvolution_le` and
  `addConvolutionExists_and_summable_sq_one_add_abs_rpow_mul_norm_addConvolution`: for `s > 1 / 2`
  and a complete target, convolution maps the weighted `ℓ²` spaces of `E` and `E'` on `ℤ` into
  that of `F`: the convolution `a ⋆ b` exists, and
  `‖(1 + |n|) ^ s (a ⋆ b)‖₂² ≤ 4 ^ (s + 1) ‖L‖² (∑ₙ (1 + |n|) ^ (-2 s)) ‖(1 + |n|) ^ s a‖₂²
  ‖(1 + |n|) ^ s b‖₂²`.

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, Section 3 (Sobolev spaces as
  algebras, and the tame product estimate).
* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  Proposition 8.9 (Young's inequality).
-/

public section

open scoped ENNReal DiscreteConvolution

namespace DiscreteConvolution

section Existence

variable {𝕜 M E E' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On a right-cancellative monoid, the convolution of a bounded family with a summable family
exists. -/
@[to_additive (dont_translate := 𝕜 E E' F) addConvolutionExists_of_memℓp
  /-- On a right-cancellative additive monoid, the convolution of a bounded family with a
  summable family exists. -/]
theorem convolutionExists_of_memℓp [RightCancelMonoid M] [CompleteSpace F]
    (L : E →L[𝕜] E' →L[𝕜] F) {f : M → E}
    {g : M → E'} (hf : Memℓp f ∞) (hg : Memℓp g 1) :
    ConvolutionExists L.toLinearMap₁₂ f g := by
  intro x
  obtain ⟨C, hC⟩ := memℓp_infty_iff.1 hf
  have hg' : Summable fun y ↦ ‖g y‖ := by simpa using (memℓp_gen_iff (by simp)).1 hg
  -- The second coordinate is injective on the fibre at `x`.
  have hinj : Function.Injective fun ab : mulFiber x ↦ ab.val.2 := fun ab ab' h ↦ by
    have h₁ := mem_mulFiber.1 ab.property
    have h₂ := mem_mulFiber.1 ab'.property
    have h' : ab.val.2 = ab'.val.2 := h
    refine Subtype.ext <| Prod.ext (mul_right_cancel (b := ab.val.2) ?_) h
    rw [h₁, h', h₂]
  refine Summable.of_norm_bounded ((hg'.comp_injective hinj).mul_left (‖L‖ * C)) fun ab ↦ ?_
  calc ‖L.toLinearMap₁₂ (f ab.val.1) (g ab.val.2)‖ ≤ ‖L‖ * ‖f ab.val.1‖ * ‖g ab.val.2‖ :=
        L.le_opNorm₂ _ _
    _ ≤ ‖L‖ * C * ‖g ab.val.2‖ := by
        gcongr
        exact hC ⟨_, rfl⟩

/-- On a left-cancellative monoid, the convolution of a summable family with a bounded family
exists. -/
@[to_additive (dont_translate := 𝕜 E E' F) addConvolutionExists_of_memℓp'
  /-- On a left-cancellative additive monoid, the convolution of a summable family with a
  bounded family exists. -/]
theorem convolutionExists_of_memℓp' [LeftCancelMonoid M] [CompleteSpace F]
    (L : E →L[𝕜] E' →L[𝕜] F) {f : M → E} {g : M → E'} (hf : Memℓp f 1) (hg : Memℓp g ∞) :
    ConvolutionExists L.toLinearMap₁₂ f g := by
  intro x
  obtain ⟨C, hC⟩ := memℓp_infty_iff.1 hg
  have hf' : Summable fun y ↦ ‖f y‖ := by simpa using (memℓp_gen_iff (by simp)).1 hf
  -- The first coordinate is injective on the fibre at `x`.
  have hinj : Function.Injective fun ab : mulFiber x ↦ ab.val.1 := fun ab ab' h ↦ by
    have h₁ := mem_mulFiber.1 ab.property
    have h₂ := mem_mulFiber.1 ab'.property
    have h' : ab.val.1 = ab'.val.1 := h
    refine Subtype.ext <| Prod.ext h (mul_left_cancel (a := ab.val.1) ?_)
    rw [h₁, h', h₂]
  refine Summable.of_norm_bounded ((hf'.comp_injective hinj).mul_left (‖L‖ * C)) fun ab ↦ ?_
  calc ‖L.toLinearMap₁₂ (f ab.val.1) (g ab.val.2)‖ ≤ ‖L‖ * ‖f ab.val.1‖ * ‖g ab.val.2‖ :=
        L.le_opNorm₂ _ _
    _ ≤ ‖L‖ * ‖f ab.val.1‖ * C := by
        gcongr
        exact hC ⟨_, rfl⟩
    _ = ‖L‖ * C * ‖f ab.val.1‖ := by ring

end Existence

section ENNReal

variable {G : Type*}

/-- **Young's inequality** `‖f ⋆ g‖₂ ≤ ‖g‖₁ ‖f‖₂` for families in `ℝ≥0∞` on a group, in squared
form. No summability hypotheses are needed. -/
@[to_additive tsum_addRingConvolution_sq_le
  /-- **Young's inequality** `‖f ⋆ g‖₂ ≤ ‖g‖₁ ‖f‖₂` for families in `ℝ≥0∞` on an additive group,
  in squared form. No summability hypotheses are needed. -/]
theorem tsum_ringConvolution_sq_le [Group G] (f g : G → ℝ≥0∞) :
    ∑' x, (f ⋆ᵣ g) x ^ 2 ≤ (∑' x, g x) ^ 2 * ∑' x, f x ^ 2 := by
  -- Each correlation `∑' x, f (x / y) * f (x / z)` of two translates of `f` is at most
  -- `∑' x, f x ^ 2`, by the Cauchy–Schwarz inequality.
  have hcorr (y z : G) : ∑' x, f (x / y) * f (x / z) ≤ ∑' x, f x ^ 2 := by
    have hshift (w : G) : ∑' x, f (x / w) ^ (2 : ℝ) = ∑' x, f x ^ 2 := by
      simpa only [ENNReal.rpow_two, Equiv.divRight_apply] using
        (Equiv.divRight w).tsum_eq fun x ↦ f x ^ (2 : ℝ)
    calc ∑' x, f (x / y) * f (x / z)
        ≤ (∑' x, f (x / y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑' x, f (x / z) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.inner_le_Lp_mul_Lq_tsum _ _ Real.HolderConjugate.two_two
      _ = ∑' x, f x ^ 2 := by
          rw [hshift, hshift, ← sq, ← ENNReal.rpow_mul_natCast]
          norm_num
  -- Expand the square and sum over `x` first.
  calc ∑' x, (f ⋆ᵣ g) x ^ 2
      = ∑' y, ∑' z, g y * g z * ∑' x, f (x / y) * f (x / z) := by
        simp_rw [ringConvolution_eq_tsum_div, sq, ← ENNReal.tsum_mul_right,
          ← ENNReal.tsum_mul_left]
        rw [_root_.tsum_comm]
        refine tsum_congr fun y ↦ ?_
        rw [_root_.tsum_comm]
        exact tsum_congr fun z ↦ tsum_congr fun x ↦ by ring
    _ ≤ ∑' y, ∑' z, g y * g z * ∑' x, f x ^ 2 :=
        _root_.tsum_le_tsum fun y ↦ _root_.tsum_le_tsum fun z ↦ mul_le_mul_right (hcorr y z) _
    _ = (∑' x, g x) ^ 2 * ∑' x, f x ^ 2 := by
        simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, sq]

/-- **Young's inequality** in the other orientation, `‖f ⋆ g‖₂ ≤ ‖f‖₁ ‖g‖₂`, for families in
`ℝ≥0∞` on a group, in squared form. On a noncommutative group it does not follow from
`tsum_ringConvolution_sq_le` by commutativity; it is that inequality on the opposite group. -/
@[to_additive tsum_addRingConvolution_sq_le'
  /-- **Young's inequality** in the other orientation, `‖f ⋆ g‖₂ ≤ ‖f‖₁ ‖g‖₂`, for families in
  `ℝ≥0∞` on an additive group, in squared form. On a noncommutative group it does not follow from
  `tsum_addRingConvolution_sq_le` by commutativity; it is that inequality on the opposite
  group. -/]
theorem tsum_ringConvolution_sq_le' [Group G] (f g : G → ℝ≥0∞) :
    ∑' x, (f ⋆ᵣ g) x ^ 2 ≤ (∑' x, f x) ^ 2 * ∑' x, g x ^ 2 := by
  -- Convolution on `G` is convolution in the opposite order on `Gᵐᵒᵖ`.
  have hop (x : G) : (f ⋆ᵣ g) x =
      ((g ∘ MulOpposite.unop) ⋆ᵣ (f ∘ MulOpposite.unop)) (MulOpposite.op x) := by
    rw [ringConvolution_eq_tsum_inv_mul, ringConvolution_eq_tsum_div,
      ← (MulOpposite.opEquiv (α := G)).tsum_eq]
    exact tsum_congr fun y ↦ mul_comm _ _
  calc ∑' x, (f ⋆ᵣ g) x ^ 2
      = ∑' x : Gᵐᵒᵖ, ((g ∘ MulOpposite.unop) ⋆ᵣ (f ∘ MulOpposite.unop)) x ^ 2 := by
        simp only [hop]
        exact MulOpposite.opEquiv.tsum_eq fun x ↦
          ((g ∘ MulOpposite.unop) ⋆ᵣ (f ∘ MulOpposite.unop)) x ^ 2
    _ ≤ _ := tsum_ringConvolution_sq_le _ _
    _ = (∑' x, f x) ^ 2 * ∑' x, g x ^ 2 := by
        rw [← MulOpposite.opEquiv.symm.tsum_eq f, ← MulOpposite.opEquiv.symm.tsum_eq (g · ^ 2)]
        simp only [MulOpposite.opEquiv_symm_apply, Function.comp_apply]

/-- **Young's inequality** `‖f ⋆ g‖₂ ≤ ‖f‖₁ ‖g‖₂` for families in `ℝ≥0∞` on an additive group,
with the `ℓ²` norms written as square roots of sums of squares. -/
theorem tsum_addRingConvolution_sq_rpow_le' [AddGroup G] (f g : G → ℝ≥0∞) :
    (∑' x, (f ⋆ᵣ₊ g) x ^ 2) ^ (2⁻¹ : ℝ) ≤ (∑' x, f x) * (∑' x, g x ^ 2) ^ (2⁻¹ : ℝ) := by
  refine (ENNReal.rpow_le_rpow (tsum_addRingConvolution_sq_le' f g) (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  exact_mod_cast ENNReal.pow_rpow_inv_natCast two_ne_zero _

/-- **Almost orthogonal sums are dominated by a convolution.** Let `t ⊆ A` be a finite set of
indices and let `N j` vanish unless `k - j ∈ S`, and be at most `K n j` when `k - j ∈ S`. If the
weight `w` splits as `w k ≤ w (k - j) w j` for those `j`, then `w k ∑_{j ∈ t} N j` is at most the
convolution at `k` of the kernel `K w` on `S` with the weighted family `w n` on `A`. This is how
the weighted blocks of a sum of almost orthogonal pieces are bounded before Young's inequality. -/
theorem mul_sum_le_addRingConvolution [AddGroup G] {S A : Set G} {w N n : G → ℝ≥0∞} {K : ℝ≥0∞}
    {k : G} {t : Finset G} (htA : (t : Set G) ⊆ A)
    (hw : ∀ j ∈ t, k - j ∈ S → w k ≤ w (k - j) * w j)
    (hnear : ∀ j ∈ t, k - j ∈ S → N j ≤ K * n j) (hfar : ∀ j ∈ t, k - j ∉ S → N j = 0) :
    w k * ∑ j ∈ t, N j ≤ (S.indicator (fun d ↦ K * w d) ⋆ᵣ₊ A.indicator fun j ↦ w j * n j) k := by
  rw [addRingConvolution_eq_tsum_sub, Finset.mul_sum, sum_eq_tsum_indicator]
  refine _root_.tsum_le_tsum fun j ↦ ?_
  by_cases hj : j ∈ t
  · rw [Set.indicator_of_mem (Finset.mem_coe.2 hj), Set.indicator_of_mem (htA hj)]
    by_cases hd : k - j ∈ S
    · rw [Set.indicator_of_mem hd]
      calc w k * N j ≤ w (k - j) * w j * (K * n j) := by
            gcongr
            exacts [hw j hj hd, hnear j hj hd]
        _ = K * w (k - j) * (w j * n j) := by ring
    · simp [hfar j hj hd]
  · rw [Set.indicator_of_notMem (by exact_mod_cast hj)]
    exact zero_le

/-- **The weighted (tame) convolution estimate.** If the weight `ω` satisfies
`ω (x + y) ≤ c (ω x + ω y)`, then
`‖ω (f ⋆ g)‖₂² ≤ 2 c² (‖g‖₁² ‖ω f‖₂² + ‖f‖₁² ‖ω g‖₂²)`. -/
theorem tsum_sq_mul_addRingConvolution_le [AddGroup G] {ω : G → ℝ≥0∞} {c : ℝ≥0∞}
    (hω : ∀ x y, ω (x + y) ≤ c * (ω x + ω y)) (f g : G → ℝ≥0∞) :
    ∑' x, (ω x * (f ⋆ᵣ₊ g) x) ^ 2 ≤
      2 * c ^ 2 * ((∑' x, g x) ^ 2 * (∑' x, (ω x * f x) ^ 2) +
        (∑' x, f x) ^ 2 * ∑' x, (ω x * g x) ^ 2) := by
  -- Splitting the weight between the two factors bounds the weighted convolution pointwise.
  have hpt (x : G) : ω x * (f ⋆ᵣ₊ g) x ≤
      c * (((fun y ↦ ω y * f y) ⋆ᵣ₊ g) x + (f ⋆ᵣ₊ fun y ↦ ω y * g y) x) := by
    simp_rw [addRingConvolution_eq_tsum_sub, ← _root_.tsum_add, ← ENNReal.tsum_mul_left]
    refine _root_.tsum_le_tsum fun y ↦ ?_
    calc ω x * (f (x - y) * g y) ≤ c * (ω (x - y) + ω y) * (f (x - y) * g y) := by
          gcongr
          simpa using hω (x - y) y
      _ = c * (ω (x - y) * f (x - y) * g y + f (x - y) * (ω y * g y)) := by ring
  -- `(a + b) ^ 2 ≤ 2 (a ^ 2 + b ^ 2)`, the power mean inequality with exponent `2`.
  have hsq (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b one_le_two
    norm_num [ENNReal.rpow_two] at h
    exact h
  calc ∑' x, (ω x * (f ⋆ᵣ₊ g) x) ^ 2
      ≤ ∑' x, 2 * c ^ 2 * (((fun y ↦ ω y * f y) ⋆ᵣ₊ g) x ^ 2 +
          (f ⋆ᵣ₊ fun y ↦ ω y * g y) x ^ 2) := by
        refine _root_.tsum_le_tsum fun x ↦ ?_
        grw [hpt x, mul_pow, hsq]
        exact le_of_eq (by ring)
    _ ≤ 2 * c ^ 2 * ((∑' x, g x) ^ 2 * (∑' x, (ω x * f x) ^ 2) +
          (∑' x, f x) ^ 2 * ∑' x, (ω x * g x) ^ 2) := by
        rw [ENNReal.tsum_mul_left, _root_.tsum_add]
        gcongr
        · exact tsum_addRingConvolution_sq_le _ _
        · exact tsum_addRingConvolution_sq_le' _ _

end ENNReal

section Real

open TauCeti

variable {G : Type*} [Group G] {μ f h : G → ℝ}

/-- Pointwise, `(μ ⋆ᵣ f)(x)²` is at most the square of the convolution of the norms. -/
private theorem ofReal_ringConvolution_sq_le (μ f : G → ℝ) (x : G) :
    ENNReal.ofReal ((μ ⋆ᵣ f) x ^ 2) ≤ ((fun s ↦ ‖μ s‖ₑ) ⋆ᵣ fun s ↦ ‖f s‖ₑ) x ^ 2 := by
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
  gcongr
  rw [ringConvolution_eq_tsum_inv_mul, ringConvolution_eq_tsum_inv_mul]
  exact eNorm_tsum_le_tsum_eNorm.trans_eq (tsum_congr fun s ↦ eNorm_mul _ _)

omit [Group G] in
/-- For summable `μ` and square-summable `f`, `‖μ‖₁² ‖f‖₂²` computed in `ℝ≥0∞` is the real
`(∑' s, |μ s|)² ∑' x, f x²`. -/
private theorem tsum_enorm_sq_mul_tsum_enorm_sq (hμ : Summable μ)
    (hf : Summable fun x ↦ f x ^ 2) :
    (∑' s, ‖μ s‖ₑ) ^ 2 * ∑' x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal ((∑' s, |μ s|) ^ 2 * ∑' x, f x ^ 2) := by
  have h1 : ∑' s, ‖μ s‖ₑ = ENNReal.ofReal (∑' s, |μ s|) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hμ.abs]
    simp only [Real.eNorm_eq_ofReal_abs]
  have h2 : ∑' x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∑' x, f x ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hf]
    refine tsum_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h1, h2, ← ENNReal.ofReal_pow (tsum_nonneg fun _ ↦ abs_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]

omit [Group G] in
/-- The `ℝ≥0∞` form `∑' x, ofReal (u x ^ 2) ≤ ofReal ((∑' s, |μ s|) ^ 2 * ∑' x, f x ^ 2)` of
Young's inequality gives square-summability of `u` and the same bound in `ℝ`. -/
private theorem summable_sq_and_tsum_sq_le_of_tsum_ofReal_le {u : G → ℝ}
    (h : ∑' x, ENNReal.ofReal (u x ^ 2) ≤ ENNReal.ofReal ((∑' s, |μ s|) ^ 2 * ∑' x, f x ^ 2)) :
    (Summable fun x ↦ u x ^ 2) ∧ ∑' x, u x ^ 2 ≤ (∑' s, |μ s|) ^ 2 * ∑' x, f x ^ 2 := by
  have hs : Summable fun x ↦ u x ^ 2 := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.summable_toReal (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hs, ?_⟩
  rwa [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))] at h

omit [Group G] in
/-- The `ℝ≥0∞` form `∑' x, ofReal (u x ^ 2) ≤ ofReal ((∑' s, |μ s|) ^ 2 * ∑' x, f x ^ 2)` of
Young's inequality gives `‖u‖₂ ≤ (∑' s, |μ s|) ‖f‖₂`. -/
private theorem l2Norm_le_of_tsum_ofReal_le {u : G → ℝ}
    (h : ∑' x, ENNReal.ofReal (u x ^ 2) ≤ ENNReal.ofReal ((∑' s, |μ s|) ^ 2 * ∑' x, f x ^ 2)) :
    l2Norm u ≤ (∑' s, |μ s|) * l2Norm f := by
  rw [l2Norm_def, l2Norm_def, ← Real.sqrt_sq (tsum_nonneg fun _ ↦ abs_nonneg _),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (summable_sq_and_tsum_sq_le_of_tsum_ofReal_le h).2

/-- **Young's inequality** `‖μ ⋆ f‖₂ ≤ ‖μ‖₁ ‖f‖₂` for real families on a group, in squared form
and in `ℝ≥0∞`: for summable `μ` and square-summable `f`,
`∑' x, ofReal ((μ ⋆ᵣ f) x ^ 2) ≤ ofReal ((∑' s, |μ s|) ^ 2 * ∑' x, f x ^ 2)`. -/
theorem tsum_ofReal_ringConvolution_sq_le (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2) :
    ∑' x, ENNReal.ofReal ((μ ⋆ᵣ f) x ^ 2) ≤
      ENNReal.ofReal ((∑' s, |μ s|) ^ 2 * ∑' x, f x ^ 2) :=
  calc ∑' x, ENNReal.ofReal ((μ ⋆ᵣ f) x ^ 2)
      ≤ ∑' x, ((fun s ↦ ‖μ s‖ₑ) ⋆ᵣ fun s ↦ ‖f s‖ₑ) x ^ 2 :=
        _root_.tsum_le_tsum (ofReal_ringConvolution_sq_le μ f)
    _ ≤ (∑' s, ‖μ s‖ₑ) ^ 2 * ∑' x, ‖f x‖ₑ ^ 2 := tsum_ringConvolution_sq_le' _ _
    _ = _ := tsum_enorm_sq_mul_tsum_enorm_sq hμ hf

/-- For summable `μ` on a group, convolution by `μ` maps square-summable real functions to
square-summable functions. -/
theorem summable_ringConvolution_sq (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2) :
    Summable fun x ↦ (μ ⋆ᵣ f) x ^ 2 :=
  (summable_sq_and_tsum_sq_le_of_tsum_ofReal_le (tsum_ofReal_ringConvolution_sq_le hμ hf)).1

/-- On a left-cancellative monoid, the convolution `μ ⋆ᵣ φ` of a summable real family `μ` with a
square-summable one `φ` exists. -/
theorem convolutionExists_of_summable_of_summable_sq {M : Type*} [LeftCancelMonoid M]
    {μ φ : M → ℝ} (hμ : Summable μ) (hφ : Summable fun x ↦ φ x ^ 2) :
    ConvolutionExists (.mul ℕ ℝ) μ φ := by
  -- `φ` is in `ℓ²`, hence bounded, so the convolution exists for the bilinear map
  -- `ContinuousLinearMap.mul ℝ ℝ`; on each term it acts as `LinearMap.mul ℕ ℝ` does.
  have h := convolutionExists_of_memℓp' (ContinuousLinearMap.mul ℝ ℝ)
    ((memℓp_gen_iff (by simp)).2 (by simpa using hμ.abs))
    ((memℓp_two_iff_summable_sq.2 hφ).of_exponent_ge le_top)
  unfold ConvolutionExists ConvolutionExistsAt at h ⊢
  exact fun x ↦ (h x).congr fun ab ↦ by simp

/-- **Young's inequality** `‖μ ⋆ f‖₂ ≤ ‖μ‖₁ ‖f‖₂` for real families on a group, in squared form:
for summable `μ` and square-summable `f`,
`∑' x, (μ ⋆ᵣ f) x ^ 2 ≤ (∑' s, |μ s|) ^ 2 * ∑' x, f x ^ 2`. -/
theorem tsum_ringConvolution_sq_le_real (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2) :
    ∑' x, (μ ⋆ᵣ f) x ^ 2 ≤ (∑' s, |μ s|) ^ 2 * ∑' x, f x ^ 2 :=
  (summable_sq_and_tsum_sq_le_of_tsum_ofReal_le (tsum_ofReal_ringConvolution_sq_le hμ hf)).2

/-- **Young's inequality** for real families on a group: for summable `μ` and square-summable
`f`, `‖μ ⋆ᵣ f‖₂ ≤ (∑' s, |μ s|) ‖f‖₂`. -/
theorem l2Norm_ringConvolution_le (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2) :
    l2Norm (μ ⋆ᵣ f) ≤ (∑' s, |μ s|) * l2Norm f :=
  l2Norm_le_of_tsum_ofReal_le (tsum_ofReal_ringConvolution_sq_le hμ hf)

/-- For nonnegative `μ` with sum `m` on a group and square-summable `f`,
`‖μ ⋆ᵣ f‖₂ ≤ m ‖f‖₂`. -/
theorem l2Norm_ringConvolution_le_of_nonneg {m : ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : HasSum μ m)
    (hf : Summable fun x ↦ f x ^ 2) : l2Norm (μ ⋆ᵣ f) ≤ m * l2Norm f := by
  have habs : (fun s ↦ |μ s|) = μ := funext fun s ↦ abs_of_nonneg (h0 s)
  simpa only [habs, hμ.tsum_eq] using l2Norm_ringConvolution_le hμ.summable hf

/-- **Young's inequality** in the other orientation, `‖f ⋆ μ‖₂ ≤ ‖μ‖₁ ‖f‖₂`, for real families on
a group: for square-summable `f` and summable `μ`, `‖f ⋆ᵣ μ‖₂ ≤ (∑' s, |μ s|) ‖f‖₂`. -/
theorem l2Norm_ringConvolution_le_of_summable_right (hf : Summable fun x ↦ f x ^ 2)
    (hμ : Summable μ) :
    l2Norm (f ⋆ᵣ μ) ≤ (∑' s, |μ s|) * l2Norm f :=
  l2Norm_le_of_tsum_ofReal_le <|
    calc ∑' x, ENNReal.ofReal ((f ⋆ᵣ μ) x ^ 2)
        ≤ ∑' x, ((fun s ↦ ‖f s‖ₑ) ⋆ᵣ fun s ↦ ‖μ s‖ₑ) x ^ 2 :=
          _root_.tsum_le_tsum (ofReal_ringConvolution_sq_le f μ)
      _ ≤ (∑' s, ‖μ s‖ₑ) ^ 2 * ∑' x, ‖f x‖ₑ ^ 2 := tsum_ringConvolution_sq_le _ _
      _ = _ := tsum_enorm_sq_mul_tsum_enorm_sq hμ hf

/-- A bound `‖μ ⋆ᵣ f‖₂ ≤ r ‖f‖₂` for every finitely supported `f` forces `0 ≤ r`. -/
theorem nonneg_of_forall_l2Norm_ringConvolution_le {M : Type*} [Monoid M] {μ : M → ℝ} {r : ℝ}
    (hr : ∀ f : M →₀ ℝ, l2Norm (μ ⋆ᵣ ⇑f) ≤ r * l2Norm ⇑f) : 0 ≤ r := by
  classical
  have h1 := (l2Norm_nonneg _).trans (hr (Finsupp.single 1 1))
  rwa [Finsupp.coe_single, l2Norm_pi_single, abs_one, mul_one] at h1

/-- **Bounds on finitely supported functions extend to `ℓ²`.** If convolution by a summable `μ`
on a group satisfies `‖μ ⋆ᵣ f‖₂ ≤ r ‖f‖₂` for every finitely supported `f`, then it does so for
every square-summable `g`. -/
theorem l2Norm_ringConvolution_le_of_forall_finsupp {r : ℝ} (hμ : Summable μ)
    (hr : ∀ f : G →₀ ℝ, l2Norm (μ ⋆ᵣ ⇑f) ≤ r * l2Norm ⇑f) {g : G → ℝ}
    (hg : Summable fun x ↦ g x ^ 2) : l2Norm (μ ⋆ᵣ g) ≤ r * l2Norm g := by
  have hr0 : 0 ≤ r := nonneg_of_forall_l2Norm_ringConvolution_le hr
  classical
  set m := ∑' s, |μ s|
  have hm : 0 ≤ m := tsum_nonneg fun _ ↦ abs_nonneg _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- split `g` into its restriction `f` to a finite set `s` and a remainder `h` of small norm
  obtain ⟨s, hs⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero fun x ↦ g x ^ 2)).2
    ((ε / (m + 1)) ^ 2) (by positivity)).exists
  set f : G →₀ ℝ := Finsupp.ofSupportFinite ((s : Set G).indicator g)
    (s.finite_toSet.subset Set.support_indicator_subset)
  set h := (s : Set G)ᶜ.indicator g
  have hgfh : g = ⇑f + h := by
    simp only [f, h, Finsupp.ofSupportFinite_coe, Set.indicator_self_add_compl]
  have habs (t : Set G) (x : G) : |t.indicator g x| ≤ |g x| := by
    by_cases hx : x ∈ t <;> simp [hx]
  have hsq (t : Set G) : Summable fun x ↦ t.indicator g x ^ 2 :=
    hg.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun x ↦ sq_le_sq.2 (habs t x)
  have hfs : Summable fun x ↦ f x ^ 2 := by
    simpa only [f, Finsupp.ofSupportFinite_coe] using hsq _
  have hf : l2Norm ⇑f ≤ l2Norm g := by
    simpa only [f, Finsupp.ofSupportFinite_coe] using l2Norm_le_l2Norm_of_abs_le hg (habs _)
  have hh : l2Norm h ≤ ε / (m + 1) := by
    have hsq' : (fun x ↦ h x ^ 2) = ((s : Set G)ᶜ).indicator fun x ↦ g x ^ 2 := by
      funext x
      by_cases hx : x ∈ (s : Set G)ᶜ <;> simp [h, hx]
    rw [l2Norm_def, Real.sqrt_le_left (by positivity), hsq', ← tsum_subtype]
    exact hs.le
  calc l2Norm (μ ⋆ᵣ g) = l2Norm (μ ⋆ᵣ ⇑f + μ ⋆ᵣ h) := by
        rw [hgfh, ringConvolution_add _ _ _ (convolutionExists_of_summable_of_summable_sq hμ hfs)
          (convolutionExists_of_summable_of_summable_sq hμ (hsq _))]
    _ ≤ l2Norm (μ ⋆ᵣ ⇑f) + l2Norm (μ ⋆ᵣ h) :=
        l2Norm_add_le (summable_ringConvolution_sq hμ hfs) (summable_ringConvolution_sq hμ (hsq _))
    _ ≤ r * l2Norm g + m * (ε / (m + 1)) := by
        gcongr
        · exact (hr f).trans (mul_le_mul_of_nonneg_left hf hr0)
        · exact (l2Norm_ringConvolution_le hμ (hsq _)).trans (mul_le_mul_of_nonneg_left hh hm)
    _ ≤ r * l2Norm g + ε := by
        gcongr
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- For summable `μ` and square-summable `f`, the double family
`(x, s) ↦ |μ s| * f (s⁻¹ * x) ^ 2` is summable. -/
private theorem summable_abs_mul_sq_inv_mul (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2) :
    Summable fun p : G × G ↦ |μ p.2| * f (p.2⁻¹ * p.1) ^ 2 := by
  have hrow (s : G) : Summable fun x ↦ |μ s| * f (s⁻¹ * x) ^ 2 :=
    (hf.comp_injective (mul_right_injective s⁻¹)).mul_left |μ s|
  have hcol : Summable fun s ↦ ∑' x, |μ s| * f (s⁻¹ * x) ^ 2 := by
    refine (hμ.abs.mul_right (∑' x, f x ^ 2)).congr fun s ↦ ?_
    rw [tsum_mul_left]
    exact congrArg (|μ s| * ·) ((Equiv.mulLeft s⁻¹).tsum_eq fun y ↦ f y ^ 2).symm
  have hA : Summable fun q : G × G ↦ |μ q.1| * f (q.1⁻¹ * q.2) ^ 2 :=
    (summable_prod_of_nonneg fun q ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)).2 ⟨hrow, hcol⟩
  exact hA.prod_symm

/-- For summable `μ` and square-summable `f` and `h` on a group, the double family
`(x, s) ↦ μ s * f (s⁻¹ * x) * h x`, whose iterated sum over `s` and then `x` is the pairing
`∑' x, (μ ⋆ᵣ f) x * h x`, is summable. -/
theorem summable_mul_inv_mul_mul (hμ : Summable μ) (hf : Summable fun x ↦ f x ^ 2)
    (hh : Summable fun x ↦ h x ^ 2) :
    Summable fun p : G × G ↦ μ p.2 * f (p.2⁻¹ * p.1) * h p.1 := by
  -- The terms are dominated by `|μ s| * f (s⁻¹ * x) ^ 2 + h x ^ 2 * |μ s|`.
  refine ((summable_abs_mul_sq_inv_mul hμ hf).add
    (hh.mul_of_nonneg hμ.abs (fun _ ↦ sq_nonneg _) fun _ ↦ abs_nonneg _)).of_norm_bounded
    fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  nlinarith [abs_nonneg (μ p.2),
    mul_nonneg (abs_nonneg (μ p.2)) (sq_nonneg (|f (p.2⁻¹ * p.1)| - |h p.1|)),
    sq_abs (f (p.2⁻¹ * p.1)), sq_abs (h p.1)]

/-- The `ℓ²` pairing with a convolution, summed over the steps first: for summable `μ` and
square-summable `f` and `h` on a group,
`∑' x, (μ ⋆ᵣ f) x * h x = ∑' s, μ s * ∑' x, f (s⁻¹ * x) * h x`. -/
theorem tsum_ringConvolution_mul_eq_tsum_mul_tsum (hμ : Summable μ)
    (hf : Summable fun x ↦ f x ^ 2) (hh : Summable fun x ↦ h x ^ 2) :
    ∑' x, (μ ⋆ᵣ f) x * h x = ∑' s, μ s * ∑' x, f (s⁻¹ * x) * h x := by
  have hE := summable_mul_inv_mul_mul hμ hf hh
  calc ∑' x, (μ ⋆ᵣ f) x * h x = ∑' x, ∑' s, μ s * f (s⁻¹ * x) * h x := by
        refine tsum_congr fun x ↦ ?_
        rw [ringConvolution_eq_tsum_inv_mul, ← tsum_mul_right]
    _ = ∑' s, ∑' x, μ s * f (s⁻¹ * x) * h x :=
        (hE.tsum_comm (f := fun x s ↦ μ s * f (s⁻¹ * x) * h x)).symm
    _ = ∑' s, μ s * ∑' x, f (s⁻¹ * x) * h x := by
        refine tsum_congr fun s ↦ ?_
        rw [← tsum_mul_left]
        exact tsum_congr fun x ↦ mul_assoc _ _ _

/-- For summable symmetric `μ` (`μ g⁻¹ = μ g`) on a group, convolution by `μ` is symmetric for
the `ℓ²` pairing of square-summable real functions: `⟨μ ⋆ᵣ f, h⟩ = ⟨f, μ ⋆ᵣ h⟩`. -/
theorem tsum_ringConvolution_mul_eq_tsum_mul_ringConvolution (hμ : Summable μ)
    (hs : ∀ g, μ g⁻¹ = μ g) (hf : Summable fun x ↦ f x ^ 2) (hh : Summable fun x ↦ h x ^ 2) :
    ∑' x, (μ ⋆ᵣ f) x * h x = ∑' x, f x * (μ ⋆ᵣ h) x := by
  set E : G × G → ℝ := fun p ↦ μ p.2 * f (p.2⁻¹ * p.1) * h p.1 with hE_def
  have hE : Summable E := summable_mul_inv_mul_mul hμ hf hh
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

/-- **Polarization** for a symmetric convolution: for summable symmetric `μ` and square-summable
`a` and `b`, `⟨μ ⋆ᵣ (a + b), a + b⟩ - ⟨μ ⋆ᵣ (a - b), a - b⟩ = 4 ⟨μ ⋆ᵣ a, b⟩`, and the
parallelogram law `‖a + b‖₂² + ‖a - b‖₂² = 2 (‖a‖₂² + ‖b‖₂²)`. -/
private theorem polarization_ringConvolution (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g)
    {a b : G → ℝ} (ha : Summable fun x ↦ a x ^ 2) (hb : Summable fun x ↦ b x ^ 2) :
    ∑' x, (μ ⋆ᵣ (a + b)) x * (a + b) x - ∑' x, (μ ⋆ᵣ (a - b)) x * (a - b) x =
        4 * ∑' x, (μ ⋆ᵣ a) x * b x ∧
      l2Norm (a + b) ^ 2 + l2Norm (a - b) ^ 2 = 2 * (l2Norm a ^ 2 + l2Norm b ^ 2) := by
  have hab : Summable fun x ↦ (a + b) x ^ 2 := memℓp_two_iff_summable_sq.1
    ((memℓp_two_iff_summable_sq.2 ha).add (memℓp_two_iff_summable_sq.2 hb))
  have hd : Summable fun x ↦ (a - b) x ^ 2 := memℓp_two_iff_summable_sq.1
    ((memℓp_two_iff_summable_sq.2 ha).sub (memℓp_two_iff_summable_sq.2 hb))
  have hadd : μ ⋆ᵣ (a + b) = μ ⋆ᵣ a + μ ⋆ᵣ b :=
    ringConvolution_add _ _ _ (convolutionExists_of_summable_of_summable_sq hμ ha)
      (convolutionExists_of_summable_of_summable_sq hμ hb)
  have hsub : μ ⋆ᵣ (a - b) = μ ⋆ᵣ a - μ ⋆ᵣ b := by
    rw [eq_sub_iff_add_eq, ← ringConvolution_add _ _ _
      (convolutionExists_of_summable_of_summable_sq hμ hd)
      (convolutionExists_of_summable_of_summable_sq hμ hb), sub_add_cancel]
  have hAb := summable_mul_of_summable_sq (summable_ringConvolution_sq hμ ha) hb
  have hBa := summable_mul_of_summable_sq (summable_ringConvolution_sq hμ hb) ha
  have hsym : ∑' x, (μ ⋆ᵣ b) x * a x = ∑' x, (μ ⋆ᵣ a) x * b x := by
    rw [tsum_ringConvolution_mul_eq_tsum_mul_ringConvolution hμ hs ha hb]
    exact tsum_congr fun x ↦ mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [← (summable_mul_of_summable_sq (summable_ringConvolution_sq hμ hab) hab).tsum_sub
      (summable_mul_of_summable_sq (summable_ringConvolution_sq hμ hd) hd)]
    calc ∑' x, ((μ ⋆ᵣ (a + b)) x * (a + b) x - (μ ⋆ᵣ (a - b)) x * (a - b) x)
        = ∑' x, (2 * ((μ ⋆ᵣ a) x * b x) + 2 * ((μ ⋆ᵣ b) x * a x)) := by
          refine tsum_congr fun x ↦ ?_
          simp only [hadd, hsub, Pi.add_apply, Pi.sub_apply]
          ring
      _ = 4 * ∑' x, (μ ⋆ᵣ a) x * b x := by
          rw [(hAb.mul_left 2).tsum_add (hBa.mul_left 2), tsum_mul_left, tsum_mul_left, hsym]
          ring
  · rw [sq_l2Norm, sq_l2Norm, sq_l2Norm, sq_l2Norm, ← hab.tsum_add hd,
      ← ha.tsum_add hb, ← tsum_mul_left]
    exact tsum_congr fun x ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- For summable symmetric `μ` on a group, a bound `|⟨μ ⋆ᵣ φ, φ⟩| ≤ c ‖φ‖₂²` on the quadratic
form gives `2 ⟨μ ⋆ᵣ a, b⟩ ≤ c (‖a‖₂² + ‖b‖₂²)` for finitely supported `a` and `b`. -/
private theorem two_mul_tsum_ringConvolution_mul_le (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g)
    {c : ℝ} (hc : ∀ φ : G →₀ ℝ, |∑' x, (μ ⋆ᵣ ⇑φ) x * φ x| ≤ c * l2Norm ⇑φ ^ 2)
    (a b : G →₀ ℝ) :
    2 * ∑' x, (μ ⋆ᵣ ⇑a) x * b x ≤ c * (l2Norm ⇑a ^ 2 + l2Norm ⇑b ^ 2) := by
  obtain ⟨hpol, hpar⟩ := polarization_ringConvolution (a := ⇑a) (b := ⇑b) hμ hs
    (summable_of_ne_finset_zero (s := a.support) fun x hx ↦ by
      simp [Finsupp.notMem_support_iff.1 hx])
    (summable_of_ne_finset_zero (s := b.support) fun x hx ↦ by
      simp [Finsupp.notMem_support_iff.1 hx])
  have h1 := (le_abs_self _).trans (hc (a + b))
  have h2 := (neg_le_abs _).trans (hc (a - b))
  rw [FunLike.coe_add] at h1
  rw [FunLike.coe_sub] at h2
  have h3 := congrArg (c * ·) hpar
  simp only [mul_add] at h3
  linarith

/-- **A symmetric convolution operator is bounded by its quadratic form.** Let `μ` be summable
and symmetric (`μ g⁻¹ = μ g`) on a group. If `|⟨μ ⋆ᵣ φ, φ⟩| ≤ c ‖φ‖₂²` for every
finitely supported `φ`, then `‖μ ⋆ᵣ f‖₂ ≤ c ‖f‖₂` for every square-summable `f`. This is the
counterpart, for convolution on real functions and a test only on finitely supported functions, of
`ContinuousLinearMap.norm_eq_iSup_rayleighQuotient` for symmetric operators. -/
theorem l2Norm_ringConvolution_le_of_forall_abs_tsum_mul_le (hμ : Summable μ)
    (hs : ∀ g, μ g⁻¹ = μ g) {c : ℝ}
    (hc : ∀ φ : G →₀ ℝ, |∑' x, (μ ⋆ᵣ ⇑φ) x * φ x| ≤ c * l2Norm ⇑φ ^ 2)
    (hf : Summable fun x ↦ f x ^ 2) : l2Norm (μ ⋆ᵣ f) ≤ c * l2Norm f := by
  classical
  have hc0 : 0 ≤ c := by
    have h := (abs_nonneg _).trans (hc (Finsupp.single 1 1))
    rwa [Finsupp.coe_single, l2Norm_pi_single, abs_one, one_pow, mul_one] at h
  refine l2Norm_ringConvolution_le_of_forall_finsupp hμ (fun φ ↦ ?_) hf
  set u := μ ⋆ᵣ ⇑φ
  -- Pair `φ` with the restriction `t • u` of `u = μ ⋆ᵣ φ` to a finite set `S`: this bounds every
  -- partial sum `A = ∑ x ∈ S, u x ^ 2` by `c² ‖φ‖₂²`.
  have hS (S : Finset G) : ∑ x ∈ S, u x ^ 2 ≤ c ^ 2 * l2Norm ⇑φ ^ 2 := by
    have key (t : ℝ) : 2 * t * ∑ x ∈ S, u x ^ 2 ≤
        c * (l2Norm ⇑φ ^ 2 + t ^ 2 * ∑ x ∈ S, u x ^ 2) := by
      set b : G →₀ ℝ := Finsupp.ofSupportFinite ((S : Set G).indicator (t • u))
        (S.finite_toSet.subset Set.support_indicator_subset)
      have hb (x : G) : b x = (S : Set G).indicator (t • u) x := by
        simp only [b, Finsupp.ofSupportFinite_coe]
      have hzero {F : G → ℝ} (hF : ∀ x, x ∉ S → F x = 0) : ∑' x, F x = ∑ x ∈ S, F x :=
        tsum_eq_sum fun x hx ↦ hF x hx
      have hpair : ∑' x, u x * b x = t * ∑ x ∈ S, u x ^ 2 := by
        rw [hzero fun x hx ↦ by simp [hb, hx], Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx ↦ by simp [hb, hx]; ring
      have hnorm : l2Norm ⇑b ^ 2 = t ^ 2 * ∑ x ∈ S, u x ^ 2 := by
        rw [sq_l2Norm, hzero fun x hx ↦ by simp [hb, hx], Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx ↦ by simp [hb, hx]; ring
      have h := two_mul_tsum_ringConvolution_mul_le hμ hs hc φ b
      rw [hpair, hnorm] at h
      linarith
    rcases hc0.eq_or_lt with hc0 | hc0
    · have h := key 1
      rw [← hc0] at h ⊢
      nlinarith
    · have h := key c⁻¹
      have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0.ne'
      have e : c * (l2Norm ⇑φ ^ 2 + c⁻¹ ^ 2 * ∑ x ∈ S, u x ^ 2) =
          c * l2Norm ⇑φ ^ 2 + c⁻¹ * ∑ x ∈ S, u x ^ 2 := by
        field_simp
      rw [e] at h
      have h' := mul_le_mul_of_nonneg_left (show c⁻¹ * ∑ x ∈ S, u x ^ 2 ≤ c * l2Norm ⇑φ ^ 2 by
        linarith) hc0.le
      rw [← mul_assoc, hcc, one_mul, ← mul_assoc, ← sq] at h'
      exact h'
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc0 (l2Norm_nonneg _)) ?_
  rw [sq_l2Norm, mul_pow]
  exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hS

end Real

section Seminormed

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On an additive monoid, the norm of a convolution is bounded by `‖L‖ₑ` times the convolution
of the norms. -/
theorem enorm_addConvolution_le (L : E →L[𝕜] E' →L[𝕜] F) {M : Type*} [AddMonoid M] (f : M → E)
    (g : M → E') (x : M) :
    ‖(f ⋆₊[L.toLinearMap₁₂] g) x‖ₑ ≤ ‖L‖ₑ * ((‖f ·‖ₑ) ⋆ᵣ₊ (‖g ·‖ₑ)) x := by
  simp only [addRingConvolution_apply, addConvolution, ← ENNReal.tsum_mul_left]
  refine eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum fun ab ↦ ?_)
  rw [← mul_assoc]
  exact L.le_opENorm₂ _ _

/-- **The weighted `ℓ²` convolution estimate.** For `s ≥ 0`, convolution through a continuous
bilinear map `L` satisfies, with the weights `(1 + ‖x‖) ^ s`,
`‖(1 + ‖x‖) ^ s (a ⋆ b)‖₂² ≤ 4 ^ (s + 1) ‖L‖² (∑' x, (1 + ‖x‖) ^ (-2 s)) ‖(1 + ‖x‖) ^ s a‖₂²
‖(1 + ‖x‖) ^ s b‖₂²`.
The sums are unconditional sums in `ℝ≥0∞`. On `ℤ`, the inverse-weight sum
`∑' x, (1 + ‖x‖) ^ (-2 s)` is finite when `s > 1 / 2` (`TauCeti.summable_one_add_abs_int_rpow`),
so the bound is finite whenever the weighted square sums of `a` and `b` are also finite. -/
theorem tsum_sq_one_add_norm_rpow_mul_enorm_addConvolution_le {G : Type*}
    [SeminormedAddGroup G] (L : E →L[𝕜] E' →L[𝕜] F) {s : ℝ} (hs : 0 ≤ s) (a : G → E)
    (b : G → E') :
    ∑' x, (ENNReal.ofReal ((1 + ‖x‖) ^ s) * ‖(a ⋆₊[L.toLinearMap₁₂] b) x‖ₑ) ^ 2 ≤
      ENNReal.ofReal (4 ^ (s + 1)) * ‖L‖ₑ ^ 2 *
        (∑' x : G, ENNReal.ofReal ((1 + ‖x‖) ^ (-2 * s))) *
        (∑' x, (ENNReal.ofReal ((1 + ‖x‖) ^ s) * ‖a x‖ₑ) ^ 2) *
        ∑' x, (ENNReal.ofReal ((1 + ‖x‖) ^ s) * ‖b x‖ₑ) ^ 2 := by
  set ω : G → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + ‖x‖) ^ s) with hω_def
  set K := ∑' x : G, ENNReal.ofReal ((1 + ‖x‖) ^ (-2 * s))
  set α : G → ℝ≥0∞ := fun x ↦ ‖a x‖ₑ with hα
  set β : G → ℝ≥0∞ := fun x ↦ ‖b x‖ₑ with hβ
  -- The weight is submultiplicative up to the constant `2 ^ s`.
  have hω (x y : G) : ω (x + y) ≤ ENNReal.ofReal (2 ^ s) * (ω x + ω y) := by
    simp only [hω_def]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (TauCeti.one_add_norm_add_rpow_le hs x y)
  have hc : 2 * ENNReal.ofReal (2 ^ s) ^ 2 * 2 = ENNReal.ofReal (4 ^ (s + 1)) := by
    have h4 : (4 : ℝ) ^ (s + 1) = 2 * (2 ^ s) ^ 2 * 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two, mul_comm s, Real.rpow_mul zero_le_two]
      norm_num
      ring
    rw [h4, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  calc ∑' x, (ω x * ‖(a ⋆₊[L.toLinearMap₁₂] b) x‖ₑ) ^ 2
      ≤ ∑' x, (‖L‖ₑ * (ω x * (α ⋆ᵣ₊ β) x)) ^ 2 := by
        refine _root_.tsum_le_tsum fun x ↦ ?_
        rw [mul_left_comm]
        gcongr
        exact enorm_addConvolution_le L a b x
    _ = ‖L‖ₑ ^ 2 * ∑' x, (ω x * (α ⋆ᵣ₊ β) x) ^ 2 := by
        simp_rw [mul_pow, ENNReal.tsum_mul_left]
    _ ≤ ‖L‖ₑ ^ 2 * (2 * ENNReal.ofReal (2 ^ s) ^ 2 * ((∑' x, β x) ^ 2 *
          (∑' x, (ω x * α x) ^ 2) + (∑' x, α x) ^ 2 * ∑' x, (ω x * β x) ^ 2)) := by
        gcongr
        exact tsum_sq_mul_addRingConvolution_le hω α β
    _ ≤ ‖L‖ₑ ^ 2 * (2 * ENNReal.ofReal (2 ^ s) ^ 2 * (K * (∑' x, (ω x * β x) ^ 2) *
          (∑' x, (ω x * α x) ^ 2) + K * (∑' x, (ω x * α x) ^ 2) * ∑' x, (ω x * β x) ^ 2)) := by
        gcongr
        · exact TauCeti.sq_tsum_le_tsum_one_add_norm_rpow_mul s β
        · exact TauCeti.sq_tsum_le_tsum_one_add_norm_rpow_mul s α
    _ = _ := by simp only [hω_def, hα, hβ]; rw [← hc]; ring

/-- The weighted `ℓ²` convolution estimate on `ℤ`, as an inequality in `ℝ≥0∞` between real sums. -/
private theorem ofReal_tsum_sq_one_add_abs_rpow_mul_norm_addConvolution_le
    (L : E →L[𝕜] E' →L[𝕜] F) {s : ℝ} (hs : 1 / 2 < s) {a : ℤ → E} {b : ℤ → E'}
    (ha : Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2)
    (hb : Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖b n‖) ^ 2) :
    ∑' n : ℤ, ENNReal.ofReal (((1 + |(n : ℝ)|) ^ s * ‖(a ⋆₊[L.toLinearMap₁₂] b) n‖) ^ 2) ≤
      ENNReal.ofReal (4 ^ (s + 1) * ‖L‖ ^ 2 * (∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-2 * s)) *
        (∑' n : ℤ, ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2) *
        ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ s * ‖b n‖) ^ 2) := by
  have hK := TauCeti.summable_one_add_abs_int_rpow (r := -2 * s) (by linarith)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (norm_nonneg L), ofReal_norm,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hK,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ha,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hb]
  simp only [TauCeti.ofReal_sq_one_add_abs_rpow_mul_norm]
  simp only [← Int.norm_eq_abs]
  exact tsum_sq_one_add_norm_rpow_mul_enorm_addConvolution_le L (by linarith) a b

/-- For `s > 1 / 2` and a complete target, the convolution of two weighted `ℓ²` sequences on `ℤ`
exists. -/
private theorem addConvolutionExists_of_summable_sq_one_add_abs_rpow_mul_norm [CompleteSpace F]
    (L : E →L[𝕜] E' →L[𝕜] F) {s : ℝ} (hs : 1 / 2 < s) {a : ℤ → E} {b : ℤ → E'}
    (ha : Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2)
    (hb : Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖b n‖) ^ 2) :
    AddConvolutionExists L.toLinearMap₁₂ a b := by
  have hK : ∑' n : ℤ, ENNReal.ofReal ((1 + ‖n‖) ^ (-2 * s)) ≠ ∞ := by
    simp only [Int.norm_eq_abs]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (TauCeti.summable_one_add_abs_int_rpow (r := -2 * s) (by linarith))]
    exact ENNReal.ofReal_ne_top
  -- Weighted `ℓ²` sequences on `ℤ` are summable.
  have hl1 (h : ℤ → ℝ≥0∞) (hh : ∑' n, (ENNReal.ofReal ((1 + ‖n‖) ^ s) * h n) ^ 2 ≠ ∞) :
      ∑' n, h n ≠ ∞ := fun htop ↦ ENNReal.mul_ne_top hK hh <| top_le_iff.1 <| by
    simpa [htop] using TauCeti.sq_tsum_le_tsum_one_add_norm_rpow_mul s h
  have ha' : ∑' n, ‖a n‖ₑ ≠ ∞ := hl1 _ <| by
    simp only [← TauCeti.ofReal_sq_one_add_abs_rpow_mul_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ha]
    exact ENNReal.ofReal_ne_top
  have hb' : ∑' n, ‖b n‖ₑ ≠ ∞ := hl1 _ <| by
    simp only [← TauCeti.ofReal_sq_one_add_abs_rpow_mul_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hb]
    exact ENNReal.ofReal_ne_top
  intro x
  unfold AddConvolutionExistsAt
  refine Summable.of_norm <| tsum_eNorm_ne_top_iff_summable_norm.1 <| ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (eNorm_ne_top (x := L)) (ENNReal.mul_ne_top ha' hb')) ?_
  calc ∑' ab : addFiber x, ‖L.toLinearMap₁₂ (a ab.val.1) (b ab.val.2)‖ₑ
      ≤ ∑' p : ℤ × ℤ, ‖L.toLinearMap₁₂ (a p.1) (b p.2)‖ₑ :=
        _root_.tsum_comp_le_tsum_of_injective Subtype.val_injective
          fun p : ℤ × ℤ ↦ ‖L.toLinearMap₁₂ (a p.1) (b p.2)‖ₑ
    _ ≤ ∑' p : ℤ × ℤ, ‖L‖ₑ * ‖a p.1‖ₑ * ‖b p.2‖ₑ :=
        _root_.tsum_le_tsum fun p ↦ L.le_opENorm₂ _ _
    _ = ‖L‖ₑ * ((∑' n, ‖a n‖ₑ) * ∑' n, ‖b n‖ₑ) := by
        rw [_root_.tsum_prod (f := fun m n ↦ ‖L‖ₑ * ‖a m‖ₑ * ‖b n‖ₑ)]
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_assoc]

/-- The total convolution of two weighted square-summable sequences on `ℤ` is weighted
square-summable for `s > 1 / 2`, without requiring completeness of its target. -/
theorem summable_sq_one_add_abs_rpow_mul_norm_addConvolution
    (L : E →L[𝕜] E' →L[𝕜] F) {s : ℝ} (hs : 1 / 2 < s) {a : ℤ → E} {b : ℤ → E'}
    (ha : Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2)
    (hb : Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖b n‖) ^ 2) :
    Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖(a ⋆₊[L.toLinearMap₁₂] b) n‖) ^ 2 :=
  (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (ofReal_tsum_sq_one_add_abs_rpow_mul_norm_addConvolution_le L hs ha hb))).congr
    fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)

/-- **Convolution of weighted `ℓ²` sequences on `ℤ` is weighted `ℓ²`.** For `s > 1 / 2` and a
complete target, if `(1 + |n|) ^ s ‖a n‖` and `(1 + |n|) ^ s ‖b n‖` are square-summable, then the
convolution `a ⋆ b` exists, so it is the pointwise convolution sum, and
`(1 + |n|) ^ s ‖(a ⋆ b) n‖` is square-summable. -/
theorem addConvolutionExists_and_summable_sq_one_add_abs_rpow_mul_norm_addConvolution
    [CompleteSpace F] (L : E →L[𝕜] E' →L[𝕜] F) {s : ℝ} (hs : 1 / 2 < s) {a : ℤ → E} {b : ℤ → E'}
    (ha : Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2)
    (hb : Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖b n‖) ^ 2) :
    AddConvolutionExists L.toLinearMap₁₂ a b ∧
      Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖(a ⋆₊[L.toLinearMap₁₂] b) n‖) ^ 2 :=
  ⟨addConvolutionExists_of_summable_sq_one_add_abs_rpow_mul_norm L hs ha hb,
    summable_sq_one_add_abs_rpow_mul_norm_addConvolution L hs ha hb⟩

/-- **The weighted `ℓ²` convolution estimate on `ℤ`.** For `s > 1 / 2`,
`∑ₙ ((1 + |n|) ^ s ‖(a ⋆ b) n‖)² ≤ 4 ^ (s + 1) ‖L‖² (∑ₙ (1 + |n|) ^ (-2 s))
(∑ₙ ((1 + |n|) ^ s ‖a n‖)²) (∑ₙ ((1 + |n|) ^ s ‖b n‖)²)`. -/
theorem tsum_sq_one_add_abs_rpow_mul_norm_addConvolution_le
    (L : E →L[𝕜] E' →L[𝕜] F) {s : ℝ} (hs : 1 / 2 < s) {a : ℤ → E} {b : ℤ → E'}
    (ha : Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2)
    (hb : Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s * ‖b n‖) ^ 2) :
    ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ s * ‖(a ⋆₊[L.toLinearMap₁₂] b) n‖) ^ 2 ≤
      4 ^ (s + 1) * ‖L‖ ^ 2 * (∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-2 * s)) *
        (∑' n : ℤ, ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2) *
        ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ s * ‖b n‖) ^ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ sq_nonneg _)
    (summable_sq_one_add_abs_rpow_mul_norm_addConvolution L hs ha hb)]
  exact ofReal_tsum_sq_one_add_abs_rpow_mul_norm_addConvolution_le L hs ha hb

end Seminormed

end DiscreteConvolution
