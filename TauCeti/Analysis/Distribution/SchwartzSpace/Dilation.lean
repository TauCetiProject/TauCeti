/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Data.Set.Pointwise.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-!
# Dilation of Schwartz functions by a commutative group

Let `G` be a commutative group acting continuously and `ℝ`-linearly on a real normed space `E`,
for instance the units of `ℝ` or `ℂ` acting on a normed space over it. An element `a ∈ G` acts on
Schwartz functions on `E` by dilation of the variable,

`r(a) f (x) = f (a • x)`,

and this is a continuous linear map of Schwartz space (`SchwartzMap.compSMulCLM`). Since `G` is
commutative, `r(a b) = r(a) ∘ r(b)`, so `r` is a homomorphism from `G` to the monoid of
continuous linear endomorphisms of `𝓢(E, F)`: a group action of `G` on Schwartz space by
continuous linear automorphisms. For `G = Fˣ` and `E = F = ℝ` or `ℂ` this is the action
`r(a) f (x) = f (x a)` of `Fˣ` on the Schwartz–Bruhat space of an archimedean local field `F` in
Tate's thesis, which underlies the eigendistributions of Tate's local theory. Its transpose acts
on tempered distributions (`TemperedDistribution.contragredientSMul`).

Dilation depends continuously on the scale: as `c → c₀ ≠ 0`, `f (c • ·) → f (c₀ • ·)` in the
topology of Schwartz space (`SchwartzMap.tendsto_dilate`). Near `c = 1` the seminorms of
`f (c • ·) - f` are bounded by `|cⁿ - 1|` and `|c - 1|` times seminorms of `f`
(`SchwartzMap.seminorm_dilate_sub_le`): the `n`-th derivative of `f (c • ·)` is `cⁿ` times that of
`f` at `c • x`, and the mean value inequality along the segment from `x` to `c • x`, all of whose
points have norm at least `‖x‖ / 2`, compares it with the derivative at `x` at the cost of one
more derivative and one more power of `‖x‖`. Since a test function whose support lies in a closed
ball is the limit of dilates supported in the open ball, this is how a tempered distribution that
vanishes on an open ball is seen to vanish on the closed ball.

## Main definitions

* `SchwartzMap.compSMulCLM`: the action `r(a) f = f (a • ·)` of `G` on `𝓢(E, F)`.
* `SchwartzMap.dilate`: the specialization of this action to nonzero real scalars.

## Main results

* `SchwartzMap.exists_comp_const_sub_smul`: affine changes `x ↦ t - c • x` for `c ≠ 0`.
* `SchwartzMap.iteratedFDeriv_dilate`: the iterated derivatives of a dilate.
* `SchwartzMap.seminorm_dilate_sub_le`: the seminorms of `f (c • ·) - f` for `|c - 1| ≤ 1 / 2`.
* `SchwartzMap.exists_seminorm_iterate_sub_dilate_le`: the seminorms of the iterated differences
  `(1 - D)^M f`, where `D f = f ((1 + t) • ·)`, are `O(t ^ M)`.
* `SchwartzMap.tendsto_dilate`: continuity of dilation in the scale.
* `SchwartzMap.exists_eq_add_seminorm_le_of_support_subset`: a Schwartz function supported in a ball
  of radius `R` is supported in the ball of radius `R / (1 + t)` up to an error `O(t ^ M)`.
* `SchwartzMap.support_dilate`: the support of a dilate is `c⁻¹ • support φ`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §2.2.
* S. S. Kudla, *Tate's thesis*, in *An introduction to the Langlands program*, §3.
-/

public noncomputable section

open Filter Topology
open scoped Pointwise

namespace SchwartzMap

section

variable (𝕜' : Type*) {G E F : Type*} [CommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [ContinuousConstSMul G E] [SMulCommClass G ℝ E]
  [RCLike 𝕜'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜' F]

/-- The **dilation action** of a commutative group `G` on Schwartz functions,
`r(a) f (x) = f (a • x)`, as a homomorphism from `G` to the monoid of continuous linear
endomorphisms of `𝓢(E, F)`. -/
def compSMulCLM : G →* (𝓢(E, F) →L[𝕜'] 𝓢(E, F)) where
  toFun a := compCLMOfContinuousLinearEquiv 𝕜' (ContinuousLinearEquiv.smulLeft a : E ≃L[ℝ] E)
  map_one' := by
    ext f x
    simp only [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.smulLeft_apply_apply, one_smul, one_apply_eq_self]
  map_mul' a b := by
    ext f x
    simp only [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.smulLeft_apply_apply, mul_apply_eq_comp, mul_comm a b,
      mul_smul]

/-- The dilation action evaluates as `r(a) f (x) = f (a • x)`. -/
@[simp]
theorem compSMulCLM_apply (a : G) (f : 𝓢(E, F)) (x : E) :
    compSMulCLM 𝕜' a f x = f (a • x) :=
  (rfl)

end

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Precompose a Schwartz function with multiplication by a nonzero real scalar. -/
def dilate (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) : 𝓢(E, F) :=
  compSMulCLM ℝ (Units.mk0 c hc) f

/-- A dilated Schwartz function is evaluated at the rescaled argument. -/
@[simp]
theorem dilate_apply (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (x : E) : f.dilate hc x = f (c • x) := by
  rw [dilate, compSMulCLM_apply, Units.smul_def, Units.val_mk0]

/-- As a function, dilation is precomposition by scalar multiplication. -/
theorem coe_dilate (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) : (f.dilate hc : E → F) = fun x ↦ f (c • x) :=
  funext (f.dilate_apply hc)

/-- The support of the dilate `x ↦ φ (c x)`, `c ≠ 0`, is the image of the support of `φ` under
`x ↦ c⁻¹ • x`. -/
theorem support_dilate (φ : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) :
    Function.support (φ.dilate hc) = c⁻¹ • Function.support φ := by
  simpa only [coe_dilate, inv_inv] using support_comp_inv_smul₀ (inv_ne_zero hc) φ

/-- Precomposing a Schwartz function by `x ↦ t - c • x` preserves rapid decay for `c ≠ 0`. -/
theorem exists_comp_const_sub_smul (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (t : E) :
    ∃ g : 𝓢(E, F), ∀ x, g x = f (t - c • x) := by
  refine ⟨(compSubConstCLM ℝ (-t) f).dilate (neg_ne_zero.mpr hc), fun x ↦ ?_⟩
  rw [dilate_apply, compSubConstCLM_apply]
  apply congrArg f
  module

/-- Dilation by `1` fixes every Schwartz function. -/
@[simp]
theorem dilate_one (f : 𝓢(E, F)) : f.dilate (c := 1) one_ne_zero = f := by
  ext x
  simp only [dilate_apply, one_smul]

/-- Successive dilations multiply their scales. -/
@[simp]
theorem dilate_dilate (f : 𝓢(E, F)) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (f.dilate hc).dilate hd = f.dilate (mul_ne_zero hc hd) := by
  ext x
  simp only [dilate_apply, mul_smul]

/-- The iterated derivatives of a dilate: the `n`-th derivative of `f (c • ·)` at `x` is `cⁿ` times
the `n`-th derivative of `f` at `c • x`. -/
theorem iteratedFDeriv_dilate (f : 𝓢(E, F)) (n : ℕ) {c : ℝ} (hc : c ≠ 0) (x : E) :
    iteratedFDeriv ℝ n (f.dilate hc) x = c ^ n • iteratedFDeriv ℝ n f (c • x) := by
  rw [coe_dilate, iteratedFDeriv_comp_const_smul c (f.smooth n)]

/-- For `|c - 1| ≤ 1 / 2`, the points of the segment from `x` to `c • x` have norm at least
`‖x‖ / 2`. -/
private theorem norm_le_two_mul_norm_of_mem_segment {x y : E} {c : ℝ} (hc : |c - 1| ≤ 1 / 2)
    (hy : y ∈ segment ℝ x (c • x)) : ‖x‖ ≤ 2 * ‖y‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  rw [smul_smul, ← add_smul, norm_smul, Real.norm_eq_abs]
  have h1 : 1 / 2 ≤ a + b * c := by
    have := (abs_le.1 hc).1
    nlinarith
  rw [abs_of_pos (by linarith)]
  nlinarith [norm_nonneg x]

/-- **The mean value step.** For `|c - 1| ≤ 1 / 2`, the `n`-th derivatives of `f` at `c • x` and at
`x` differ, weighted by `‖x‖ᵏ`, by at most `2ᵏ⁺¹ |c - 1| ‖f‖_{k+1,n+1}`. -/
private theorem norm_iteratedFDeriv_smul_sub_le (f : 𝓢(E, F)) (k n : ℕ) {c : ℝ}
    (hc₁ : |c - 1| ≤ 1 / 2) (x : E) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (c • x) - iteratedFDeriv ℝ n f x‖ ≤
      2 ^ (k + 1) * |c - 1| * SchwartzMap.seminorm ℝ (k + 1) (n + 1) f := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [smul_zero, sub_self, norm_zero, mul_zero]
    positivity
  set D := iteratedFDeriv ℝ n f
  set S := SchwartzMap.seminorm ℝ (k + 1) (n + 1) f
  -- On the segment, `‖x‖ ≤ 2 ‖y‖` turns the decay of the next derivative into a bound.
  have hbound : ∀ y ∈ segment ℝ x (c • x),
      ‖fderiv ℝ D y‖ ≤ 2 ^ (k + 1) * S / ‖x‖ ^ (k + 1) := by
    intro y hy
    rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ (by positivity)]
    calc ‖iteratedFDeriv ℝ (n + 1) f y‖ * ‖x‖ ^ (k + 1)
        ≤ ‖iteratedFDeriv ℝ (n + 1) f y‖ * (2 * ‖y‖) ^ (k + 1) := by
          gcongr
          exact norm_le_two_mul_norm_of_mem_segment hc₁ hy
      _ = 2 ^ (k + 1) * (‖y‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n + 1) f y‖) := by ring
      _ ≤ 2 ^ (k + 1) * S := by
          gcongr
          exact le_seminorm ℝ (k + 1) (n + 1) f y
  have hdiff : ∀ y ∈ segment ℝ x (c • x), DifferentiableAt ℝ D y := fun y _ ↦
    (f.smooth (n + 1)).differentiable_iteratedFDeriv (by norm_cast; omega) y
  have hmv := (convex_segment x (c • x)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ x (c • x)) (right_mem_segment ℝ x (c • x))
  have hcx : c • x - x = (c - 1) • x := by rw [sub_smul, one_smul]
  rw [hcx, norm_smul, Real.norm_eq_abs] at hmv
  calc ‖x‖ ^ k * ‖D (c • x) - D x‖
      ≤ ‖x‖ ^ k * (2 ^ (k + 1) * S / ‖x‖ ^ (k + 1) * (|c - 1| * ‖x‖)) := by gcongr
    _ = 2 ^ (k + 1) * |c - 1| * S := by
        field_simp
        ring

/-- **Dilations close to the identity.** For `|c - 1| ≤ 1 / 2`, the seminorms of `f (c • ·) - f`
are bounded by `|cⁿ - 1|` and `|c - 1|` times seminorms of `f`:
`‖f (c • ·) - f‖_{k,n} ≤ 2ᵏ |cⁿ - 1| ‖f‖_{k,n} + 2ᵏ⁺¹ |c - 1| ‖f‖_{k+1,n+1}`. -/
theorem seminorm_dilate_sub_le (f : 𝓢(E, F)) (k n : ℕ) {c : ℝ} (hc : c ≠ 0)
    (hc₁ : |c - 1| ≤ 1 / 2) :
    SchwartzMap.seminorm ℝ k n (f.dilate hc - f) ≤
      2 ^ k * |c ^ n - 1| * SchwartzMap.seminorm ℝ k n f +
        2 ^ (k + 1) * |c - 1| * SchwartzMap.seminorm ℝ (k + 1) (n + 1) f := by
  refine seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  set D := iteratedFDeriv ℝ n f
  have hD : iteratedFDeriv ℝ n (⇑(f.dilate hc - f)) x =
      (c ^ n - 1) • D (c • x) + (D (c • x) - D x) := by
    rw [FunLike.coe_sub, iteratedFDeriv_sub_apply ((f.dilate hc).smooth n).contDiffAt
      (f.smooth n).contDiffAt, iteratedFDeriv_dilate, sub_smul, one_smul]
    abel
  rw [hD]
  -- The first term: the derivative at `c • x`, weighted by `‖x‖ ^ k ≤ 2 ^ k ‖c • x‖ ^ k`.
  have h₁ : ‖x‖ ^ k * ‖(c ^ n - 1) • D (c • x)‖ ≤
      2 ^ k * |c ^ n - 1| * SchwartzMap.seminorm ℝ k n f := by
    have hx : ‖x‖ ≤ 2 * ‖c • x‖ :=
      norm_le_two_mul_norm_of_mem_segment hc₁ (right_mem_segment ℝ x (c • x))
    rw [norm_smul, Real.norm_eq_abs]
    calc ‖x‖ ^ k * (|c ^ n - 1| * ‖D (c • x)‖)
        ≤ (2 * ‖c • x‖) ^ k * (|c ^ n - 1| * ‖D (c • x)‖) := by gcongr
      _ = 2 ^ k * |c ^ n - 1| * (‖c • x‖ ^ k * ‖D (c • x)‖) := by ring
      _ ≤ 2 ^ k * |c ^ n - 1| * SchwartzMap.seminorm ℝ k n f := by
          gcongr
          exact le_seminorm ℝ k n f (c • x)
  -- The second term: the mean value inequality along the segment from `x` to `c • x`.
  have h₂ := norm_iteratedFDeriv_smul_sub_le f k n hc₁ x
  calc ‖x‖ ^ k * ‖(c ^ n - 1) • D (c • x) + (D (c • x) - D x)‖
      ≤ ‖x‖ ^ k * ‖(c ^ n - 1) • D (c • x)‖ + ‖x‖ ^ k * ‖D (c • x) - D x‖ := by
        rw [← mul_add]
        gcongr
        exact norm_add_le _ _
    _ ≤ _ := add_le_add h₁ h₂

/-- **Dilation is continuous in the scale.** If `c a → c₀ ≠ 0` along a filter, then
`f (c a • ·) → f (c₀ • ·)` in Schwartz space. -/
theorem tendsto_dilate (f : 𝓢(E, F)) {α : Type*} {l : Filter α} {c : α → ℝ}
    (hc : ∀ a, c a ≠ 0) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (h : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun a ↦ f.dilate (hc a)) l (𝓝 (f.dilate hc₀)) := by
  -- Reduce to `c₀ = 1` by writing `f (c a • ·)` as a dilate of `f (c₀ • ·)` by `c a / c₀`.
  have hd (a : α) : c a / c₀ ≠ 0 := div_ne_zero (hc a) hc₀
  have heq (a : α) : f.dilate (hc a) = (f.dilate hc₀).dilate (hd a) := by
    ext x
    simp only [dilate_apply, smul_smul, mul_div_cancel₀ _ hc₀]
  have hlim : Tendsto (fun a ↦ c a / c₀) l (𝓝 1) := by
    simpa [div_self hc₀] using h.div_const c₀
  simp only [heq]
  set g := f.dilate hc₀
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  -- The bound of `seminorm_dilate_sub_le` tends to `0` with the scale.
  have hb : Tendsto (fun t : ℝ ↦ 2 ^ k * |t ^ n - 1| * SchwartzMap.seminorm ℝ k n g +
      2 ^ (k + 1) * |t - 1| * SchwartzMap.seminorm ℝ (k + 1) (n + 1) g) (𝓝 1) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ ↦ 2 ^ k * |t ^ n - 1| * SchwartzMap.seminorm ℝ k n g +
        2 ^ (k + 1) * |t - 1| * SchwartzMap.seminorm ℝ (k + 1) (n + 1) g := by fun_prop
    simpa using hcont.tendsto 1
  filter_upwards [(hb.comp hlim).eventually (gt_mem_nhds hε),
    hlim.eventually (Metric.closedBall_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
    with a ha ha'
  rw [Real.dist_eq] at ha'
  rw [schwartzSeminormFamily_apply]
  exact (g.seminorm_dilate_sub_le k n (hd a) ha').trans_lt ha

/-- The iterated dilation differences `(1 - D_{1 + t})^M f`, with `D_c f = f (c • ·)`, are
`O(t ^ M)` in every Schwartz seminorm, for `0 < t ≤ 1 / 2`, uniformly for `f` in a bounded set of
Schwartz functions: the constant is a multiple of finitely many Schwartz seminorms of `f`. -/
theorem exists_seminorm_iterate_sub_dilate_le (M k n : ℕ) :
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ (f : 𝓢(E, F)) (t : ℝ), 0 < t → t ≤ 1 / 2 →
      ∀ hc : 1 + t ≠ 0, SchwartzMap.seminorm ℝ k n ((fun g : 𝓢(E, F) ↦ g - g.dilate hc)^[M] f) ≤
        C * s.sup (schwartzSeminormFamily ℝ E F) f * t ^ M := by
  induction M generalizing k n with
  | zero => exact ⟨1, {(k, n)}, zero_le_one, fun f t _ _ _ ↦ by simp [schwartzSeminormFamily]⟩
  | succ M ih =>
    obtain ⟨C₀, s₀, hC₀, h₀⟩ := ih k n
    obtain ⟨C₁, s₁, hC₁, h₁⟩ := ih (k + 1) (n + 1)
    refine ⟨2 ^ k * (n * 2 ^ (n - 1)) * C₀ + 2 ^ (k + 1) * C₁, s₀ ∪ s₁, by positivity,
      fun f t ht ht' hc ↦ ?_⟩
    set g := (fun g : 𝓢(E, F) ↦ g - g.dilate hc)^[M] f
    set P := (s₀ ∪ s₁).sup (schwartzSeminormFamily ℝ E F) f
    have hP₀ : s₀.sup (schwartzSeminormFamily ℝ E F) f ≤ P :=
      Finset.sup_mono (f := schwartzSeminormFamily ℝ E F) Finset.subset_union_left f
    have hP₁ : s₁.sup (schwartzSeminormFamily ℝ E F) f ≤ P :=
      Finset.sup_mono (f := schwartzSeminormFamily ℝ E F) Finset.subset_union_right f
    have ht1 : |1 + t - 1| = t := by rw [add_sub_cancel_left, abs_of_pos ht]
    have hpow : |(1 + t) ^ n - 1| ≤ t * n * 2 ^ (n - 1) := by
      have h := abs_pow_sub_pow_le (a := 1 + t) (b := 1) (n := n)
      rw [one_pow, ht1, abs_one] at h
      have h2 : max |1 + t| 1 ≤ 2 := max_le (abs_le.2 ⟨by linarith, by linarith⟩) one_le_two
      exact h.trans (by gcongr)
    rw [Function.iterate_succ_apply', map_sub_rev]
    calc SchwartzMap.seminorm ℝ k n (g.dilate hc - g)
        ≤ 2 ^ k * |(1 + t) ^ n - 1| * SchwartzMap.seminorm ℝ k n g +
          2 ^ (k + 1) * |1 + t - 1| * SchwartzMap.seminorm ℝ (k + 1) (n + 1) g :=
          g.seminorm_dilate_sub_le k n hc (by rwa [ht1])
      _ ≤ 2 ^ k * (t * n * 2 ^ (n - 1)) * (C₀ * P * t ^ M) +
          2 ^ (k + 1) * t * (C₁ * P * t ^ M) := by
          rw [ht1]
          gcongr
          · exact (h₀ f t ht ht' hc).trans (by gcongr)
          · exact (h₁ f t ht ht' hc).trans (by gcongr)
      _ = _ := by ring

/-- **Shrinking the support of a Schwartz function up to a small error.** Let `M` be a natural
number, let `f` be a Schwartz function supported in the closed ball of radius `R`, and let
`0 < t ≤ 1 / 2`. There is a decomposition `f = g + h` in which `h` is supported in the smaller ball
of radius `R / (1 + t)`, and every Schwartz seminorm of `g` is `O(t ^ M)`, with a constant which is
a multiple of finitely many Schwartz seminorms of `f` and does not depend on `R` or `t`. The
remainder `g` is the iterated difference `(1 - D)^M f`, where `D f = f ((1 + t) • ·)`: all the terms
of its expansion other than `f` are supported in the smaller ball. -/
theorem exists_eq_add_seminorm_le_of_support_subset (M : ℕ) :
    ∃ (C : ℕ → ℕ → ℝ) (s : ℕ → ℕ → Finset (ℕ × ℕ)), (∀ k n, 0 ≤ C k n) ∧
      ∀ (f : 𝓢(E, F)) {R : ℝ}, Function.support f ⊆ Metric.closedBall 0 R →
        ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ g h : 𝓢(E, F), f = g + h ∧
          (∀ k n, SchwartzMap.seminorm ℝ k n g ≤
            C k n * (s k n).sup (schwartzSeminormFamily ℝ E F) f * t ^ M) ∧
          Function.support h ⊆ Metric.closedBall 0 (R / (1 + t)) := by
  choose C s hC hCM using exists_seminorm_iterate_sub_dilate_le (E := E) (F := F) M
  refine ⟨C, s, hC, fun f R hf t ht ht' ↦ ?_⟩
  have hc0 : 0 < 1 + t := by linarith
  set T : 𝓢(E, F) → 𝓢(E, F) := fun g ↦ g - g.dilate hc0.ne'
  refine ⟨T^[M] f, f - T^[M] f, (add_sub_cancel _ _).symm,
    fun k n ↦ hCM k n f t ht ht' hc0.ne', ?_⟩
  -- Outside the smaller ball `T^[m] f = f`, since the dilates that are subtracted vanish there.
  have key (m : ℕ) (x : E) (hx : R / (1 + t) < ‖x‖) : T^[m] f x = f x := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      have hcx : R < ‖(1 + t) • x‖ := by
        rwa [norm_smul, Real.norm_of_nonneg hc0.le, mul_comm, ← div_lt_iff₀ hc0]
      have hR : R / (1 + t) < ‖(1 + t) • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc0.le]
        nlinarith [norm_nonneg x]
      have h0 : f ((1 + t) • x) = 0 := by
        by_contra h
        exact hcx.not_ge (mem_closedBall_zero_iff.1 (hf h))
      rw [Function.iterate_succ_apply', sub_apply, dilate_apply, ih x hx, ih _ hR, h0, sub_zero]
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hx (by rw [sub_apply, key M x h, sub_self])

end SchwartzMap
