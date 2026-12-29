/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Calculus.Deriv.Mul

/-!
# Elementary facts about `dslope`

Elementary divided-slope facts. Away from its base point `dslope` is the plain difference quotient,
so most of these are statements about a normed field and its norm. The product rule, germ
congruence, and coordinate factorization also use the derivative at the base point.

## Main results

* `TauCeti.eqOn_of_sub_smul_eq_sub_smul`: functions continuous on an open set that agree after
  multiplication by `t - c` agree on the whole set.
* `TauCeti.sub_inv_smul_eq_dslope_add_sub_inv_smul`: off the base point `a`, the Cauchy kernel
  `(b - a)⁻¹ • f b` is `dslope f a b` plus the polar part `(b - a)⁻¹ • f a`.
* `Function.Odd.even_dslope_zero`: the divided difference at `0` of an odd function is even.
* `TauCeti.dslope_comm`: `dslope` is symmetric in its two point arguments.
* `TauCeti.dslope_eq_zero_iff`: the zeros of `dslope` are the pairs of distinct points with the same
  image and the diagonal pairs at zeros of the derivative.
* `TauCeti.norm_dslope_eq_one_of_norm_sub_map_eq`: a map that moves two points exactly as far
  apart as they already are has unimodular difference quotient between them. This is the
  hypothesis the equality case of Schwarz's lemma
  (`Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div`) takes, and the two Tau Ceti consumers of
  that equality case — the Schwarz--Pick rigidity theorem and the classification of the disc
  rotations — reach it by exactly this route, at base point `0`.
* `TauCeti.eventually_mul_norm_sub_le_norm_sub`: for every `c < ‖deriv f a‖`, near `a` the
  increment `‖f w - f a‖` is at least `c * ‖w - a‖`.
* `TauCeti.sum_add_pow_sub_smul_iterate_dslope`: Taylor's formula with divided-difference
  remainder, `f b = Σ_{j<n} (b - a)^j • c_j + (b - a)^n • q_n b`, where `c_j` is the value at `a`
  of the `j`-th iterated divided difference `(swap dslope a)^[j] f` and `q_n` is the `n`-th one.
  For an analytic `f` the `c_j` are its Taylor coefficients at `a` and `q_n` is analytic.
* `TauCeti.inv_pow_sub_smul_eq_iterate_dslope_add_sum`: the same formula divided by `(b - a)^n`,
  which writes `(b - a)⁻ⁿ • f b` off `a` as `q_n b` plus the polar terms
  `(b - a)^{-(j+1)} • c_{n-1-j}`, `j < n`; this is the Laurent expansion at `a` of a function with a
  pole of order at most `n` there.
* `TauCeti.sub_mul_sub_smul_dslope_dslope_of_zero`: a function vanishing at two distinct points
  `a` and `b` is `(z - a) (z - b)` times its double divided difference `dslope (dslope f a) b`.
* `TauCeti.dslope_mul`: the product rule for divided differences.
* `TauCeti.dslope_neg`: the divided difference of `-f` is the negative of that of `f`.
* `TauCeti.dslope_const`, `TauCeti.dslope_id`: the divided differences of a constant and of the
  identity are `0` and `1`.
* `TauCeti.dslope_add`: divided differences of functions differentiable at the base point add.
* `Filter.EventuallyEq.dslope`: divided differences at `a` of functions with the same germ at `a`
  have the same germ at `a`.
* `TauCeti.eventuallyEq_dslope_update_of_factorization`: a local coordinate factorization
  identifies the coordinate divided difference with its factor.
-/

public section

namespace TauCeti

/-- A function is its value at the base point plus the displacement times its divided
difference. -/
theorem eq_const_add_sub_smul_dslope {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) (a : 𝕜) :
    f = (fun _ ↦ f a) + (fun z ↦ z - a) • dslope f a := by
  funext z
  exact eq_add_of_sub_eq' (sub_smul_dslope f a z).symm

/-- **Cancelling a linear factor.** Let `F` be a `𝕜`-module with a Hausdorff topology (no
continuity of the operations is needed). Two functions `𝕜 → F` continuous on an open set `U` that
agree on `U` after multiplication by `t - c` agree on all of `U`, also at `c`. This is the
uniqueness of the continuous factor `dslope f c` in `f t - f c = (t - c) • dslope f c t`. -/
theorem eqOn_of_sub_smul_eq_sub_smul {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommMonoid F] [Module 𝕜 F]
    [TopologicalSpace F] [T2Space F] {U : Set 𝕜} (hU : IsOpen U) {g h : 𝕜 → F}
    (hg : ContinuousOn g U) (hh : ContinuousOn h U) {c : 𝕜}
    (hgh : ∀ t ∈ U, (t - c) • g t = (t - c) • h t) : Set.EqOn g h U :=
  Set.EqOn.of_subset_closure (s := U ∩ {c}ᶜ)
    (fun t ht ↦ smul_right_injective F (sub_ne_zero.2 ht.2) (hgh t ht.1)) hg hh
    Set.inter_subset_left
    ((dense_compl_singleton c).open_subset_closure_inter hU)

/-- **The Cauchy kernel split through the divided difference.** Off the base point,
`(b - a)⁻¹ • f b = dslope f a b + (b - a)⁻¹ • f a`: the divided difference is the regular part of
the kernel and `(b - a)⁻¹ • f a` its polar part. -/
theorem sub_inv_smul_eq_dslope_add_sub_inv_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) {a b : 𝕜} (h : b ≠ a) :
    (b - a)⁻¹ • f b = dslope f a b + (b - a)⁻¹ • f a := by
  rw [dslope_of_ne f h, slope_def_module, smul_sub, sub_add_cancel]

/-- `dslope` is symmetric in its two point arguments: off the diagonal both sides are the same
difference quotient, and on the diagonal they coincide trivially. -/
theorem dslope_comm {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : 𝕜 → E) (a b : 𝕜) : dslope f a b = dslope f b a := by
  rcases eq_or_ne b a with rfl | h
  · rfl
  · rw [dslope_of_ne f h, dslope_of_ne f h.symm, slope_comm]

/-- The divided difference of `f` at `a` and `b` vanishes exactly when `a ≠ b` have the same image,
or `a = b` is a zero of the derivative. -/
theorem dslope_eq_zero_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 → E} {a b : 𝕜} :
    dslope f a b = 0 ↔ a ≠ b ∧ f a = f b ∨ a = b ∧ deriv f a = 0 := by
  rcases eq_or_ne a b with rfl | h
  · simp
  · rw [← smul_eq_zero_iff_right (sub_ne_zero.2 h.symm), sub_smul_dslope, sub_eq_zero]
    simp [h, eq_comm]

/-- **A map preserving the distance between two points has unit difference quotient between
them.** For `y ≠ x` with `‖g y - g x‖ = ‖y - x‖`, the difference quotient `dslope g x y` is
unimodular.

No differentiability is involved: away from the base point `dslope` is the plain difference
quotient. -/
lemma norm_dslope_eq_one_of_norm_sub_map_eq {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g : 𝕜 → E} {x y : 𝕜} (hxy : y ≠ x)
    (hnorm : ‖g y - g x‖ = ‖y - x‖) : ‖dslope g x y‖ = 1 := by
  rw [dslope_of_ne _ hxy, slope_def_module, norm_smul, norm_inv, hnorm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]

/-- **A local lower bound on increments.** For every `c < ‖deriv f a‖`, near `a` the increment
`‖f w - f a‖` is at least `c * ‖w - a‖`. If `f` is not differentiable at `a`, then
`deriv f a = 0`, so `c < 0` and the bound is trivial. -/
theorem eventually_mul_norm_sub_le_norm_sub {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a : 𝕜} {c : ℝ}
    (hc : c < ‖deriv f a‖) :
    ∀ᶠ w in nhds a, c * ‖w - a‖ ≤ ‖f w - f a‖ := by
  rcases eq_or_ne (deriv f a) 0 with hd | hd
  · rw [hd, norm_zero] at hc
    exact .of_forall fun w ↦
      (mul_nonpos_of_nonpos_of_nonneg hc.le (norm_nonneg _)).trans (norm_nonneg _)
  have hcont : ContinuousAt (dslope f a) a :=
    continuousAt_dslope_same.2 (differentiableAt_of_deriv_ne_zero hd)
  rw [← dslope_same] at hc
  filter_upwards [hcont.norm.eventually (lt_mem_nhds hc)] with w hw
  rw [← sub_smul_dslope f a w, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)

/-- **Taylor's formula with divided-difference remainder.** For every function `f` and every `n`,
`f b = Σ_{j<n} (b - a)^j • c_j + (b - a)^n • q_n b`, where `c_j = (swap dslope a)^[j] f a` and
`q_n = (swap dslope a)^[n] f`. This is `n` applications of `f b = f a + (b - a) • dslope f a b`.
When the `c_j` vanish this is Mathlib's `pow_sub_smul_iterate_dslope_of_zero`. -/
theorem sum_add_pow_sub_smul_iterate_dslope {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) (a b : 𝕜) (n : ℕ) :
    ∑ j ∈ Finset.range n, (b - a) ^ j • (Function.swap dslope a)^[j] f a +
      (b - a) ^ n • (Function.swap dslope a)^[n] f b = f b := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ', Function.iterate_succ_apply, pow_succ', mul_smul,
      ← Finset.smul_sum, pow_zero, one_smul, Function.iterate_zero_apply]
    rw [add_right_comm, ← smul_add, ih]
    exact eq_sub_iff_add_eq.1 (sub_smul_dslope f a b)

/-- **Taylor's formula divided by a power.** Off the base point, dividing
`TauCeti.sum_add_pow_sub_smul_iterate_dslope` by `(b - a)^n` gives
`(b - a)⁻ⁿ • f b = q_n b + Σ_{j<n} (b - a)^{-(j+1)} • c_{n-1-j}`, where
`c_k = (swap dslope a)^[k] f a` and `q_n = (swap dslope a)^[n] f`. For an analytic `f` this is the
Laurent expansion at `a` of `(z - a)⁻ⁿ • f z`: `q_n` is analytic and the sum is the principal
part. -/
theorem inv_pow_sub_smul_eq_iterate_dslope_add_sum {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) {a b : 𝕜} (hb : b ≠ a) (n : ℕ) :
    ((b - a) ^ n)⁻¹ • f b = (Function.swap dslope a)^[n] f b +
      ∑ j ∈ Finset.range n, ((b - a) ^ (j + 1))⁻¹ • (Function.swap dslope a)^[n - 1 - j] f a := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hb
  conv_lhs => rw [← sum_add_pow_sub_smul_iterate_dslope f a b n]
  rw [smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hba), one_smul, add_comm,
    Finset.smul_sum, ← Finset.sum_range_reflect]
  refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [smul_smul]
  congr 1
  have hpow : (b - a) ^ n = (b - a) ^ (n - 1 - j) * (b - a) ^ (j + 1) := by
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.1 hj
    omega
  rw [hpow, mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hba), one_mul]

/-- **Factoring out two zeros.** A function vanishing at two distinct points `a` and `b` is
`(z - a) (z - b)` times its double divided difference `dslope (dslope f a) b`. That divided
difference is continuous when `f` is continuous and differentiable at `a` and `b`
(`TauCeti.continuous_dslope_dslope`). -/
theorem sub_mul_sub_smul_dslope_dslope_of_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a b : 𝕜} (ha : f a = 0) (hb : f b = 0)
    (hab : a ≠ b) (z : 𝕜) : ((z - a) * (z - b)) • dslope (dslope f a) b z = f z := by
  have h₁ : dslope f a b = 0 := by
    rw [dslope_of_ne f hab.symm, slope_def_module, ha, hb, sub_zero, smul_zero]
  rw [mul_smul, sub_smul_dslope_of_zero h₁, sub_smul_dslope_of_zero ha]

/-- **Product rule for divided differences.** If `f` and `g` are differentiable at `a`, then
`dslope (f * g) a b = f a * dslope g a b + dslope f a b * g b` for every `b`. -/
theorem dslope_mul {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
    {f g : 𝕜 → A} {a : 𝕜} (hf : DifferentiableAt 𝕜 f a) (hg : DifferentiableAt 𝕜 g a) (b : 𝕜) :
    dslope (f * g) a b = f a * dslope g a b + dslope f a b * g b := by
  rcases eq_or_ne b a with rfl | hb
  · rw [dslope_same, dslope_same, dslope_same, deriv_mul hf hg, add_comm]
  · simp only [dslope_of_ne _ hb, slope_def_module, Pi.mul_apply, mul_smul_comm, smul_mul_assoc,
      ← smul_add]
    congr 1
    noncomm_ring

/-- The divided difference of `-f` is the negative of the divided difference of `f`. -/
@[simp]
theorem dslope_neg {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : 𝕜 → E) (a : 𝕜) : dslope (-f) a = -dslope f a := by
  ext b
  rcases eq_or_ne b a with rfl | hb
  · rw [Pi.neg_apply, dslope_same, dslope_same, deriv.neg]
  · rw [Pi.neg_apply, dslope_of_ne _ hb, dslope_of_ne _ hb, slope_neg_fun, Pi.neg_apply,
      Pi.neg_apply]

/-- The divided difference of a constant function vanishes. -/
@[simp]
theorem dslope_const {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (c : E) (a : 𝕜) : dslope (fun _ ↦ c) a = 0 := by
  ext b
  rcases eq_or_ne b a with rfl | hb
  · rw [dslope_same, deriv_const, Pi.zero_apply]
  · rw [dslope_of_ne _ hb, slope_def_module, sub_self, smul_zero, Pi.zero_apply]

/-- The divided difference of the identity is `1`. -/
@[simp]
theorem dslope_id {𝕜 : Type*} [NontriviallyNormedField 𝕜] (a b : 𝕜) : dslope id a b = 1 := by
  rcases eq_or_ne b a with rfl | hb
  · rw [dslope_same, deriv_id]
  · rw [dslope_of_ne _ hb, slope_def_field, id, id, div_self (sub_ne_zero.2 hb)]

/-- **Additivity of divided differences.** If `f` and `g` are differentiable at `a`, then
`dslope (f + g) a b = dslope f a b + dslope g a b` for every `b`. -/
theorem dslope_add {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f g : 𝕜 → E} {a : 𝕜} (hf : DifferentiableAt 𝕜 f a)
    (hg : DifferentiableAt 𝕜 g a) (b : 𝕜) :
    dslope (f + g) a b = dslope f a b + dslope g a b := by
  rcases eq_or_ne b a with rfl | hb
  · rw [dslope_same, dslope_same, dslope_same, deriv_add hf hg]
  · simp only [dslope_of_ne _ hb, slope_def_module, Pi.add_apply, ← smul_add]
    congr 1
    abel

/-- Divided differences at `a` of functions with the same germ at `a` have the same germ at `a`. -/
theorem _root_.Filter.EventuallyEq.dslope {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f g : 𝕜 → E} {a : 𝕜} (h : f =ᶠ[nhds a] g) :
    dslope f a =ᶠ[nhds a] dslope g a := by
  filter_upwards [h] with b hb
  rcases eq_or_ne b a with rfl | hba
  · rw [dslope_same, dslope_same, h.deriv_eq]
  · rw [dslope_of_ne _ hba, dslope_of_ne _ hba, slope_def_module, slope_def_module, hb,
      h.eq_of_nhds]

/-- A local factorization by a coordinate difference identifies the coordinate divided
difference with its factor. On the base hyperplane only continuity of the factor's
one-dimensional slices is needed; the index type can be infinite and the base coordinate
need not agree with the coordinate of the germ's center. -/
theorem eventuallyEq_dslope_update_of_factorization {𝕜 ι F : Type*}
    [NontriviallyNormedField 𝕜] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : (ι → 𝕜) → F} {x : ι → 𝕜} {i : ι} {ζ : 𝕜}
    (hg : ∀ᶠ z in nhds x, z i = ζ →
      ContinuousAt (fun w ↦ g (Function.update z i w)) ζ)
    (hfg : (fun z ↦ f z - f (Function.update z i ζ)) =ᶠ[nhds x]
      fun z ↦ (z i - ζ) • g z) :
    (fun z ↦ dslope (fun w ↦ f (Function.update z i w)) ζ (z i)) =ᶠ[nhds x] g := by
  filter_upwards [hfg.eventually_nhds, hg] with z hz hgz
  by_cases hzi : z i = ζ
  · have huz : Function.update z i ζ = z := by rw [← hzi, Function.update_eq_self]
    have hu : ContinuousAt (Function.update z i) ζ :=
      continuousAt_const.update i continuousAt_id
    have heq := hu.tendsto.eventually (huz ▸ hz)
    have heq' : (fun w ↦ f (Function.update z i w) - f z) =ᶠ[nhds ζ]
        (fun w ↦ (w - ζ) • g (Function.update z i w)) := by
      filter_upwards [heq] with w hw
      simpa only [Function.update_self, Function.update_idem, huz] using hw
    have hd : HasDerivAt (fun w ↦ (w - ζ) • g (Function.update z i w))
        (g z) ζ := by
      simpa only [id_eq, one_smul, huz] using
        ((hasDerivAt_id ζ).sub_const ζ).smul_of_eq_zero (hgz hzi) (sub_self ζ)
    have hd' : HasDerivAt (fun w ↦ f (Function.update z i w)) (g z) ζ :=
      (hasDerivAt_sub_const_iff (f z)).mp (hd.congr_of_eventuallyEq heq')
    simpa only [hzi, dslope_same] using hd'.deriv
  · have hmul : (z i - ζ) •
        dslope (fun w ↦ f (Function.update z i w)) ζ (z i) =
          (z i - ζ) • g z := by
      rw [sub_smul_dslope, Function.update_eq_self]
      exact mem_of_mem_nhds hz
    exact smul_right_injective _ (sub_ne_zero.mpr hzi) hmul

end TauCeti

/-- The divided difference at `0` of an odd function is even. -/
theorem Function.Odd.even_dslope_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E}
    (hf : Function.Odd f) : Function.Even (dslope f 0) := by
  intro t
  by_cases ht : t = 0
  · simp [ht]
  have h0 : f 0 = -f 0 := by simpa only [neg_zero] using hf 0
  have hsmul : -(t⁻¹ • f 0) = t⁻¹ • f 0 := by rw [← smul_neg, ← h0]
  simp [dslope_of_ne, ht, slope_def_module, hf t, sub_eq_add_neg, ← h0, hsmul]
