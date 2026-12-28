/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Algebra.Group.BackwardDiff
import TauCeti.Analysis.LaplaceTransform.BinomialKernel.Ray
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Contiguous
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Wronskian
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Tricomi's function for large argument

For all complex `a` and `b`, Tricomi's function has the expansion (DLMF 13.7.3)

`U(a, b, z) ∼ z^{−a} ∑ (a)_s (a − b + 1)_s / s! (−z)^{−s}` as `z → ∞` in `|ph z| ≤ 3π/2 − δ`,

for every `δ > 0`. The sector is wider than the principal sheet, so the expansion is stated for
the function `Complex.kummerULog` of the logarithmic coordinate `w` of `z = e^w`, as `Re w → ∞`
with `|Im w| ≤ 3π/2 − δ`. On the principal sheet it holds as `z → ∞` without restriction, up to
and on the cut.

In particular `U(a, b, z) ∼ z^{−a}` (DLMF 13.2.6), and this determines `U` among the solutions of
Kummer's equation `z w'' + (b − z) w' − a w = 0`: every solution is a combination of `U(a, b, z)`
and `e^z U(b − a, b, e^{πi} z)`, and the second function grows like `e^x x^{Re (a − b)}` along the
positive axis. So a solution that is `o(e^x x^{Re (a − b)})` there is a multiple of `U(a, b, z)`:
`U` is the recessive solution at `+∞`.

For `Re a > 0`, `U(a, b, e^w)` is a Laplace integral along a ray `arg t = θ`, `|θ| < π`, and
Watson's lemma gives the expansion in `|Im w + θ| ≤ π/2 − δ`; three rays cover the strip. The
contiguous relation DLMF 13.3.10, `U(a − 1, b, z) = z U(a, b + 1, z) − (b − a) U(a, b, z)`,
carries the expansion to every `a`.

## Main results

* `Complex.hasAsymptoticExpansion_kummerULog`, `Complex.isBigO_kummerULog_sub_sum`: DLMF 13.7.3 in
  `|ph z| ≤ 3π/2 − δ`;
* `Complex.hasAsymptoticExpansion_kummerU`: the expansion of the principal branch;
* `Complex.tendsto_exp_mul_kummerULog`, `Complex.tendsto_cpow_mul_kummerU_cobounded`:
  `z^a U(a, b, z) → 1` (DLMF 13.2.6);
* `Complex.isTheta_kummerULog_log_add_mul_I`: `|U(a, b, x e^{iφ})|` has the order `x^{−Re a}`;
* `IsOpen.exists_eqOn_const_mul_kummerU_iff_isLittleO`: a solution of Kummer's equation is a
  multiple of `U(a, b, z)` exactly when it is `o(e^x x^{Re (a − b)})` along the positive axis;
* `IsOpen.eqOn_const_mul_kummerU_of_tendsto`: a solution with `x^a w(x) → c` is `c U(a, b, z)`
  (DLMF 13.2.6, uniqueness).

## References

* NIST Digital Library of Mathematical Functions, 13.2.6 and 13.7.3, <https://dlmf.nist.gov/13>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7, §10.1,
  pp. 256–257.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, §9.12, equations
  (9.12.2) and (9.12.3), p. 270: the Laplace integral for `Re a > 0` and a recurrence for the
  other values of `a`.
-/

public section

noncomputable section

open Asymptotics Bornology Filter Polynomial Set
open scoped Nat Real Topology

namespace Complex

/-! ### The expansion -/

/-- The coefficients of the Laplace integral are those of DLMF 13.7.3. -/
private theorem Gamma_mul_choose_eq {a : ℂ} (ha : 0 < a.re) (b : ℂ) (s : ℕ) :
    (Gamma a)⁻¹ * (Gamma (a + s) * Ring.choose (b - a - 1) s) =
      (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ s).eval (a - b + 1) / s ! * (-1) ^ s := by
  have hs : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 s.factorial_ne_zero
  have h := TauCeti.Ring.factorial_mul_choose_mul_neg_one_pow (b - a - 1) s
  have h1 : ((-1 : ℂ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
  rw [show -(b - a - 1) = a - b + 1 by ring] at h
  rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul (ne_neg_natCast_of_re_pos ha), ← h]
  field_simp [Gamma_ne_zero_of_re_pos ha]
  linear_combination -((ascPochhammer ℂ s).eval a * Ring.choose (b - a - 1) s) * h1

/-- The expansion for `Re a > 0`, from one ray. -/
private theorem hasAsymptoticExpansion_kummerULog_ray {a : ℂ} (ha : 0 < a.re) (b : ℂ) {θ δ : ℝ}
    (hθ : |θ| < π) (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap re atTop ⊓ 𝓟 {w | |w.im + θ| ≤ π / 2 - δ})
      (fun s w => cexp (-((a + s) * w)))
      (fun s => (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ s).eval (a - b + 1) / s ! * (-1) ^ s)
      (kummerULog a b) := by
  refine (((hasAsymptoticExpansion_rayLaplace_cpow_mul_one_add_cpow ha (b - a - 1) hθ
    hδ).const_smul (Gamma a)⁻¹).congr_coeff (Gamma_mul_choose_eq ha b)).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
  exact (kummerULog_eq_rayLaplace ha b hθ (hw.trans_lt (by linarith))).symm

/-- The coefficients of DLMF 13.7.3 satisfy the contiguous relation DLMF 13.3.10. -/
private theorem coeff_sub_one (a b : ℂ) (s : ℕ) :
    (ascPochhammer ℂ (s + 1)).eval (a - 1) * (ascPochhammer ℂ (s + 1)).eval (a - 1 - b + 1) /
        (s + 1)! * (-1) ^ (s + 1) =
      (ascPochhammer ℂ (s + 1)).eval a * (ascPochhammer ℂ (s + 1)).eval (a - (b + 1) + 1) /
          (s + 1)! * (-1) ^ (s + 1) -
        (b - a) * ((ascPochhammer ℂ s).eval a * (ascPochhammer ℂ s).eval (a - b + 1) / s ! *
          (-1) ^ s) := by
  have h := congrFun (TauCeti.bwdDiff_ascPochhammer_succ_eval (R := ℂ) s) a
  rw [TauCeti.bwdDiff_apply] at h
  have h₂ : (ascPochhammer ℂ (s + 1)).eval (a - b) =
      (a - b) * (ascPochhammer ℂ s).eval (a - b + 1) := by
    rw [TauCeti.ascPochhammer_succ_eval_left]
  have hs : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 s.factorial_ne_zero
  have hs' : (s + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero s
  rw [show a - 1 - b + 1 = a - b by ring, show a - (b + 1) + 1 = a - b by ring, h₂,
    Nat.factorial_succ]
  push_cast at h ⊢
  field_simp
  linear_combination (-1) ^ s * (a - b) * (ascPochhammer ℂ s).eval (a - b + 1) * h

/-- The step `a → a − 1`: the expansions of `U(a, b + 1, z)` and `U(a, b, z)` give that of
`U(a − 1, b, z)`. -/
private theorem hasAsymptoticExpansion_kummerULog_sub_one {a b : ℂ} {l : Filter ℂ}
    (hl : l ≤ comap re atTop)
    (h : ∀ c, HasAsymptoticExpansion l (fun s w => cexp (-((a + s) * w)))
      (fun s => (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ s).eval (a - c + 1) / s ! * (-1) ^ s)
      (kummerULog a c)) :
    HasAsymptoticExpansion l (fun s w => cexp (-((a - 1 + s) * w)))
      (fun s => (ascPochhammer ℂ s).eval (a - 1) * (ascPochhammer ℂ s).eval (a - 1 - b + 1) / s ! *
        (-1) ^ s) (kummerULog (a - 1) b) := by
  have h₁ := ((h (b + 1)).smul_left cexp).congr_scale
    (ψ := fun s w => cexp (-((a - 1 + s) * w))) fun s => .of_forall fun w => by
      dsimp only
      rw [← exp_add]
      ring_nf
  have h₂ : HasAsymptoticExpansion l (fun s w => cexp (-((a - 1 + s) * w)))
      (fun s => Nat.casesOn s 0 fun s => (ascPochhammer ℂ s).eval a *
        (ascPochhammer ℂ s).eval (a - b + 1) / s ! * (-1) ^ s) (kummerULog a b) := by
    refine .of_succ rfl (IsBigO.of_bound 1 ?_) ((h b).congr_scale fun s => .of_forall fun w => ?_)
    · filter_upwards [hl (tendsto_comap.eventually_ge_atTop 0)] with w hw
      rw [one_mul, norm_exp, norm_exp, Real.exp_le_exp]
      simp only [Nat.cast_one, Nat.cast_zero, neg_re, mul_re, add_re, sub_re, one_re, add_im,
        sub_im, one_im, zero_re, zero_im]
      linarith
    · push_cast
      ring_nf
  refine ((h₁.sub (h₂.const_smul (b - a))).congr_coeff fun s => ?_).congr' (.of_forall fun w => ?_)
  · cases s with
    | zero => simp
    | succ s => exact (coeff_sub_one a b s).symm
  · have := kummerULog_contiguous_upper_sub_one_lower_add_one a b w
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -this

/-- **The large-argument expansion of Tricomi's function** (DLMF 13.7.3): for all complex `a`,
`b` and every `δ > 0`, `U(a, b, z) ∼ z^{−a} ∑ (a)_s (a − b + 1)_s / s! (−z)^{−s}` as `z → ∞` in
`|ph z| ≤ 3π/2 − δ`. The function is `U(a, b, e^w)` on the logarithmic plane: the remainder after
`N` terms is `O(e^{−(a + N)w})` as `Re w → ∞` with `|Im w| ≤ 3π/2 − δ`. -/
theorem hasAsymptoticExpansion_kummerULog (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ})
      (fun s w => cexp (-((a + s) * w)))
      (fun s => (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ s).eval (a - b + 1) / s ! * (-1) ^ s)
      (kummerULog a b) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a.re)
  induction n generalizing a b with
  | zero =>
    have ha : 0 < a.re := by simpa using hn
    have hπ := Real.pi_pos
    -- the rays `0` and `±(π - 3ε/4)` cover the strip
    obtain ⟨ε, hε, hεδ, hεπ⟩ : ∃ ε > 0, ε ≤ δ ∧ ε ≤ π :=
      ⟨min δ π, lt_min hδ hπ, min_le_left _ _, min_le_right _ _⟩
    have hray {θ : ℝ} (hθ : |θ| < π) :=
      hasAsymptoticExpansion_kummerULog_ray ha b hθ (δ := ε / 4) (by linarith)
    have hθ : |π - 3 * ε / 4| < π := abs_lt.2 ⟨by linarith, by linarith⟩
    have h₀ := hray (θ := 0) (by simpa using hπ)
    have h₁ := hray hθ
    have h₂ := hray (θ := -(π - 3 * ε / 4)) (by rwa [abs_neg])
    refine .of_isBigO fun N => (((h₀.isBigO N).sup (h₁.isBigO N)).sup (h₂.isBigO N)).mono ?_
    rw [← inf_sup_left, ← inf_sup_left, sup_principal, sup_principal]
    refine inf_le_inf_left _ (principal_mono.2 fun w hw => ?_)
    simp only [mem_union, mem_ofPred_eq, abs_le] at hw ⊢
    rcases le_total w.im (-(π / 2 - ε / 4)) with h | h
    · exact .inl (.inr ⟨by linarith, by linarith⟩)
    · rcases le_total w.im (π / 2 - ε / 4) with h' | h'
      · exact .inl (.inl ⟨by linarith, by linarith⟩)
      · exact .inr ⟨by linarith, by linarith⟩
  | succ n ih =>
    have h := hasAsymptoticExpansion_kummerULog_sub_one (a := a + 1) (b := b) inf_le_left
      fun c => ih (a + 1) c (by push_cast at hn; rw [add_re, one_re]; linarith)
    simpa only [add_sub_cancel_right] using h

/-- **The remainder in the large-argument expansion of Tricomi's function** (DLMF 13.7.3): for
all complex `a`, `b`, every `δ > 0` and every `N`,
`U(a, b, e^w) = e^{−aw} ∑_{s<N} (a)_s (a − b + 1)_s / s! (−1)^s e^{−sw} + O(e^{−(a + N)w})` as
`Re w → ∞` with `|Im w| ≤ 3π/2 − δ`. -/
theorem isBigO_kummerULog_sub_sum (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun w => kummerULog a b w - cexp (-(a * w)) * ∑ s ∈ Finset.range N,
        (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ s).eval (a - b + 1) / s ! * (-1) ^ s *
          cexp (-(s * w)))
      =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ}] fun w => cexp (-((a + N) * w)) := by
  refine ((hasAsymptoticExpansion_kummerULog a b hδ).isBigO N).congr_left fun w => ?_
  rw [Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [show -((a + s) * w) = -(a * w) + -(s * w) by ring, exp_add, smul_eq_mul]
  ring

/-- **The large-argument expansion of the principal branch of Tricomi's function** (DLMF 13.7.3):
`U(a, b, z) ∼ ∑ (a)_s (a − b + 1)_s / s! (−1)^s z^{−a−s}` as `z → ∞`, with principal powers. The
expansion is uniform in `ph z`, up to and on the cut. -/
theorem hasAsymptoticExpansion_kummerU (a b : ℂ) :
    HasAsymptoticExpansion (cobounded ℂ) (fun s z => z ^ (-(a + s)))
      (fun s => (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ s).eval (a - b + 1) / s ! * (-1) ^ s)
      (kummerU a b) := by
  refine (((hasAsymptoticExpansion_kummerULog a b (half_pos Real.pi_pos)).comp_tendsto
    (tendsto_log_cobounded_strip (by linarith))).congr_scale fun s => ?_).congr'
      (.of_forall fun z => (kummerU_def a b z).symm)
  filter_upwards [eventually_ne_cobounded 0] with z hz
  rw [cpow_def_of_ne_zero hz]
  ring_nf

/-! ### The leading term -/

/-- **The leading behaviour of Tricomi's function at infinity** (DLMF 13.2.6):
`z^a U(a, b, z) → 1` as `z → ∞` in `|ph z| ≤ 3π/2 − δ`, on the logarithmic plane. -/
theorem tendsto_exp_mul_kummerULog (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun w => cexp (a * w) * kummerULog a b w)
      (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ}) (𝓝 1) := by
  have h := ((hasAsymptoticExpansion_kummerULog a b hδ).smul_left fun w => cexp (a * w)
    ).congr_scale (ψ := fun s w => cexp (-w) ^ s) fun s => .of_forall fun w => by
      dsimp only
      rw [← exp_natCast_mul, ← exp_add]
      ring_nf
  have hexp : Tendsto (fun w : ℂ => cexp (-w)) (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ})
      (𝓝 0) :=
    (tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2
      (tendsto_neg_atTop_atBot.comp tendsto_comap))).mono_left inf_le_left
  simpa using h.tendsto_coeff_zero_of_pow hexp

/-- **The leading behaviour of the principal branch of Tricomi's function** (DLMF 13.2.6):
`z^a U(a, b, z) → 1` as `z → ∞`. -/
theorem tendsto_cpow_mul_kummerU_cobounded (a b : ℂ) :
    Tendsto (fun z => z ^ a * kummerU a b z) (cobounded ℂ) (𝓝 1) := by
  refine ((tendsto_exp_mul_kummerULog a b (half_pos Real.pi_pos)).comp
    (tendsto_log_cobounded_strip (by linarith))).congr' ?_
  filter_upwards [eventually_ne_cobounded 0] with z hz
  rw [Function.comp_apply, cpow_def_of_ne_zero hz, kummerU_def, mul_comm a]

/-! ### The recessive solution -/

/-- For `|θ| < 3π/2`, Tricomi's function on the ray `ph z = θ` has the exact order
`U(a, b, x e^{iθ}) = Θ(x^{−Re a})` as `x → +∞`. For `θ = 0` this is `U(a, b, x)`. -/
theorem isTheta_kummerULog_log_add_mul_I (a b : ℂ) {θ : ℝ} (hθ : |θ| < 3 * π / 2) :
    (fun x : ℝ => kummerULog a b (log x + θ * I)) =Θ[atTop] fun x => x ^ (-a.re) := by
  have hlim : Tendsto (fun x : ℝ => log x + θ * I) atTop
      (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - (3 * π / 2 - |θ|)}) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (Real.tendsto_log_atTop.congr fun x => ?_),
      tendsto_principal.2 ?_⟩
    · simp [log_re]
    · filter_upwards [eventually_ge_atTop 0] with x hx
      simp [log_im, arg_ofReal_of_nonneg hx]
  have h : (fun x : ℝ => cexp (a * (log x + θ * I)) * kummerULog a b (log x + θ * I))
      =Θ[atTop] fun _ => (1 : ℝ) :=
    ((isEquivalent_const_iff_tendsto one_ne_zero).2 ((tendsto_exp_mul_kummerULog a b
      (sub_pos.2 hθ)).comp hlim)).isTheta.trans (isTheta_const_const one_ne_zero one_ne_zero)
  -- the factor `z^{−a}` has the norm `e^{θ Im a} x^{−Re a}`
  have hpow : (fun x : ℝ => cexp (-(a * (log x + θ * I)))) =Θ[atTop] fun x => x ^ (-a.re) := by
    refine (IsTheta.of_norm_eventuallyEq (g := fun x => Real.exp (a.im * θ) * x ^ (-a.re)) ?_).trans
      ((isTheta_const_mul_left (Real.exp_ne_zero _)).2 isTheta_rfl)
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [norm_exp, Real.rpow_def_of_pos hx, ← Real.exp_add, ← ofReal_log hx.le]
    congr 1
    simp
    ring
  have hmul := hpow.mul h
  simp only [mul_one, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at hmul
  exact hmul

/-- **Tricomi's function is the recessive solution of Kummer's equation at `+∞`.** Let `U` be a
preconnected open subset of the slit plane that contains all large positive real numbers. For all
complex `a` and `b`, a holomorphic solution `w` of `z w'' + (b − z) w' − a w = 0` on `U` is a
constant multiple of `U(a, b, z)` if and only if `w(x) = o(e^x x^{Re (a − b)})` as `x → +∞`. The
comparison function is the order of the second solution `e^z U(b − a, b, e^{πi} z)`. -/
theorem _root_.IsOpen.exists_eqOn_const_mul_kummerU_iff_isLittleO {a b : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ slitPlane)
    (hUx : ∀ᶠ x : ℝ in atTop, (x : ℂ) ∈ U) {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w U)
    (hwe : ∀ z ∈ U, z * deriv^[2] w z + (b - z) * deriv w z - a * w z = 0) :
    (∃ c : ℂ, EqOn w (fun z => c * kummerU a b z) U) ↔
      (fun x : ℝ => w x) =o[atTop] fun x => Real.exp x * x ^ (a - b).re := by
  have hrec : (fun x : ℝ => kummerU a b x) =o[atTop] fun x => Real.exp x * x ^ (a - b).re := by
    have h₁ : (fun x : ℝ => kummerU a b x) =Θ[atTop] fun x => x ^ (-a.re) := by
      simpa [kummerU_def] using
        isTheta_kummerULog_log_add_mul_I a b (θ := 0) (by rw [abs_zero]; positivity)
    exact h₁.trans_isLittleO (Real.isLittleO_rpow_exp_mul_rpow _ _)
  constructor
  · rintro ⟨c, hc⟩
    refine (hrec.const_mul_left c).congr' ?_ .rfl
    filter_upwards [hUx] with x hx
    exact (hc hx).symm
  · intro h
    obtain ⟨c₁, c₂, hc⟩ := (hU.exists_eq_mul_kummerU_add_mul_of_kummerEquation hUc hUs hw hwe).1
    have hdom : (fun x : ℝ => cexp x * kummerULog (b - a) b (log x + π * I)) =Θ[atTop]
        fun x => Real.exp x * x ^ (a - b).re := by
      have h₁ := isTheta_kummerULog_log_add_mul_I (b - a) b (θ := π)
        (by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
      rw [← neg_re, neg_sub] at h₁
      exact (IsTheta.of_norm_eventuallyEq (.of_forall fun x => by
        simp only [norm_exp, ofReal_re])).mul h₁
    -- the second solution is not `o` of its own order, so its coefficient vanishes
    have h₂ : (fun x : ℝ => c₂ * (cexp x * kummerULog (b - a) b (log x + π * I))) =o[atTop]
        fun x => Real.exp x * x ^ (a - b).re := by
      refine (h.sub (hrec.const_mul_left c₁)).congr' ?_ .rfl
      filter_upwards [hUx] with x hx
      rw [hc x hx, add_sub_cancel_left]
    have hc₂ : c₂ = 0 := by
      by_contra hc₂
      have h₃ := (((isTheta_const_mul_left hc₂).2 hdom).symm.trans_isLittleO h₂)
      refine isLittleO_irrefl (Eventually.frequently ?_) h₃
      filter_upwards [eventually_gt_atTop 0] with x hx
      positivity
    exact ⟨c₁, fun z hz => by rw [hc z hz, hc₂, zero_mul, add_zero]⟩

/-- **Tricomi's function is determined by its behaviour at `+∞`** (DLMF 13.2.6): if a holomorphic
solution `w` of `z w'' + (b − z) w' − a w = 0` on a preconnected open subset `U` of the slit plane
containing all large positive real numbers satisfies `x^a w(x) → c` as `x → +∞`, then
`w(z) = c U(a, b, z)` on `U`. For `c = 1`, `U(a, b, z)` is the only solution with
`w(x) ∼ x^{−a}`. -/
theorem _root_.IsOpen.eqOn_const_mul_kummerU_of_tendsto {a b : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hUs : U ⊆ slitPlane) (hUx : ∀ᶠ x : ℝ in atTop, (x : ℂ) ∈ U)
    {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w U)
    (hwe : ∀ z ∈ U, z * deriv^[2] w z + (b - z) * deriv w z - a * w z = 0) {c : ℂ}
    (h : Tendsto (fun x : ℝ => (x : ℂ) ^ a * w x) atTop (𝓝 c)) :
    EqOn w (fun z => c * kummerU a b z) U := by
  have hO : (fun x : ℝ => w x) =o[atTop] fun x => Real.exp x * x ^ (a - b).re := by
    have h₁ : (fun x : ℝ => w x) =O[atTop] fun x : ℝ => x ^ (-a.re) := by
      have hpow : (fun x : ℝ => (x : ℂ) ^ (-a)) =O[atTop] fun x : ℝ => x ^ (-a.re) :=
        IsBigO.of_norm_eventuallyLE <| by
          filter_upwards [eventually_gt_atTop 0] with x hx
          rw [norm_cpow_eq_rpow_re_of_pos hx, neg_re]
      refine (hpow.mul (h.isBigO_one ℝ)).congr' ?_ (.of_forall fun x => mul_one _)
      filter_upwards [eventually_gt_atTop 0] with x hx
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
      rw [← mul_assoc, ← cpow_add _ _ hx0, neg_add_cancel, cpow_zero, one_mul]
    exact h₁.trans_isLittleO (Real.isLittleO_rpow_exp_mul_rpow _ _)
  obtain ⟨d, hd⟩ := (hU.exists_eqOn_const_mul_kummerU_iff_isLittleO hUc hUs hUx hw hwe).2 hO
  have hlim : Tendsto (fun x : ℝ => (x : ℂ) ^ a * w x) atTop (𝓝 (d * 1)) := by
    refine (((tendsto_cpow_mul_kummerU_cobounded a b).comp
      (RCLike.tendsto_ofReal_atTop_cobounded ℂ)).const_mul d).congr' ?_
    filter_upwards [hUx] with x hx
    rw [hd hx]
    exact mul_left_comm _ _ _
  rwa [tendsto_nhds_unique h hlim, mul_one]

end Complex
