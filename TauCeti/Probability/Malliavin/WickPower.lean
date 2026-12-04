/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import TauCeti.Probability.Malliavin.Isonormal
public import TauCeti.RingTheory.Polynomial.Hermite.Heat
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Hermite.Heat
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Wick powers of an isonormal Gaussian process

For a family `W : H → Ω → ℝ` indexed by a normed space, the **Wick power** of order `n` at `h` is
`:W(h)ⁿ: = Hₙ(W h; ‖h‖²)`, the Hermite polynomial with variance parameter `‖h‖²`
(`TauCeti.hermiteHeat`) evaluated at `W h`, with the value `0 ^ n` at zero norm. Equivalently
(`TauCeti.wickPower_eq_mul_hermite`) it is `‖h‖ⁿ Heₙ(W(h)/‖h‖)`, where
`Heₙ = Polynomial.hermite n` is the monic probabilists' Hermite polynomial: the homogeneous form
of `Heₙ`. At `h = 0` it is `1` in order `0` and `0` in every positive order.

For an isonormal process, the closed span of the Wick powers of order `n` is the Wiener chaos of
order `n`. This file computes their means and covariances, `E[:W(h)ⁿ: :W(g)ᵐ:] = δₙₘ n! ⟪h, g⟫ⁿ`,
which make chaoses of different orders orthogonal.

## Main definitions

* `TauCeti.wickPower W n h`: the Wick power `:W(h)ⁿ:`.

## Main results

* `TauCeti.wickPower_eq_eval_hermiteHeat`: at `h ≠ 0`, `:W(h)ⁿ: = Hₙ(W h; ‖h‖²)`.
* `TauCeti.wickPower_eq_mul_hermite`: `:W(h)ⁿ: = ‖h‖ⁿ Heₙ(W(h)/‖h‖)` at every `h`.
* `TauCeti.wickPower_zero`, `TauCeti.wickPower_one`, `TauCeti.wickPower_of_norm_eq_zero`: the
  first two orders and the value at zero norm.
* `TauCeti.IsIsonormal.wickPower_ae_eq`: for an isonormal process the same holds almost surely at
  every `h`, including `h = 0`.
* `TauCeti.IsIsonormal.memLp_wickPower`: every Wick power has finite moments of every order.
* `TauCeti.IsIsonormal.integral_wickPower`: `E[:W(h)ⁿ:]` is `1` for `n = 0` and `0` otherwise.
* `TauCeti.IsIsonormal.integral_wickPower_mul`: the covariance of two Wick powers,
  `E[:W(h)ⁿ: :W(g)ᵐ:] = δₙₘ n! ⟪h, g⟫ⁿ`.

## Implementation notes

For the covariance, write `g = a • h + k` with `a = ⟪h, g⟫ / ‖h‖²` and `k ⟂ h`. Then
`W g = a W h + W k` almost surely, `W h` and `W k` are independent, and
`‖g‖² = a² ‖h‖² + ‖k‖²`, so the addition formula `TauCeti.eval_hermiteHeat_add_add` and the
scaling `TauCeti.eval_hermiteHeat_sq_mul_mul` expand `:W(g)ᵐ:` as
`∑ⱼ (m choose j) aᵐ⁻ʲ H_{m-j}(W h; ‖h‖²) Hⱼ(W k; ‖k‖²)`. Only the term `j = 0` survives in the
expectation against `:W(h)ⁿ:`, and the one-dimensional Gaussian orthogonality relation
`TauCeti.integral_eval_hermiteHeat_mul_eval_hermiteHeat_gaussianReal` gives the result. The
decomposition needs no case split: at `h = 0` it reads `a = 0` and `k = g`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, (1.2)–(1.4)
  and Lemma 1.1.1, p. 5, and Exercise 1.1.1, p. 23 (the homogeneous form).
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Proposition 2.2.1, p. 26.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped RealInnerProductSpace NNReal ENNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Norm

variable {H : Type*} [Norm H]

/-- The order-`n` Wick power of `W h`, with variance parameter `‖h‖ ^ 2`,
in the monic probabilists’ normalization and with value `0 ^ n` at zero norm.
Nualart’s homogeneous Hermite form (Exercise 1.1.1) is this Wick power divided by `n!`. -/
noncomputable def wickPower (W : H → Ω → ℝ) (n : ℕ) (h : H) (ω : Ω) : ℝ :=
  if ‖h‖ = 0 then 0 ^ n else (hermiteHeat n (‖h‖ ^ 2)).eval (W h ω)

/-- At nonzero norm the Wick power evaluates the variance-parameterized Hermite polynomial. -/
theorem wickPower_eq_eval_hermiteHeat (W : H → Ω → ℝ) (n : ℕ) {h : H}
    (hh : ‖h‖ ≠ 0) (ω : Ω) :
    wickPower W n h ω = (hermiteHeat n (‖h‖ ^ 2)).eval (W h ω) :=
  ite_eq_right hh

/-- At zero norm the Wick power is pointwise the constant `0 ^ n`. -/
@[simp]
theorem wickPower_of_norm_eq_zero (W : H → Ω → ℝ) (n : ℕ) {h : H}
    (hh : ‖h‖ = 0) : wickPower W n h = fun _ ↦ (0 : ℝ) ^ n := by
  funext ω
  exact ite_eq_left hh

/-- At order zero the Wick power is the constant function one. -/
@[simp]
theorem wickPower_zero (W : H → Ω → ℝ) (h : H) : wickPower W 0 h = 1 := by
  funext ω
  by_cases hh : ‖h‖ = 0
  · simp only [wickPower_of_norm_eq_zero W 0 hh, pow_zero, Pi.one_apply]
  · simp only [wickPower_eq_eval_hermiteHeat W 0 hh, hermiteHeat_zero, Polynomial.eval_one,
      Pi.one_apply]

/-- At order one and nonzero norm the Wick power is the original process coordinate. -/
@[simp]
theorem wickPower_one (W : H → Ω → ℝ) {h : H} (hh : ‖h‖ ≠ 0) : wickPower W 1 h = W h := by
  funext ω
  simp only [wickPower_eq_eval_hermiteHeat W 1 hh, hermiteHeat_one, Polynomial.eval_X]

/-- The Wick power is the monic Hermite polynomial evaluated at the normalized
coordinate and multiplied by the norm of the index to the given order. At zero norm
this product still gives the pointwise convention `0 ^ n`. -/
theorem wickPower_eq_mul_hermite (W : H → Ω → ℝ) (n : ℕ) (h : H) (ω : Ω) :
    wickPower W n h ω = ‖h‖ ^ n * Polynomial.aeval (W h ω / ‖h‖) (Polynomial.hermite n) := by
  by_cases hh : ‖h‖ = 0
  · rw [wickPower_of_norm_eq_zero W n hh, hh]
    cases n with
    | zero => simp
    | succ n => simp only [zero_pow (Nat.succ_ne_zero n), zero_mul]
  · have hscale : ‖h‖ * (W h ω / ‖h‖) = W h ω := mul_div_cancel₀ _ hh
    rw [wickPower_eq_eval_hermiteHeat W n hh, ← eval_hermiteHeat_sq_mul, hscale]

end Norm

/-- At `h = 0`, the Wick power of every positive order is `0`. -/
@[simp]
theorem wickPower_zero_right {H : Type*} [SeminormedAddGroup H] (W : H → Ω → ℝ) {n : ℕ}
    (hn : n ≠ 0) : wickPower W n 0 = 0 := by
  rw [wickPower_of_norm_eq_zero W n norm_zero]
  ext
  simp [hn]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

namespace IsIsonormal

/-- For an isonormal process, `:W(h)ⁿ: = Hₙ(W h; ‖h‖²)` almost surely at every `h`; at `h = 0`
this uses `W 0 = 0` almost surely. -/
theorem wickPower_ae_eq (hW : IsIsonormal W P) (n : ℕ) (h : H) :
    wickPower W n h =ᵐ[P] fun ω ↦ (hermiteHeat n (‖h‖ ^ 2)).eval (W h ω) := by
  rcases eq_or_ne h 0 with rfl | hh
  · have h0 : W 0 =ᵐ[P] fun _ ↦ 0 := by simpa using hW.ae_eq_add 0 0 0 0
    filter_upwards [h0] with ω hω
    rw [wickPower_eq_mul_hermite]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, hω]
  · exact Filter.Eventually.of_forall (wickPower_eq_eval_hermiteHeat W n (norm_ne_zero_iff.2 hh))

/-- The Wick power of order `1` is `W h`, almost surely. -/
theorem wickPower_one_ae_eq (hW : IsIsonormal W P) (h : H) : wickPower W 1 h =ᵐ[P] W h := by
  simpa using hW.wickPower_ae_eq 1 h

/-- The Wick power of order `2` is `W(h)² - ‖h‖²`, almost surely. -/
theorem wickPower_two_ae_eq (hW : IsIsonormal W P) (h : H) :
    wickPower W 2 h =ᵐ[P] fun ω ↦ W h ω ^ 2 - ‖h‖ ^ 2 := by
  simpa [hermiteHeat_two] using hW.wickPower_ae_eq 2 h

/-- **Homogeneity.** `:W(a h)ⁿ: = aⁿ :W(h)ⁿ:` almost surely. -/
theorem wickPower_smul_ae_eq (hW : IsIsonormal W P) (n : ℕ) (a : ℝ) (h : H) :
    wickPower W n (a • h) =ᵐ[P] fun ω ↦ a ^ n * wickPower W n h ω := by
  have hlin : W (a • h) =ᵐ[P] fun ω ↦ a * W h ω := by simpa using hW.ae_eq_add a 0 h 0
  filter_upwards [hW.wickPower_ae_eq n (a • h), hW.wickPower_ae_eq n h, hlin] with ω h₁ h₂ h₃
  rw [h₁, h₂, h₃, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, eval_hermiteHeat_sq_mul_mul]

/-- **Binomial formula for orthogonal sums.** If `⟪h, k⟫ = 0`, then almost surely
`:W(h + k)ᵐ: = ∑_{j ≤ m} (m choose j) :W(h)ᵐ⁻ʲ: :W(k)ʲ:`. -/
theorem wickPower_add_ae_eq (hW : IsIsonormal W P) (m : ℕ) {h k : H} (hhk : ⟪h, k⟫ = 0) :
    wickPower W m (h + k) =ᵐ[P] fun ω ↦
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * wickPower W (m - j) h ω * wickPower W j k ω := by
  have hlin : W (h + k) =ᵐ[P] fun ω ↦ W h ω + W k ω := by simpa using hW.ae_eq_add 1 1 h k
  have hnorm : ‖h + k‖ ^ 2 = ‖h‖ ^ 2 + ‖k‖ ^ 2 := by
    rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real hhk]
  filter_upwards [hW.wickPower_ae_eq m (h + k), hlin, ae_all_iff.2 fun i ↦ hW.wickPower_ae_eq i h,
    ae_all_iff.2 fun j ↦ hW.wickPower_ae_eq j k] with ω h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, hnorm, eval_hermiteHeat_add_add]

/-- A polynomial in a coordinate of an isonormal process has finite moments of every order. -/
private theorem memLp_eval (hW : IsIsonormal W P) (q : ℝ[X]) (h : H) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ q.eval (W h ω)) p P :=
  memLp_eval_of_forall_integrable_pow (fun x _ _ ↦ norm_pow x _) hp
    (fun k ↦ (hW.hasLaw h).integrable_fun_comp (integrable_pow_gaussianReal 0 _ k)) q

/-- Every Wick power of an isonormal process has finite moments of every order. -/
theorem memLp_wickPower (hW : IsIsonormal W P) (n : ℕ) (h : H) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (wickPower W n h) p P :=
  (hW.memLp_eval _ h hp).ae_eq (hW.wickPower_ae_eq n h).symm

/-- The orthogonality relation for the Hermite polynomials with variance parameter `‖h‖²`
along `W h`, which has law `N(0, ‖h‖²)`. -/
private theorem integral_eval_hermiteHeat_mul (hW : IsIsonormal W P) (m n : ℕ) (h : H) :
    ∫ ω, (hermiteHeat m (‖h‖ ^ 2)).eval (W h ω) * (hermiteHeat n (‖h‖ ^ 2)).eval (W h ω) ∂P =
      if m = n then (n.factorial : ℝ) * (‖h‖ ^ 2) ^ n else 0 := by
  have hv : ((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖h‖ ^ 2 := by simp
  have := (hW.hasLaw h).integral_comp
    (f := fun x ↦ (hermiteHeat m (‖h‖ ^ 2)).eval x * (hermiteHeat n (‖h‖ ^ 2)).eval x)
    (by fun_prop)
  rw [Function.comp_def] at this
  rw [this, ← hv, integral_eval_hermiteHeat_mul_eval_hermiteHeat_gaussianReal]

/-- **Mean of a Wick power.** `E[:W(h)ⁿ:]` is `1` for `n = 0` and `0` otherwise. -/
theorem integral_wickPower (hW : IsIsonormal W P) (n : ℕ) (h : H) :
    ∫ ω, wickPower W n h ω ∂P = if n = 0 then 1 else 0 := by
  have := hW.integral_eval_hermiteHeat_mul 0 n h
  rw [integral_congr_ae (hW.wickPower_ae_eq n h)]
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using this
  · simpa [hn, hn.symm] using this

/-- A product of two polynomials in `W h` and one polynomial in `W k` is integrable. -/
private theorem integrable_eval_mul_eval_mul_eval (hW : IsIsonormal W P) (p q r : ℝ[X]) (h k : H) :
    Integrable (fun ω ↦ p.eval (W h ω) * q.eval (W h ω) * r.eval (W k ω)) P := by
  have hpq : MemLp (fun ω ↦ p.eval (W h ω) * q.eval (W h ω)) 2 P := by
    simpa only [eval_mul] using hW.memLp_eval (p * q) h (p := 2) (by simp)
  exact hpq.integrable_mul (hW.memLp_eval r k (p := 2) (by simp))

/-- For orthogonal `h` and `k`, the coordinates `W h` and `W k` are independent, so the moment of a
product of polynomials in `W h` and in `W k` factors. -/
private theorem integral_eval_mul_eval_mul_eval (hW : IsIsonormal W P) (p q r : ℝ[X]) {h k : H}
    (hhk : ⟪h, k⟫ = 0) :
    ∫ ω, p.eval (W h ω) * q.eval (W h ω) * r.eval (W k ω) ∂P =
      (∫ ω, p.eval (W h ω) * q.eval (W h ω) ∂P) * ∫ ω, r.eval (W k ω) ∂P := by
  have hφ : Measurable fun x ↦ p.eval x * q.eval x := by fun_prop
  have hψ : Measurable fun x ↦ r.eval x := by fun_prop
  exact (((hW.indepFun_iff h k).2 hhk).comp hφ hψ).integral_mul_eq_mul_integral
    (hφ.comp (hW.measurable h)).aestronglyMeasurable
    (hψ.comp (hW.measurable k)).aestronglyMeasurable

/-- **Covariance of Wick powers.** For an isonormal process,
`E[:W(h)ⁿ: :W(g)ᵐ:] = δₙₘ n! ⟪h, g⟫ⁿ`. -/
theorem integral_wickPower_mul (hW : IsIsonormal W P) (n m : ℕ) (h g : H) :
    ∫ ω, wickPower W n h ω * wickPower W m g ω ∂P =
      if n = m then (n.factorial : ℝ) * ⟪h, g⟫ ^ n else 0 := by
  -- Decompose `g = a • h + k` with `k ⟂ h`; at `h = 0` this reads `a = 0` and `k = g`.
  set a : ℝ := ⟪h, g⟫ / ‖h‖ ^ 2
  set k : H := g - a • h with hk
  have hak : a * ‖h‖ ^ 2 = ⟪h, g⟫ := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · exact div_mul_cancel₀ _ (by positivity)
  have hhk : ⟪h, k⟫ = 0 := by
    rw [hk, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hak, sub_self]
  have hg : a • h + k = g := by rw [hk, add_sub_cancel]
  have hahk : ⟪a • h, k⟫ = 0 := by rw [real_inner_smul_left, hhk, mul_zero]
  -- Write both Wick powers as Hermite polynomials in `W h` and `W k`.
  set A : ℕ → ℝ[X] := fun i ↦ hermiteHeat i (‖h‖ ^ 2)
  set B : ℕ → ℝ[X] := fun j ↦ hermiteHeat j (‖k‖ ^ 2)
  have hB (j : ℕ) : ∫ ω, (B j).eval (W k ω) ∂P = if j = 0 then 1 else 0 := by
    rw [← integral_congr_ae (hW.wickPower_ae_eq j k), hW.integral_wickPower]
  calc ∫ ω, wickPower W n h ω * wickPower W m g ω ∂P
      = ∫ ω, ∑ j ∈ range (m + 1), (m.choose j : ℝ) * a ^ (m - j) *
          ((A n).eval (W h ω) * (A (m - j)).eval (W h ω) * (B j).eval (W k ω)) ∂P := by
        refine integral_congr_ae ?_
        rw [← hg]
        filter_upwards [hW.wickPower_add_ae_eq m hahk,
          ae_all_iff.2 fun i ↦ hW.wickPower_smul_ae_eq i a h,
          ae_all_iff.2 fun i ↦ hW.wickPower_ae_eq i h,
          ae_all_iff.2 fun j ↦ hW.wickPower_ae_eq j k] with ω h₁ h₂ h₃ h₄
        simp only [h₁, h₂, h₃, h₄, mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j ∈ range (m + 1), (m.choose j : ℝ) * a ^ (m - j) *
          ((∫ ω, (A n).eval (W h ω) * (A (m - j)).eval (W h ω) ∂P) *
            ∫ ω, (B j).eval (W k ω) ∂P) := by
        rw [integral_finsetSum _ fun j _ ↦
          (hW.integrable_eval_mul_eval_mul_eval _ _ _ h k).const_mul _]
        exact sum_congr rfl fun j _ ↦ by
          rw [integral_const_mul, hW.integral_eval_mul_eval_mul_eval _ _ _ hhk]
    _ = if n = m then (n.factorial : ℝ) * ⟪h, g⟫ ^ n else 0 := by
        rw [sum_eq_single 0 (fun j _ hj ↦ by simp [hB, hj]) (by simp)]
        simp only [Nat.choose_zero_right, Nat.sub_zero, hB, ↓reduceIte, A,
          hW.integral_eval_hermiteHeat_mul, Nat.cast_one, one_mul, mul_one]
        split_ifs with hnm
        · subst hnm
          rw [← hak]
          ring
        · rw [mul_zero]

end IsIsonormal

end TauCeti
