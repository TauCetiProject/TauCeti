/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.ApproximationScheme.ApproxSpace
public import TauCeti.Analysis.Approximation.QuasiENorm.Couple
public import TauCeti.Analysis.Approximation.QuasiENorm.Map
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Analysis.Approximation.QuasiENorm.AokiRolewicz
import TauCeti.Analysis.MeanInequalities.DiscreteHardy
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Approximation spaces as real interpolation spaces

Let `A` be an approximation scheme of a quasi-normed space `(X, N)`, with errors of best
approximation `E_n(f)`, and let `ι : Y → X` be a linear map from a quasi-normed space `(Y, NY)`. The
*Jackson inequality* of order `r > 0` is `E_n(ι y) ≤ B n^{-r} NY y`, and the *Bernstein inequality*
of order `r` says that each `a` in the level `n` is `ι y` for some `y` with `NY y ≤ B n^r N a`, both
for `n ≥ 1`. Under these two inequalities the approximation spaces of `A` are real interpolation
spaces: for `0 < s < r` and every exponent `q`,

`A^s_q = (X, ι Y)_{s/r,q}`

(`TauCeti.ApproximationScheme.approxSpace_eq_finiteSubmodule_kMethodQuasiENorm`), and if `ι` is
bounded then the two quasi-norms are equivalent
(`TauCeti.ApproximationScheme.exists_approxNorm_le_and_kMethodENorm_le`). The couple consists of the
quasi-norm `N` and the image `NY.map ι` of `NY` on `X`. Boundedness is needed only for the
quasi-norms: the Jackson inequality says nothing about elements of the first level.

Each half uses one of the inequalities, and is stated for a second quasi-norm `N₁` on `X` itself.
The Jackson inequality gives `E_n(f) ≤ C K(n^{-r}, f)`. The Bernstein inequality, applied to the
differences of near-best approximants of the dyadic levels, bounds `K(2^{-kr}, f)` by a sum over
`j ≤ k` of the errors `E_{2^{j-1}}(f)` weighted with `2^{(j-k)r}`, in `ℓ_ρ` for a `ρ`-norm
equivalent to `N₁`; the discrete Hardy inequality sums these bounds since `s < r`. No quasi-norm
needs to be definite or complete, and the constants depend on the quasi-norms only through a bound
for their quasi-triangle constants.

## Main results

* `TauCeti.ApproximationScheme.approxError_le_mul_kFunctional`: the Jackson inequality bounds errors
  of best approximation by the K-functional.
* `TauCeti.ApproximationScheme.kFunctional_two_rpow_neg_le`: the Bernstein inequality bounds the
  K-functional by errors of best approximation.
* `TauCeti.ApproximationScheme.exists_approxNorm_le_mul_add_kMethodENorm`,
  `TauCeti.ApproximationScheme.exists_kMethodENorm_le_mul_approxNorm`: the resulting comparisons of
  the approximation quasi-norm with the K-method quasi-norm.
* `TauCeti.ApproximationScheme.exists_approxNorm_le_and_kMethodENorm_le`,
  `TauCeti.ApproximationScheme.approxSpace_eq_finiteSubmodule_kMethodQuasiENorm`: the
  representation theorem, for the quasi-norms and for the spaces.

## References

* A. Pietsch, *Approximation spaces*, J. Approx. Theory **32** (1981), 115–134.
* R. A. DeVore, *Nonlinear approximation*, Acta Numerica **7** (1998), 51–150, §4.3, Theorem 1.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 7.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

namespace ApproximationScheme

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {N N₁ : QuasiENorm 𝕜 X}
  (A : ApproximationScheme N)

/-! ### Jackson's inequality -/

/-- A Jackson inequality `E_n(x) ≤ B t N₁ x` at one level `n` bounds the error of best
approximation by the K-functional of the couple `(N, N₁)` at `t`. -/
theorem approxError_le_mul_kFunctional {n : ℕ} {B : ℝ≥0} {t : ℝ≥0∞}
    (jackson : ∀ x, A.approxError n x ≤ B * t * N₁ x) (f : X) :
    A.approxError n f ≤ (N.K * max 1 B : ℝ≥0) * (QuasiCouple.mk N N₁).kFunctional t f := by
  have hc : (N.K * max 1 B : ℝ≥0) ≠ 0 := (mul_pos N.K_pos (lt_max_of_lt_left one_pos)).ne'
  simp only [QuasiCouple.kFunctional_def,
    ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 hc) ENNReal.coe_ne_top]
  refine le_iInf fun x₀ ↦ le_iInf₂ fun x₁ h ↦ ?_
  calc A.approxError n f ≤ N.K * (A.approxError n x₁ + N (f - x₁)) :=
        A.approxError_le_mul_add n f x₁
    _ ≤ N.K * ((max 1 B : ℝ≥0) * t * N₁ x₁ + (max 1 B : ℝ≥0) * N x₀) := by
        rw [← h, add_sub_cancel_right]
        gcongr
        · refine (jackson x₁).trans ?_
          gcongr
          exact le_max_right _ _
        · exact le_mul_of_one_le_left' (by exact_mod_cast le_max_left 1 B)
    _ = _ := by push_cast; ring

/-- **Jackson's inequality bounds the approximation quasi-norm by the K-method.** For `r > 0`, real
`s` and every exponent `q` there is a constant `D`, depending only on `s`, `r`, `q`, the constant
`B` of the Jackson inequality `E_n(x) ≤ B n^{-r} N₁ x` and a bound `κ` for the quasi-triangle
constant of `N`, such that `‖f‖_{A^s_q} ≤ D (N f + ‖f‖_{s/r,q})`, where `‖·‖_{s/r,q}` is the
K-method quasi-norm of the couple `(N, N₁)`. -/
theorem exists_approxNorm_le_mul_add_kMethodENorm {r : ℝ} (hr : 0 < r) (s : ℝ) (q : ℝ≥0∞)
    (κ B : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N N₁ : QuasiENorm 𝕜 X} (A : ApproximationScheme N), N.K ≤ κ →
      (∀ (x : X) (n : ℕ), 1 ≤ n → A.approxError n x ≤ B * (n : ℝ≥0∞) ^ (-r) * N₁ x) →
      ∀ f, A.approxNorm s q f ≤
        D * (N f + (QuasiCouple.mk N N₁).kMethodENorm (s / r) q f) := by
  obtain ⟨C₁, hC₁⟩ := exists_approxNorm_le_mul_approxNormDyadic s q
  obtain ⟨C₂, hC₂⟩ := QuasiCouple.exists_eLpNorm_kFunctional_le_mul_add_kMethodENorm hr (s / r) q
  rw [mul_div_cancel₀ s hr.ne'] at hC₂
  refine ⟨C₁ * (1 + κ * max 1 B * C₂), fun {_ X} _ _ _ {N N₁} A hK jackson f ↦ ?_⟩
  set c : ℝ≥0 := κ * max 1 B
  set M := N f + (QuasiCouple.mk N N₁).kMethodENorm (s / r) q f
  set u : ℕ → ℝ≥0∞ := fun k ↦
    2 ^ ((k : ℝ) * s) * (QuasiCouple.mk N N₁).kFunctional (2 ^ (-((k : ℝ) * r))) f
  have hterm (k : ℕ) : (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f ≤ c * u k := by
    have h := A.approxError_le_mul_kFunctional (fun x ↦ jackson x (2 ^ k) Nat.one_le_two_pow) f
    rw [Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_neg] at h
    rw [mul_left_comm, mul_comm s]
    gcongr
    refine h.trans ?_
    gcongr
    exact mul_le_mul_left hK _
  have hdyadic : A.approxNormDyadic s q f ≤ (1 + c * C₂) * M := by
    rw [approxNormDyadic_def, add_mul, one_mul]
    gcongr
    · exact le_self_add
    · rw [mul_assoc]
      exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := u) q .of_discrete
        (.of_forall hterm)).trans (mul_le_mul_right (hC₂ (QuasiCouple.mk N N₁) f) _)
  calc A.approxNorm s q f ≤ C₁ * A.approxNormDyadic s q f := hC₁ A f
    _ ≤ C₁ * ((1 + c * C₂) * M) := by gcongr
    _ = _ := by push_cast; ring

/-! ### Bernstein's inequality -/

private theorem natCast_two_pow_succ_rpow (j : ℕ) (r : ℝ) :
    ((2 ^ (j + 1) : ℕ) : ℝ≥0∞) ^ r = 2 ^ r * 2 ^ ((j : ℝ) * r) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
  push_cast
  ring_nf

/-- Bernstein's inequality for the difference of two approximants of `f` with error at most `e`, of
the levels `2 ^ j / 2` and `2 ^ (j + 1) / 2`. -/
private theorem apply_sub_le_of_bernstein {r : ℝ} {B : ℝ≥0∞}
    (bernstein : ∀ (n : ℕ) (a : X), 1 ≤ n → a ∈ A.level n → N₁ a ≤ B * (n : ℝ≥0∞) ^ r * N a)
    {j : ℕ} {f a b : X} {e : ℝ≥0∞} (ha : a ∈ A.level (2 ^ j / 2))
    (hb : b ∈ A.level (2 ^ (j + 1) / 2)) (hfa : N (f - a) ≤ e) (hfb : N (f - b) ≤ e) :
    N₁ (b - a) ≤ 2 ^ (r + 1) * B * N.K * ((2 : ℝ≥0∞) ^ ((j : ℝ) * r) * e) := by
  have hmem : b - a ∈ A.level (2 ^ (j + 1)) := by
    have h := A.add_mem hb (A.smul_mem (-1 : 𝕜) ha)
    rw [neg_one_smul, ← sub_eq_add_neg] at h
    exact A.monotone_level (by rw [pow_succ]; omega) h
  have hN : N (b - a) ≤ N.K * (2 * e) := by
    have h := N.add_le (f - a) (-(f - b))
    rw [N.map_neg_eq_map, show f - a + -(f - b) = b - a by abel] at h
    refine h.trans ?_
    rw [two_mul]
    gcongr
  calc N₁ (b - a) ≤ B * ((2 ^ (j + 1) : ℕ) : ℝ≥0∞) ^ r * N (b - a) :=
        bernstein _ _ Nat.one_le_two_pow hmem
    _ ≤ B * (2 ^ r * 2 ^ ((j : ℝ) * r)) * (N.K * (2 * e)) := by
        rw [natCast_two_pow_succ_rpow]
        gcongr
    _ = _ := by
        rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
        ring

/-- The bound of `kFunctional_two_rpow_neg_le` with the errors of best approximation enlarged by
`η > 0`, so that they are attained. -/
private theorem kFunctional_two_rpow_neg_le_add {ρ r : ℝ} (hρ : 0 < ρ) (hN₁ : N₁.IsRhoNorm ρ)
    {B : ℝ≥0∞}
    (bernstein : ∀ (n : ℕ) (a : X), 1 ≤ n → a ∈ A.level n → N₁ a ≤ B * (n : ℝ≥0∞) ^ r * N a)
    (k : ℕ) (f : X) {η : ℝ≥0∞} (hη : η ≠ 0) :
    (QuasiCouple.mk N N₁).kFunctional (2 ^ (-((k : ℝ) * r))) f ≤
      (1 + 2 ^ (r + 1) * B * N.K) * 2 ^ (-((k : ℝ) * r)) *
        (∑ j ∈ Finset.range (k + 1),
          ((2 : ℝ≥0∞) ^ ((j : ℝ) * r) * (A.approxError (2 ^ j / 2) f + η)) ^ ρ) ^ (1 / ρ) := by
  -- near-best approximants `a j` of level `2 ^ j / 2`; so `a 0 = 0`
  set e : ℕ → ℝ≥0∞ := fun j ↦ A.approxError (2 ^ j / 2) f + η
  have hex (j : ℕ) : ∃ a ∈ A.level (2 ^ j / 2), N (f - a) ≤ e j := by
    rcases eq_or_ne (A.approxError (2 ^ j / 2) f) ∞ with h | h
    · exact ⟨0, A.zero_mem_level _, by simp [e, h]⟩
    · obtain ⟨a, ha, hlt⟩ := approxError_lt_iff.1 (ENNReal.lt_add_right h hη)
      exact ⟨a, ha, hlt.le⟩
  choose a ha hae using hex
  have ha₀ : a 0 = 0 := by simpa [A.level_zero] using ha 0
  have he : Antitone e := fun i j hij ↦ add_le_add_left
    (A.approxError_antitone f (Nat.div_le_div_right (Nat.pow_le_pow_right two_pos hij))) η
  set S := (∑ j ∈ Finset.range (k + 1), ((2 : ℝ≥0∞) ^ ((j : ℝ) * r) * e j) ^ ρ) ^ (1 / ρ)
  have hblock (j : ℕ) : N₁ (a (j + 1) - a j) ≤
      2 ^ (r + 1) * B * N.K * ((2 : ℝ≥0∞) ^ ((j : ℝ) * r) * e j) :=
    A.apply_sub_le_of_bernstein bernstein (ha j) (ha (j + 1)) (hae j)
      ((hae (j + 1)).trans (he j.le_succ))
  have hsum : N₁ (a (k + 1)) ≤ 2 ^ (r + 1) * B * N.K * S := by
    rw [← ENNReal.rpow_le_rpow_iff hρ, ENNReal.mul_rpow_of_nonneg _ _ hρ.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hρ.ne', ENNReal.rpow_one, Finset.mul_sum]
    calc N₁ (a (k + 1)) ^ ρ = N₁ (∑ j ∈ Finset.range (k + 1), (a (j + 1) - a j)) ^ ρ := by
          rw [Finset.sum_range_sub, ha₀, sub_zero]
      _ ≤ ∑ j ∈ Finset.range (k + 1), N₁ (a (j + 1) - a j) ^ ρ := hN₁.rpow_sum_le hρ _ _
      _ ≤ _ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hρ.le]
          exact ENNReal.rpow_le_rpow (hblock j) hρ.le
  have hlast : e k ≤ 2 ^ (-((k : ℝ) * r)) * S := by
    have h : (2 : ℝ≥0∞) ^ ((k : ℝ) * r) * e k ≤ S := by
      rw [← ENNReal.rpow_le_rpow_iff hρ, ← ENNReal.rpow_mul, one_div_mul_cancel hρ.ne',
        ENNReal.rpow_one]
      exact Finset.single_le_sum
        (f := fun j : ℕ ↦ ((2 : ℝ≥0∞) ^ ((j : ℝ) * r) * e j) ^ ρ) (fun _ _ ↦ zero_le)
        (Finset.self_mem_range_succ k)
    calc e k = 2 ^ (-((k : ℝ) * r)) * (2 ^ ((k : ℝ) * r) * e k) := by
          rw [← mul_assoc, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
            neg_add_cancel, ENNReal.rpow_zero, one_mul]
      _ ≤ _ := by gcongr
  calc (QuasiCouple.mk N N₁).kFunctional (2 ^ (-((k : ℝ) * r))) f
      ≤ N (f - a (k + 1)) + 2 ^ (-((k : ℝ) * r)) * N₁ (a (k + 1)) :=
        QuasiCouple.kFunctional_le (sub_add_cancel f _)
    _ ≤ 2 ^ (-((k : ℝ) * r)) * S + 2 ^ (-((k : ℝ) * r)) * (2 ^ (r + 1) * B * N.K * S) := by
        gcongr
        exact ((hae (k + 1)).trans (he k.le_succ)).trans hlast
    _ = _ := by ring

/-- **Bernstein's inequality bounds the K-functional by the errors of best approximation.** If `N₁`
is a `ρ`-norm and `N₁ a ≤ B n^r N a` for `a` in the level `n ≥ 1` of the scheme, then
`K(2^{-kr}, f) ≤ C 2^{-kr} (∑_{j ≤ k} (2^{jr} e_j)^ρ)^{1/ρ}` with `e_0 = N f`,
`e_{j+1} = E_{2^j}(f)` and `C = 1 + 2^{r+1} B K`, where `K` is the quasi-triangle constant of `N`.
The level of `e_j` is written as the natural number quotient `2 ^ j / 2`. -/
theorem kFunctional_two_rpow_neg_le {ρ r : ℝ} (hρ : 0 < ρ) (hN₁ : N₁.IsRhoNorm ρ) {B : ℝ≥0}
    (bernstein : ∀ (n : ℕ) (a : X), 1 ≤ n → a ∈ A.level n → N₁ a ≤ B * (n : ℝ≥0∞) ^ r * N a)
    (k : ℕ) (f : X) :
    (QuasiCouple.mk N N₁).kFunctional (2 ^ (-((k : ℝ) * r))) f ≤
      (1 + 2 ^ (r + 1) * B * N.K) * 2 ^ (-((k : ℝ) * r)) *
        (∑ j ∈ Finset.range (k + 1),
          ((2 : ℝ≥0∞) ^ ((j : ℝ) * r) * A.approxError (2 ^ j / 2) f) ^ ρ) ^ (1 / ρ) := by
  set D : ℝ≥0∞ := (1 + 2 ^ (r + 1) * B * N.K) * 2 ^ (-((k : ℝ) * r))
  have hD : D ≠ ∞ := by finiteness
  have hcont : Continuous fun η : ℝ≥0∞ ↦ D * (∑ j ∈ Finset.range (k + 1),
      ((2 : ℝ≥0∞) ^ ((j : ℝ) * r) * (A.approxError (2 ^ j / 2) f + η)) ^ ρ) ^ (1 / ρ) := by
    refine (ENNReal.continuous_const_mul hD).comp (ENNReal.continuous_rpow_const.comp
      (continuous_finsetSum _ fun j _ ↦ ENNReal.continuous_rpow_const.comp
        ((ENNReal.continuous_const_mul (by finiteness)).comp (continuous_const.add continuous_id))))
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact A.kFunctional_two_rpow_neg_le_add hρ hN₁ bernstein k f (ne_of_gt hη)

/-- The sum of the weighted errors of `kFunctional_two_rpow_neg_le`, measured in `ℓ_q`, is bounded
by the dyadic approximation quasi-norm. -/
private theorem eLpNorm_two_rpow_mul_approxError_half_le (s : ℝ) (q : ℝ≥0∞) (f : X) :
    eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ ((k : ℝ) * s) * A.approxError (2 ^ k / 2) f) q count ≤
      ENNReal.LpAddConst q * (1 + 2 ^ s) * A.approxNormDyadic s q f := by
  have hsucc (k : ℕ) : (2 : ℝ≥0∞) ^ (((k + 1 : ℕ) : ℝ) * s) * A.approxError (2 ^ (k + 1) / 2) f =
      2 ^ s * (2 ^ (s * k) * A.approxError (2 ^ k) f) := by
    rw [pow_succ, Nat.mul_div_cancel _ two_pos, ← mul_assoc,
      ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
    push_cast
    ring_nf
  refine (eLpNorm_count_le_LpAddConst_mul_add_eLpNorm_succ _ q).trans ?_
  simp only [hsucc, eLpNorm_const_mul_ennreal .of_discrete, eNorm_eq_self, approxNormDyadic_def]
  rw [mul_assoc]
  gcongr
  rw [add_mul, one_mul]
  gcongr
  · simp
  · exact le_add_self

/-- The weighted bound of `kFunctional_two_rpow_neg_le` for a quasi-norm `N₁` that is only
equivalent to a `ρ`-norm. -/
private theorem two_rpow_mul_kFunctional_le {ρ r : ℝ} (s : ℝ) (hρ : 0 < ρ) {κ B : ℝ≥0}
    (hκρ : (κ : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1)) (hK : N.K ≤ κ) (hK₁ : N₁.K ≤ κ)
    (bernstein : ∀ (n : ℕ) (a : X), 1 ≤ n → a ∈ A.level n → N₁ a ≤ B * (n : ℝ≥0∞) ^ r * N a)
    (k : ℕ) (f : X) :
    (2 : ℝ≥0∞) ^ ((k : ℝ) * s) * (QuasiCouple.mk N N₁).kFunctional (2 ^ (-((k : ℝ) * r))) f ≤
      4 ^ ρ⁻¹ * (1 + 2 ^ (r + 1) * B * κ) * (2 ^ (-((k : ℝ) * (r - s))) *
        (∑ j ∈ Finset.range (k + 1),
          ((2 : ℝ≥0∞) ^ ((j : ℝ) * r) * A.approxError (2 ^ j / 2) f) ^ ρ) ^ (1 / ρ)) := by
  obtain ⟨N', hN', hle, hge⟩ :=
    N₁.exists_isRhoNorm_le_le ((ENNReal.coe_le_coe.2 hK₁).trans hκρ)
  have h₁ := A.kFunctional_two_rpow_neg_le hρ hN'
    (fun n a hn ha ↦ (hle a).trans (bernstein n a hn ha)) k f
  have h4 : 1 ≤ (4 : ℝ≥0∞) ^ ρ⁻¹ := ENNReal.one_le_rpow (by norm_num) (by positivity)
  have h₂ : (QuasiCouple.mk N N₁).kFunctional (2 ^ (-((k : ℝ) * r))) f ≤
      4 ^ ρ⁻¹ * (QuasiCouple.mk N N').kFunctional (2 ^ (-((k : ℝ) * r))) f :=
    QuasiCouple.kFunctional_le_mul_kFunctional (C := .mk N N₁) (C' := .mk N N') (by finiteness)
      (fun x ↦ le_mul_of_one_le_left' h4) hge _ f
  set T := (∑ j ∈ Finset.range (k + 1),
    ((2 : ℝ≥0∞) ^ ((j : ℝ) * r) * A.approxError (2 ^ j / 2) f) ^ ρ) ^ (1 / ρ)
  calc _ ≤ (2 : ℝ≥0∞) ^ ((k : ℝ) * s) *
        (4 ^ ρ⁻¹ * ((1 + 2 ^ (r + 1) * B * κ) * 2 ^ (-((k : ℝ) * r)) * T)) := by
        refine mul_le_mul_right (h₂.trans (mul_le_mul_right (h₁.trans ?_) _)) _
        gcongr
    _ = 4 ^ ρ⁻¹ * (1 + 2 ^ (r + 1) * B * κ) *
          (2 ^ ((k : ℝ) * s) * 2 ^ (-((k : ℝ) * r)) * T) := by ring
    _ = _ := by
        rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
          show (k : ℝ) * s + -(k * r) = -(k * (r - s)) by ring]

/-- **Bernstein's inequality bounds the K-method by the approximation quasi-norm.** For `0 < s < r`
and every exponent `q` there is a constant `D`, depending only on `s`, `r`, `q`, the constant `B` of
the Bernstein inequality `N₁ a ≤ B n^r N a` for `a` in the level `n ≥ 1`, and a bound `κ` for the
quasi-triangle constants of `N` and `N₁`, such that `‖f‖_{s/r,q} ≤ D ‖f‖_{A^s_q}`, where
`‖·‖_{s/r,q}` is the K-method quasi-norm of the couple `(N, N₁)`. -/
theorem exists_kMethodENorm_le_mul_approxNorm {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    (q : ℝ≥0∞) (κ B : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N N₁ : QuasiENorm 𝕜 X} (A : ApproximationScheme N), N.K ≤ κ → N₁.K ≤ κ →
      (∀ (n : ℕ) (a : X), 1 ≤ n → a ∈ A.level n → N₁ a ≤ B * (n : ℝ≥0∞) ^ r * N a) →
      ∀ f, (QuasiCouple.mk N N₁).kMethodENorm (s / r) q f ≤ D * A.approxNorm s q f := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, fun A _ _ _ f ↦ by simp [QuasiCouple.kMethodENorm_exponent_zero]⟩
  have hr : 0 < r := hs.trans hsr
  -- an exponent `ρ` such that a quasi-norm with constant at most `κ` is equivalent to a `ρ`-norm
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt κ one_lt_two
  set ρ : ℝ := ((m : ℝ) + 1)⁻¹
  have hρ : 0 < ρ := by positivity
  have hκρ : (κ : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1) := by
    rw [inv_inv, add_sub_cancel_right, ENNReal.rpow_natCast]
    exact_mod_cast hm.le
  obtain ⟨C₁, hC₁⟩ := exists_approxNormDyadic_le_mul_approxNorm s hq
  obtain ⟨C₂, hC₂⟩ := QuasiCouple.exists_kMethodENorm_le_mul_add_eLpNorm hr (div_pos hs hr) q
  rw [mul_div_cancel₀ s hr.ne'] at hC₂
  obtain ⟨C₃, hC₃⟩ := exists_eLpNorm_two_rpow_neg_mul_rpow_sum_range_le (sub_pos.2 hsr) hρ q
  set c : ℝ≥0∞ := 1 + 2 ^ (r + 1) * B * κ
  set L := ENNReal.LpAddConst q
  have hL : L ≠ ∞ := (ENNReal.LpAddConst_lt_top q).ne
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0,
      (D : ℝ≥0∞) = C₂ * (1 + 4 ^ ρ⁻¹ * c * C₃ * (L * (1 + 2 ^ s))) * C₁ :=
    ⟨_, ENNReal.coe_toNNReal (by finiteness)⟩
  refine ⟨D, fun {_ X} _ _ _ {N N₁} A hK hK₁ bernstein f ↦ ?_⟩
  -- the partial sums to which the Hardy inequality is applied
  set v : ℕ → ℝ≥0∞ := fun k ↦ 2 ^ (-((k : ℝ) * (r - s))) * (∑ j ∈ Finset.range (k + 1),
    ((2 : ℝ≥0∞) ^ ((j : ℝ) * r) * A.approxError (2 ^ j / 2) f) ^ ρ) ^ (1 / ρ)
  have hhardy : eLpNorm v q count ≤
      C₃ * (L * (1 + 2 ^ s) * A.approxNormDyadic s q f) := by
    refine (hC₃ _).trans (mul_le_mul_right ?_ _)
    refine le_trans (le_of_eq ?_) (A.eLpNorm_two_rpow_mul_approxError_half_le s q f)
    congr 1 with k
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
    ring_nf
  have hsamples : eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ ((k : ℝ) * s) *
      (QuasiCouple.mk N N₁).kFunctional (2 ^ (-((k : ℝ) * r))) f) q count ≤
      4 ^ ρ⁻¹ * c * eLpNorm v q count :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q .of_discrete
      (.of_forall fun k ↦ A.two_rpow_mul_kFunctional_le s hρ hκρ hK hK₁ bernstein k f)
  calc (QuasiCouple.mk N N₁).kMethodENorm (s / r) q f
      ≤ C₂ * (N f + _) := hC₂ (QuasiCouple.mk N N₁) f
    _ ≤ C₂ * (A.approxNormDyadic s q f +
          4 ^ ρ⁻¹ * c * (C₃ * (L * (1 + 2 ^ s) * A.approxNormDyadic s q f))) := by
        gcongr
        · exact A.le_approxNormDyadic s q f
        · exact hsamples.trans (mul_le_mul_right hhardy _)
    _ = C₂ * (1 + 4 ^ ρ⁻¹ * c * C₃ * (L * (1 + 2 ^ s))) * A.approxNormDyadic s q f := by ring
    _ ≤ C₂ * (1 + 4 ^ ρ⁻¹ * c * C₃ * (L * (1 + 2 ^ s))) * (C₁ * A.approxNorm s q f) := by
        gcongr
        exact hC₁ A f
    _ = _ := by rw [hD]; ring

/-! ### The representation theorem -/

section LinearMap

variable {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y] {NY : QuasiENorm 𝕜 Y} {ι : Y →ₗ[𝕜] X}

/-- A Jackson inequality for `ι : Y → X` is one for the quasi-norm that `ι` induces on `X`. -/
private theorem approxError_le_mul_map {A : ApproximationScheme N} {B : ℝ≥0} (hB : B ≠ 0) {r : ℝ}
    (jackson : ∀ (y : Y) (n : ℕ), 1 ≤ n → A.approxError n (ι y) ≤ B * (n : ℝ≥0∞) ^ (-r) * NY y)
    (x : X) (n : ℕ) (hn : 1 ≤ n) :
    A.approxError n x ≤ B * (n : ℝ≥0∞) ^ (-r) * NY.map ι x := by
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  have hc : (B : ℝ≥0∞) * (n : ℝ≥0∞) ^ (-r) ≠ 0 :=
    mul_ne_zero (ENNReal.coe_ne_zero.2 hB)
      (ENNReal.rpow_pos hn₀.bot_lt (ENNReal.natCast_ne_top n)).ne'
  have hc' : (B : ℝ≥0∞) * (n : ℝ≥0∞) ^ (-r) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_ne_zero hn₀ (ENNReal.natCast_ne_top n))
  exact (QuasiENorm.le_mul_map_iff hc hc').2 fun y hy ↦ hy ▸ jackson y n hn

/-- A Bernstein inequality for `ι : Y → X` is one for the quasi-norm that `ι` induces on `X`. -/
private theorem map_le_mul_of_bernstein {A : ApproximationScheme N} {B : ℝ≥0} {r : ℝ}
    (bernstein : ∀ (n : ℕ) (a : X), 1 ≤ n → a ∈ A.level n →
      ∃ y, ι y = a ∧ NY y ≤ B * (n : ℝ≥0∞) ^ r * N a)
    (n : ℕ) (a : X) (hn : 1 ≤ n) (ha : a ∈ A.level n) :
    NY.map ι a ≤ B * (n : ℝ≥0∞) ^ r * N a := by
  obtain ⟨y, rfl, hy⟩ := bernstein n a hn ha
  exact (NY.map_apply_le ι y).trans hy

/-- **The representation theorem, with equivalent quasi-norms.** Let `ι : Y → X` be a linear map
that is bounded, `N (ι y) ≤ B NY y`, and satisfies the Jackson and Bernstein inequalities of order
`r` for an approximation scheme of `(X, N)`. For `0 < s < r` and every exponent `q` the
approximation quasi-norm `‖·‖_{A^s_q}` and the K-method quasi-norm `‖·‖_{s/r,q}` of the couple
`(X, ι Y)` bound each other. The constant depends only on `s`, `r`, `q`, `B` and a bound `κ` for the
quasi-triangle constants of `N` and `NY`. -/
theorem exists_approxNorm_le_and_kMethodENorm_le {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    (q : ℝ≥0∞) (κ B : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ {𝕜 X Y : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y]
      [Module 𝕜 Y] {N : QuasiENorm 𝕜 X} {NY : QuasiENorm 𝕜 Y} {ι : Y →ₗ[𝕜] X}
      (A : ApproximationScheme N), N.K ≤ κ → NY.K ≤ κ → (∀ y, N (ι y) ≤ B * NY y) →
      (∀ (y : Y) (n : ℕ), 1 ≤ n → A.approxError n (ι y) ≤ B * (n : ℝ≥0∞) ^ (-r) * NY y) →
      (∀ (n : ℕ) (a : X), 1 ≤ n → a ∈ A.level n →
        ∃ y, ι y = a ∧ NY y ≤ B * (n : ℝ≥0∞) ^ r * N a) →
      ∀ f, A.approxNorm s q f ≤ D * (QuasiCouple.mk N (NY.map ι)).kMethodENorm (s / r) q f ∧
        (QuasiCouple.mk N (NY.map ι)).kMethodENorm (s / r) q f ≤ D * A.approxNorm s q f := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, fun A _ _ _ _ _ f ↦ by
      simp [approxNorm_def, eLpNorm_exponent_zero AEStronglyMeasurable.of_discrete]⟩
  -- a nonzero constant, so that it can be taken out of the infimum over a fibre of `ι`
  set B' := max 1 B
  have hB' : B' ≠ 0 := (lt_max_of_lt_left one_pos).ne'
  obtain ⟨D₁, hD₁⟩ := exists_approxNorm_le_mul_add_kMethodENorm (hs.trans hsr) s q κ B'
  obtain ⟨D₂, hD₂⟩ := exists_kMethodENorm_le_mul_approxNorm hs hsr q κ B
  obtain ⟨D₃, hD₃⟩ := QuasiCouple.exists_apply_le_mul_kMethodENorm (s / r) hq κ B'
  refine ⟨max (D₁ * (D₃ + 1)) D₂, fun {_ X Y} _ _ _ _ _ {N NY ι} A hK hKY hι jackson bernstein f ↦
    ⟨?_, ?_⟩⟩
  · have hle (x : X) : N x ≤ B' * NY.map ι x := by
      refine (QuasiENorm.le_mul_map_iff (ENNReal.coe_ne_zero.2 hB') ENNReal.coe_ne_top).2
        fun y hy ↦ hy ▸ (hι y).trans ?_
      gcongr
      exact le_max_right _ _
    have hjackson (y : Y) (n : ℕ) (hn : 1 ≤ n) :
        A.approxError n (ι y) ≤ B' * (n : ℝ≥0∞) ^ (-r) * NY y := by
      refine (jackson y n hn).trans ?_
      gcongr
      exact le_max_right _ _
    set M := (QuasiCouple.mk N (NY.map ι)).kMethodENorm (s / r) q f
    calc A.approxNorm s q f ≤ D₁ * (N f + M) :=
          hD₁ A hK (approxError_le_mul_map hB' hjackson) f
      _ ≤ D₁ * (D₃ * M + M) := by
          gcongr
          exact hD₃ (QuasiCouple.mk N (NY.map ι)) hK hle f
      _ = (D₁ * (D₃ + 1) : ℝ≥0) * M := by push_cast; ring
      _ ≤ _ := by
          gcongr
          exact le_max_left _ _
  · refine (hD₂ A hK ((NY.K_map_le ι).trans hKY) (map_le_mul_of_bernstein bernstein) f).trans ?_
    gcongr
    exact le_max_right _ _

/-- **The representation theorem for approximation spaces**: `A^s_q = (X, ι Y)_{s/r,q}` for
`0 < s < r` and every exponent `q`, when a linear map `ι : Y → X` satisfies the Jackson inequality
`E_n(ι y) ≤ B n^{-r} NY y` and the Bernstein inequality `NY y ≤ B n^r N a`, for some `y` over each
`a` in the level `n`, for `n ≥ 1`. The right-hand side is the K-method space of the couple of the
quasi-norms `N` and `NY.map ι` on `X`. -/
theorem approxSpace_eq_finiteSubmodule_kMethodQuasiENorm {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    (q : ℝ≥0∞) {B : ℝ≥0}
    (jackson : ∀ (y : Y) (n : ℕ), 1 ≤ n → A.approxError n (ι y) ≤ B * (n : ℝ≥0∞) ^ (-r) * NY y)
    (bernstein : ∀ (n : ℕ) (a : X), 1 ≤ n → a ∈ A.level n →
      ∃ y, ι y = a ∧ NY y ≤ B * (n : ℝ≥0∞) ^ r * N a) :
    A.approxSpace s q =
      ((QuasiCouple.mk N (NY.map ι)).kMethodQuasiENorm (s / r) q).finiteSubmodule := by
  ext f
  rw [mem_approxSpace_iff, QuasiENorm.mem_finiteSubmodule, QuasiCouple.kMethodQuasiENorm_apply]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [approxNorm_def, eLpNorm_exponent_zero AEStronglyMeasurable.of_discrete]
  constructor
  · intro h
    obtain ⟨D, hD⟩ := exists_kMethodENorm_le_mul_approxNorm hs hsr q (max N.K NY.K) B
    exact (hD A (le_max_left _ _) ((NY.K_map_le ι).trans (le_max_right _ _))
      (map_le_mul_of_bernstein bernstein) f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h)
  · intro h
    have hB' : max 1 B ≠ 0 := (lt_max_of_lt_left one_pos).ne'
    have hjackson := approxError_le_mul_map (ι := ι) (NY := NY) (A := A) (r := r) hB'
      fun y n hn ↦ (jackson y n hn).trans (by gcongr; exact le_max_right _ _)
    obtain ⟨C, hC⟩ := QuasiCouple.exists_kFunctional_one_le_mul_kMethodENorm (s / r) hq
    -- `f` has a finite error of best approximation by the first level, so `N f < ∞`
    have hf : N f < ∞ := by
      refine (A.approxError_lt_top_iff (n := 1)).1
        ((A.approxError_le_mul_kFunctional (B := max 1 B) (t := 1) (fun x ↦ ?_) f).trans_lt
          (ENNReal.mul_lt_top ENNReal.coe_lt_top
            ((hC (QuasiCouple.mk N (NY.map ι)) f).trans_lt
              (ENNReal.mul_lt_top ENNReal.coe_lt_top h))))
      simpa using hjackson x 1 le_rfl
    obtain ⟨D, hD⟩ := exists_approxNorm_le_mul_add_kMethodENorm (hs.trans hsr) s q N.K (max 1 B)
    exact (hD A le_rfl hjackson f).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨hf, h⟩))

end LinearMap

end ApproximationScheme

end TauCeti
