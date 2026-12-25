/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.Atom
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Lebesgue.Tsum
import TauCeti.Data.ENNReal.Inv

/-!
# The atomic `(1, q)`-norm

Defines the extended atomic `(1, q)`-norm `TauCeti.eAtomicNorm` of Coifman and Weiss (1977) on a
pseudometric measure space `(X, d, μ)` for `f : X → 𝕜` (`[RCLike 𝕜]`). Following
`TauCeti.IsHardyAtom`, no `(1, q)`-atoms exist when `q < 1` (so `eAtomicNorm f q μ = ∞`); the
non-degenerate regime is `1 ≤ q`, required for `eAtomicNorm_const_smul` (when `t = 0`) and
`eAtomicNorm_mono_exponent` (`1 ≤ q₂ ≤ q₁`).

## Main declarations

* `TauCeti.eAtomicNorm`, `eAtomicNorm_def`: `⨅ ∑' n, ‖c n‖ₑ` over representations of `f` by
  atoms `a n`, where `∑ n, c n * a n x` converges unconditionally (`HasSum`) to `f x` for a.e. `x`.
* `TauCeti.eAtomicNorm_le`, `le_eAtomicNorm_iff`, `eAtomicNorm_lt_iff`: upper-, lower-, and
  strict-upper-bound characterizations.
* `TauCeti.IsHardyAtom.eAtomicNorm_le_one`: every `(1, q)`-atom has norm at most `1`.
* `TauCeti.eAtomicNorm_eq_top_of_lt_one`: `eAtomicNorm f q μ = ∞` for `q < 1`.
* `TauCeti.eAtomicNorm_zero` (`1 ≤ q`), `eAtomicNorm_zero_eq_zero_iff`: the zero function has
  norm `0` (iff `1 ≤ q`).
* `TauCeti.eAtomicNorm_congr_ae`, `eAtomicNorm_const_smul_of_ne_zero`, `eAtomicNorm_neg`,
  `eAtomicNorm_const_smul` (`1 ≤ q`), `eAtomicNorm_add_le`, `eAtomicNorm_mono_exponent`
  (`1 ≤ q₂ ≤ q₁`), `eLpNorm_one_le_eAtomicNorm`: seminorm, monotonicity, and `L¹`-domination API.
* `TauCeti.eAtomicNorm_eq_zero_iff` (`1 ≤ q`): `eAtomicNorm f q μ = 0` iff `f = 0` a.e.
* `TauCeti.eAtomicNorm_le_measure_ball_rpow_mul_eLpNorm_of_integral_eq_zero` (`1 ≤ q`): a function
  with integral zero that vanishes almost everywhere outside a ball `B` has atomic norm at most
  `μ(B) ^ (1 - 1 / q.toReal) * eLpNorm f q μ`. This bounds the atomic norm without exhibiting a
  representation by atoms.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section
noncomputable section

open Metric MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {X 𝕜 : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [RCLike 𝕜]
  {μ : Measure X} {q : ℝ≥0∞} {f g : X → 𝕜}

/-- The extended **atomic `(1, q)`-norm** of `f : X → 𝕜`: the infimum of `∑' n, ‖c n‖ₑ` over
sequences `c : ℕ → 𝕜` and `(1, q)`-atoms `a : ℕ → X → 𝕜` such that the series `∑ n, c n * a n x`
converges unconditionally (`HasSum`) to `f x` for `μ`-a.e. `x`, taking the value `∞` if no such
representation exists. -/
def eAtomicNorm (f : X → 𝕜) (q : ℝ≥0∞) (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (c : ℕ → 𝕜) (a : ℕ → X → 𝕜) (_ : ∀ n, IsHardyAtom (a n) q μ)
    (_ : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)), ∑' n, ‖c n‖ₑ

/-- Unfolding lemma for `TauCeti.eAtomicNorm`. -/
theorem eAtomicNorm_def :
    eAtomicNorm f q μ =
      ⨅ (c : ℕ → 𝕜) (a : ℕ → X → 𝕜) (_ : ∀ n, IsHardyAtom (a n) q μ)
        (_ : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)), ∑' n, ‖c n‖ₑ :=
  (rfl)

/-- If the `a n` are `(1, q)`-atoms and the series `∑ n, c n * a n x` converges unconditionally
(`HasSum`) to `f x` for `μ`-a.e. `x`, then `eAtomicNorm f q μ ≤ ∑' n, ‖c n‖ₑ`. -/
theorem eAtomicNorm_le {c : ℕ → 𝕜} {a : ℕ → X → 𝕜} (ha : ∀ n, IsHardyAtom (a n) q μ)
    (hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)) : eAtomicNorm f q μ ≤ ∑' n, ‖c n‖ₑ :=
  iInf₂_le_of_le c a (iInf₂_le ha hsum)

/-- Every `(1, q)`-atom has atomic `(1, q)`-norm at most `1`. -/
theorem IsHardyAtom.eAtomicNorm_le_one {a : X → 𝕜} (ha : IsHardyAtom a q μ) :
    eAtomicNorm a q μ ≤ 1 := by
  have hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ (Pi.single 0 1 : ℕ → 𝕜) n * a x) (a x) :=
    Eventually.of_forall fun x ↦ by
      simpa only [Pi.single_eq_same, one_mul] using
        hasSum_single (f := fun n ↦ (Pi.single 0 1 : ℕ → 𝕜) n * a x) 0
          fun n hn ↦ by simp only [Pi.single_eq_of_ne hn, zero_mul]
  calc eAtomicNorm a q μ
      ≤ ∑' n, ‖(Pi.single 0 1 : ℕ → 𝕜) n‖ₑ :=
        eAtomicNorm_le (c := Pi.single 0 1) (a := fun _ ↦ a) (fun _ ↦ ha) hsum
    _ = ‖(Pi.single 0 1 : ℕ → 𝕜) 0‖ₑ :=
        tsum_eq_single 0 fun n hn ↦ by simp only [Pi.single_eq_of_ne hn, eNorm_zero]
    _ = 1 := by rw [Pi.single_eq_same, eNorm_one]

/-- Lower bound characterization of `eAtomicNorm f q μ`: `r ≤ eAtomicNorm f q μ` iff
`r ≤ ∑' n, ‖c n‖ₑ` for all coefficients `c` and `(1, q)`-atoms `a` such that the series
`∑ n, c n * a n x` converges unconditionally (`HasSum`) to `f x` for `μ`-a.e. `x`. -/
theorem le_eAtomicNorm_iff {r : ℝ≥0∞} :
    r ≤ eAtomicNorm f q μ ↔
      ∀ (c : ℕ → 𝕜) (a : ℕ → X → 𝕜), (∀ n, IsHardyAtom (a n) q μ) →
        (∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)) → r ≤ ∑' n, ‖c n‖ₑ := by
  simp only [eAtomicNorm, le_iInf_iff]

/-- Strict upper-bound characterization of `eAtomicNorm f q μ`: `eAtomicNorm f q μ < r` iff
there exist coefficients `c` and `(1, q)`-atoms `a` with `∑' n, ‖c n‖ₑ < r` such that the series
`∑ n, c n * a n x` converges unconditionally (`HasSum`) to `f x` for `μ`-a.e. `x`. -/
theorem eAtomicNorm_lt_iff {r : ℝ≥0∞} :
    eAtomicNorm f q μ < r ↔
      ∃ (c : ℕ → 𝕜) (a : ℕ → X → 𝕜), (∀ n, IsHardyAtom (a n) q μ) ∧
        (∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)) ∧ ∑' n, ‖c n‖ₑ < r := by
  simp only [eAtomicNorm, iInf_lt_iff, exists_prop]

/-- For `q < 1`, every function has infinite atomic `(1, q)`-norm. -/
theorem eAtomicNorm_eq_top_of_lt_one (hq : q < 1) : eAtomicNorm f q μ = ∞ :=
  top_unique <| le_eAtomicNorm_iff.2 fun _ _ ha ↦ absurd (ha 0).one_le hq.not_ge

/-- The extended atomic `(1, q)`-norm is invariant under almost-everywhere equality. -/
theorem eAtomicNorm_congr_ae (hfg : f =ᵐ[μ] g) : eAtomicNorm f q μ = eAtomicNorm g q μ := by
  have hle : ∀ {u v : X → 𝕜}, u =ᵐ[μ] v → eAtomicNorm u q μ ≤ eAtomicNorm v q μ :=
    fun huv ↦ le_eAtomicNorm_iff.2 fun _ _ ha hsum ↦
      eAtomicNorm_le ha (hsum.and huv |>.mono fun _ ⟨hx, heq⟩ ↦ heq.symm ▸ hx)
  exact le_antisymm (hle hfg) (hle hfg.symm)

/-- For `1 ≤ q`, the zero function has atomic `(1, q)`-norm `0`. -/
@[to_fun (attr := simp) eAtomicNorm_fun_zero]
theorem eAtomicNorm_zero (hq : 1 ≤ q) : eAtomicNorm (0 : X → 𝕜) q μ = 0 :=
  le_antisymm
    (calc eAtomicNorm (0 : X → 𝕜) q μ
        ≤ ∑' _ : ℕ, ‖(0 : 𝕜)‖ₑ :=
          eAtomicNorm_le (c := fun _ ↦ (0 : 𝕜)) (a := fun _ ↦ (0 : X → 𝕜))
            (fun _ ↦ isHardyAtom_zero_iff.2 hq)
            (Eventually.of_forall fun _ ↦ by simp only [Pi.zero_apply, mul_zero, hasSum_zero])
      _ = 0 := by simp only [eNorm_zero, tsum_zero])
    zero_le

/-- The zero function has atomic `(1, q)`-norm `0` if and only if `1 ≤ q`. -/
theorem eAtomicNorm_zero_eq_zero_iff : eAtomicNorm (0 : X → 𝕜) q μ = 0 ↔ 1 ≤ q :=
  ⟨fun h0 ↦ not_lt.1 fun hlt ↦
    ENNReal.top_ne_zero (eAtomicNorm_eq_top_of_lt_one (f := (0 : X → 𝕜)) hlt ▸ h0),
    eAtomicNorm_zero⟩

/-- Scalar multiplication by a nonzero scalar `t : 𝕜` scales `eAtomicNorm f q μ` by `‖t‖ₑ`,
for arbitrary exponent `q`. -/
theorem eAtomicNorm_const_smul_of_ne_zero {t : 𝕜} (ht : t ≠ 0) :
    eAtomicNorm (t • f) q μ = ‖t‖ₑ * eAtomicNorm f q μ := by
  have hle : ∀ {s : 𝕜}, s ≠ 0 → ∀ h : X → 𝕜,
      eAtomicNorm (s • h) q μ ≤ ‖s‖ₑ * eAtomicNorm h q μ := by
    intro s hs h
    rw [← ENNReal.inv_mul_le_iff (by simp [hs]) eNorm_ne_top, le_eAtomicNorm_iff]
    intro c a ha hsum; rw [ENNReal.inv_mul_le_iff (by simp [hs]) eNorm_ne_top]
    have hsum' : ∀ᵐ x ∂μ, HasSum (fun n ↦ s * c n * a n x) ((s • h) x) := hsum.mono fun x hx ↦ by
      simpa only [mul_assoc, Pi.smul_apply, smul_eq_mul] using hx.mul_left s
    calc eAtomicNorm (s • h) q μ
        ≤ ∑' n, ‖s * c n‖ₑ := eAtomicNorm_le (c := fun n ↦ s * c n) ha hsum'
      _ = ‖s‖ₑ * ∑' n, ‖c n‖ₑ := by simp only [eNorm_mul, ENNReal.tsum_mul_left]
  refine le_antisymm (hle ht f) ?_
  calc ‖t‖ₑ * eAtomicNorm f q μ
      = ‖t‖ₑ * eAtomicNorm (t⁻¹ • (t • f)) q μ := by simp [inv_smul_smul₀ ht]
    _ ≤ ‖t‖ₑ * (‖t⁻¹‖ₑ * eAtomicNorm (t • f) q μ) :=
        mul_le_mul_right (hle (inv_ne_zero ht) (t • f)) _
    _ = eAtomicNorm (t • f) q μ := by rw [← mul_assoc, ← eNorm_mul]; simp [ht]

/-- Negation preserves the extended atomic `(1, q)`-norm. -/
@[simp]
theorem eAtomicNorm_neg : eAtomicNorm (-f) q μ = eAtomicNorm f q μ := by
  simpa using eAtomicNorm_const_smul_of_ne_zero (f := f) (q := q) (μ := μ) (t := (-1 : 𝕜)) (by simp)

/-- For `1 ≤ q`, scalar multiplication by `t : 𝕜` scales `eAtomicNorm f q μ` by `‖t‖ₑ`. -/
theorem eAtomicNorm_const_smul (hq : 1 ≤ q) (t : 𝕜) :
    eAtomicNorm (t • f) q μ = ‖t‖ₑ * eAtomicNorm f q μ := by
  by_cases ht : t = 0
  · simp [ht, eAtomicNorm_zero hq]
  · exact eAtomicNorm_const_smul_of_ne_zero ht

/-- Subadditivity of the extended atomic `(1, q)`-norm. -/
theorem eAtomicNorm_add_le : eAtomicNorm (f + g) q μ ≤ eAtomicNorm f q μ + eAtomicNorm g q μ := by
  rw [← tsub_le_iff_left, le_eAtomicNorm_iff]; intro c₂ a₂ ha₂ hsum₂
  rw [tsub_le_iff_left, ← tsub_le_iff_right, le_eAtomicNorm_iff]; intro c₁ a₁ ha₁ hsum₁
  rw [tsub_le_iff_right]
  -- Reindex both representations together over `ℕ ⊕ ℕ`; any bijection with `ℕ` serves.
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ ⊕ ℕ) := ⟨Equiv.natSumNatEquivNat.symm⟩
  have ha (s : ℕ ⊕ ℕ) : IsHardyAtom (Sum.elim a₁ a₂ s) q μ := by
    rcases s with n | n
    · simpa only [Sum.elim_inl] using ha₁ n
    · simpa only [Sum.elim_inr] using ha₂ n
  have hsum : ∀ᵐ x ∂μ,
      HasSum (fun n ↦ Sum.elim c₁ c₂ (e n) * Sum.elim a₁ a₂ (e n) x) ((f + g) x) := by
    filter_upwards [hsum₁, hsum₂] with x hx₁ hx₂
    have hx : HasSum (fun s ↦ Sum.elim c₁ c₂ s * Sum.elim a₁ a₂ s x) (f x + g x) :=
      HasSum.sum (by simpa only [Function.comp_def, Sum.elim_inl] using hx₁)
        (by simpa only [Function.comp_def, Sum.elim_inr] using hx₂)
    simpa only [Function.comp_def, Pi.add_apply] using e.hasSum_iff.2 hx
  calc eAtomicNorm (f + g) q μ
      ≤ ∑' n, ‖Sum.elim c₁ c₂ (e n)‖ₑ :=
        eAtomicNorm_le (c := fun n ↦ Sum.elim c₁ c₂ (e n)) (a := fun n ↦ Sum.elim a₁ a₂ (e n))
          (fun n ↦ ha (e n)) hsum
    _ = ∑' s, ‖Sum.elim c₁ c₂ s‖ₑ := e.tsum_eq fun s ↦ ‖Sum.elim c₁ c₂ s‖ₑ
    _ = ∑' n, ‖c₁ n‖ₑ + ∑' n, ‖c₂ n‖ₑ := by
        rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
        simp only [Sum.elim_inl, Sum.elim_inr]

/-- Exponent monotonicity: for `1 ≤ q₂ ≤ q₁`, `eAtomicNorm f q₂ μ ≤ eAtomicNorm f q₁ μ`. -/
theorem eAtomicNorm_mono_exponent {q₁ q₂ : ℝ≥0∞} (hq₂ : 1 ≤ q₂) (hq : q₂ ≤ q₁) :
    eAtomicNorm f q₂ μ ≤ eAtomicNorm f q₁ μ :=
  le_eAtomicNorm_iff.2 fun _ _ ha hsum ↦ eAtomicNorm_le (fun n ↦ (ha n).mono_exponent hq₂ hq) hsum

/-- The `L¹` seminorm is dominated by the extended atomic `(1, q)`-norm. -/
theorem eLpNorm_one_le_eAtomicNorm : eLpNorm f 1 μ ≤ eAtomicNorm f q μ := by
  refine le_eAtomicNorm_iff.2 fun c a ha hsum ↦ ?_
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x ↦ c n * a n x) μ :=
    (ha n).aestronglyMeasurable.const_mul (c n)
  calc eLpNorm f 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ :=
        eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_of_ae_hasSum hmeas hsum)
    _ ≤ ∑' n, ∫⁻ x, ‖c n * a n x‖ₑ ∂μ :=
        lintegral_eNorm_le_tsum_lintegral_eNorm_of_ae_hasSum hmeas hsum
    _ = ∑' n, ‖c n‖ₑ * eLpNorm (a n) 1 μ := tsum_congr fun n ↦ by
        simp only [eNorm_mul]
        rw [lintegral_const_mul' ‖c n‖ₑ _ eNorm_ne_top,
          eLpNorm_one_eq_lintegral_eNorm (ha n).aestronglyMeasurable]
    _ ≤ ∑' n, ‖c n‖ₑ := tsum_le_tsum fun n ↦ mul_le_of_le_one_right' (ha n).eLpNorm_one_le_one

/-- For `1 ≤ q`, the atomic `(1, q)`-norm of `f` is `0` if and only if `f = 0` almost everywhere. -/
theorem eAtomicNorm_eq_zero_iff (hq : 1 ≤ q) : eAtomicNorm f q μ = 0 ↔ f =ᵐ[μ] 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ (eAtomicNorm_congr_ae h).trans (eAtomicNorm_zero hq)⟩
  have hf : eLpNorm f 1 μ = 0 :=
    le_antisymm ((eLpNorm_one_le_eAtomicNorm (q := q)).trans_eq h) zero_le
  exact (eLpNorm_eq_zero_iff one_ne_zero).1 hf

/-- **Mean-zero functions supported on a ball have bounded atomic norm.** If `1 ≤ q` and `f`
vanishes almost everywhere outside a ball `B` and has integral zero, then
`eAtomicNorm f q μ ≤ μ(B) ^ (1 - 1 / q.toReal) * eLpNorm f q μ`. -/
theorem eAtomicNorm_le_measure_ball_rpow_mul_eLpNorm_of_integral_eq_zero (hq : 1 ≤ q)
    {x : X} {r : ℝ} (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → f y = 0)
    (hmean : ∫ y, f y ∂μ = 0) :
    eAtomicNorm f q μ ≤ μ (ball x r) ^ (1 - 1 / q.toReal) * eLpNorm f q μ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  set C := μ (ball x r) ^ (1 - 1 / q.toReal) * eLpNorm f q μ with hC
  -- If `f = 0` almost everywhere, the left side vanishes.
  by_cases hf0 : f =ᵐ[μ] 0
  · rw [eAtomicNorm_congr_ae hf0, eAtomicNorm_zero hq]
    exact zero_le
  by_cases hμ0 : μ (ball x r) = 0
  · refine absurd ?_ hf0
    filter_upwards [hsupp, measure_eq_zero_iff_ae_notMem.1 hμ0] with y hy hyx
    exact hy hyx
  -- If the right side is infinite, the bound is trivial.
  by_cases hCtop : C = ∞
  · rw [hCtop]
    exact le_top
  have hr : 0 < r := nonempty_ball.1 (nonempty_of_measure_ne_zero hμ0)
  have hfn : eLpNorm f q μ ≠ 0 := fun h ↦ hf0 ((eLpNorm_eq_zero_iff hq0).1 h)
  have hexp : 0 ≤ 1 - 1 / q.toReal := ENNReal.one_sub_one_div_toReal_nonneg hq
  have hpow0 : μ (ball x r) ^ (1 - 1 / q.toReal) ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hμ0) hexp).ne'
  have hC0 : C ≠ 0 := mul_ne_zero hpow0 hfn
  have hpowtop : μ (ball x r) ^ (1 - 1 / q.toReal) ≠ ∞ := fun h ↦
    hCtop (by rw [hC, h, ENNReal.top_mul hfn])
  have hc : 0 < C.toReal := ENNReal.toReal_pos hC0 hCtop
  have hnormC : ‖(C.toReal : 𝕜)‖ₑ = C := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_pos hc, ENNReal.ofReal_toReal hCtop]
  -- The normalised function `C.toReal⁻¹ • f` is a `(1, q)`-atom.
  have hatom : IsHardyAtom ((C.toReal⁻¹ : 𝕜) • f) q μ := by
    refine .of_ball (x := x) hq hr ?_ ?_ ?_
    · filter_upwards [hsupp] with y hy hyx
      simp [hy hyx]
    · have hinv : ‖(C.toReal⁻¹ : 𝕜)‖ₑ = C⁻¹ := by
        rw [eNorm_inv (RCLike.ofReal_ne_zero.2 hc.ne'), hnormC]
      have hprod :
          μ (ball x r) ^ (1 / q.toReal - 1) * μ (ball x r) ^ (1 - 1 / q.toReal) = 1 := by
        rw [← neg_sub, ENNReal.rpow_neg, ENNReal.inv_mul_cancel hpow0 hpowtop]
      rw [eLpNorm_const_smul, hinv, ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff hC0 hCtop, hC,
        ← mul_assoc, hprod, one_mul]
    · simp only [Pi.smul_apply]
      rw [integral_smul, hmean, smul_zero]
  calc eAtomicNorm f q μ
      = eAtomicNorm ((C.toReal : 𝕜) • ((C.toReal⁻¹ : 𝕜) • f)) q μ := by
        rw [smul_inv_smul₀ (RCLike.ofReal_ne_zero.2 hc.ne')]
    _ ≤ ‖(C.toReal : 𝕜)‖ₑ :=
        (eAtomicNorm_const_smul hq _).trans_le (mul_le_of_le_one_right' hatom.eAtomicNorm_le_one)
    _ = C := hnormC

end TauCeti
