/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.Atom

/-!
# The atomic `(1, q)`-norm

Defines the extended atomic `(1, q)`-norm `TauCeti.eAtomicNorm` of Coifman and Weiss (1977) on a
pseudometric measure space `(X, d, μ)` for `f : X → 𝕜` (`[RCLike 𝕜]`). Following
`TauCeti.IsHardyAtom`, no `(1, q)`-atoms exist when `q < 1` (so `eAtomicNorm f q μ = ∞`); the
non-degenerate regime is `1 ≤ q`, required for `eAtomicNorm_zero_iff`, `eAtomicNorm_const_smul`,
and `eAtomicNorm_mono_exponent` (`1 ≤ q₂ ≤ q₁`).

## Main declarations

* `TauCeti.eAtomicNorm`: `⨅ ∑' n, ‖c n‖ₑ` over a.e. representations `f = ∑' n, c n * a n`.
* `TauCeti.eAtomicNorm_le`, `le_eAtomicNorm_iff`: upper- and lower-bound characterizations.
* `TauCeti.eAtomicNorm_of_lt_one`: `eAtomicNorm f q μ = ∞` for `q < 1`.
* `TauCeti.eAtomicNorm_congr_ae`, `eAtomicNorm_zero_iff` (`1 ≤ q`), `eAtomicNorm_neg`,
  `eAtomicNorm_const_smul` (`1 ≤ q`), `eAtomicNorm_add_le`, `eAtomicNorm_mono_exponent`
  (`1 ≤ q₂ ≤ q₁`), `eLpNorm_one_le_eAtomicNorm`: seminorm, monotonicity, and `L¹`-domination API.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {X 𝕜 : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [RCLike 𝕜]
  {μ : Measure X} {q : ℝ≥0∞} {f g : X → 𝕜}

/-- The extended **atomic `(1, q)`-norm** of `f : X → 𝕜`: the infimum of `∑' n, ‖c n‖ₑ` over
sequences `c : ℕ → 𝕜` and `(1, q)`-atoms `a : ℕ → X → 𝕜` with `∑' n, c n * a n x = f x` a.e.,
taking the value `∞` if no such representation exists. -/
def eAtomicNorm (f : X → 𝕜) (q : ℝ≥0∞) (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (c : ℕ → 𝕜) (a : ℕ → X → 𝕜) (_ : ∀ n, IsHardyAtom (a n) q μ)
    (_ : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)), ∑' n, ‖c n‖ₑ

/-- Any a.e. atomic representation `f = ∑' n, c n * a n` bounds `eAtomicNorm f q μ` above by
`∑' n, ‖c n‖ₑ`. -/
theorem eAtomicNorm_le {c : ℕ → 𝕜} {a : ℕ → X → 𝕜} (ha : ∀ n, IsHardyAtom (a n) q μ)
    (hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)) : eAtomicNorm f q μ ≤ ∑' n, ‖c n‖ₑ :=
  iInf₂_le_of_le c a (iInf₂_le ha hsum)

/-- Lower bound characterization of `eAtomicNorm f q μ`: `r ≤ eAtomicNorm f q μ` iff
`r ≤ ∑' n, ‖c n‖ₑ` for every a.e. `(1, q)`-atomic representation `f = ∑' n, c n * a n`. -/
theorem le_eAtomicNorm_iff {r : ℝ≥0∞} :
    r ≤ eAtomicNorm f q μ ↔
      ∀ (c : ℕ → 𝕜) (a : ℕ → X → 𝕜), (∀ n, IsHardyAtom (a n) q μ) →
        (∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)) → r ≤ ∑' n, ‖c n‖ₑ := by
  simp only [eAtomicNorm, le_iInf_iff]

/-- For `q < 1`, every function has infinite atomic `(1, q)`-norm. -/
theorem eAtomicNorm_of_lt_one (hq : q < 1) : eAtomicNorm f q μ = ∞ :=
  top_unique <| le_eAtomicNorm_iff.2 fun _ _ ha ↦ absurd (ha 0).one_le hq.not_ge

/-- The extended atomic `(1, q)`-norm is invariant under almost-everywhere equality. -/
theorem eAtomicNorm_congr_ae (hfg : f =ᵐ[μ] g) : eAtomicNorm f q μ = eAtomicNorm g q μ := by
  have hle : ∀ {u v : X → 𝕜}, u =ᵐ[μ] v → eAtomicNorm u q μ ≤ eAtomicNorm v q μ :=
    fun huv ↦ le_eAtomicNorm_iff.2 fun _ _ ha hsum ↦
      eAtomicNorm_le ha (hsum.and huv |>.mono fun _ ⟨hx, heq⟩ ↦ heq.symm ▸ hx)
  exact le_antisymm (hle hfg) (hle hfg.symm)

/-- The zero function has atomic `(1, q)`-norm `0` if and only if `1 ≤ q`. -/
@[to_fun (attr := simp) eAtomicNorm_fun_zero_iff]
theorem eAtomicNorm_zero_iff : eAtomicNorm (0 : X → 𝕜) q μ = 0 ↔ 1 ≤ q := by
  refine ⟨fun h0 ↦ not_lt.1 fun hlt ↦
      ENNReal.top_ne_zero (eAtomicNorm_of_lt_one (f := (0 : X → 𝕜)) hlt ▸ h0),
    fun hq ↦ le_antisymm ?_ zero_le⟩
  simpa using eAtomicNorm_le (f := (0 : X → 𝕜)) (c := 0) (a := fun _ ↦ 0)
    (fun _ ↦ isHardyAtom_zero_iff.2 hq) (Eventually.of_forall fun _ ↦ by simp)

/-- Negation preserves the extended atomic `(1, q)`-norm. -/
@[simp]
theorem eAtomicNorm_neg : eAtomicNorm (-f) q μ = eAtomicNorm f q μ := by
  have hle : ∀ h : X → 𝕜, eAtomicNorm (-h) q μ ≤ eAtomicNorm h q μ := fun h ↦
    le_eAtomicNorm_iff.2 fun c _ ha hsum ↦ by
      simpa using eAtomicNorm_le ha (c := -c)
        (hsum.mono fun x hx ↦ by simpa [neg_mul] using hx.neg)
  exact le_antisymm (hle f) (by simpa using hle (-f))

/-- For `1 ≤ q`, scalar multiplication by `t : 𝕜` scales `eAtomicNorm f q μ` by `‖t‖ₑ`. -/
theorem eAtomicNorm_const_smul (hq : 1 ≤ q) (t : 𝕜) :
    eAtomicNorm (t • f) q μ = ‖t‖ₑ * eAtomicNorm f q μ := by
  have hle : ∀ (s : 𝕜) (h : X → 𝕜), eAtomicNorm (s • h) q μ ≤ ‖s‖ₑ * eAtomicNorm h q μ := by
    intro s h; by_cases hs : s = 0
    · simp [hs, eAtomicNorm_zero_iff.2 hq]
    · rw [← ENNReal.inv_mul_le_iff (by simp [hs]) eNorm_ne_top, le_eAtomicNorm_iff]
      intro c _ ha hsum; rw [ENNReal.inv_mul_le_iff (by simp [hs]) eNorm_ne_top]
      simpa [eNorm_mul, ENNReal.tsum_mul_left] using eAtomicNorm_le ha (c := fun n ↦ s * c n)
        (hsum.mono fun x hx ↦ by simpa [mul_assoc, smul_eq_mul] using hx.mul_left s)
  refine le_antisymm (hle t f) ?_; by_cases ht : t = 0
  · simp [ht]
  · calc ‖t‖ₑ * eAtomicNorm f q μ
        = ‖t‖ₑ * eAtomicNorm (t⁻¹ • (t • f)) q μ := by simp [inv_smul_smul₀ ht]
      _ ≤ ‖t‖ₑ * (‖t⁻¹‖ₑ * eAtomicNorm (t • f) q μ) := mul_le_mul_right (hle t⁻¹ (t • f)) _
      _ = eAtomicNorm (t • f) q μ := by rw [← mul_assoc, ← eNorm_mul]; simp [ht]

/-- Subadditivity of the extended atomic `(1, q)`-norm. -/
theorem eAtomicNorm_add_le : eAtomicNorm (f + g) q μ ≤ eAtomicNorm f q μ + eAtomicNorm g q μ := by
  rw [← tsub_le_iff_left, le_eAtomicNorm_iff]; intro c₂ a₂ ha₂ hsum₂
  rw [tsub_le_iff_left, ← tsub_le_iff_right, le_eAtomicNorm_iff]; intro c₁ a₁ ha₁ hsum₁
  rw [tsub_le_iff_right]
  let c : ℕ → 𝕜 := fun n ↦ if Even n then c₁ (n / 2) else c₂ (n / 2)
  let a : ℕ → X → 𝕜 := fun n ↦ if Even n then a₁ (n / 2) else a₂ (n / 2)
  have ha : ∀ n, IsHardyAtom (a n) q μ := fun n ↦ by
    dsimp [a]; split_ifs <;> [exact ha₁ _; exact ha₂ _]
  have hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) ((f + g) x) := by
    filter_upwards [hsum₁, hsum₂] with x hx₁ hx₂
    exact HasSum.even_add_odd (by simpa [c, a] using hx₁)
      (by simpa [c, a, Nat.not_even_bit1, Nat.mul_add_div zero_lt_two] using hx₂)
  refine (eAtomicNorm_le ha hsum).trans_eq ?_
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable]
  simp [c, Nat.not_even_bit1, Nat.mul_add_div zero_lt_two]

/-- Exponent monotonicity: for `1 ≤ q₂ ≤ q₁`, `eAtomicNorm f q₂ μ ≤ eAtomicNorm f q₁ μ`. -/
theorem eAtomicNorm_mono_exponent {q₁ q₂ : ℝ≥0∞} (hq₂ : 1 ≤ q₂) (hq : q₂ ≤ q₁) :
    eAtomicNorm f q₂ μ ≤ eAtomicNorm f q₁ μ :=
  le_eAtomicNorm_iff.2 fun _ _ ha hsum ↦ eAtomicNorm_le (fun n ↦ (ha n).mono_exponent hq₂ hq) hsum

/-- The `L¹` seminorm is dominated by the extended atomic `(1, q)`-norm. -/
theorem eLpNorm_one_le_eAtomicNorm : eLpNorm f 1 μ ≤ eAtomicNorm f q μ := by
  refine le_eAtomicNorm_iff.2 fun c a ha hsum ↦ ?_
  have hmeas : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
      (ha n).aestronglyMeasurable.const_mul (c n)) (hsum.mono fun x hx ↦ hx.tendsto_sum_nat)
  calc eLpNorm f 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ := eLpNorm_one_eq_lintegral_eNorm hmeas
    _ ≤ ∫⁻ x, ∑' n, ‖c n * a n x‖ₑ ∂μ := lintegral_mono_ae <|
        hsum.mono fun x hx ↦ hx.eNorm_le_of_bounded CompleteLattice.summable.hasSum fun _ ↦ le_rfl
    _ = ∑' n, ∫⁻ x, ‖c n * a n x‖ₑ ∂μ :=
        lintegral_tsum fun n ↦ ((ha n).aestronglyMeasurable.const_mul (c n)).eNorm
    _ = ∑' n, ‖c n‖ₑ * eLpNorm (a n) 1 μ := by
        congr 1; ext n; simp_rw [eNorm_mul]
        rw [lintegral_const_mul'' _ (ha n).aestronglyMeasurable.eNorm,
          eLpNorm_one_eq_lintegral_eNorm (ha n).aestronglyMeasurable]
    _ ≤ ∑' n, ‖c n‖ₑ := tsum_le_tsum fun n ↦ mul_le_of_le_one_right' (ha n).eLpNorm_one_le_one

end TauCeti
