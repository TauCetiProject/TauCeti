/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.Atom
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The atomic `(1, q)`-norm

Defines the extended atomic `(1, q)`-norm `TauCeti.eAtomicNorm` of Coifman and Weiss (1977) on a
pseudometric measure space `(X, d, μ)` for `f : X → 𝕜` (`[RCLike 𝕜]`). Following
`TauCeti.IsHardyAtom`, no `(1, q)`-atoms exist when `q < 1` (so `eAtomicNorm f q μ = ∞`); the
non-degenerate regime is `1 ≤ q`, required for `eAtomicNorm_const_smul` (when `t = 0`) and
`eAtomicNorm_mono_exponent` (`1 ≤ q₂ ≤ q₁`).

## Main declarations

* `TauCeti.eAtomicNorm`, `eAtomicNorm_def`: `⨅ ∑' n, ‖c n‖ₑ` over a.e. representations
  `f = ∑' n, c n * a n`.
* `TauCeti.eAtomicNorm_le`, `le_eAtomicNorm_iff`, `eAtomicNorm_lt_iff`: upper-, lower-, and
  strict-upper-bound characterizations.
* `TauCeti.IsHardyAtom.eAtomicNorm_le_one`: every `(1, q)`-atom has norm at most `1`.
* `TauCeti.eAtomicNorm_eq_top_of_lt_one`: `eAtomicNorm f q μ = ∞` for `q < 1`.
* `TauCeti.eAtomicNorm_zero` (`1 ≤ q`), `eAtomicNorm_zero_iff`: the zero function has norm `0`
  (iff `1 ≤ q`).
* `TauCeti.eAtomicNorm_congr_ae`, `eAtomicNorm_const_smul_of_ne_zero`, `eAtomicNorm_neg`,
  `eAtomicNorm_const_smul` (`1 ≤ q`), `eAtomicNorm_add_le`, `eAtomicNorm_mono_exponent`
  (`1 ≤ q₂ ≤ q₁`), `eLpNorm_one_le_eAtomicNorm`: seminorm, monotonicity, and `L¹`-domination API.
* `TauCeti.eAtomicNorm_eq_zero_iff` (`1 ≤ q`): `eAtomicNorm f q μ = 0` iff `f = 0` a.e.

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

/-- Unfolding lemma for `TauCeti.eAtomicNorm`. -/
theorem eAtomicNorm_def :
    eAtomicNorm f q μ =
      ⨅ (c : ℕ → 𝕜) (a : ℕ → X → 𝕜) (_ : ∀ n, IsHardyAtom (a n) q μ)
        (_ : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)), ∑' n, ‖c n‖ₑ :=
  (rfl)

/-- Any a.e. atomic representation `f = ∑' n, c n * a n` bounds `eAtomicNorm f q μ` above by
`∑' n, ‖c n‖ₑ`. -/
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
`r ≤ ∑' n, ‖c n‖ₑ` for every a.e. `(1, q)`-atomic representation `f = ∑' n, c n * a n`. -/
theorem le_eAtomicNorm_iff {r : ℝ≥0∞} :
    r ≤ eAtomicNorm f q μ ↔
      ∀ (c : ℕ → 𝕜) (a : ℕ → X → 𝕜), (∀ n, IsHardyAtom (a n) q μ) →
        (∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)) → r ≤ ∑' n, ‖c n‖ₑ := by
  simp only [eAtomicNorm, le_iInf_iff]

/-- Strict upper-bound characterization of `eAtomicNorm f q μ`: `eAtomicNorm f q μ < r` iff
there exist coefficients `c` and `(1, q)`-atoms `a` with `f = ∑' n, c n * a n` a.e. and
`∑' n, ‖c n‖ₑ < r`. -/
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
theorem eAtomicNorm_zero_iff : eAtomicNorm (0 : X → 𝕜) q μ = 0 ↔ 1 ≤ q :=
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

/-- Two sequences `u` and `v` are the even and odd subsequences of a single sequence. -/
private theorem exists_interleave {β : Type*} (u v : ℕ → β) :
    ∃ w : ℕ → β, (∀ k, w (2 * k) = u k) ∧ ∀ k, w (2 * k + 1) = v k := by
  refine ⟨fun n ↦ if n % 2 = 0 then u (n / 2) else v (n / 2), fun k ↦ ?_, fun k ↦ ?_⟩
  · have hmod : 2 * k % 2 = 0 := by omega
    have hdiv : 2 * k / 2 = k := by omega
    change (if 2 * k % 2 = 0 then u (2 * k / 2) else v (2 * k / 2)) = u k
    rw [ite_eq_left hmod, hdiv]
  · have hmod : ¬(2 * k + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    change (if (2 * k + 1) % 2 = 0 then u ((2 * k + 1) / 2) else v ((2 * k + 1) / 2)) = v k
    rw [ite_eq_right hmod, hdiv]

/-- Subadditivity of the extended atomic `(1, q)`-norm. -/
theorem eAtomicNorm_add_le : eAtomicNorm (f + g) q μ ≤ eAtomicNorm f q μ + eAtomicNorm g q μ := by
  rw [← tsub_le_iff_left, le_eAtomicNorm_iff]; intro c₂ a₂ ha₂ hsum₂
  rw [tsub_le_iff_left, ← tsub_le_iff_right, le_eAtomicNorm_iff]; intro c₁ a₁ ha₁ hsum₁
  rw [tsub_le_iff_right]
  obtain ⟨c, hc_even, hc_odd⟩ := exists_interleave c₁ c₂
  obtain ⟨a, ha_even, ha_odd⟩ := exists_interleave a₁ a₂
  have ha : ∀ n, IsHardyAtom (a n) q μ := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [ha_even k]; exact ha₁ k
    · rw [ha_odd k]; exact ha₂ k
  have hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) ((f + g) x) := by
    filter_upwards [hsum₁, hsum₂] with x hx₁ hx₂
    exact HasSum.even_add_odd
      (by simpa only [hc_even, ha_even] using hx₁)
      (by simpa only [hc_odd, ha_odd] using hx₂)
  refine (eAtomicNorm_le ha hsum).trans_eq ?_
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable]
  simp only [hc_even, hc_odd]

/-- Exponent monotonicity: for `1 ≤ q₂ ≤ q₁`, `eAtomicNorm f q₂ μ ≤ eAtomicNorm f q₁ μ`. -/
theorem eAtomicNorm_mono_exponent {q₁ q₂ : ℝ≥0∞} (hq₂ : 1 ≤ q₂) (hq : q₂ ≤ q₁) :
    eAtomicNorm f q₂ μ ≤ eAtomicNorm f q₁ μ :=
  le_eAtomicNorm_iff.2 fun _ _ ha hsum ↦ eAtomicNorm_le (fun n ↦ (ha n).mono_exponent hq₂ hq) hsum

/-- The `L¹` seminorm is dominated by the extended atomic `(1, q)`-norm. -/
theorem eLpNorm_one_le_eAtomicNorm : eLpNorm f 1 μ ≤ eAtomicNorm f q μ := by
  refine le_eAtomicNorm_iff.2 fun c a ha hsum ↦ ?_
  have hmeas : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_ae_hasSum (fun n ↦ (ha n).aestronglyMeasurable.const_mul (c n)) hsum
  calc eLpNorm f 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ := eLpNorm_one_eq_lintegral_eNorm hmeas
    _ ≤ ∫⁻ x, ∑' n, ‖(c n • a n) x‖ₑ ∂μ := lintegral_mono_ae <|
        hsum.mono fun x hx ↦ hx.eNorm_le_of_bounded CompleteLattice.summable.hasSum fun _ ↦ le_rfl
    _ = ∑' n, ∫⁻ x, ‖(c n • a n) x‖ₑ ∂μ :=
        lintegral_tsum fun n ↦ ((ha n).aestronglyMeasurable.const_smul (c n)).eNorm
    _ = ∑' n, ‖c n‖ₑ * eLpNorm (a n) 1 μ := tsum_congr fun n ↦ by
        rw [← eLpNorm_one_eq_lintegral_eNorm ((ha n).aestronglyMeasurable.const_smul (c n)),
          eLpNorm_const_smul (c n) (a n) 1 μ]
    _ ≤ ∑' n, ‖c n‖ₑ := tsum_le_tsum fun n ↦ mul_le_of_le_one_right' (ha n).eLpNorm_one_le_one

/-- For `1 ≤ q`, the atomic `(1, q)`-norm of `f` is `0` if and only if `f = 0` almost everywhere. -/
theorem eAtomicNorm_eq_zero_iff (hq : 1 ≤ q) : eAtomicNorm f q μ = 0 ↔ f =ᵐ[μ] 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ (eAtomicNorm_congr_ae h).trans (eAtomicNorm_zero hq)⟩
  have hf : eLpNorm f 1 μ = 0 :=
    le_antisymm ((eLpNorm_one_le_eAtomicNorm (q := q)).trans_eq h) zero_le
  exact (eLpNorm_eq_zero_iff one_ne_zero).1 hf

end TauCeti
