/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.Fourier.CompactAbelian.Transform
import TauCeti.Analysis.Fourier.CompactAbelian.Parseval

/-!
# The large spectrum of a function on a compact abelian group

The `η`-large spectrum of `f : G → ℂ` is the set of continuous characters `ψ` at which the Fourier
coefficient of `f` is at least `η` times its largest possible size `∫ ‖f‖`. Bessel's inequality
bounds the number of its elements: for the indicator function of a set of density `α` there are at
most `1 / (η² α)` of them.

## Main definitions

* `TauCeti.largeSpec`: the large spectrum.

## Main results

* `TauCeti.finite_largeSpec`: the `η`-large spectrum of a square-integrable function that is not
  almost everywhere zero is finite for `0 < η`.
* `TauCeti.card_mul_le_of_subset_largeSpec`: `#s * (η * ∫ ‖f‖)² ≤ ∫ ‖f‖²` for every finite set `s`
  of characters in `largeSpec f μ η`.
* `TauCeti.ncard_largeSpec_mul_le`: `#(largeSpec f μ η) * (η * ∫ ‖f‖)² ≤ ∫ ‖f‖²`.
* `TauCeti.ncard_largeSpec_indicator_one_le`: `#(largeSpec (A.indicator 1) μ η) ≤ 1 / (η² * μ A)`.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press (2006), Section 4.6.
* The name and the form of the definition follow `largeSpec` in
  [LeanAPAP](https://github.com/YaelDillies/LeanAPAP) (Yaël Dillies and Bhavik Mehta), which treats
  finite abelian groups with the counting measure and the unnormalised Fourier transform.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace TauCeti

section Defs

variable {G : Type*} [AddMonoid G] [TopologicalSpace G] [MeasurableSpace G]

/-- The **large spectrum** of `f` at level `η`: the continuous characters `ψ` with
`η * ∫ ‖f‖ ≤ ‖cft f μ ψ‖`. Continuity is part of the definition because `cft` is defined at every
character, whereas only the continuous ones are orthonormal in `L²`. -/
def largeSpec (f : G → ℂ) (μ : Measure G) (η : ℝ) : Set (AddChar G Circle) :=
  {ψ | Continuous ψ ∧ η * ∫ x, ‖f x‖ ∂μ ≤ ‖cft f μ ψ‖}

variable {f g : G → ℂ} {μ : Measure G} {η θ : ℝ} {ψ : AddChar G Circle}

/-- Membership in the large spectrum. -/
@[simp]
theorem mem_largeSpec :
    ψ ∈ largeSpec f μ η ↔ Continuous ψ ∧ η * ∫ x, ‖f x‖ ∂μ ≤ ‖cft f μ ψ‖ := Iff.rfl

/-- The large spectrum decreases as the level increases. -/
theorem largeSpec_anti (f : G → ℂ) (μ : Measure G) : Antitone (largeSpec f μ) :=
  fun _ _ h _ hψ ↦ ⟨hψ.1,
    (mul_le_mul_of_nonneg_right h (integral_nonneg fun _ ↦ norm_nonneg _)).trans hψ.2⟩

/-- The large spectrum only depends on the almost-everywhere class of the function. -/
theorem largeSpec_congr_ae (h : f =ᵐ[μ] g) (η : ℝ) : largeSpec f μ η = largeSpec g μ η := by
  ext ψ
  rw [mem_largeSpec, mem_largeSpec, cft_congr_ae h,
    integral_congr_ae (h.mono fun x hx ↦ congrArg norm hx)]

/-- At a level `η ≤ 0` the large spectrum contains every continuous character. -/
theorem largeSpec_of_nonpos (f : G → ℂ) (μ : Measure G) (hη : η ≤ 0) :
    largeSpec f μ η = {ψ : AddChar G Circle | Continuous ψ} := by
  ext ψ
  exact and_iff_left <| (mul_nonpos_of_nonpos_of_nonneg hη
    (integral_nonneg fun _ ↦ norm_nonneg _)).trans (norm_nonneg _)

/-- Multiplying a function by a nonzero scalar does not change its large spectrum. -/
theorem largeSpec_smul {c : ℂ} (hc : c ≠ 0) (f : G → ℂ) (μ : Measure G) (η : ℝ) :
    largeSpec (c • f) μ η = largeSpec f μ η := by
  ext ψ
  simp only [mem_largeSpec, Pi.smul_apply, smul_eq_mul, norm_mul, cft_smul, integral_const_mul,
    mul_left_comm η, mul_le_mul_iff_right₀ (norm_pos_iff.2 hc)]

/-- The trivial character lies in the large spectrum of a nonnegative function at every level
`η ≤ 1`. -/
theorem one_mem_largeSpec {f : G → ℝ} (hf : 0 ≤ᵐ[μ] f) (hη : η ≤ 1) :
    1 ∈ largeSpec (fun x ↦ (f x : ℂ)) μ η := by
  have h : ∫ x, ‖(f x : ℂ)‖ ∂μ = ∫ x, f x ∂μ :=
    integral_congr_ae <| hf.mono fun x hx ↦ by simpa using hx
  refine mem_largeSpec.2 ⟨continuous_const, ?_⟩
  rw [cft_one_right, h, integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg_of_ae hf)]
  exact mul_le_of_le_one_left (integral_nonneg_of_ae hf) hη

/-- The trivial character lies in the large spectrum of the indicator function of a set at every
level `η ≤ 1`. -/
theorem one_mem_largeSpec_indicator_one (A : Set G) (μ : Measure G) (hη : η ≤ 1) :
    1 ∈ largeSpec (A.indicator 1) μ η := by
  have h : (A.indicator 1 : G → ℂ) = fun x ↦ ((A.indicator 1 x : ℝ) : ℂ) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [h]
  exact one_mem_largeSpec (.of_forall (indicator_nonneg fun _ _ ↦ zero_le_one)) hη

end Defs

section Group

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {η : ℝ}

/-- The large spectrum of the complex conjugate of a function consists of the inverses of the
characters in its large spectrum. -/
theorem inv_mem_largeSpec_conj {f : G → ℂ} {ψ : AddChar G Circle} :
    ψ⁻¹ ∈ largeSpec (fun x ↦ conj (f x)) μ η ↔ ψ ∈ largeSpec f μ η := by
  have hψ : Continuous (ψ⁻¹ : AddChar G Circle) ↔ Continuous ψ := by
    simp only [← mem_continuousAddChars, inv_mem_iff]
  simp only [mem_largeSpec, hψ, cft_conj, inv_inv, RCLike.norm_conj]

/-- The large spectrum of a real-valued function is closed under inversion. -/
theorem inv_mem_largeSpec_ofReal {f : G → ℝ} {ψ : AddChar G Circle} :
    ψ⁻¹ ∈ largeSpec (fun x ↦ (f x : ℂ)) μ η ↔ ψ ∈ largeSpec (fun x ↦ (f x : ℂ)) μ η := by
  simpa only [Complex.conj_ofReal] using
    inv_mem_largeSpec_conj (f := fun x ↦ (f x : ℂ)) (μ := μ) (η := η) (ψ := ψ)

/-- The large spectrum of the indicator function of a set is closed under inversion. -/
theorem inv_mem_largeSpec_indicator_one {A : Set G} {ψ : AddChar G Circle} :
    ψ⁻¹ ∈ largeSpec (A.indicator 1) μ η ↔ ψ ∈ largeSpec (A.indicator 1) μ η := by
  have h : (fun x ↦ conj (A.indicator (1 : G → ℂ) x)) = A.indicator 1 := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  simpa only [h] using inv_mem_largeSpec_conj (f := A.indicator 1) (μ := μ) (η := η) (ψ := ψ)

/-- Translating a function does not change its large spectrum. -/
theorem largeSpec_comp_add_right [MeasurableAdd G] [μ.IsAddLeftInvariant] (f : G → ℂ) (a : G) :
    largeSpec (fun x ↦ f (x + a)) μ η = largeSpec f μ η := by
  ext ψ
  simp only [mem_largeSpec, cft_comp_add_right, integral_add_right_eq_self (fun x ↦ ‖f x‖),
    norm_mul, Circle.norm_coe, one_mul]

end Group

section Compact

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
  [IsProbabilityMeasure μ] {f : G → ℂ} {η : ℝ}

/-- **Bessel's inequality in the large spectrum**: a finite set `s` of characters in
`largeSpec f μ η` satisfies `#s * (η * ∫ ‖f‖)² ≤ ∫ ‖f‖²`. The large spectrum itself may be
infinite. -/
theorem card_mul_le_of_subset_largeSpec (hf : MemLp f 2 μ) (hη : 0 ≤ η)
    {s : Finset (AddChar G Circle)} (hs : (s : Set (AddChar G Circle)) ⊆ largeSpec f μ η) :
    s.card * (η * ∫ x, ‖f x‖ ∂μ) ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  classical
  have h0 : 0 ≤ η * ∫ x, ‖f x‖ ∂μ := mul_nonneg hη (integral_nonneg fun _ ↦ norm_nonneg _)
  calc s.card * (η * ∫ x, ‖f x‖ ∂μ) ^ 2
      ≤ ∑ ψ ∈ s, ‖cft f μ ψ‖ ^ 2 := by
        rw [← nsmul_eq_mul]
        exact s.card_nsmul_le_sum _ _ fun ψ hψ ↦ pow_le_pow_left₀ h0 (hs hψ).2 2
    _ = ∑ ψ ∈ s.subtype (· ∈ continuousAddChars G), ‖cft f μ ψ‖ ^ 2 :=
        (Finset.sum_subtype_of_mem (fun ψ ↦ ‖cft f μ ψ‖ ^ 2)
          fun ψ hψ ↦ mem_continuousAddChars.2 (hs hψ).1).symm
    _ ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := sum_norm_cft_sq_le hf _

/-- **Finiteness of the large spectrum.** At a positive level, the large spectrum of a
square-integrable function that is not almost everywhere zero is finite. -/
theorem finite_largeSpec (hf : MemLp f 2 μ) (hf0 : ¬ f =ᵐ[μ] 0) (hη : 0 < η) :
    (largeSpec f μ η).Finite := by
  have h1 : 0 < ∫ x, ‖f x‖ ∂μ := by
    refine (integral_nonneg fun _ ↦ norm_nonneg _).lt_of_ne' fun h ↦ hf0 ?_
    have := (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _)
      (hf.integrable one_le_two).norm).1 h
    exact this.mono fun x hx ↦ norm_eq_zero.1 hx
  have h2 : 0 < (η * ∫ x, ‖f x‖ ∂μ) ^ 2 := by positivity
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt ((∫ x, ‖f x‖ ^ 2 ∂μ) / (η * ∫ x, ‖f x‖ ∂μ) ^ 2)
  obtain ⟨s, hs, rfl⟩ := Set.Infinite.exists_subset_card_eq hinf n
  exact (((div_lt_iff₀ h2).1 hn).trans_le (card_mul_le_of_subset_largeSpec hf hη.le hs)).false

/-- **The size of the large spectrum**: `#(largeSpec f μ η) * (η * ∫ ‖f‖)² ≤ ∫ ‖f‖²`. If the
large spectrum is infinite, then its `Set.ncard` is `0`; see `TauCeti.finite_largeSpec`. -/
theorem ncard_largeSpec_mul_le (hf : MemLp f 2 μ) (hη : 0 ≤ η) :
    (largeSpec f μ η).ncard * (η * ∫ x, ‖f x‖ ∂μ) ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  by_cases hfin : (largeSpec f μ η).Finite
  · rw [ncard_eq_toFinset_card _ hfin]
    exact card_mul_le_of_subset_largeSpec hf hη (by simp)
  · rw [Set.Infinite.ncard hfin, Nat.cast_zero, zero_mul]
    exact integral_nonneg fun _ ↦ sq_nonneg _

variable {A : Set G}

/-- At a positive level, the large spectrum of the indicator function of a set of positive measure
is finite. -/
theorem finite_largeSpec_indicator_one (hA : NullMeasurableSet A μ) (hA0 : μ A ≠ 0) (hη : 0 < η) :
    (largeSpec (A.indicator 1) μ η).Finite :=
  finite_largeSpec (memLp_indicator_const 2 hA 1 (.inr (measure_ne_top μ A)))
    (fun h ↦ hA0 <| by simpa [indicator_ae_eq_zero] using h) hη

/-- **The large spectrum of a set**: for a set `A` of measure `α > 0`, at most `1 / (η² α)`
continuous characters `ψ` satisfy `η * α ≤ ‖cft (A.indicator 1) μ ψ‖`. -/
theorem ncard_largeSpec_indicator_one_le (hA : NullMeasurableSet A μ) (hA0 : μ A ≠ 0) (hη : 0 < η) :
    ((largeSpec (A.indicator 1) μ η).ncard : ℝ) ≤ 1 / (η ^ 2 * μ.real A) := by
  have hα : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have h := ncard_largeSpec_mul_le
    (memLp_indicator_const 2 hA (1 : ℂ) (.inr (measure_ne_top μ A))) hη.le
  have h1 : ∫ x, ‖A.indicator (fun _ ↦ (1 : ℂ)) x‖ ∂μ = μ.real A := by
    simp [norm_indicator_eq_indicator_norm, integral_indicator₀ hA]
  have h2 : ∫ x, ‖A.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2 ∂μ = μ.real A := by
    rw [← h1]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  rw [h1, h2, ← Pi.one_def] at h
  rw [le_div_iff₀ (by positivity)]
  -- Bessel's inequality `h` reads `n * (η * α) ^ 2 ≤ α`; cancel one factor `α`.
  refine le_of_mul_le_mul_right ?_ hα
  linarith

end Compact

end TauCeti

end
