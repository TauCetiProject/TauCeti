/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.Dissociation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Fourier.RieszProduct
import TauCeti.Combinatorics.Additive.DissociatedSpan
import TauCeti.MeasureTheory.Integral.AddChar

/-!
# Chang's lemma

Let `G` be a commutative group with an invariant probability measure `μ`, such as a compact abelian
group with its Haar measure. The Fourier coefficients of `f : G → ℂ` are
`∫ x, f x * conj (ψ x) ∂μ`, for characters `ψ` of `G`. Chang's lemma describes the characters at
which they are large: a set `S` of characters `ψ` with `η * ∫ ‖f‖ ≤ ‖∫ f * conj ψ‖` is spanned by a
dissociated subset `Δ`, whose size is at most a constant times
`η⁻² * log (e * (∫ ‖f‖ ^ 2) / (∫ ‖f‖) ^ 2)`. Here `Δ` spans `S` if every element of `S` is a
product of elements of `Δ` with exponents in `{-1, 0, 1}`. For the indicator function of a set of
measure `α` the bound is `4 * η⁻² * log α⁻¹`, whereas Bessel's inequality only bounds the size of
`S`, by `η⁻² * α⁻¹`.

The size of `Δ` is bounded by *Chang's inequality*, which bounds the sum of the squares of the
Fourier coefficients of `f` over a dissociated set of characters.

The characters are only assumed almost everywhere strongly measurable. This holds for continuous
characters and the Borel `σ`-algebra. The span is written out, because `Finset.mulSpan` is only
defined in finite groups.

## Main results

* `MulDissociated.sum_norm_integral_mul_conj_sq_le` and
  `MulDissociated.sum_norm_integral_mul_conj_sq_le_of_nonneg`: Chang's inequality for complex and
  for nonnegative functions.
* `TauCeti.exists_mulDissociated_card_le_forall_eq_prod_zpow`: Chang's lemma for complex functions.
* `TauCeti.exists_mulDissociated_card_le_forall_eq_prod_zpow_of_nonneg`: Chang's lemma for
  nonnegative functions.
* `TauCeti.exists_mulDissociated_card_le_forall_eq_prod_zpow_indicator_one`: Chang's lemma for the
  indicator function of a set.

## References

* M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. 113 (2002), 399–419.
* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press (2006), Section 4.6.
* R. Impagliazzo, C. Moore and A. Russell, *An entropic proof of Chang's inequality*, SIAM J.
  Discrete Math. 28 (2014), 173–176. The proof here also uses entropy in place of Rudin's
  inequality.
-/

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
  [μ.IsAddRightInvariant] [IsProbabilityMeasure μ]

namespace MulDissociated

variable {Δ : Finset (AddChar G Circle)}

/-- A Riesz product of the conjugates of a dissociated set of characters has integral `1`. -/
private theorem integral_prod_one_add_re_mul_conj
    (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) (d : AddChar G Circle → ℂ)
    (hd : ∀ ψ ∈ Δ, ‖d ψ‖ ≤ 1) :
    ∫ x, ∏ ψ ∈ Δ, (1 + (d ψ * conj (ψ x : ℂ)).re) ∂μ = 1 := by
  have h := AddChar.abs_integral_prod_one_add_re_mul_sub_le (d := fun ψ ↦ conj (d ψ)) (δ := 0)
    hmeas (fun t u ht hu htu hne ↦ by
      rw [AddChar.integral_eq_ite, ite_eq_right, norm_zero]
      rw [div_eq_one]
      refine fun h ↦ ?_
      obtain rfl := hΔ (coe_subset.2 ht) (coe_subset.2 hu) h
      simp_all) (by simpa using hd)
  have hre (ψ : AddChar G Circle) (x : G) :
      (d ψ * conj (ψ x : ℂ)).re = (conj (d ψ) * ψ x).re := by
    rw [← Complex.conj_re, map_mul, Complex.conj_conj]
  simpa [hre, sub_eq_zero] using h

/-- **Chang's inequality** for a nonnegative function: the squares of the Fourier coefficients of
`f ≥ 0` over a dissociated set of characters sum to at most
`4 * (∫ f) ^ 2 * log ((∫ f ^ 2) / (∫ f) ^ 2)`. -/
theorem sum_norm_integral_mul_conj_sq_le_of_nonneg
    (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) {f : G → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ) :
    ∑ ψ ∈ Δ, ‖∫ x, f x * conj (ψ x : ℂ) ∂μ‖ ^ 2 ≤
      4 * (∫ x, f x ∂μ) ^ 2 * log ((∫ x, f x ^ 2 ∂μ) / (∫ x, f x ∂μ) ^ 2) := by
  simpa using TauCeti.sum_norm_integral_mul_sq_le_of_nonneg
    (ψ := fun (ψ : AddChar G Circle) x ↦ conj (ψ x : ℂ))
    (fun ψ hψ ↦ Complex.continuous_conj.comp_aestronglyMeasurable (hmeas ψ hψ))
    (fun ψ _ ↦ .of_forall fun x ↦ by simp) (fun d hd ↦ (hΔ.integral_prod_one_add_re_mul_conj hmeas d
      fun ψ hψ ↦ (hd ψ hψ).trans (by norm_num)).le) hf0 hf

/-- **Chang's inequality**: the squares of the Fourier coefficients of `f` over a dissociated set of
characters sum to at most `64 * (∫ ‖f‖) ^ 2 * log (e * ((∫ ‖f‖ ^ 2) / (∫ ‖f‖) ^ 2))`. -/
theorem sum_norm_integral_mul_conj_sq_le (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) {f : G → ℂ}
    (hf : MemLp f 2 μ) :
    ∑ ψ ∈ Δ, ‖∫ x, f x * conj (ψ x : ℂ) ∂μ‖ ^ 2 ≤
      64 * (∫ x, ‖f x‖ ∂μ) ^ 2 *
        log (exp 1 * ((∫ x, ‖f x‖ ^ 2 ∂μ) / (∫ x, ‖f x‖ ∂μ) ^ 2)) := by
  simpa using TauCeti.sum_norm_integral_mul_sq_le
    (ψ := fun (ψ : AddChar G Circle) x ↦ conj (ψ x : ℂ))
    (fun ψ hψ ↦ Complex.continuous_conj.comp_aestronglyMeasurable (hmeas ψ hψ))
    (fun ψ _ ↦ .of_forall fun x ↦ by simp) (fun d hd ↦ (hΔ.integral_prod_one_add_re_mul_conj hmeas d
      fun ψ hψ ↦ (hd ψ hψ).trans (by norm_num)).le) hf

end MulDissociated

namespace TauCeti

/-- If `c ψ` is at least `η * P` on `S`, and the sum of the squares of `c` over every dissociated
subset of `S` is at most `B * P ^ 2`, then `S` is spanned by a dissociated subset of size at most
`B * η⁻²`. -/
private theorem exists_mulDissociated_card_le_of_sum_sq_le {α : Type*} [CommGroup α] {S : Set α}
    {c : α → ℝ} {η P B : ℝ} (hη : 0 < η) (hP : 0 < P) (hc : ∀ ψ ∈ S, η * P ≤ c ψ)
    (hB : ∀ Δ : Finset α, (Δ : Set α) ⊆ S → MulDissociated (Δ : Set α) →
      ∑ ψ ∈ Δ, c ψ ^ 2 ≤ B * P ^ 2) :
    ∃ Δ : Finset α, (Δ : Set α) ⊆ S ∧ MulDissociated (Δ : Set α) ∧ #Δ ≤ B * η⁻¹ ^ 2 ∧
      ∀ ψ ∈ S, ∃ ε : α → ℤ, (∀ φ, ε φ = -1 ∨ ε φ = 0 ∨ ε φ = 1) ∧ ∏ φ ∈ Δ, φ ^ ε φ = ψ := by
  have hcard (Δ : Finset α) (hΔS : (Δ : Set α) ⊆ S) (hΔ : MulDissociated (Δ : Set α)) :
      (#Δ : ℝ) ≤ B * η⁻¹ ^ 2 := by
    have h : #Δ * (η * P) ^ 2 ≤ B * P ^ 2 := by
      refine le_trans ?_ (hB Δ hΔS hΔ)
      rw [← nsmul_eq_mul]
      exact Δ.card_nsmul_le_sum _ _ fun ψ hψ ↦
        pow_le_pow_left₀ (by positivity) (hc ψ (hΔS hψ)) 2
    rw [mul_pow, ← mul_assoc, mul_le_mul_iff_left₀ (by positivity)] at h
    rwa [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  obtain ⟨Δ, hΔS, hΔ, hspan⟩ := exists_mulDissociated_forall_eq_prod_zpow
    fun Δ hΔS hΔ ↦ Nat.le_floor (hcard Δ hΔS hΔ)
  exact ⟨Δ, hΔS, hΔ, hcard Δ hΔS hΔ, hspan⟩

variable {S : Set (AddChar G Circle)} {η : ℝ}

/-- **Chang's lemma.** Let `f` be a square-integrable function that is not almost everywhere zero,
and let `S` be a set of characters at which the Fourier coefficient of `f` is at least `η * ∫ ‖f‖`
in absolute value. Then `S` is spanned by a dissociated subset of size at most
`64 * log (e * ((∫ ‖f‖ ^ 2) / (∫ ‖f‖) ^ 2)) * η⁻²`. -/
theorem exists_mulDissociated_card_le_forall_eq_prod_zpow {f : G → ℂ} (hf : MemLp f 2 μ)
    (hf0 : ¬ f =ᵐ[μ] 0) (hη : 0 < η)
    (hmeas : ∀ ψ ∈ S, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ)
    (hS : ∀ ψ ∈ S, η * ∫ x, ‖f x‖ ∂μ ≤ ‖∫ x, f x * conj (ψ x : ℂ) ∂μ‖) :
    ∃ Δ : Finset (AddChar G Circle), (Δ : Set (AddChar G Circle)) ⊆ S ∧
      MulDissociated (Δ : Set (AddChar G Circle)) ∧
      #Δ ≤ 64 * log (exp 1 * ((∫ x, ‖f x‖ ^ 2 ∂μ) / (∫ x, ‖f x‖ ∂μ) ^ 2)) * η⁻¹ ^ 2 ∧
      ∀ ψ ∈ S, ∃ ε : AddChar G Circle → ℤ, (∀ φ, ε φ = -1 ∨ ε φ = 0 ∨ ε φ = 1) ∧
        ∏ φ ∈ Δ, φ ^ ε φ = ψ := by
  have hP : 0 < ∫ x, ‖f x‖ ∂μ := by
    refine (integral_nonneg fun _ ↦ norm_nonneg _).lt_of_ne' fun h ↦ hf0 ?_
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _)
      (hf.integrable one_le_two).norm).1 h).mono fun x hx ↦ norm_eq_zero.1 hx
  refine exists_mulDissociated_card_le_of_sum_sq_le hη hP hS fun Δ hΔS hΔ ↦ ?_
  rw [mul_right_comm]
  exact hΔ.sum_norm_integral_mul_conj_sq_le (fun ψ hψ ↦ hmeas ψ (hΔS hψ)) hf

/-- **Chang's lemma for nonnegative functions.** Let `f ≥ 0` be a square-integrable function with
positive integral, and let `S` be a set of characters at which the Fourier coefficient of `f` is at
least `η * ∫ f` in absolute value. Then `S` is spanned by a dissociated subset of size at most
`4 * log ((∫ f ^ 2) / (∫ f) ^ 2) * η⁻²`. -/
theorem exists_mulDissociated_card_le_forall_eq_prod_zpow_of_nonneg {f : G → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ) (hpos : 0 < ∫ x, f x ∂μ) (hη : 0 < η)
    (hmeas : ∀ ψ ∈ S, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ)
    (hS : ∀ ψ ∈ S, η * ∫ x, f x ∂μ ≤ ‖∫ x, f x * conj (ψ x : ℂ) ∂μ‖) :
    ∃ Δ : Finset (AddChar G Circle), (Δ : Set (AddChar G Circle)) ⊆ S ∧
      MulDissociated (Δ : Set (AddChar G Circle)) ∧
      #Δ ≤ 4 * log ((∫ x, f x ^ 2 ∂μ) / (∫ x, f x ∂μ) ^ 2) * η⁻¹ ^ 2 ∧
      ∀ ψ ∈ S, ∃ ε : AddChar G Circle → ℤ, (∀ φ, ε φ = -1 ∨ ε φ = 0 ∨ ε φ = 1) ∧
        ∏ φ ∈ Δ, φ ^ ε φ = ψ := by
  refine exists_mulDissociated_card_le_of_sum_sq_le hη hpos hS fun Δ hΔS hΔ ↦ ?_
  rw [mul_right_comm]
  exact hΔ.sum_norm_integral_mul_conj_sq_le_of_nonneg (fun ψ hψ ↦ hmeas ψ (hΔS hψ)) hf0 hf

/-- **Chang's lemma for a set.** Let `A` be a set of positive measure, and let `S` be a set of
characters at which the Fourier coefficient of the indicator function of `A` is at least
`η * μ(A)` in absolute value. Then `S` is spanned by a dissociated subset of size at most
`4 * log μ(A)⁻¹ * η⁻²`. -/
theorem exists_mulDissociated_card_le_forall_eq_prod_zpow_indicator_one {A : Set G}
    (hA : NullMeasurableSet A μ) (hA0 : μ A ≠ 0) (hη : 0 < η)
    (hmeas : ∀ ψ ∈ S, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ)
    (hS : ∀ ψ ∈ S, η * μ.real A ≤ ‖∫ x, A.indicator 1 x * conj (ψ x : ℂ) ∂μ‖) :
    ∃ Δ : Finset (AddChar G Circle), (Δ : Set (AddChar G Circle)) ⊆ S ∧
      MulDissociated (Δ : Set (AddChar G Circle)) ∧
      #Δ ≤ 4 * log (μ.real A)⁻¹ * η⁻¹ ^ 2 ∧
      ∀ ψ ∈ S, ∃ ε : AddChar G Circle → ℤ, (∀ φ, ε φ = -1 ∨ ε φ = 0 ∨ ε φ = 1) ∧
        ∏ φ ∈ Δ, φ ^ ε φ = ψ := by
  have hα : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have h1 : ∫ x, A.indicator (1 : G → ℝ) x ∂μ = μ.real A := by
    simp [integral_indicator₀ hA]
  have h2 : ∫ x, A.indicator (1 : G → ℝ) x ^ 2 ∂μ = μ.real A := by
    rw [← h1]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  have hcast (x : G) : ((A.indicator (1 : G → ℝ) x : ℝ) : ℂ) = A.indicator 1 x := by
    by_cases hx : x ∈ A <;> simp [hx]
  have hα' : μ.real A / μ.real A ^ 2 = (μ.real A)⁻¹ := by field_simp
  simpa only [h1, h2, hα'] using exists_mulDissociated_card_le_forall_eq_prod_zpow_of_nonneg
    (f := A.indicator 1) (.of_forall (Set.indicator_nonneg fun _ _ ↦ zero_le_one))
    (memLp_indicator_const 2 hA 1 (.inr (measure_ne_top μ A))) (by rwa [h1]) hη hmeas
    (by simpa only [h1, hcast] using hS)

end TauCeti
