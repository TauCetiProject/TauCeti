/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.NormalizedDilation
import TauCeti.Analysis.Distribution.SchwartzSpace.RadialWavelet
import TauCeti.Analysis.Fourier.Continuous

/-!
# A discrete reproducing formula with compactly supported factors

For a function `g` on a real inner product space `E` of dimension `n` and `c ≠ 0` write
`g_c x = |c ^ n| g (c x)`. This file constructs Schwartz functions `Φ`, `ψ` and `θ` supported in a
given ball around `0`, with `∫ Φ = 1`, `∫ ψ = 0` and `∫ θ = 0`, such that

`Φ_{2 c} ⋆ f - Φ_c ⋆ f = θ_c ⋆ (ψ_c ⋆ f)`

for all `c ≠ 0` and all Schwartz functions `f`
(`TauCeti.exists_convolution_dilate_two_mul_sub_eq`). Summed over the scales `c = 2 ^ j`,
`J₀ ≤ j < J₁`, it writes `Φ_{2 ^ J₁} ⋆ f - Φ_{2 ^ J₀} ⋆ f` as a finite sum of terms
`θ_{2 ^ j} ⋆ (ψ_{2 ^ j} ⋆ f)` (`TauCeti.sum_Ico_convolution_dilate_two_zpow_eq_sub`).
Such a decomposition can be used in proofs of the `T(1)` theorem: applied to both arguments of a
bilinear form on Schwartz functions, it splits the form into pieces at each dyadic scale, and the
compact supports of the factors are what the weak boundedness property
(`TauCeti.HasWeakBoundedness`) requires.

The formula is algebraic. Let `P x = 3 x ^ 2 - 2 x ^ 3`, so that
`P q - P p = (3 (p + q) - 2 (p ^ 2 + p q + q ^ 2)) (q - p)`. With convolution as the product,
`p = φ_c` and `q = φ_{a c}` for any Schwartz function `φ` and any `a ≠ 0`, the left side is
`Φ_{a c} - Φ_c` for `Φ = 3 φ ⋆ φ - 2 φ ⋆ φ ⋆ φ`, and the two factors on the right are `θ_c` and
`ψ_c`. This is `SchwartzMap.convolution_dilate_mul_sub_eq`. The file then takes `a = 2` and `φ` with
integral `1` and small support. The integral of `ψ = φ_2 - φ` is `1 - 1 = 0`, and that of `θ` is
`P' 1 = 0`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module
open scoped FourierTransform SchwartzMap

namespace SchwartzMap

/-- A Schwartz function that vanishes for `3 / 4 * r < ‖x‖`, `r > 0`, has its topological support
in `ball 0 r`. -/
private theorem tsupport_subset_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : 𝓢(E, ℂ)} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x, 3 / 4 * r < ‖x‖ → f x = 0) : tsupport f ⊆ ball 0 r :=
  (closure_minimal (fun x hx ↦ mem_closedBall_zero_iff.2 (not_lt.1 (mt (hf x) hx)))
    isClosed_closedBall).trans (closedBall_subset_ball (by linarith))

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The algebraic identity behind the discrete reproducing formula.** Write
`g_c x = |c ^ dim E| g (c x)`. For a Schwartz function `φ : 𝓢(E, ℂ)` and `a ≠ 0`, put `χ = φ_a`,
`Φ = 3 φ ⋆ φ - 2 φ ⋆ (φ ⋆ φ)`, `ψ = χ - φ` and `θ = 3 (φ + χ) - 2 (φ ⋆ φ + φ ⋆ χ + χ ⋆ χ)`. Then

`Φ_{a c} ⋆ f - Φ_c ⋆ f = θ_c ⋆ (ψ_c ⋆ f)`

for every `c ≠ 0` and every Schwartz function `f` with values in a complex normed space. -/
theorem convolution_dilate_mul_sub_eq (φ : 𝓢(E, ℂ)) {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (f : 𝓢(E, F)) :
    let χ : 𝓢(E, ℂ) := |a ^ finrank ℝ E| • φ.dilate ha
    let Φ : 𝓢(E, ℂ) := (3 : ℂ) • convolution (lsmul ℂ ℂ) φ φ -
      (2 : ℂ) • convolution (lsmul ℂ ℂ) φ (convolution (lsmul ℂ ℂ) φ φ)
    let ψ : 𝓢(E, ℂ) := χ - φ
    let θ : 𝓢(E, ℂ) := (3 : ℂ) • (φ + χ) - (2 : ℂ) • (convolution (lsmul ℂ ℂ) φ φ +
      convolution (lsmul ℂ ℂ) φ χ + convolution (lsmul ℂ ℂ) χ χ)
    convolution (lsmul ℂ ℂ) (|(a * c) ^ finrank ℝ E| • Φ.dilate (mul_ne_zero ha hc)) f -
        convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • Φ.dilate hc) f =
      convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • θ.dilate hc)
        (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • ψ.dilate hc) f) := by
  intro χ Φ ψ θ
  by_cases hF : CompleteSpace F
  · -- The Fourier transform is injective and turns convolutions into products.
    refine (FourierTransform.fourierCLE ℂ 𝓢(E, F)).injective (SchwartzMap.ext fun ξ ↦ ?_)
    have h : 𝓕 χ (c⁻¹ • ξ) = 𝓕 φ ((a * c)⁻¹ • ξ) := by
      rw [show χ = |a ^ finrank ℝ E| • φ.dilate ha from rfl,
        fourier_abs_pow_finrank_smul_dilate_apply, smul_smul, mul_inv]
    simp only [FourierTransform.fourierCLE_apply, FourierTransform.fourier_sub,
      fourier_convolution, sub_apply, pairing_apply_apply, lsmul_apply,
      fourier_abs_pow_finrank_smul_dilate_apply]
    simp only [Φ, ψ, θ, FourierTransform.fourier_sub, FourierTransform.fourier_add,
      FourierTransform.fourier_smul, fourier_convolution, sub_apply, add_apply, smul_apply,
      pairing_apply_apply, lsmul_apply, h, smul_eq_mul, smul_smul, ← sub_smul]
    congr 1
    ring
  · have h₀ (g : 𝓢(E, ℂ)) (k : 𝓢(E, F)) : convolution (lsmul ℂ ℂ) g k = 0 :=
      convolution_eq_zero_of_not_completeSpace_target _ hF g k
    simp only [h₀, sub_zero]

/-- **A discrete reproducing formula.** For every `r > 0` there are Schwartz functions `Φ`, `ψ`,
`θ` with topological support in `ball 0 r`, `∫ Φ = 1`, `∫ ψ = 0` and `∫ θ = 0`, such that

`Φ_{2 c} ⋆ f - Φ_c ⋆ f = θ_c ⋆ (ψ_c ⋆ f)`, where `g_c x = |c ^ dim E| g (c x)`,

for every `c ≠ 0` and every Schwartz function `f` with values in a complex normed space `F`. The
functions `Φ`, `ψ`, `θ` do not depend on `F`. -/
theorem _root_.TauCeti.exists_convolution_dilate_two_mul_sub_eq {r : ℝ} (hr : 0 < r) :
    ∃ Φ ψ θ : 𝓢(E, ℂ), tsupport Φ ⊆ ball 0 r ∧ tsupport ψ ⊆ ball 0 r ∧ tsupport θ ⊆ ball 0 r ∧
      ∫ x, Φ x = 1 ∧ ∫ x, ψ x = 0 ∧ ∫ x, θ x = 0 ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {c : ℝ} (hc : c ≠ 0) (f : 𝓢(E, F)),
        convolution (lsmul ℂ ℂ)
            (|(2 * c) ^ finrank ℝ E| • Φ.dilate (mul_ne_zero two_ne_zero hc)) f -
          convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • Φ.dilate hc) f =
        convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • θ.dilate hc)
          (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • ψ.dilate hc) f) := by
  obtain ⟨φ, hφ, hφt⟩ := TauCeti.exists_integral_eq_one_and_tsupport_subset_closedBall (V := E)
    (by positivity : 0 < r / 4)
  have hφs : Function.support φ ⊆ closedBall 0 (r / 4) := (subset_tsupport _).trans hφt
  set φ₂ : 𝓢(E, ℂ) := |(2 : ℝ) ^ finrank ℝ E| • φ.dilate two_ne_zero with hφ₂
  -- The Fourier transform turns convolutions into products and integrals into values at `0`.
  have hφ1 : 𝓕 φ 0 = 1 := by rw [fourier_coe, Real.fourier_apply_zero, hφ]
  have hφ₂1 : 𝓕 φ₂ 0 = 1 := by
    rw [hφ₂, fourier_abs_pow_finrank_smul_dilate_apply, smul_zero, hφ1]
  -- A function supported in `closedBall 0 s` vanishes at every `x` with `s < ‖x‖`.
  have h₀ {g : 𝓢(E, ℂ)} {s : ℝ} (hg : Function.support g ⊆ closedBall 0 s) (x : E)
      (hx : s < ‖x‖) : g x = 0 :=
    Function.support_subset_iff'.1 hg x fun h ↦ not_le.2 hx (mem_closedBall_zero_iff.1 h)
  have hφ₂s : Function.support φ₂ ⊆ closedBall 0 (r / 4) :=
    Function.support_subset_iff'.2 fun x hx ↦ by
      have hx' : r / 4 < ‖x‖ := not_le.1 fun h ↦ hx (mem_closedBall_zero_iff.2 h)
      simp [hφ₂, h₀ hφs ((2 : ℝ) • x) (by rw [norm_smul, Real.norm_two]; linarith [norm_nonneg x])]
  -- The radii of the supports add under convolution.
  have hconv {f g : 𝓢(E, ℂ)} {s t : ℝ} (hf : Function.support f ⊆ closedBall 0 s)
      (hg : Function.support g ⊆ closedBall 0 t) :
      Function.support (convolution (lsmul ℂ ℂ) f g) ⊆ closedBall 0 (s + t) :=
    Function.support_subset_iff'.2 fun x hx ↦ by
      rw [convolution_apply]
      by_contra h
      exact hx (support_convolution_subset_closedBall _ hf hg h)
  have h₁₁ := hconv hφs hφs
  have h₁₂ := hconv hφs hφ₂s
  have h₂₂ := hconv hφ₂s hφ₂s
  have h₁₁₁ := hconv hφs h₁₁
  refine ⟨(3 : ℂ) • convolution (lsmul ℂ ℂ) φ φ -
      (2 : ℂ) • convolution (lsmul ℂ ℂ) φ (convolution (lsmul ℂ ℂ) φ φ), φ₂ - φ,
    (3 : ℂ) • (φ + φ₂) - (2 : ℂ) • (convolution (lsmul ℂ ℂ) φ φ + convolution (lsmul ℂ ℂ) φ φ₂ +
      convolution (lsmul ℂ ℂ) φ₂ φ₂), tsupport_subset_ball hr fun x hx ↦ ?_,
    tsupport_subset_ball hr fun x hx ↦ ?_, tsupport_subset_ball hr fun x hx ↦ ?_, ?_, ?_, ?_,
    fun {F} _ _ {c} hc f ↦ ?_⟩
  · simp [h₀ h₁₁ x (by linarith), h₀ h₁₁₁ x (by linarith)]
  · simp [h₀ hφs x (by linarith), h₀ hφ₂s x (by linarith)]
  · simp [h₀ hφs x (by linarith), h₀ hφ₂s x (by linarith), h₀ h₁₁ x (by linarith),
      h₀ h₁₂ x (by linarith), h₀ h₂₂ x (by linarith)]
  · rw [← Real.fourier_apply_zero, ← fourier_coe]
    simp [FourierTransform.fourier_sub, FourierTransform.fourier_smul, fourier_convolution, hφ1]
    norm_num
  · rw [← Real.fourier_apply_zero, ← fourier_coe]
    simp [FourierTransform.fourier_sub, hφ1, hφ₂1]
  · rw [← Real.fourier_apply_zero, ← fourier_coe]
    simp [FourierTransform.fourier_sub, FourierTransform.fourier_add,
      FourierTransform.fourier_smul, fourier_convolution, hφ1, hφ₂1]
    norm_num
  · exact convolution_dilate_mul_sub_eq φ two_ne_zero hc f

/-- **The discrete reproducing formula summed over the scales.** If
`Φ_{2 c} ⋆ f - Φ_c ⋆ f = θ_c ⋆ (ψ_c ⋆ f)` for all `c ≠ 0`, where `g_c x = |c ^ dim E| g (c x)`, then
the sum of `θ_{2 ^ j} ⋆ (ψ_{2 ^ j} ⋆ f)` over `m ≤ j < n` is `Φ_{2 ^ n} ⋆ f - Φ_{2 ^ m} ⋆ f`. The
functions of `TauCeti.exists_convolution_dilate_two_mul_sub_eq` satisfy the hypothesis. -/
theorem _root_.TauCeti.sum_Ico_convolution_dilate_two_zpow_eq_sub {Φ ψ θ : 𝓢(E, ℂ)} {f : 𝓢(E, F)}
    (h : ∀ {c : ℝ} (hc : c ≠ 0), convolution (lsmul ℂ ℂ)
        (|(2 * c) ^ finrank ℝ E| • Φ.dilate (mul_ne_zero two_ne_zero hc)) f -
          convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • Φ.dilate hc) f =
      convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • θ.dilate hc)
        (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • ψ.dilate hc) f)) {m n : ℤ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.Ico m n, convolution (lsmul ℂ ℂ)
        (|((2 : ℝ) ^ j) ^ finrank ℝ E| • θ.dilate (zpow_ne_zero j two_ne_zero))
        (convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ E| • ψ.dilate (zpow_ne_zero j two_ne_zero)) f) =
      convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ n) ^ finrank ℝ E| • Φ.dilate (zpow_ne_zero n two_ne_zero)) f -
        convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ m) ^ finrank ℝ E| • Φ.dilate (zpow_ne_zero m two_ne_zero)) f := by
  obtain ⟨S, hS⟩ : ∃ S : ℤ → 𝓢(E, F), ∀ j, S j = convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ E| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f := ⟨_, fun _ ↦ rfl⟩
  have hd {c d : ℝ} (hc : c ≠ 0) (hcd : c = d) : |c ^ finrank ℝ E| • Φ.dilate hc =
      |d ^ finrank ℝ E| • Φ.dilate (hcd ▸ hc) := by subst hcd; rfl
  have hstep (j : ℤ) := h (zpow_ne_zero j (two_ne_zero (α := ℝ)))
  have h2 (j : ℤ) : 2 * (2 : ℝ) ^ j = 2 ^ (j + 1) := by rw [zpow_add_one₀ two_ne_zero, mul_comm]
  simp only [hd _ (h2 _), ← hS] at hstep
  simp only [← hstep, ← hS]
  exact Finset.sum_Ico_int_sub_of_le S hmn

end SchwartzMap
