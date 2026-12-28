/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fourier kernels of the Littlewood–Paley cutoffs

The homogeneous cutoffs at integer scales and the positive-index inhomogeneous cutoffs each
give a family of dilates of a single Schwartz kernel. These estimates feed the uniform `Lᵖ`
block bounds, the commutator estimate and the Besov estimates.

* `ContDiffBump.memLp_fourierInv_littlewoodPaley`, `ContDiffBump.eLpNorm_fourierInv_littlewoodPaley`
  and `ContDiffBump.eLpNorm_one_fourierInv_littlewoodPaley_eq`: the homogeneous kernels belong to
  every `Lᵖ`. Dilation by `2^j` scales their `Lʳ` norms by `2^{jn(1 - 1/r)}` for `r ≠ 0` and
  preserves their `L¹` norm.
* `ContDiffBump.fourierInv_inhomogeneousLittlewoodPaley_succ_apply`: the positive-index kernel
  `𝓕⁻ ψ_{j+1}` is the pointwise dilate `2^{jn} 𝓕⁻ ψ₁ (2^j ·)`. The same norm scaling laws apply.
  At `r = 0` both sides of each norm identity are zero by convention.
* `ContDiffBump.eLpNorm_fourierInv_littlewoodPaley_ne_zero` and
  `ContDiffBump.eLpNorm_fourierInv_inhomogeneousLittlewoodPaley_ne_zero`: on a nontrivial space
  each kernel has nonzero extended `Lʳ` seminorm for `r ≠ 0`.
* `ContDiffBump.integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ` and
  `ContDiffBump.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le`: the
  `k`-th moments of the kernels `𝓕⁻ ψⱼ` are `O(2^{-jk})`.
* `ContDiffBump.exists_ofReal_integral_norm_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le`:
  the first moments, in `ℝ≥0∞`, are `O(2^{-j})`.
* `ContDiffBump.integral_norm_rpow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ`: the
  totalized Bochner integrals with weight `‖x‖ ^ s` scale by `2^{-js}`. They are finite moments
  when the weighted kernel norm is integrable, and zero by convention otherwise.
* `ContDiffBump.integral_fourierInv_inhomogeneousLittlewoodPaley_succ_smul_apply_eq_zero`: the
  kernels have vanishing polynomial moments in any complex Banach space, since `ψ_{j+1}`
  vanishes near the origin. For an incomplete target, compose the polynomial with the
  embedding into its completion to obtain the same cancellation there.
* `exists_integrable_and_integral_norm_rpow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le`,
  in the namespace `ContDiffBump`: the moments of real order `α ≥ 0` of the kernels `𝓕⁻ ψⱼ` are
  `O(2^{-jα})`.
* `ContDiffBump.integral_fourierInv_inhomogeneousLittlewoodPaley_succ`: the kernels `𝓕⁻ ψⱼ`,
  `j ≥ 1`, have integral zero.
* `ContDiffBump.fourierInv_inhomogeneousLittlewoodPaley_neg`: the kernels `𝓕⁻ ψⱼ` are even.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.2.
-/

public section

open Filter Topology FourierTransform
open scoped SchwartzMap

namespace ContDiffBump

section Homogeneous

open MeasureTheory
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (φ : ContDiffBump (0 : V))

variable [MeasurableSpace V] [BorelSpace V]

/-- The kernel `𝓕⁻ ψⱼ` of a homogeneous Littlewood–Paley block is a Schwartz function, so it lies
in every `Lᵖ` with `p ≠ 0`. -/
theorem memLp_fourierInv_littlewoodPaley (j : ℤ) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))) p volume := by
  rw [← coe_littlewoodPaleySchwartz, ← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ (littlewoodPaleySchwartz φ j)).memLp p hp volume

/-- **The `Lʳ` norms of the homogeneous kernels.** Since `𝓕⁻ ψⱼ = 2^{jn} 𝓕⁻ ψ₀ (2^j ·)` in
dimension `n`, the `Lʳ` norm of `𝓕⁻ ψⱼ` is `(2^j)^{n - n/r}` times that of `𝓕⁻ ψ₀`, for every
`j ∈ ℤ`, where `1/∞ = 0`. At `r = 0` both seminorms are zero by convention. -/
theorem eLpNorm_fourierInv_littlewoodPaley (j : ℤ) (r : ℝ≥0∞) :
    eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) r volume =
      ENNReal.ofReal
          ((2 ^ j : ℝ) ^ ((Module.finrank ℝ V : ℝ) - Module.finrank ℝ V / r.toReal)) *
        eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) r volume := by
  simp_rw [φ.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply j]
  exact TauCeti.eLpNorm_fourierInv_comp_inv_smul (fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ))
    (zpow_pos two_pos j) r

/-- At `p = 1` dilation does not change the `L¹` norm of the kernel: `‖𝓕⁻ ψⱼ‖₁ = ‖𝓕⁻ ψ₀‖₁` for
every `j ∈ ℤ`. -/
theorem eLpNorm_one_fourierInv_littlewoodPaley_eq (j : ℤ) :
    eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) 1 volume =
      eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume := by
  -- At `r = 1` the dilation factor `(2^j)^{n - n / r}` is `1`.
  rw [φ.eLpNorm_fourierInv_littlewoodPaley j 1]
  simp

end Homogeneous

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (φ : ContDiffBump (0 : E))

/-- The Schwartz kernel `𝓕⁻ ψⱼ`, as a function, is the inverse Fourier transform of the function
`ψⱼ`. -/
theorem coe_fourierInv_inhomogeneousLittlewoodPaleySchwartz (j : ℕ) :
    ⇑(𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j) : 𝓢(E, ℂ)) =
      𝓕⁻ fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) := by
  rw [SchwartzMap.fourierInv_coe, φ.coe_inhomogeneousLittlewoodPaleySchwartz]

/-- Dilation by `2^j` scales the totalized Bochner integral of the kernel norm weighted by
`‖x‖ ^ s` by `2^{-js}`. This gives a finite real-order moment when the weighted norm is integrable.
For a nonintegrable weight times the kernel norm, both integrals are zero by convention. -/
theorem integral_norm_rpow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ (s : ℝ) (j : ℕ) :
    ∫ x, ‖x‖ ^ s * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) x‖ =
      ((2 ^ j : ℝ) ^ s)⁻¹ *
        ∫ x, ‖x‖ ^ s * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) x‖ := by
  simp_rw [φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j]
  rw [TauCeti.integral_norm_rpow_mul_norm_fourierInv_comp_smul
    (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) s (inv_ne_zero (pow_ne_zero _ two_ne_zero)),
    abs_of_pos (by positivity), Real.inv_rpow (by positivity)]

/-- **The moments of the dyadic kernels scale with `j`.** The `k`-th moment
`∫ ‖x‖ ^ k ‖𝓕⁻ ψ_{j+1} x‖` is `2^{-jk}` times that of `𝓕⁻ ψ₁`. -/
theorem integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ (k j : ℕ) :
    ∫ x, ‖x‖ ^ k * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) x‖ =
      ((2 ^ j) ^ k)⁻¹ *
        ∫ x, ‖x‖ ^ k * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) x‖ := by
  simpa only [Real.rpow_natCast] using
    φ.integral_norm_rpow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ k j

/-- **The dyadic kernels have vanishing moments.** Since `ψ_{j+1}` vanishes near the origin, the
kernel `𝓕⁻ ψ_{j+1}` annihilates the diagonal of a continuous multilinear map into a complex
Banach space. The integral in an incomplete target is zero by convention. Applying the theorem
to `UniformSpace.Completion.toComplL.compContinuousMultilinearMap A` gives the vanishing
moment in the completion. -/
theorem integral_fourierInv_inhomogeneousLittlewoodPaley_succ_smul_apply_eq_zero (j : ℕ) {n : ℕ}
    (A : E [×n]→L[ℝ] F) :
    ∫ y, 𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) y •
      A (fun _ ↦ y) = 0 := by
  rw [← φ.coe_inhomogeneousLittlewoodPaleySchwartz, ← SchwartzMap.fourierInv_coe]
  refine SchwartzMap.integral_smul_apply_eq_zero_of_iteratedFDeriv_fourier_eq_zero _ ?_ A
  have h0 : (𝓕 ⇑(𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz (j + 1)) : 𝓢(E, ℂ))) =ᶠ[𝓝 0] 0 := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) (mul_pos (pow_pos two_pos j) φ.rIn_pos)]
      with ξ hξ
    simp [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (mem_closedBall_zero_iff.1 hξ)]
  simpa using (h0.iteratedFDeriv ℝ n).eq_of_nhds

/-- **The dyadic kernels are `L¹`-dilates of one another.** Since `ψ_{j+1} = ψ₁ (2^{-j} ·)`, the
kernel `𝓕⁻ ψ_{j+1}` is `2^{jn} 𝓕⁻ ψ₁ (2^j ·)` in dimension `n`, so it has the same `L¹` norm as
`𝓕⁻ ψ₁`. -/
theorem integral_norm_fourierInv_inhomogeneousLittlewoodPaley_succ (j : ℕ) :
    ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) x‖ =
      ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) x‖ := by
  simpa using φ.integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ 0 j

/-- **The dyadic kernels are dilates of the first one.** Since `ψ_{j+1} = ψ₁ (2^{-j} ·)`, the
kernel `𝓕⁻ ψ_{j+1}` is the `L¹`-normalised dilate `2^{jn} 𝓕⁻ ψ₁ (2^j ·)` in dimension `n`. -/
theorem fourierInv_inhomogeneousLittlewoodPaley_succ_apply (j : ℕ) (x : E) :
    𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) x =
      ((2 : ℝ) ^ j) ^ Module.finrank ℝ E •
        𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) ((2 : ℝ) ^ j • x) := by
  simp_rw [φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j]
  rw [TauCeti.fourierInv_comp_smul (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ))]
  simp [abs_of_pos]

open scoped NNReal in
/-- **The `k`-th moments of the kernels `𝓕⁻ ψⱼ` are `O(2^{-jk})`.** There is `C`, depending only
on `φ` and `k`, with `∫ ‖x‖ ^ k ‖𝓕⁻ ψⱼ x‖ ≤ 2^{-jk} C` for every `j`. -/
theorem exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le (k : ℕ) :
    ∃ C : ℝ≥0, ∀ j : ℕ,
      ∫ x, ‖x‖ ^ k * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖ ≤
        ((2 ^ j) ^ k)⁻¹ * C := by
  set M : ℕ → ℝ := fun j ↦
    ∫ x, ‖x‖ ^ k * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖
  have hM0 : 0 ≤ M 0 := MeasureTheory.integral_nonneg fun x ↦ by positivity
  refine ⟨⟨max (M 0) (2 ^ k * M 1), hM0.trans (le_max_left _ _)⟩, fun j ↦ ?_⟩
  rcases j with _ | j
  · rw [pow_zero, one_pow, inv_one, one_mul]
    exact le_max_left _ _
  · calc M (j + 1) = ((2 ^ (j + 1)) ^ k)⁻¹ * (2 ^ k * M 1) := by
          rw [pow_succ, mul_pow, mul_inv, mul_assoc, inv_mul_cancel_left₀ (by positivity)]
          exact φ.integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_succ k j
      _ ≤ _ := by gcongr; exact le_max_right _ _

open scoped NNReal ENNReal in
/-- **The first moments of the kernels `𝓕⁻ ψⱼ` are `O(2^{-j})`**, in `ℝ≥0∞`. There is `C`,
depending only on `φ`, with `ENNReal.ofReal (∫ ‖x‖ ‖𝓕⁻ ψⱼ x‖) ≤ C 2^{-j}` for every `j`. This is the
`k = 1` case of
`ContDiffBump.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le`, in the
form in which the commutator estimates use it. -/
theorem exists_ofReal_integral_norm_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le :
    ∃ C : ℝ≥0, ∀ j : ℕ,
      ENNReal.ofReal (∫ x, ‖x‖ * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖) ≤
        C * (2 ^ j)⁻¹ := by
  obtain ⟨C, hC⟩ := φ.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le 1
  simp only [pow_one] at hC
  refine ⟨C, fun j ↦ (ENNReal.ofReal_le_ofReal (hC j)).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, mul_comm]

open MeasureTheory in
/-- **The moments of order `α ≥ 0` of the kernels `𝓕⁻ ψⱼ` are `O(2^{-jα})`.** There is `C`,
depending only on `φ` and `α`, such that `x ↦ ‖x‖ ^ α ‖𝓕⁻ ψⱼ x‖` is integrable with
`∫ ‖x‖ ^ α ‖𝓕⁻ ψⱼ x‖ ≤ 2^{-jα} C` for every `j`. This is the real-exponent form of
`ContDiffBump.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le`. -/
theorem exists_integrable_and_integral_norm_rpow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      Integrable (fun x ↦ ‖x‖ ^ α * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖) ∧
      ∫ x, ‖x‖ ^ α * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖ ≤
        ((2 : ℝ) ^ (α * j))⁻¹ * C := by
  -- With `n = ⌈α⌉₊`, the scaled weight satisfies `(2^j ‖x‖) ^ α ≤ 1 + (2^j ‖x‖) ^ n`, which
  -- reduces the claim to the moments of orders `0` and `n`.
  set n := ⌈α⌉₊
  obtain ⟨C₀, hC₀⟩ :=
    φ.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le 0
  obtain ⟨Cₙ, hCₙ⟩ :=
    φ.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le n
  refine ⟨C₀ + Cₙ, by positivity, fun j ↦ ?_⟩
  set κ : 𝓢(E, ℂ) := 𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j)
  have hκ : (κ : E → ℂ) = 𝓕⁻ fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) :=
    φ.coe_fourierInv_inhomogeneousLittlewoodPaleySchwartz j
  rw [← hκ, mul_comm α, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  set c : ℝ := 2 ^ j
  have hle (x : E) : ‖x‖ ^ α * ‖κ x‖ ≤ (c ^ α)⁻¹ * (‖κ x‖ + c ^ n * (‖x‖ ^ n * ‖κ x‖)) := by
    have hy : 0 ≤ c * ‖x‖ := by positivity
    have h : (c * ‖x‖) ^ α ≤ 1 + (c * ‖x‖) ^ n := by
      rcases le_total (c * ‖x‖) 1 with h1 | h1
      · linarith [Real.rpow_le_one hy h1 hα, pow_nonneg hy n]
      · linarith [Real.rpow_natCast (c * ‖x‖) n ▸
          Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil α)]
    rw [Real.mul_rpow (by positivity) (norm_nonneg x), mul_pow] at h
    calc ‖x‖ ^ α * ‖κ x‖ = (c ^ α)⁻¹ * (c ^ α * ‖x‖ ^ α * ‖κ x‖) := by
          rw [mul_assoc (c ^ α), inv_mul_cancel_left₀ (by positivity)]
      _ ≤ (c ^ α)⁻¹ * ((1 + c ^ n * ‖x‖ ^ n) * ‖κ x‖) := by gcongr
      _ = _ := by ring
  have hint₀ : Integrable fun x ↦ ‖κ x‖ := κ.integrable.norm
  have hintₙ : Integrable fun x ↦ ‖x‖ ^ n * ‖κ x‖ := κ.integrable_pow_mul volume n
  have hdom : Integrable fun x ↦ (c ^ α)⁻¹ * (‖κ x‖ + c ^ n * (‖x‖ ^ n * ‖κ x‖)) :=
    (hint₀.add (hintₙ.const_mul _)).const_mul _
  have hint : Integrable fun x ↦ ‖x‖ ^ α * ‖κ x‖ :=
    hdom.mono' ((continuous_norm.rpow_const fun _ ↦ Or.inr hα).mul
      κ.continuous.norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (by positivity)).trans_le (hle x))
  refine ⟨hint, (integral_mono hint hdom hle).trans ?_⟩
  have h₀ : ∫ x, ‖κ x‖ ≤ C₀ := by simpa [hκ] using hC₀ j
  have hₙ : ∫ x, ‖x‖ ^ n * ‖κ x‖ ≤ (c ^ n)⁻¹ * Cₙ := by simpa [hκ, c] using hCₙ j
  rw [integral_const_mul, integral_add hint₀ (hintₙ.const_mul _), integral_const_mul]
  calc (c ^ α)⁻¹ * ((∫ x, ‖κ x‖) + c ^ n * ∫ x, ‖x‖ ^ n * ‖κ x‖)
      ≤ (c ^ α)⁻¹ * (C₀ + c ^ n * ((c ^ n)⁻¹ * Cₙ)) := by gcongr
    _ = (c ^ α)⁻¹ * (C₀ + Cₙ) := by rw [mul_inv_cancel_left₀ (by positivity)]

open MeasureTheory in
/-- **The dyadic kernels have integral zero.** For `j ≥ 1` the symbol `ψⱼ` vanishes at the
origin, so its kernel `𝓕⁻ ψⱼ` has integral `ψⱼ 0 = 0`: the blocks `Δⱼ` with `j ≥ 1` annihilate
constants. -/
theorem integral_fourierInv_inhomogeneousLittlewoodPaley_succ (j : ℕ) :
    ∫ x, 𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) x = 0 := by
  rw [← φ.coe_fourierInv_inhomogeneousLittlewoodPaleySchwartz,
    SchwartzMap.integral_fourierInv_eq_apply_zero, inhomogeneousLittlewoodPaleySchwartz_apply,
    φ.inhomogeneousLittlewoodPaley_succ_apply]
  simp

/-- The kernels `𝓕⁻ ψⱼ` are even, since the symbols `ψⱼ` are. -/
theorem fourierInv_inhomogeneousLittlewoodPaley_neg (j : ℕ) (x : E) :
    𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) (-x) =
      𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x := by
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, Real.fourierInv_eq_fourier_comp_neg]
  simp only [φ.inhomogeneousLittlewoodPaley_neg]

open MeasureTheory in
/-- **The `Lʳ` norms of the dyadic kernels.** Since `𝓕⁻ ψ_{j+1} = 2^{jn} 𝓕⁻ ψ₁ (2^j ·)` in
dimension `n`, the `Lʳ` norm of `𝓕⁻ ψ_{j+1}` is `(2^j)^{n - n/r}` times that of `𝓕⁻ ψ₁`, where
`1/∞ = 0`. At `r = 0` both seminorms are zero by convention. -/
theorem eLpNorm_fourierInv_inhomogeneousLittlewoodPaley_succ (j : ℕ) (r : ENNReal) :
    eLpNorm (𝓕⁻ fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) r volume =
      ENNReal.ofReal
          ((2 ^ j : ℝ) ^ ((Module.finrank ℝ E : ℝ) - Module.finrank ℝ E / r.toReal)) *
        eLpNorm (𝓕⁻ fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) r volume := by
  simp_rw [φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j]
  exact TauCeti.eLpNorm_fourierInv_comp_inv_smul
    (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) (pow_pos two_pos j) r

open MeasureTheory in
/-- **The `Lʳ` norms of the Schwartz dyadic kernels.** In dimension `n`, the `Lʳ` norm of
`𝓕⁻ ψ_{j+1}` is `2^{n (1 - 1/r) j}` times that of `𝓕⁻ ψ₁`, where `1/∞ = 0`. At `r = 0` both
norms are zero by convention. -/
theorem norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_succ (j : ℕ) (r : ENNReal) :
    ‖(𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz (j + 1))).toLp r (volume : Measure E)‖ =
      (2 : ℝ) ^ ((Module.finrank ℝ E * (1 - r.toReal⁻¹)) * j) *
        ‖(𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz 1)).toLp r (volume : Measure E)‖ := by
  simp only [SchwartzMap.norm_toLp, SchwartzMap.fourierInv_coe,
    φ.coe_inhomogeneousLittlewoodPaleySchwartz]
  rw [φ.eLpNorm_fourierInv_inhomogeneousLittlewoodPaley_succ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  congr 2
  rw [div_eq_mul_inv]
  ring

open MeasureTheory in
/-- **Geometric-sequence law for weighted dyadic kernel norms.** For every `s : ℝ` and
`r : ℝ≥0∞`, `2^{s (j+1)} ‖𝓕⁻ ψ_{j+1}‖_r = (2^s ‖𝓕⁻ ψ₁‖_r) (2^{s + n (1 - 1/r)})^j`.
At `r = 0` both sides vanish by convention. -/
theorem rpow_mul_norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_succ (s : ℝ) (j : ℕ)
    (r : ENNReal) :
    (2 : ℝ) ^ (s * (j + 1 : ℕ)) *
        ‖(𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz (j + 1))).toLp r (volume : Measure E)‖ =
      2 ^ s * ‖(𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz 1)).toLp r (volume : Measure E)‖ *
        (2 ^ (s + Module.finrank ℝ E * (1 - r.toReal⁻¹))) ^ j := by
  set m : ℝ := Module.finrank ℝ E * (1 - r.toReal⁻¹)
  set c : ℝ := ‖(𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz 1)).toLp r (volume : Measure E)‖
  rw [φ.norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_succ,
    ← Real.rpow_mul_natCast zero_le_two]
  calc (2 : ℝ) ^ (s * (j + 1 : ℕ)) * (2 ^ (m * j) * c)
      = 2 ^ (s * (j + 1 : ℕ) + m * j) * c := by rw [Real.rpow_add two_pos]; ring
    _ = 2 ^ (s + (s + m) * j) * c := by push_cast; ring_nf
    _ = 2 ^ s * c * 2 ^ ((s + m) * j) := by rw [Real.rpow_add two_pos]; ring

open MeasureTheory in
/-- **The kernels are nonzero.** On a nontrivial space, each `𝓕⁻ ψⱼ` has nonzero `Lʳ` norm for
every `r ≠ 0`: it is continuous, so vanishing almost everywhere would force `ψⱼ = 0`. -/
theorem eLpNorm_fourierInv_inhomogeneousLittlewoodPaley_ne_zero [Nontrivial E] (j : ℕ)
    {r : ENNReal} (hr : r ≠ 0) :
    eLpNorm (𝓕⁻ fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) r volume ≠ 0 := by
  set σ := φ.inhomogeneousLittlewoodPaleySchwartz j
  have hσ : (σ : E → ℂ) = _ := φ.coe_inhomogeneousLittlewoodPaleySchwartz j
  rw [← hσ, ← SchwartzMap.fourierInv_coe]
  intro h
  -- `𝓕⁻ σ` is continuous and vanishes almost everywhere, hence it is `0`, and so is `σ`.
  have hσ0 : σ = 0 := by
    have h0 : 𝓕⁻ σ = 0 := SchwartzMap.ext fun x ↦ congrFun
      ((Continuous.ae_eq_iff_eq volume (𝓕⁻ σ).continuous continuous_zero).1
        ((eLpNorm_eq_zero_iff hr).1 h)) x
    simpa using congrArg (fun g : 𝓢(E, ℂ) ↦ (𝓕 g : 𝓢(E, ℂ))) h0
  obtain ⟨ξ, hξ⟩ := φ.exists_inhomogeneousLittlewoodPaley_pos j
  have := congrFun hσ ξ
  rw [hσ0, zero_apply] at this
  exact hξ.ne' (Complex.ofReal_eq_zero.1 this.symm)

open MeasureTheory in
/-- On a nontrivial space, each Schwartz dyadic kernel `𝓕⁻ ψⱼ` has strictly positive `Lʳ` norm
for every `r ≠ 0`. -/
theorem norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_pos [Nontrivial E] (j : ℕ)
    {r : ENNReal} (hr : r ≠ 0) :
    0 < ‖(𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j)).toLp r (volume : Measure E)‖ := by
  rw [SchwartzMap.norm_toLp]
  refine ENNReal.toReal_pos ?_ (SchwartzMap.eLpNorm_lt_top _ r volume).ne
  rw [SchwartzMap.fourierInv_coe, φ.coe_inhomogeneousLittlewoodPaleySchwartz]
  exact φ.eLpNorm_fourierInv_inhomogeneousLittlewoodPaley_ne_zero j hr

open MeasureTheory in
/-- **The homogeneous kernels are nonzero.** On a nontrivial space, each kernel `𝓕⁻ ψⱼ` of a
homogeneous cutoff `ψⱼ`, `j ∈ ℤ`, has nonzero `Lʳ` norm for every `r ≠ 0`, since it is a dilate,
by a positive finite factor, of the kernel `𝓕⁻ ψ₁` of the inhomogeneous piece `ψ₁`. -/
theorem eLpNorm_fourierInv_littlewoodPaley_ne_zero [Nontrivial E] (j : ℤ) {r : ENNReal}
    (hr : r ≠ 0) :
    eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) r volume ≠ 0 := by
  -- The kernel `𝓕⁻ ψ₀` is nonzero, since `𝓕⁻ ψ₁` is a multiple of it.
  have h0 : eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) r volume ≠ 0 := by
    have h1 := φ.eLpNorm_fourierInv_inhomogeneousLittlewoodPaley_ne_zero 1 hr
    rw [φ.inhomogeneousLittlewoodPaley_of_ne_zero (j := 1) one_ne_zero,
      φ.eLpNorm_fourierInv_littlewoodPaley ((1 : ℕ) : ℤ)] at h1
    exact right_ne_zero_of_mul h1
  rw [φ.eLpNorm_fourierInv_littlewoodPaley j]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (zpow_pos two_pos j) _)).ne' h0

end ContDiffBump
