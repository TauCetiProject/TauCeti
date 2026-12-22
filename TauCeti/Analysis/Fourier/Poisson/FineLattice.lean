/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Poisson.Remainder

/-!
# Sums of Schwartz functions over fine lattices

Let `L` be a full lattice in a Euclidean space `E` of dimension `n` and let `f` be a Schwartz
function on `E`. For `h > 0` and `v : E`, the sum `hⁿ covol(L) ∑ ℓ ∈ L, f (v + h ℓ)` is a Riemann
sum for `∫ f` over the translate `v + h L` of the lattice `h L`. By Poisson summation its error is
the sum of the nonzero Fourier modes `𝓕 f (m / h)`, `m ∈ L^∨`, so the error is `O(h ^ K)` for every
`K`, uniformly in the translate `v`.

The sum may also be restricted to a window that contains the ball of radius `ρ h ^ (-a)` about the
origin, for fixed `ρ, a > 0`: the terms outside such a window contribute `O(h ^ K)` for every `K`.
This is the form in which lattice sums occur in Laplace's method for series, where the summand is
close to a Gaussian only in a window that grows slowly as `h → 0`.

## Main results

* `SchwartzMap.exists_norm_tsum_smul_sub_integral_le`: the error of the full sum is at most
  `C h ^ K` for all `h > 0`, if `K` is at least the dimension.
* `SchwartzMap.exists_norm_tsum_indicator_smul_sub_integral_le`: the error of the sum over the
  window is at most `C h ^ K` for `0 < h ≤ 1`, for every `K`.

The points outside the window are bounded by `SchwartzMap.exists_tsum_indicator_compl_smul_le`, in
`TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice`.

## References

* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, Chapter VII, §2 (Poisson summation).
-/

public section

open MeasureTheory Metric Module Set
open scoped FourierTransform SchwartzMap

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The nonzero Fourier modes `𝓕 f (h⁻¹ m)`, `m ∈ L^∨`, of a Schwartz function have an absolute sum
of at most `C h ^ K` for all `h > 0`, if `K` exceeds the dimension. -/
private theorem exists_tsum_norm_fourier_inv_smul_le (f : 𝓢(E, ℂ)) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {K : ℕ} (hK : finrank ℝ E < K) :
    ∃ C, ∀ h : ℝ, 0 < h →
      ∑' m : {m : ZLattice.dual L // m ≠ 0}, ‖𝓕 (f : E → ℂ) (h⁻¹ • (m : E))‖ ≤ C * h ^ K := by
  obtain ⟨C, _, hC⟩ := (𝓕 f).decay K 0
  simp only [norm_iteratedFDeriv_zero, SchwartzMap.fourier_coe] at hC
  have hsum : Summable fun m : ZLattice.dual L ↦ ‖m‖⁻¹ ^ K :=
    ZLattice.summable_norm_pow_inv _ K (by rwa [ZLattice.rank ℝ])
  have hs := hsum.subtype fun m ↦ m ≠ 0
  refine ⟨C * ∑' m : {m : ZLattice.dual L // m ≠ 0}, ‖(m : ZLattice.dual L)‖⁻¹ ^ K,
    fun h hh ↦ ?_⟩
  have hmode (m : {m : ZLattice.dual L // m ≠ 0}) :
      ‖𝓕 (f : E → ℂ) (h⁻¹ • (m : E))‖ ≤ C * h ^ K * ‖(m : ZLattice.dual L)‖⁻¹ ^ K := by
    have hm : 0 < ‖(m : E)‖ := by simpa using m.property
    have := hC (h⁻¹ • (m : E))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le, mul_pow, inv_pow] at this
    rw [← Submodule.norm_coe, inv_pow]
    field_simp at this ⊢
    linarith
  refine (((hs.mul_left (C * h ^ K)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmode).tsum_le_tsum
    hmode (hs.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, mul_right_comm]

/-- The error bound `C h ^ K` for the full lattice sum, if `K` is larger than the dimension. -/
private theorem exists_norm_tsum_smul_sub_integral_le_of_lt (f : 𝓢(E, ℂ)) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {K : ℕ} (hK : finrank ℝ E < K) :
    ∃ C, ∀ h : ℝ, 0 < h → ∀ v : E,
      ‖(h ^ finrank ℝ E * ZLattice.covolume L : ℝ) * ∑' ℓ : L, f (v + h • (ℓ : E)) - ∫ x, f x‖ ≤
        C * h ^ K := by
  obtain ⟨C, hC⟩ := f.exists_tsum_norm_fourier_inv_smul_le L hK
  refine ⟨C, fun h hh v ↦ ?_⟩
  have hcov := ZLattice.covolume_pos L volume
  have hhn : 0 < h ^ finrank ℝ E := pow_pos hh _
  -- Poisson summation for the dilate `x ↦ f (h x)`, whose modes are `h⁻ⁿ 𝓕 f (h⁻¹ m)`.
  have hF (y : E) : 𝓕 (f.dilate hh.ne' : E → ℂ) y =
      ((h ^ finrank ℝ E : ℝ) : ℂ)⁻¹ * 𝓕 (f : E → ℂ) (h⁻¹ • y) := by
    rw [coe_dilate, TauCeti.fourier_comp_smul, abs_of_pos hhn, Complex.real_smul,
      Complex.ofReal_inv]
  have key := (f.dilate hh.ne').norm_tsum_lattice_sub_le L (h⁻¹ • v)
  simp only [hF, dilate_apply, smul_add, smul_inv_smul₀ hh.ne', smul_zero, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hhn.le, tsum_mul_left] at key
  have h₀ : 𝓕 (f : E → ℂ) 0 = ∫ x, f x := by simp [Real.fourier_eq]
  have hA : ((h ^ finrank ℝ E * ZLattice.covolume L : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hhn hcov).ne'
  calc _ = ‖((h ^ finrank ℝ E * ZLattice.covolume L : ℝ) : ℂ) *
        (∑' ℓ : L, f (v + h • (ℓ : E)) - (ZLattice.covolume L : ℂ)⁻¹ *
          (((h ^ finrank ℝ E : ℝ) : ℂ)⁻¹ * 𝓕 (f : E → ℂ) 0))‖ := by
        rw [h₀]
        push_cast at hA ⊢
        field_simp
    _ ≤ h ^ finrank ℝ E * ZLattice.covolume L * ((ZLattice.covolume L)⁻¹ *
          ((h ^ finrank ℝ E)⁻¹ * (C * h ^ K))) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos hhn hcov).le]
        gcongr
        exact key.trans (by gcongr; exact hC h hh)
    _ = _ := by field_simp

/-- **Riemann sums of a Schwartz function over fine lattices converge rapidly.** If `K` is at least
the dimension `n` of `E`, then `hⁿ covol(L) ∑ ℓ ∈ L, f (v + h ℓ)` differs from `∫ f` by at most
`C h ^ K`, for all `h > 0` and all translates `v`. -/
theorem exists_norm_tsum_smul_sub_integral_le (f : 𝓢(E, ℂ)) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {K : ℕ} (hK : finrank ℝ E ≤ K) :
    ∃ C, ∀ h : ℝ, 0 < h → ∀ v : E,
      ‖(h ^ finrank ℝ E * ZLattice.covolume L : ℝ) * ∑' ℓ : L, f (v + h • (ℓ : E)) - ∫ x, f x‖ ≤
        C * h ^ K := by
  obtain ⟨C₁, hC₁⟩ := f.exists_norm_tsum_smul_sub_integral_le_of_lt L (Nat.lt_succ_of_le hK)
  obtain ⟨C₂, hC₂⟩ := f.exists_tsum_norm_apply_add_smul_le L one_pos
  have hcov := ZLattice.covolume_pos L volume
  refine ⟨max |C₁| (ZLattice.covolume L * C₂ + ‖∫ x, f x‖), fun h hh v ↦ ?_⟩
  rcases le_total h 1 with h₁ | h₁
  · calc _ ≤ C₁ * h ^ (K + 1) := hC₁ h hh v
      _ ≤ |C₁| * h ^ K := mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one hh.le h₁ K.le_succ)
          (by positivity) (abs_nonneg _)
      _ ≤ _ := by gcongr; exact le_max_left _ _
  -- For `h ≥ 1` the two terms are bounded separately.
  · have hs : ‖∑' ℓ : L, f (v + h • (ℓ : E))‖ ≤ C₂ :=
      (norm_tsum_le_tsum_norm (f.summable_norm_apply_add_smul L hh.ne' v)).trans (hC₂ h h₁ v)
    calc _ ≤ h ^ finrank ℝ E * (ZLattice.covolume L * C₂) + 1 * ‖∫ x, f x‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul, mul_assoc]
          gcongr
      _ ≤ h ^ K * (ZLattice.covolume L * C₂) + h ^ K * ‖∫ x, f x‖ := by
          have : 0 ≤ C₂ := (norm_nonneg _).trans hs
          gcongr
          exact one_le_pow₀ h₁
      _ = (ZLattice.covolume L * C₂ + ‖∫ x, f x‖) * h ^ K := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Riemann sums over a growing window.** Fix `ρ, a > 0` and `K`. If the sum
`hⁿ covol(L) ∑ ℓ ∈ L, f (v + h ℓ)` is restricted to the points in a window `W` that contains the
closed ball of radius `ρ h ^ (-a)` about the origin, it differs from `∫ f` by at most `C h ^ K` for
`0 < h ≤ 1`, with `C` independent of `v` and `W`. The case `W = univ` is the full sum. -/
theorem exists_norm_tsum_indicator_smul_sub_integral_le (f : 𝓢(E, ℂ)) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (K : ℕ) :
    ∃ C, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ v : E, ∀ W : Set E, closedBall 0 (ρ * h ^ (-a)) ⊆ W →
      ‖(h ^ finrank ℝ E * ZLattice.covolume L : ℝ) *
          ∑' ℓ : L, W.indicator f (v + h • (ℓ : E)) - ∫ x, f x‖ ≤ C * h ^ K := by
  obtain ⟨C₁, hC₁⟩ := f.exists_norm_tsum_smul_sub_integral_le L
    (K := K + finrank ℝ E) (by omega)
  obtain ⟨C₂, hC₂⟩ := f.exists_tsum_indicator_compl_smul_le L hρ ha K
  refine ⟨|C₁| + ZLattice.covolume L * C₂, fun h hh v W hW ↦ ?_⟩
  have hcov := ZLattice.covolume_pos L volume
  have hs := f.summable_norm_apply_add_smul L hh.1.ne' v
  have hsW (S : Set E) : Summable fun ℓ : L ↦ ‖S.indicator f (v + h • (ℓ : E))‖ :=
    hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_indicator_le_norm_self _ _
  have hsplit : ∑' ℓ : L, W.indicator f (v + h • (ℓ : E)) =
      ∑' ℓ : L, f (v + h • (ℓ : E)) - ∑' ℓ : L, Wᶜ.indicator f (v + h • (ℓ : E)) := by
    rw [eq_sub_iff_add_eq, ← (hsW W).of_norm.tsum_add (hsW Wᶜ).of_norm]
    exact tsum_congr fun ℓ ↦ indicator_self_add_compl_apply W f _
  have htail : ‖∑' ℓ : L, Wᶜ.indicator f (v + h • (ℓ : E))‖ ≤ C₂ * h ^ K := by
    refine (norm_tsum_le_tsum_norm (hsW Wᶜ)).trans (le_trans (le_of_eq ?_) (hC₂ h hh.1 v W hW))
    exact tsum_congr fun ℓ ↦ norm_indicator_eq_indicator_norm _ _
  have hpow : h ^ finrank ℝ E ≤ 1 := pow_le_one₀ hh.1.le hh.2
  have hfull := (hC₁ h hh.1 v).trans <|
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (pow_nonneg hh.1.le _)).trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.1.le hh.2
        (K.le_add_right (finrank ℝ E))) (abs_nonneg C₁)
  rw [hsplit, mul_sub, sub_right_comm, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add hfull ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := hh.1; positivity), mul_assoc]
  calc _ ≤ 1 * (ZLattice.covolume L * (C₂ * h ^ K)) := by
        refine mul_le_mul hpow ?_ (by positivity) zero_le_one
        exact mul_le_mul_of_nonneg_left htail hcov.le
    _ = _ := by rw [one_mul, mul_assoc]

end SchwartzMap
