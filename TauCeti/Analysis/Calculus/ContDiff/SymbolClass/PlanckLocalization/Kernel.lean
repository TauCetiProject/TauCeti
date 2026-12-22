/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.PlanckLocalization.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Kernels of the Planck pieces of a symbol

Let `a ∈ S^m_δ` be a family of symbols on a finite-dimensional real inner product space `E`, and
let `a_p` be its Planck piece of index `p` (`TauCeti.planckPiece`), supported in the ball of
radius `h ^ δ ⟨ω_p⟩ / 2` about the centre `ω_p`, where `⟨ω⟩ = (1 + ‖ω‖ ^ 2) ^ (1 / 2)`. This file
computes the kernel of its rescaled quantization, the Fourier transform of `η ↦ a_p(h η)`, and
bounds its moments.

Rescaling the ball to the unit scale gives the **normalized profile**

`φ_p(ξ) = a_p(ω_p + h ^ δ ⟨ω_p⟩ ξ)` (`TauCeti.planckProfile`),

supported in the ball of radius `1 / 2` about the origin
(`TauCeti.tsupport_planckProfile_subset_closedBall`). Since `⟨ξ⟩` and `⟨ω_p⟩` are comparable on the
Planck ball, the weights `h ^ (δ k) ⟨ξ⟩ ^ k` of the seminorms of `S^0_δ` dominate the factors
`(h ^ δ ⟨ω_p⟩) ^ k` produced by the chain rule, so the derivatives of `φ_p` are bounded by those
seminorms of the piece (`TauCeti.norm_iteratedFDeriv_planckProfile_le`). The profiles of a family
in `S^m_δ` therefore form a bounded set of smooth functions supported in a fixed ball, uniformly in
the index and the parameter (`TauCeti.exists_norm_iteratedFDeriv_planckProfile_le`).

With `A = h ^ (δ - 1) ⟨ω_p⟩` the rescaled piece is `a_p(h η) = φ_p(A⁻¹ (η - ω_p / h))`, so its
Fourier transform is the modulated `L¹`-normalized dilate

`𝓕 (a_p(h ·))(x) = 𝐞(-⟪ω_p / h, x⟫) A ^ n 𝓕 φ_p(A x)` (`TauCeti.fourier_planckPiece_comp_smul`),

`n = dim E`. In the imaginary-dual coordinate `ξ = 2πi⟪η, ·⟫`, `𝓕 (a_p(h ·))` is the inverse
transform `(a_p)_h^∨` against which the rescaled quantization integrates the representation, and
this is the formula `(a_ω)_h^∨(x) = e^{-ωx/h} A^n φ_ω^∨(Ax)` of Nelson–Venkatesh. Changing
variables, its moment of order `r` is `A ^ (-r)` times that of `𝓕 φ_p`, which is bounded uniformly
because the profiles are. Hence, for every order `m` and moment `r`, there is a constant `C` with

`∫ ‖x‖ ^ r ‖𝓕 (a_p(h ·)) x‖ dx ≤ C M A ^ (-r)`

for every type `δ ≥ 0`, every set of parameters `h ∈ (0, 1]`, every family `a` whose seminorms of
order `m` and degree at most `r + n + 1` are bounded by `M`, and every index `p`
(`TauCeti.exists_integrable_and_integral_norm_pow_mul_norm_fourier_planckPiece_comp_smul_le`).
The summand `⟨ω_p⟩ ^ m a_p` of the Planck decomposition carries the extra factor `⟨ω_p⟩ ^ m`
(`TauCeti.exists_integrable_and_integral_norm_pow_mul_norm_fourier_smul_planckPiece_comp_smul_le`).
At `r = 0` these are uniform `L¹` bounds on the kernels, which control the quantizations of the
pieces on unitary representations.

## References

* P. D. Nelson and A. Venkatesh, *The orbit method and analysis of automorphic forms*,
  Acta Math. 226 (2021), Definition 7.9, Lemma 7.10 and (7.9)–(7.10).
-/

public section

open Finset Metric Module Set MeasureTheory
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

namespace TauCeti

section Profile

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **normalized Planck profile** `φ_p(ξ) = a_p(ω_p + h ^ δ ⟨ω_p⟩ ξ)` of index `p`: the Planck
piece `TauCeti.planckPiece δ m a p h`, rescaled from its ball of radius `h ^ δ ⟨ω_p⟩ / 2` about
the centre `ω_p` to the ball of radius `1 / 2` about the origin
(`TauCeti.tsupport_planckProfile_subset_closedBall`). -/
noncomputable def planckProfile (δ m : ℝ) (a : ℝ → E → F) (p : ℕ × (Fin (finrank ℝ E) → ℤ))
    (h : ℝ) (ξ : E) : F :=
  planckPiece δ m a p h
    (planckCenter δ p h + (h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2)) • ξ)

theorem planckProfile_def (δ m : ℝ) (a : ℝ → E → F) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (h : ℝ)
    (ξ : E) : planckProfile δ m a p h ξ = planckPiece δ m a p h
      (planckCenter δ p h + (h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2)) • ξ) :=
  (rfl)

/-- The normalized Planck profiles of a family of smooth maps are smooth. -/
theorem contDiff_planckProfile {n : ℕ∞} (δ m : ℝ) {a : ℝ → E → F} {h : ℝ}
    (ha : ContDiff ℝ n (a h)) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) :
    ContDiff ℝ n (planckProfile δ m a p h) := by
  rw [funext (planckProfile_def δ m a p h)]
  exact (contDiff_planckPiece δ m ha p).comp (contDiff_const.add (contDiff_id.const_smul _))

/-- **The normalized Planck profiles are supported in a fixed ball**: when `0 < h ^ δ ≤ 1`, the
profile of every index is supported in the ball of radius `1 / 2` about the origin. -/
theorem tsupport_planckProfile_subset_closedBall {δ h : ℝ} (hpos : 0 < h ^ δ) (hδ1 : h ^ δ ≤ 1)
    (m : ℝ) (a : ℝ → E → F) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) :
    tsupport (planckProfile δ m a p h) ⊆ closedBall 0 (1 / 2) := by
  refine closure_minimal (fun ξ hξ ↦ ?_) isClosed_closedBall
  have hs : 0 < h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2) := by positivity
  have hζ : planckCenter δ p h + (h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2)) • ξ ∈
      Function.support (planckPiece δ m a p h) := by
    rwa [Function.mem_support, planckProfile_def] at hξ
  have hmem := tsupport_planckPiece_subset_planckBall hpos hδ1 m a p (subset_tsupport _ hζ)
  rw [mem_planckBall_iff, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le,
    div_eq_mul_one_div _ 2] at hmem
  exact mem_closedBall_zero_iff.2 (le_of_mul_le_mul_left hmem hs)

/-- **Derivative bounds for the normalized Planck profiles.** Let `0 ≤ δ`. If the seminorm of
degree `l` of the Planck pieces of index `p` in `S^0_δ`, over a set `I ⊆ (0, 1]` of parameters, is
at most `B ≥ 0`, then for every `h ∈ I` the derivative of order `l` of the profile of index `p` is
bounded by `2 ^ l B`. -/
theorem norm_iteratedFDeriv_planckProfile_le {δ m : ℝ} (hδ : 0 ≤ δ) {I : Set ℝ}
    (hI : I ⊆ Ioc 0 1) {a : ℝ → E → F} {p : ℕ × (Fin (finrank ℝ E) → ℤ)} {l : ℕ} {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : semiclassicalSymbolSeminorm I δ 0 l (planckPiece δ m a p) ≤ ENNReal.ofReal B) {h : ℝ}
    (hh : h ∈ I) (ξ : E) :
    ‖iteratedFDeriv ℝ l (planckProfile δ m a p h) ξ‖ ≤ 2 ^ l * B := by
  obtain ⟨h0, h1⟩ := hI hh
  have hpos : 0 < h ^ δ := Real.rpow_pos_of_pos h0 δ
  have hδ1 : h ^ δ ≤ 1 := Real.rpow_le_one h0.le h1 hδ
  set c := planckCenter δ p h
  set ζ := c + (h ^ δ * √(1 + ‖c‖ ^ 2)) • ξ
  rw [funext (planckProfile_def δ m a p h), norm_iteratedFDeriv_comp_add_const_smul,
    Real.norm_of_nonneg (by positivity)]
  by_cases hζ : ζ ∈ tsupport (planckPiece δ m a p h)
  · -- On the Planck ball, `⟨c⟩ ≤ 2 ⟨ζ⟩`.
    have hW : √(1 + ‖c‖ ^ 2) ≤ 2 * √(1 + ‖ζ‖ ^ 2) := by
      have h4 := (one_add_norm_sq_le_four_mul_of_norm_sub_le
        (norm_sub_planckCenter_le_of_mem_planckBall hδ1
          (tsupport_planckPiece_subset_planckBall hpos hδ1 m a p hζ))).2
      calc √(1 + ‖c‖ ^ 2) ≤ √(4 * (1 + ‖ζ‖ ^ 2)) := Real.sqrt_le_sqrt h4
        _ = 2 * √(1 + ‖ζ‖ ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    -- The seminorm bounds the weighted derivative at `ζ`.
    have hseminorm : h ^ (δ * l) * ((1 + ‖ζ‖ ^ 2) ^ (((l : ℝ) - 0) / 2) *
        ‖iteratedFDeriv ℝ l (planckPiece δ m a p h) ζ‖) ≤ B := by
      rw [← ENNReal.ofReal_le_ofReal_iff hB0, ENNReal.ofReal_mul (by positivity)]
      exact (mul_le_mul' le_rfl (ofReal_le_symbolSeminorm 0 l _ ζ)).trans
        ((ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm hh).trans hB)
    rw [sub_zero, Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast,
      Real.rpow_mul_natCast h0.le] at hseminorm
    calc (h ^ δ * √(1 + ‖c‖ ^ 2)) ^ l * ‖iteratedFDeriv ℝ l (planckPiece δ m a p h) ζ‖
        ≤ (h ^ δ * (2 * √(1 + ‖ζ‖ ^ 2))) ^ l *
            ‖iteratedFDeriv ℝ l (planckPiece δ m a p h) ζ‖ := by gcongr
      _ = 2 ^ l * ((h ^ δ) ^ l * (√(1 + ‖ζ‖ ^ 2) ^ l *
            ‖iteratedFDeriv ℝ l (planckPiece δ m a p h) ζ‖)) := by ring
      _ ≤ 2 ^ l * B := by gcongr
  · rw [image_eq_zero_of_notMem_tsupport fun hl ↦ hζ (tsupport_iteratedFDeriv_subset l hl),
      norm_zero, mul_zero]
    positivity

/-- **The normalized Planck profiles are uniformly bounded.** For every order `m` and degree `N`
there is a constant `D`, depending only on `m`, `N`, `E` and `F` (not on `δ`, `I`, `a`, `M`, `p`
or `h`), with the following property. Let `δ ≥ 0`, `I ⊆ (0, 1]` a set of parameters, and `a` a
family of `C^N` maps whose seminorms of order `m` and degree at most `N` in `S^m_δ` over `I` are at
most `M ≥ 0`. Then for every index `p` and every `h ∈ I`, the derivatives of order at most `N` of
the profile of index `p` are bounded by `D M`. -/
theorem exists_norm_iteratedFDeriv_planckProfile_le (m : ℝ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃I : Set ℝ⦄, I ⊆ Ioc 0 1 → ∀ (a : ℝ → E → F),
      (∀ h ∈ I, ContDiff ℝ N (a h)) → ∀ ⦃M : ℝ⦄, 0 ≤ M →
      (∀ l ≤ N, semiclassicalSymbolSeminorm I δ m l a ≤ ENNReal.ofReal M) →
      ∀ (p : ℕ × (Fin (finrank ℝ E) → ℤ)) ⦃h : ℝ⦄, h ∈ I →
        ∀ l ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ l (planckProfile δ m a p h) ξ‖ ≤ D * M := by
  choose Cl hCl0 hCl using fun l : ℕ ↦
    exists_semiclassicalSymbolSeminorm_planckPiece_le (E := E) (F := F) m l
  refine ⟨∑ l ∈ range (N + 1), 2 ^ l * (Cl l * (l + 1)),
    sum_nonneg fun l _ ↦ by have := hCl0 l; positivity,
    fun δ hδ I hI a ha M hM0 hM p h hh l hl ξ ↦ ?_⟩
  -- The seminorms of `a` of degree at most `l` sum to at most `(l + 1) M`.
  have hsum : ∑ l' ∈ range (l + 1), semiclassicalSymbolSeminorm I δ m l' a ≤
      ENNReal.ofReal ((l + 1) * M) := by
    calc ∑ l' ∈ range (l + 1), semiclassicalSymbolSeminorm I δ m l' a
        ≤ ∑ _l' ∈ range (l + 1), ENNReal.ofReal M :=
          sum_le_sum fun l' hl' ↦ hM l' (by have := mem_range.1 hl'; omega)
      _ = ENNReal.ofReal ((l + 1) * M) := by
          rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
          norm_cast
  have hpiece : semiclassicalSymbolSeminorm I δ 0 l (planckPiece δ m a p) ≤
      ENNReal.ofReal (Cl l * ((l + 1) * M)) := by
    refine (hCl l hδ hI a (fun h' hh' ↦ (ha h' hh').of_le (by exact_mod_cast hl)) p).trans ?_
    rw [ENNReal.ofReal_mul (hCl0 l)]
    gcongr
  refine (norm_iteratedFDeriv_planckProfile_le hδ hI (by have := hCl0 l; positivity)
    hpiece hh ξ).trans ?_
  calc 2 ^ l * (Cl l * ((l + 1) * M)) = 2 ^ l * (Cl l * (l + 1)) * M := by ring
    _ ≤ (∑ l ∈ range (N + 1), 2 ^ l * (Cl l * ((l : ℝ) + 1))) * M := by
      gcongr
      exact single_le_sum (f := fun l ↦ 2 ^ l * (Cl l * ((l : ℝ) + 1)))
        (fun l _ ↦ by have := hCl0 l; positivity) (mem_range.2 (Nat.lt_succ_of_le hl))

/-- The Planck piece is recovered from its normalized profile:
`a_p(ζ) = φ_p((h ^ δ ⟨ω_p⟩)⁻¹ (ζ - ω_p))` whenever `h ^ δ ≠ 0`. This inverts
`TauCeti.planckProfile_def`. -/
theorem planckPiece_eq_planckProfile {δ h : ℝ} (hpos : h ^ δ ≠ 0) (m : ℝ) (a : ℝ → E → F)
    (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (ζ : E) :
    planckPiece δ m a p h ζ = planckProfile δ m a p h
      ((h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2))⁻¹ • (ζ - planckCenter δ p h)) := by
  have hs : h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2) ≠ 0 := mul_ne_zero hpos (by positivity)
  rw [planckProfile_def, smul_inv_smul₀ hs, add_sub_cancel]

/-- The rescaled Planck piece is a translated dilation of the normalized profile:
`a_p(h η) = φ_p(A⁻¹ (η - ω_p / h))` with `A = h ^ (δ - 1) ⟨ω_p⟩`, for `h > 0`. -/
theorem planckPiece_smul_eq_planckProfile {δ h : ℝ} (hh : 0 < h) (m : ℝ)
    (a : ℝ → E → F) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (η : E) :
    planckPiece δ m a p h (h • η) = planckProfile δ m a p h
      ((h ^ (δ - 1) * √(1 + ‖planckCenter δ p h‖ ^ 2))⁻¹ • (η - h⁻¹ • planckCenter δ p h)) := by
  have hW : √(1 + ‖planckCenter δ p h‖ ^ 2) ≠ 0 := by positivity
  have hcoef : h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2) *
      (h ^ (δ - 1) * √(1 + ‖planckCenter δ p h‖ ^ 2))⁻¹ = h := by
    rw [Real.rpow_sub_one hh.ne']
    field_simp [hW]
  rw [planckProfile_def, smul_smul, hcoef, smul_sub, smul_inv_smul₀ hh.ne', add_sub_cancel]

end Profile

section Kernel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The kernel of a rescaled Planck piece.** For `h > 0`, with `A = h ^ (δ - 1) ⟨ω_p⟩` and
`n = dim E`, the Fourier transform of `η ↦ a_p(h η)` is the modulated `L¹`-normalized dilate
`𝓕 (a_p(h ·))(x) = 𝐞(-⟪ω_p / h, x⟫) A ^ n 𝓕 φ_p(A x)` of the transform of the normalized profile
`φ_p = TauCeti.planckProfile δ m a p h`. -/
theorem fourier_planckPiece_comp_smul {δ h : ℝ} (hh : 0 < h) (m : ℝ) (a : ℝ → E → F)
    (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (x : E) :
    𝓕 (fun η ↦ planckPiece δ m a p h (h • η)) x =
      𝐞 (-⟪h⁻¹ • planckCenter δ p h, x⟫) •
        (h ^ (δ - 1) * √(1 + ‖planckCenter δ p h‖ ^ 2)) ^ finrank ℝ E •
          𝓕 (planckProfile δ m a p h)
            ((h ^ (δ - 1) * √(1 + ‖planckCenter δ p h‖ ^ 2)) • x) := by
  have hA : 0 < h ^ (δ - 1) * √(1 + ‖planckCenter δ p h‖ ^ 2) := by positivity
  simp_rw [planckPiece_smul_eq_planckProfile hh]
  rw [fourier_comp_inv_smul_sub, abs_of_pos hA]

/-- **Moment bounds for the kernels of the Planck pieces.** For every order `m` and moment `r`
there is a constant `C`, depending only on `m`, `r`, `E` and `F` (not on `δ`, `I`, `a`, `M`, `p`
or `h`), with the following property. Let `n = dim E`, `δ ≥ 0`, `I ⊆ (0, 1]` a set of
parameters, and `a` a family of `C^(r + n + 1)` maps whose seminorms of order `m` and degree at
most `r + n + 1` in `S^m_δ` over `I` are at most `M ≥ 0`. Then for every index `p` and every
`h ∈ I`, with `A = h ^ (δ - 1) ⟨ω_p⟩`, the moment of order `r` of the kernel of the rescaled Planck
piece is integrable and

`∫ ‖x‖ ^ r ‖𝓕 (a_p(h ·)) x‖ dx ≤ C M A ^ (-r)`. -/
theorem exists_integrable_and_integral_norm_pow_mul_norm_fourier_planckPiece_comp_smul_le (m : ℝ)
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃I : Set ℝ⦄, I ⊆ Ioc 0 1 → ∀ (a : ℝ → E → F),
      (∀ h ∈ I, ContDiff ℝ (r + finrank ℝ E + 1) (a h)) → ∀ ⦃M : ℝ⦄, 0 ≤ M →
      (∀ l ≤ r + finrank ℝ E + 1, semiclassicalSymbolSeminorm I δ m l a ≤ ENNReal.ofReal M) →
      ∀ (p : ℕ × (Fin (finrank ℝ E) → ℤ)) ⦃h : ℝ⦄, h ∈ I →
        Integrable (fun x ↦ ‖x‖ ^ r * ‖𝓕 (fun η ↦ planckPiece δ m a p h (h • η)) x‖) ∧
        ∫ x, ‖x‖ ^ r * ‖𝓕 (fun η ↦ planckPiece δ m a p h (h • η)) x‖ ≤
          C * M / (h ^ (δ - 1) * √(1 + ‖planckCenter δ p h‖ ^ 2)) ^ r := by
  obtain ⟨D, hD, hder⟩ :=
    exists_norm_iteratedFDeriv_planckProfile_le (E := E) (F := F) m (r + finrank ℝ E + 1)
  set S : Set E := closedBall 0 (1 / 2)
  set J := ∫ w : E, (1 + ‖w‖) ^ (-((finrank ℝ E : ℝ) + 1))
  refine ⟨2 ^ (r + finrank ℝ E + 1) * (D * volume.real S) * J, by positivity,
    fun δ hδ I hI a ha M hM0 hM p h hh ↦ ?_⟩
  obtain ⟨h0, h1⟩ := hI hh
  have hpos : 0 < h ^ δ := Real.rpow_pos_of_pos h0 δ
  have hA : 0 < h ^ (δ - 1) * √(1 + ‖planckCenter δ p h‖ ^ 2) := by positivity
  have hcd := contDiff_planckProfile δ m (ha h hh) p
  have hsupp := tsupport_planckProfile_subset_closedBall hpos (Real.rpow_le_one h0.le h1 hδ) m a p
  have hS : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  have hb := hder hδ hI a ha hM0 hM p hh
  -- The rescaled piece is a translated dilation of the profile at scale `A`.
  rw [funext (planckPiece_smul_eq_planckProfile h0 m a p)]
  refine ⟨?_, ?_⟩
  · rw [integrable_norm_pow_mul_norm_fourier_comp_inv_smul_sub_iff _ _ _ hA.ne']
    exact integrable_norm_pow_mul_norm_fourier_of_tsupport_subset hcd hS hsupp hb
  · rw [integral_norm_pow_mul_norm_fourier_comp_inv_smul_sub _ _ _ hA.ne', abs_of_pos hA,
      inv_mul_eq_div]
    gcongr
    calc ∫ y, ‖y‖ ^ r * ‖𝓕 (planckProfile δ m a p h) y‖
        ≤ 2 ^ (r + finrank ℝ E + 1) * (D * M * volume.real S) * J :=
          integral_norm_pow_mul_norm_fourier_le_of_tsupport_subset hcd hS hsupp hb
      _ = 2 ^ (r + finrank ℝ E + 1) * (D * volume.real S) * J * M := by ring

/-- **Moment bounds for the kernels of the weighted Planck summands.** The summand
`⟨ω_p⟩ ^ m a_p` of the Planck decomposition `TauCeti.hasSum_planckPiece` carries the extra
factor `⟨ω_p⟩ ^ m`: under the hypotheses of
`TauCeti.exists_integrable_and_integral_norm_pow_mul_norm_fourier_planckPiece_comp_smul_le`, with
`A = h ^ (δ - 1) ⟨ω_p⟩`, the moment of order `r` of the kernel of the weighted summand is
integrable and

`∫ ‖x‖ ^ r ‖𝓕 (⟨ω_p⟩ ^ m a_p(h ·)) x‖ dx ≤ C M ⟨ω_p⟩ ^ m A ^ (-r)`. -/
theorem exists_integrable_and_integral_norm_pow_mul_norm_fourier_smul_planckPiece_comp_smul_le
    (m : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃I : Set ℝ⦄, I ⊆ Ioc 0 1 → ∀ (a : ℝ → E → F),
      (∀ h ∈ I, ContDiff ℝ (r + finrank ℝ E + 1) (a h)) → ∀ ⦃M : ℝ⦄, 0 ≤ M →
      (∀ l ≤ r + finrank ℝ E + 1, semiclassicalSymbolSeminorm I δ m l a ≤ ENNReal.ofReal M) →
      ∀ (p : ℕ × (Fin (finrank ℝ E) → ℤ)) ⦃h : ℝ⦄, h ∈ I →
        Integrable (fun x ↦ ‖x‖ ^ r * ‖𝓕 (fun η ↦ (1 + ‖planckCenter δ p h‖ ^ 2) ^ (m / 2) •
          planckPiece δ m a p h (h • η)) x‖) ∧
        ∫ x, ‖x‖ ^ r * ‖𝓕 (fun η ↦ (1 + ‖planckCenter δ p h‖ ^ 2) ^ (m / 2) •
          planckPiece δ m a p h (h • η)) x‖ ≤
          C * M * (1 + ‖planckCenter δ p h‖ ^ 2) ^ (m / 2) /
            (h ^ (δ - 1) * √(1 + ‖planckCenter δ p h‖ ^ 2)) ^ r := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_integrable_and_integral_norm_pow_mul_norm_fourier_planckPiece_comp_smul_le
      (E := E) (F := F) m r
  refine ⟨C, hC0, fun δ hδ I hI a ha M hM0 hM p h hh ↦ ?_⟩
  set c := (1 + ‖planckCenter δ p h‖ ^ 2) ^ (m / 2)
  have hc : 0 ≤ c := by positivity
  -- The real weight is a complex scalar, which commutes with `𝓕`.
  have hfun : (fun η ↦ c • planckPiece δ m a p h (h • η)) =
      (c : ℂ) • fun η ↦ planckPiece δ m a p h (h • η) := by
    funext η
    rw [Pi.smul_apply, Complex.coe_smul]
  have hnorm (x : E) : ‖x‖ ^ r * ‖𝓕 (fun η ↦ c • planckPiece δ m a p h (h • η)) x‖ =
      c * (‖x‖ ^ r * ‖𝓕 (fun η ↦ planckPiece δ m a p h (h • η)) x‖) := by
    rw [hfun, Real.fourier_const_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc]
    ring
  simp_rw [hnorm]
  refine ⟨(hC hδ hI a ha hM0 hM p hh).1.const_mul c, ?_⟩
  rw [integral_const_mul]
  calc c * ∫ x, ‖x‖ ^ r * ‖𝓕 (fun η ↦ planckPiece δ m a p h (h • η)) x‖
      ≤ c * (C * M / (h ^ (δ - 1) * √(1 + ‖planckCenter δ p h‖ ^ 2)) ^ r) := by
        gcongr
        exact (hC hδ hI a ha hM0 hM p hh).2
    _ = C * M * c / (h ^ (δ - 1) * √(1 + ‖planckCenter δ p h‖ ^ 2)) ^ r := by ring

end Kernel

end TauCeti
