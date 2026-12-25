/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.Dilatation.Basic
import TauCeti.Analysis.InnerProductSpace.Radial.Stretch
import TauCeti.Analysis.Quasiregular.RadialStretch
import TauCeti.Analysis.Sobolev.WeakDeriv.NormRpow

/-!
# Dilatations of the radial stretch

Let `E` be a real inner product space of finite dimension `n ≥ 2`, `Ω ⊆ E` open and nonempty, and
`a > 0`. The radial stretch `x ↦ ‖x‖ ^ (a - 1) • x` has on `Ω`

* for `a ≥ 1`: `K_O = a ^ (n - 1)` and `K_I = a`, so `K = a ^ (n - 1)`;
* for `a ≤ 1`: `K_O = a⁻¹` and `K_I = a⁻¹ ^ (n - 1)`, so `K = a⁻¹ ^ (n - 1)`.

So `K_O = K_I ^ (n - 1)` in the first case and `K_I = K_O ^ (n - 1)` in the second: the comparisons
`TauCeti.outerDilatationOn_le_innerDilatationOn_pow` and
`TauCeti.innerDilatationOn_le_outerDilatationOn_pow` are best possible, for every value of the
smaller dilatation.

## Checks

In `ℝ³`, the radial stretch with `a = 1/2` has `K_O = 2` and `K_I = K = 4`
(`TauCeti.outerDilatationOn_norm_rpow_smul_self_half_fin_three` and its companions). So it is
`2`-quasiregular in the sense of `TauCeti.IsQuasiregularOn`, while for Martio, Rickman and Väisälä,
who bound the maximal dilatation, it is `4`-quasiregular and not `2`-quasiregular.

## References

* O. Martio, S. Rickman, J. Väisälä, *Definitions for quasiregular mappings*, Ann. Acad. Sci.
  Fenn. Ser. A I 448 (1969), 2.20, p. 14, and p. 15.
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a : ℝ} {Ω : Opens E}

/-- If off the origin the derivative `D` of the radial stretch satisfies `det D = c ℓ(D)ⁿ` with
`1 ≤ c`, then on a nonempty open set the radial stretch has inner dilatation `c`. -/
private theorem innerDilatationOn_norm_rpow_smul_self_eq [Nontrivial E] {c : ℝ} (ha : 0 < a)
    (hc : 1 ≤ c) (hΩ : (Ω : Set E).Nonempty)
    (h : ∀ x : E, x ≠ 0 →
      LinearMap.det (fderiv ℝ (fun y : E ↦ ‖y‖ ^ (a - 1) • y) x : E →ₗ[ℝ] E) =
        c * (fderiv ℝ (fun y : E ↦ ‖y‖ ^ (a - 1) • y) x : E →ₗ[ℝ] E).minimalStretch ^
          finrank ℝ E) :
    innerDilatationOn Ω (fun x : E ↦ ‖x‖ ^ (a - 1) • x) = ENNReal.ofReal c := by
  have hq : ∃ K, IsQuasiregularOn K Ω (fun x : E ↦ ‖x‖ ^ (a - 1) • x) := by
    rcases le_total 1 a with h1 | h1
    · exact ⟨_, isQuasiregularOn_norm_rpow_smul_self_of_one_le h1 Ω⟩
    · exact ⟨_, isQuasiregularOn_norm_rpow_smul_self_of_le_one ha h1 Ω⟩
  have hDu := hasWeakFDerivOn_norm_rpow_smul_self (μ := volume) (p := a - 1)
    (by linarith [le_max_left (1 : ℝ) (finrank ℝ E)]) Ω
  have hne : ∀ᵐ x ∂volume.restrict (Ω : Set E), x ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_ne volume (0 : E))
  refine le_antisymm ((innerDilatationOn_le_ofReal_iff hDu).2 ⟨hc, hq, ?_⟩) ?_
  · filter_upwards [hne] with x hx
    rw [← fderiv_norm_rpow_smul_self_of_ne (a - 1) hx]
    exact (h x hx).le
  · rw [← ENNReal.ofReal_toReal (innerDilatationOn_lt_top_iff.2 hq).ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have := ae_restrict_neBot.2 (Ω.isOpen.measure_pos volume hΩ).ne'
    obtain ⟨x, hx, hle⟩ := (hne.and (isLeast_innerDilatationOn hq hDu).1.2).exists
    rw [← fderiv_norm_rpow_smul_self_of_ne (a - 1) hx] at hle
    have hdet : 0 < LinearMap.det
        (fderiv ℝ (fun y : E ↦ ‖y‖ ^ (a - 1) • y) x : E →ₗ[ℝ] E) := by
      rw [det_fderiv_norm_rpow_smul_self a hx]
      have := norm_pos_iff.2 hx
      positivity
    rw [h x hx] at hle hdet
    exact le_of_mul_le_mul_right hle (pos_of_mul_pos_right hdet (zero_le_one.trans hc))

/-- **Outer dilatation of the radial stretch for `a ≥ 1`**: it is `a ^ (n - 1)` on every nonempty
open set. -/
theorem outerDilatationOn_norm_rpow_smul_self_of_one_le (ha : 1 ≤ a)
    (hΩ : (Ω : Set E).Nonempty) :
    outerDilatationOn Ω (fun x : E ↦ ‖x‖ ^ (a - 1) • x) =
      ENNReal.ofReal (a ^ (finrank ℝ E - 1)) := by
  have hq := isQuasiregularOn_norm_rpow_smul_self_of_one_le ha Ω
  refine le_antisymm (outerDilatationOn_le_ofReal_iff.2 hq) ?_
  rw [← ENNReal.ofReal_toReal (outerDilatationOn_lt_top_iff.2 ⟨_, hq⟩).ne]
  exact ENNReal.ofReal_le_ofReal (pow_le_of_isQuasiregularOn_norm_rpow_smul_self ha hΩ
    (isLeast_outerDilatationOn ⟨_, hq⟩).1)

/-- **Outer dilatation of the radial stretch for `0 < a ≤ 1`** in dimension at least two: it is
`a⁻¹` on every nonempty open set. -/
theorem outerDilatationOn_norm_rpow_smul_self_of_le_one (hE : 2 ≤ finrank ℝ E) (ha : 0 < a)
    (ha₁ : a ≤ 1) (hΩ : (Ω : Set E).Nonempty) :
    outerDilatationOn Ω (fun x : E ↦ ‖x‖ ^ (a - 1) • x) = ENNReal.ofReal a⁻¹ := by
  have hq := isQuasiregularOn_norm_rpow_smul_self_of_le_one ha ha₁ Ω
  refine le_antisymm (outerDilatationOn_le_ofReal_iff.2 hq) ?_
  rw [← ENNReal.ofReal_toReal (outerDilatationOn_lt_top_iff.2 ⟨_, hq⟩).ne]
  exact ENNReal.ofReal_le_ofReal (inv_le_of_isQuasiregularOn_norm_rpow_smul_self hE ha ha₁ hΩ
    (isLeast_outerDilatationOn ⟨_, hq⟩).1)

/-- **Inner dilatation of the radial stretch for `a ≥ 1`** in dimension at least two: it is `a` on
every nonempty open set. -/
theorem innerDilatationOn_norm_rpow_smul_self_of_one_le (hE : 2 ≤ finrank ℝ E) (ha : 1 ≤ a)
    (hΩ : (Ω : Set E).Nonempty) :
    innerDilatationOn Ω (fun x : E ↦ ‖x‖ ^ (a - 1) • x) = ENNReal.ofReal a :=
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  innerDilatationOn_norm_rpow_smul_self_eq (by linarith) ha hΩ
    fun _ hx ↦ det_fderiv_norm_rpow_smul_self_eq_of_one_le hE ha hx

/-- **Inner dilatation of the radial stretch for `0 < a ≤ 1`**: it is `a⁻¹ ^ (n - 1)` on every
nonempty open set. -/
theorem innerDilatationOn_norm_rpow_smul_self_of_le_one (ha : 0 < a) (ha₁ : a ≤ 1)
    (hΩ : (Ω : Set E).Nonempty) :
    innerDilatationOn Ω (fun x : E ↦ ‖x‖ ^ (a - 1) • x) =
      ENNReal.ofReal (a⁻¹ ^ (finrank ℝ E - 1)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim (fun x : E ↦ ‖x‖ ^ (a - 1) • x) id, innerDilatationOn_id,
      finrank_zero_of_subsingleton, Nat.zero_sub, pow_zero, ENNReal.ofReal_one]
  refine innerDilatationOn_norm_rpow_smul_self_eq ha (one_le_pow₀ ((one_le_inv₀ ha).2 ha₁)) hΩ
    fun x hx ↦ ?_
  rw [← pow_mul_det_fderiv_norm_rpow_smul_self_eq_of_le_one ha ha₁ hx, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ ha.ne', one_pow, one_mul]

/-- **Maximal dilatation of the radial stretch for `a ≥ 1`**: it is `a ^ (n - 1)` on every nonempty
open set. -/
theorem maximalDilatationOn_norm_rpow_smul_self_of_one_le (ha : 1 ≤ a)
    (hΩ : (Ω : Set E).Nonempty) :
    maximalDilatationOn Ω (fun x : E ↦ ‖x‖ ^ (a - 1) • x) =
      ENNReal.ofReal (a ^ (finrank ℝ E - 1)) := by
  rcases Nat.lt_or_ge (finrank ℝ E) 2 with hE | hE
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ hE), pow_zero, ENNReal.ofReal_one]
    exact maximalDilatationOn_eq_one_of_finrank_le_one (Nat.le_of_lt_succ hE)
      ⟨_, isQuasiregularOn_norm_rpow_smul_self_of_one_le ha Ω⟩
  rw [maximalDilatationOn_def, outerDilatationOn_norm_rpow_smul_self_of_one_le ha hΩ,
    innerDilatationOn_norm_rpow_smul_self_of_one_le hE ha hΩ]
  exact max_eq_left (ENNReal.ofReal_le_ofReal (le_self_pow₀ ha (by omega)))

/-- **Maximal dilatation of the radial stretch for `0 < a ≤ 1`**: it is `a⁻¹ ^ (n - 1)` on every
nonempty open set. -/
theorem maximalDilatationOn_norm_rpow_smul_self_of_le_one (ha : 0 < a) (ha₁ : a ≤ 1)
    (hΩ : (Ω : Set E).Nonempty) :
    maximalDilatationOn Ω (fun x : E ↦ ‖x‖ ^ (a - 1) • x) =
      ENNReal.ofReal (a⁻¹ ^ (finrank ℝ E - 1)) := by
  rcases Nat.lt_or_ge (finrank ℝ E) 2 with hE | hE
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ hE), pow_zero, ENNReal.ofReal_one]
    exact maximalDilatationOn_eq_one_of_finrank_le_one (Nat.le_of_lt_succ hE)
      ⟨_, isQuasiregularOn_norm_rpow_smul_self_of_le_one ha ha₁ Ω⟩
  rw [maximalDilatationOn_def, outerDilatationOn_norm_rpow_smul_self_of_le_one hE ha ha₁ hΩ,
    innerDilatationOn_norm_rpow_smul_self_of_le_one ha ha₁ hΩ]
  exact max_eq_right (ENNReal.ofReal_le_ofReal
    (le_self_pow₀ ((one_le_inv₀ ha).2 ha₁) (by omega)))

/-! ### Checks in `ℝ³` -/

section FinThree

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}

/-- **Check.** In `ℝ³` the radial stretch with `a = 1/2` has outer dilatation `2`. -/
theorem outerDilatationOn_norm_rpow_smul_self_half_fin_three
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 3))).Nonempty) :
    outerDilatationOn Ω (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ ((1 / 2 : ℝ) - 1) • x) = 2 := by
  rw [outerDilatationOn_norm_rpow_smul_self_of_le_one (by simp) (by norm_num) (by norm_num) hΩ]
  simp

/-- **Check.** In `ℝ³` the radial stretch with `a = 1/2` has inner dilatation `4`. -/
theorem innerDilatationOn_norm_rpow_smul_self_half_fin_three
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 3))).Nonempty) :
    innerDilatationOn Ω (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ ((1 / 2 : ℝ) - 1) • x) = 4 := by
  rw [innerDilatationOn_norm_rpow_smul_self_of_le_one (by norm_num) (by norm_num) hΩ,
    finrank_euclideanSpace_fin]
  norm_num

/-- **Check.** In `ℝ³` the radial stretch with `a = 1/2` has maximal dilatation `4`, although it is
`2`-quasiregular in the sense of `TauCeti.IsQuasiregularOn`. For Martio, Rickman and Väisälä it is
`4`-quasiregular and not `2`-quasiregular. -/
theorem maximalDilatationOn_norm_rpow_smul_self_half_fin_three
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 3))).Nonempty) :
    maximalDilatationOn Ω (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ ((1 / 2 : ℝ) - 1) • x) =
      4 := by
  rw [maximalDilatationOn_def, outerDilatationOn_norm_rpow_smul_self_half_fin_three hΩ,
    innerDilatationOn_norm_rpow_smul_self_half_fin_three hΩ]
  norm_num

end FinThree

end TauCeti
