/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.ConcatenationLimit
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Checks for the concatenation law of the infinite-time scattering data

* **Zero tail.** If `q` vanishes almost everywhere after time `s ≥ 0`, the tail potential
  `q(s + ·)` has reflection ratio `ρ₂ = 0`, and the concatenation law gives back
  `ρ(∞, z) = ρ(s, z)` and `a(∞, z) = a₂(∞, z) a(s, z)` on the upper half-plane
  (`TauCeti.Examples.DiracConcatenationLimit.diracScatteringRhoLimit_eq_of_ae_eq_zero`,
  `TauCeti.Examples.DiracConcatenationLimit.diracScatteringALimit_eq_of_ae_eq_zero`).
* **The pseudo-hyperbolic identity at `ρ₁ = ρ₂ = 1/2`, `u = 1`.** The concatenated ratio is
  `(1/2 + 1/2) / (1 + 1/4) = 4/5`, and both sides of the identity equal `9/25`
  (`TauCeti.Examples.DiracConcatenationLimit.concat_half_half`,
  `TauCeti.Examples.DiracConcatenationLimit.one_sub_norm_sq_concat_half_half`,
  `TauCeti.Examples.DiracConcatenationLimit.defect_ratio_half_half`).
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace TauCeti.Examples.DiracConcatenationLimit

variable {q : ℝ → ℂ} {s : ℝ} {z : ℂ}

/-- If `q` vanishes almost everywhere after time `s`, the tail potential `q(s + ·)` has
infinite-time reflection ratio `0` on the closed upper half-plane. -/
theorem diracScatteringRhoLimit_tail_eq_zero (hz : 0 ≤ z.im)
    (h0 : ∀ᵐ u ∂volume.restrict (Ioi s), q u = 0) :
    diracScatteringRhoLimit (fun u ↦ q (s + u)) z = 0 := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ s + u) (volume.restrict (Ioi 0))
      (volume.restrict (Ioi s)) := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) s).restrict_preimage
      (measurableSet_Ioi (a := s))
    have hpre : (fun u : ℝ ↦ s + u) ⁻¹' Ioi s = Ioi 0 := by
      ext u
      simp
    rwa [hpre] at h
  have h0' : ∀ᵐ u ∂volume.restrict (Ioi 0), q (s + u) = 0 :=
    hmp.quasiMeasurePreserving.ae (p := fun v ↦ q v = 0) h0
  have hint : IntegrableOn (fun u ↦ q (s + u)) (Icc 0 0) := by
    simp
  rw [diracScatteringRhoLimit_eq_diracScatteringRho_of_ae_eq_zero hint le_rfl hz h0',
    diracScatteringRho_zero]

variable (hq : MemLp q 2 (volume.restrict (Ici 0))) (hs : 0 ≤ s) (hz : 0 < z.im)
  (h0 : ∀ᵐ u ∂volume.restrict (Ioi s), q u = 0)
include hq hs hz h0

/-- Zero tail: the concatenation law gives `ρ(∞, z) = ρ(s, z)`. -/
theorem diracScatteringRhoLimit_eq_of_ae_eq_zero :
    diracScatteringRhoLimit q z = diracScatteringRho q s z := by
  rw [diracScatteringRhoLimit_eq_add_div hq hs hz,
    diracScatteringRhoLimit_tail_eq_zero hz.le h0]
  simp

/-- Zero tail: the concatenation law gives `a(∞, z) = a₂(∞, z) a(s, z)`. -/
theorem diracScatteringALimit_eq_of_ae_eq_zero :
    diracScatteringALimit q z =
      diracScatteringALimit (fun u ↦ q (s + u)) z * diracScatteringA q s z := by
  rw [diracScatteringALimit_eq_mul_one_add hq hs hz,
    diracScatteringRhoLimit_tail_eq_zero hz.le h0]
  simp

omit hq hs hz h0

/-- At `ρ₁ = ρ₂ = 1/2` and `u = 1` the concatenated ratio is `4/5`. -/
theorem concat_half_half :
    ((1 : ℂ) * (1 / 2) + 1 / 2) / (1 + 1 * (1 / 2) * conj (1 / 2 : ℂ)) = 4 / 5 := by
  rw [map_div₀, map_one, map_ofNat]
  norm_num

/-- At `ρ₁ = ρ₂ = 1/2` and `u = 1`, the defect of the concatenated ratio is `9/25`. -/
theorem one_sub_norm_sq_concat_half_half :
    1 - ‖((1 : ℂ) * (1 / 2) + 1 / 2) / (1 + 1 * (1 / 2) * conj (1 / 2 : ℂ))‖ ^ 2 = 9 / 25 := by
  rw [concat_half_half, show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- At `ρ₁ = ρ₂ = 1/2` and `u = 1`, the right side of the pseudo-hyperbolic identity is `9/25`. -/
theorem defect_ratio_half_half :
    (1 - ‖(1 / 2 : ℂ)‖ ^ 2) * (1 - ‖(1 / 2 : ℂ)‖ ^ 2) /
      ‖1 + 1 * (1 / 2 : ℂ) * conj (1 / 2 : ℂ)‖ ^ 2 = 9 / 25 := by
  rw [map_div₀, map_one, map_ofNat,
    show (1 + 1 * (1 / 2 : ℂ) * (1 / 2)) = ((5 / 4 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_real, norm_real,
    Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
  norm_num

end TauCeti.Examples.DiracConcatenationLimit
