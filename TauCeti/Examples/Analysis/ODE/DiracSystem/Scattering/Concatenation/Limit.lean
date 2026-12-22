/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Concatenation.Limit

/-!
# Checks for the concatenation law of the infinite-time scattering data

If `q` vanishes almost everywhere after time `s ≥ 0`, the tail potential `q(s + ·)` has
reflection ratio `ρ₂ = 0`, and the concatenation law gives back `ρ(∞, z) = ρ(s, z)` and
`a(∞, z) = a₂(∞, z) a(s, z)` on the upper half-plane
(`TauCeti.Examples.DiracConcatenationLimit.diracScatteringRhoLimit_eq_of_ae_eq_zero`,
`TauCeti.Examples.DiracConcatenationLimit.diracScatteringALimit_eq_of_ae_eq_zero`).
-/

public section

open Complex MeasureTheory Set

namespace TauCeti.Examples.DiracConcatenationLimit

variable {q : ℝ → ℂ} {s : ℝ} {z : ℂ}

/-- If `q` vanishes almost everywhere after time `s`, the tail potential `q(s + ·)` has
infinite-time reflection ratio `0` on the closed upper half-plane. -/
theorem diracScatteringRhoLimit_tail_eq_zero (hz : 0 ≤ z.im)
    (h0 : ∀ᵐ u ∂volume.restrict (Ioi s), q u = 0) :
    diracScatteringRhoLimit (fun u ↦ q (s + u)) z = 0 := by
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) s).restrict_preimage
    (measurableSet_Ioi (a := s))
  rw [preimage_const_add_Ioi, sub_self] at hmp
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

end TauCeti.Examples.DiracConcatenationLimit
