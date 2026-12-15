/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.PlaneWave
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Homogeneous Besov norms of distributions with spectrum in a dyadic annulus

When the Fourier transform of `u` is carried by one dyadic annulus, `u` is a single homogeneous
Littlewood–Paley block, and its homogeneous Besov seminorm `‖(2^{ks} ‖Pₖ u‖_p)_{k ∈ ℤ}‖_{ℓ^q}` is
computed exactly. With the convention here the cutoff `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)`, `j ∈ ℤ`,
is supported in `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut` and equals `1` where
`2^{j-1} φ.rOut ≤ ‖ξ‖ ≤ 2^j φ.rIn`.

* **One block.** If `u ∈ \dot B^s_{p,q}` is the `Lᵖ` function `f` and its spectrum lies in the
  closed annulus `2^{j-1} φ.rOut ≤ ‖ξ‖ ≤ 2^j φ.rIn`, then `Pⱼ u = f`, every other block vanishes
  (`TauCeti.HomogeneousBesovSpace.block_eq_ite_of_isVanishingOn_fourier`), and
  `‖u‖ = 2^{js} ‖f‖_p` for every `q`
  (`TauCeti.HomogeneousBesovSpace.norm_eq_of_isVanishingOn_fourier`).
* **Plane waves.** The plane wave `e_ξ(x) = 𝐞 ⟪x, ξ⟫` with `2^{j-1} φ.rOut ≤ ‖ξ‖ ≤ 2^j φ.rIn`,
  whose spectrum is the single point `ξ` where `ψⱼ = 1`, lies in every `\dot B^s_{∞,q}`
  (`TemperedDistribution.memHomogeneousBesov_fourierInv_delta`) and has seminorm `2^{js}` there
  (`TauCeti.HomogeneousBesovSpace.norm_eq_of_toDistr_eq_fourierInv_delta`).

The plane waves show the difference between the homogeneous and the inhomogeneous norms at low
frequency. For `j ≥ 1` the homogeneous block `Pⱼ` is the inhomogeneous block `Δⱼ`
(`TemperedDistribution.homogeneousLittlewoodPaleyBlock_natCast`), and the two norms of `e_ξ` agree:
both are `2^{js}` (`TauCeti.BesovSpace.norm_eq_of_toDistr_eq_fourierInv_delta`). For `j ≤ 0` the
frequency satisfies `‖ξ‖ ≤ φ.rIn`, so the inhomogeneous decomposition puts `e_ξ` into its
low-frequency block `Δ₀` and its inhomogeneous norm is `1` for every `s`
(`TauCeti.BesovSpace.norm_eq_one_of_toDistr_eq_fourierInv_delta_of_norm_le`), whereas its
homogeneous seminorm is still `2^{js}`. Since `e_ξ (2^m x) = e_{2^m ξ}(x)`, the homogeneous seminorm
of a plane wave obeys the dilation law `‖u (2^m ·)‖ = 2^{ms} ‖u‖` of `\dot B^s_{∞,q}`
(`TauCeti.HomogeneousBesovSpace.norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv`) at every
frequency, while the inhomogeneous norm does not rescale at low frequency.

The vanishing of the blocks off the annulus is
`TemperedDistribution.homogeneousLittlewoodPaleyBlock_eq_ite_of_isVanishingOn`, and the seminorm
of an element with a single block is `TauCeti.HomogeneousBesovSpace.norm_eq_of_block_eq_zero`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.2
  (the homogeneous Littlewood–Paley decomposition) and Section 2.4 (homogeneous Besov spaces).
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The blocks of a distribution with spectrum in one dyadic annulus.** If `u ∈ \dot B^s_{p,q}`
is the `Lᵖ` function `f` and its Fourier transform is carried by the closed annulus
`2^{j-1} φ.rOut ≤ ‖ξ‖ ≤ 2^j φ.rIn`, then `Pⱼ u = f` and all other blocks of `u` vanish. -/
theorem block_eq_ite_of_isVanishingOn_fourier {u : HomogeneousBesovSpace F φ s p q}
    {f : Lp F p (volume : Measure E)} (hf : u.toDistr = f) {j : ℤ}
    (hu : Distribution.IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F))
      {ξ | ‖ξ‖ < 2 ^ (j - 1) * φ.rOut ∨ 2 ^ j * φ.rIn < ‖ξ‖}) (k : ℤ) :
    u.block k = if k = j then f else 0 :=
  Lp.toTemperedDistribution_injective <| by
    simp only [coe_block]
    rw [homogeneousLittlewoodPaleyBlock_eq_ite_of_isVanishingOn φ hu k, hf]
    split_ifs <;> simp

/-- **A distribution with spectrum in one dyadic annulus is a single block.** If
`u ∈ \dot B^s_{p,q}` is the `Lᵖ` function `f` and its Fourier transform is carried by the closed
annulus `2^{j-1} φ.rOut ≤ ‖ξ‖ ≤ 2^j φ.rIn`, where `ψⱼ = 1`, then `‖u‖ = 2^{js} ‖f‖_p`. -/
theorem norm_eq_of_isVanishingOn_fourier [Fact (1 ≤ q)] {u : HomogeneousBesovSpace F φ s p q}
    {f : Lp F p (volume : Measure E)} (hf : u.toDistr = f) {j : ℤ}
    (hu : Distribution.IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F))
      {ξ | ‖ξ‖ < 2 ^ (j - 1) * φ.rOut ∨ 2 ^ j * φ.rIn < ‖ξ‖}) :
    ‖u‖ = 2 ^ (s * j) * ‖f‖ := by
  have hb := block_eq_ite_of_isVanishingOn_fourier hf hu
  rw [norm_eq_of_block_eq_zero (m := j) fun k hk ↦ by simp [hb, hk], hb]
  simp only [↓reduceIte]

/-- **A plane wave of dyadic frequency lies in every homogeneous Hölder–Zygmund space.** If
`2^{j-1} φ.rOut ≤ ‖ξ‖ ≤ 2^j φ.rIn` for some `j ∈ ℤ`, then the plane wave `e_ξ = 𝓕⁻ δ_ξ` lies in
`\dot B^s_{∞,q}` for every `s` and `q`. -/
theorem _root_.TemperedDistribution.memHomogeneousBesov_fourierInv_delta {ξ : E} {j : ℤ}
    (h₁ : 2 ^ (j - 1) * φ.rOut ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ j * φ.rIn) (s : ℝ) (q : ℝ≥0∞) :
    (𝓕⁻ (delta ξ) : 𝓢'(E, ℂ)).MemHomogeneousBesov φ s ∞ q :=
  memHomogeneousBesov_of_homogeneousLittlewoodPaleyBlock_eq_ite (m := j)
    (f := (Real.memLp_top_fourierChar_inner ξ).toLp _) fun k ↦ by
      rw [homogeneousLittlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le φ h₁ h₂,
        TauCeti.toTemperedDistribution_toLp_fourierChar_inner]

/-- **The homogeneous Besov seminorm of a plane wave.** If the tempered distribution of
`u ∈ \dot B^s_{∞,q}` is the plane wave `e_ξ = 𝓕⁻ δ_ξ` with `2^{j-1} φ.rOut ≤ ‖ξ‖ ≤ 2^j φ.rIn` for
some `j ∈ ℤ`, then `‖u‖ = 2^{js}`: its only block is `Pⱼ u = e_ξ`, of norm `1` in `L^∞`. -/
theorem norm_eq_of_toDistr_eq_fourierInv_delta [Fact (1 ≤ q)]
    {u : HomogeneousBesovSpace ℂ φ s ∞ q} {ξ : E} (hu : u.toDistr = 𝓕⁻ (delta ξ)) {j : ℤ}
    (h₁ : 2 ^ (j - 1) * φ.rOut ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ j * φ.rIn) : ‖u‖ = 2 ^ (s * j) := by
  rw [norm_eq_of_isVanishingOn_fourier (j := j)
      (hu.trans (TauCeti.toTemperedDistribution_toLp_fourierChar_inner ξ).symm)
      (hu ▸ isVanishingOn_fourier_fourierInv_delta fun h ↦ h.elim h₁.not_gt h₂.not_gt),
    Real.norm_toLp_fourierChar_inner, mul_one]

end TauCeti.HomogeneousBesovSpace
