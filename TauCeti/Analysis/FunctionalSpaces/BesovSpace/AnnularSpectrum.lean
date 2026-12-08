/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.SingleBlock
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Besov norms of distributions with spectrum in a dyadic annulus

When the Fourier transform of `u` is carried by a dyadic annulus, only boundedly many
Littlewood–Paley blocks of `u` are nonzero, and the Besov norm `‖(2^{ks} ‖Δₖ u‖_p)ₖ‖_{ℓ^q}` is a
finite expression in them. This file computes it exactly. With the convention here the piece
`ψ_{j+1}` of the bump `φ` is supported in `2^j φ.rIn ≤ ‖ξ‖ ≤ 2^{j+1} φ.rOut` and equals `1` where
`2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`.

* **One block.** If the spectrum of `u` lies in the closed annulus
  `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, then `u` is its own block `Δ_{j+1}` and
  `‖u‖_{B^s_{p,q}} = 2^{(j+1)s} ‖u‖_p` for every `q`
  (`TauCeti.BesovSpace.norm_eq_of_isVanishingOn_fourier`). In particular this holds when the
  spectrum lies on a sphere `‖ξ‖ = R` with `2^j φ.rOut ≤ R ≤ 2^{j+1} φ.rIn`, where `ψ_{j+1} = 1`
  (`TauCeti.BesovSpace.norm_eq_of_isVanishingOn_fourier_compl_sphere`); for the bump with
  `φ.rIn = 1` and `φ.rOut = 2` the closed annulus is the sphere `‖ξ‖ = 2^{j+1}` itself.
* **Two blocks.** If the spectrum lies in the closed annulus `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+2} φ.rIn`,
  then only `Δ_{j+1} u` and `Δ_{j+2} u` survive, and
  `‖u‖^q = (2^{(j+1)s} ‖Δ_{j+1} u‖_p)^q + (2^{(j+2)s} ‖Δ_{j+2} u‖_p)^q` for `q < ∞`
  (`TauCeti.BesovSpace.norm_rpow_eq_add_of_isVanishingOn_fourier`), while for `q = ∞` the norm is
  the larger of the two terms (`TauCeti.BesovSpace.norm_eq_max_of_isVanishingOn_fourier`). For the
  bump with `φ.rIn = 1` and `φ.rOut = 2` this is the closed dyadic annulus
  `2^{j+1} ≤ ‖ξ‖ ≤ 2^{j+2}`.
* **Plane waves.** The plane wave `e_ξ(x) = 𝐞 ⟪x, ξ⟫` with `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`,
  whose spectrum is the single point `ξ` where `ψ_{j+1} = 1`, has norm `2^{(j+1)s}` in
  `B^s_{∞,q}` (`TauCeti.BesovSpace.norm_eq_of_toDistr_eq_fourierInv_delta`); so passing from
  `s = 0` to `s = 1` multiplies its norm by `2^{j+1}`. A plane wave of low frequency,
  `‖ξ‖ ≤ φ.rIn`, has norm `1` for every `s`
  (`TauCeti.BesovSpace.norm_eq_one_of_toDistr_eq_fourierInv_delta_of_norm_le`).
* **Low frequencies.** If the spectrum of `u` lies in the closed ball of radius `ρ ≤ φ.rIn`, where
  `ψ₀ = 1`, then `u` is its own block `Δ₀` and `‖u‖_{B^s_{p,q}} = ‖Δ₀ u‖_p` for every `s` and `q`
  (`TauCeti.BesovSpace.norm_eq_norm_block_zero_of_isVanishingOn`).

The annulus hypotheses ask the Fourier transform to vanish on the open complement of the closed
annulus. The pieces of the neighbouring blocks are supported in closed balls, or outside open
balls, that meet the annulus only on its boundary spheres, and a tempered distribution vanishing
on an open ball vanishes on every test function supported in the closed ball
(`Distribution.TemperedDistribution.isVanishingOn_closedBall_of_isVanishingOn_ball`): such a test
function is the limit in Schwartz space of its dilates, which are supported in the open ball.

The plane waves show that the inhomogeneous Besov norm is not homogeneous under dilation. Since
`e_ξ(2 x) = e_{2ξ}(x)`, a dilation by `2` multiplies the norm of a high-frequency plane wave by
`2^s`, the factor of the homogeneous norm on `L^∞`, while it leaves the norm `1` of a plane wave
with `2 ‖ξ‖ ≤ φ.rIn` unchanged: the low-frequency block `Δ₀` does not rescale.

The vanishing of the blocks away from the annulus is
`TemperedDistribution.littlewoodPaleyBlock_eq_zero_of_isVanishingOn_norm_lt_or_lt_norm`, and the
norms of elements with finitely many blocks are
`TauCeti.BesovSpace.norm_eq_of_block_eq_zero`,
`TauCeti.BesovSpace.norm_rpow_eq_sum_of_block_eq_zero` and
`TauCeti.BesovSpace.norm_eq_sup'_of_block_eq_zero`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.2
  (the Littlewood–Paley decomposition) and Section 2.7 (Besov spaces).
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Real
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Blocks off a dyadic annulus vanish.** If the Fourier transform of `u ∈ B^s_{p,q}` is carried
by the closed annulus `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+n} φ.rIn`, then `Δₖ u = 0` unless `j < k ≤ j + n`. -/
theorem block_eq_zero_of_isVanishingOn_fourier {u : BesovSpace F φ s p q} {j n k : ℕ}
    (hu : Distribution.IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F))
      {ξ | ‖ξ‖ < 2 ^ j * φ.rOut ∨ 2 ^ (j + n) * φ.rIn < ‖ξ‖})
    (hk : k ≤ j ∨ j + n < k) : u.block k = 0 :=
  Lp.toTemperedDistribution_injective <| by
    simp only [coe_block, littlewoodPaleyBlock_eq_zero_of_isVanishingOn_norm_lt_or_lt_norm φ hu hk,
      Lp.toTemperedDistribution_zero]

/-- For a spectrum in the closed annulus `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+2} φ.rIn`, only the blocks
`Δ_{j+1} u` and `Δ_{j+2} u` can be nonzero. -/
private theorem block_eq_zero_of_notMem_pair {u : BesovSpace F φ s p q} {j : ℕ}
    (hu : Distribution.IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F))
      {ξ | ‖ξ‖ < 2 ^ j * φ.rOut ∨ 2 ^ (j + 2) * φ.rIn < ‖ξ‖})
    (k : ℕ) (hk : k ∉ ({j + 1, j + 2} : Finset ℕ)) : u.block k = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact block_eq_zero_of_isVanishingOn_fourier hu (by omega)

variable [Fact (1 ≤ q)]

/-- **A distribution with spectrum in one dyadic annulus is a single block.** If `u ∈ B^s_{p,q}`
is the `Lᵖ` function `f` and its Fourier transform is carried by the closed annulus
`2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, where `ψ_{j+1} = 1`, then `‖u‖ = 2^{(j+1)s} ‖f‖_p`. -/
theorem norm_eq_of_isVanishingOn_fourier {u : BesovSpace F φ s p q}
    {f : Lp F p (volume : Measure E)} (hf : u.toDistr = f) {j : ℕ}
    (hu : Distribution.IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F))
      {ξ | ‖ξ‖ < 2 ^ j * φ.rOut ∨ 2 ^ (j + 1) * φ.rIn < ‖ξ‖}) :
    ‖u‖ = 2 ^ (s * (j + 1 : ℕ)) * ‖f‖ := by
  have h0 (k : ℕ) (hk : k ≠ j + 1) : u.block k = 0 :=
    block_eq_zero_of_isVanishingOn_fourier hu (by omega)
  -- The blocks sum to `u`, and only `Δ_{j+1} u` is nonzero, so `Δ_{j+1} u = u = f`.
  have hblock : u.block (j + 1) = f := Lp.toTemperedDistribution_injective <| by
    have hsum := sum_littlewoodPaleyBlock_eq_self (u := u.toDistr) φ {j + 1} fun k hk ↦ by
      rw [← coe_block, h0 k (Finset.notMem_singleton.1 hk), Lp.toTemperedDistribution_zero]
    rw [Finset.sum_singleton] at hsum
    dsimp only
    rw [coe_block, hsum, hf]
  rw [norm_eq_of_block_eq_zero h0, hblock]

/-- **A distribution with spectrum on a sphere is a single block.** If `u ∈ B^s_{p,q}` is the `Lᵖ`
function `f` and its Fourier transform is carried by the sphere `‖ξ‖ = R`, where
`2^j φ.rOut ≤ R ≤ 2^{j+1} φ.rIn` so that `ψ_{j+1} = 1` there, then `‖u‖ = 2^{(j+1)s} ‖f‖_p`. -/
theorem norm_eq_of_isVanishingOn_fourier_compl_sphere {u : BesovSpace F φ s p q}
    {f : Lp F p (volume : Measure E)} (hf : u.toDistr = f) {j : ℕ} {R : ℝ}
    (hR₁ : 2 ^ j * φ.rOut ≤ R) (hR₂ : R ≤ 2 ^ (j + 1) * φ.rIn)
    (hu : Distribution.IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F)) (Metric.sphere 0 R)ᶜ) :
    ‖u‖ = 2 ^ (s * (j + 1 : ℕ)) * ‖f‖ :=
  norm_eq_of_isVanishingOn_fourier hf <| hu.mono fun ξ hξ ↦ by
    rw [Set.mem_compl_iff, mem_sphere_zero_iff_norm]
    rcases hξ with hξ | hξ <;> [exact (hξ.trans_le hR₁).ne; exact (hR₂.trans_lt hξ).ne']

/-- **A distribution with spectrum in a dyadic annulus has two blocks.** For `q < ∞`, if the
Fourier transform of `u ∈ B^s_{p,q}` is carried by the closed annulus
`2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+2} φ.rIn`, then
`‖u‖^q = (2^{(j+1)s} ‖Δ_{j+1} u‖_p)^q + (2^{(j+2)s} ‖Δ_{j+2} u‖_p)^q`. -/
theorem norm_rpow_eq_add_of_isVanishingOn_fourier (hq : q ≠ ∞) {u : BesovSpace F φ s p q}
    {j : ℕ}
    (hu : Distribution.IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F))
      {ξ | ‖ξ‖ < 2 ^ j * φ.rOut ∨ 2 ^ (j + 2) * φ.rIn < ‖ξ‖}) :
    ‖u‖ ^ q.toReal = (2 ^ (s * (j + 1 : ℕ)) * ‖u.block (j + 1)‖) ^ q.toReal +
      (2 ^ (s * (j + 2 : ℕ)) * ‖u.block (j + 2)‖) ^ q.toReal := by
  rw [norm_rpow_eq_sum_of_block_eq_zero hq (block_eq_zero_of_notMem_pair hu),
    Finset.sum_pair (by omega)]

/-- **A distribution with spectrum in a dyadic annulus has two blocks, `q = ∞`.** If the Fourier
transform of `u ∈ B^s_{p,∞}` is carried by the closed annulus `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+2} φ.rIn`,
then `‖u‖` is the larger of `2^{(j+1)s} ‖Δ_{j+1} u‖_p` and `2^{(j+2)s} ‖Δ_{j+2} u‖_p`. -/
theorem norm_eq_max_of_isVanishingOn_fourier {u : BesovSpace F φ s p ∞} {j : ℕ}
    (hu : Distribution.IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F))
      {ξ | ‖ξ‖ < 2 ^ j * φ.rOut ∨ 2 ^ (j + 2) * φ.rIn < ‖ξ‖}) :
    ‖u‖ = max (2 ^ (s * (j + 1 : ℕ)) * ‖u.block (j + 1)‖)
      (2 ^ (s * (j + 2 : ℕ)) * ‖u.block (j + 2)‖) := by
  rw [norm_eq_sup'_of_block_eq_zero (Finset.insert_nonempty _ _)
      (block_eq_zero_of_notMem_pair hu), Finset.sup'_insert (H := Finset.singleton_nonempty _),
    Finset.sup'_singleton]

/-- **The norm of a plane wave of low frequency.** If `‖ξ‖ ≤ φ.rIn`, then the plane wave
`e_ξ = 𝓕⁻ δ_ξ`, as an element of `B^s_{∞,q}`, has norm `1`, whatever `s`. -/
theorem norm_eq_one_of_toDistr_eq_fourierInv_delta_of_norm_le {u : BesovSpace ℂ φ s ∞ q}
    {ξ : E} (hu : u.toDistr = 𝓕⁻ (delta ξ)) (hξ : ‖ξ‖ ≤ φ.rIn) : ‖u‖ = 1 := by
  have hb := block_eq_ite_of_toDistr_eq_fourierInv_delta_of_norm_le hu hξ
  rw [norm_eq_of_block_eq_zero (m := 0) fun k hk ↦ by simp [hb, hk], hb]
  simp only [↓reduceIte, norm_toLp_fourierChar_inner, CharP.cast_eq_zero, mul_zero,
    Real.rpow_zero, mul_one]

/-- **The Besov norm at low frequencies.** If the Fourier transform of `u ∈ B^s_{p,q}` vanishes
outside the closed ball of radius `ρ ≤ φ.rIn`, then `u` is its own low-frequency block and
`‖u‖ = ‖Δ₀ u‖_p`, whatever `s` and `q`. -/
theorem norm_eq_norm_block_zero_of_isVanishingOn {u : BesovSpace F φ s p q} {ρ : ℝ}
    (hu : Distribution.IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F)) (Metric.closedBall 0 ρ)ᶜ)
    (hρ : ρ ≤ φ.rIn) : ‖u‖ = ‖u.block 0‖ := by
  rw [norm_eq_of_block_eq_zero (m := 0) fun k hk ↦ block_eq_zero_iff.2 <| by
    simp [littlewoodPaleyBlock_eq_ite_of_isVanishingOn φ hu hρ, hk]]
  simp

end TauCeti.BesovSpace
