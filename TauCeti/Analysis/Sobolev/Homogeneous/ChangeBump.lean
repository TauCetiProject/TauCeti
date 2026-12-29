/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.Realized
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.LowPass
import TauCeti.Analysis.Sobolev.Homogeneous.Besov

/-!
# Change of the bump function in the realised homogeneous Sobolev spaces

Let `\dot W^{s,p}` be the realised homogeneous Sobolev space
(`TauCeti.HomogeneousSobolevSpace F φ s p`) on a real inner product space `E` of dimension `n`,
where `s ∈ ℝ`, `1 ≤ p ≤ ∞` and `φ` is the bump function of the Littlewood–Paley blocks. An element
of `\dot W^{s,p}` for `φ` is one for another bump function `φ'`, with the same Riesz derivative and
the same norm, as soon as it and its Riesz derivative lie in the space `𝓢'_h` of `φ'`. This holds
in two cases.

* **Equal spaces `𝓢'_h`**, for all `s` and `p`
  (`TauCeti.HomogeneousSobolevSpace.bumpEquivOfEq`). This applies to `φ' = φ (2^k ·)`, `k ∈ ℤ`.
* **Low order, `p < ∞`.** If `s < n/p`, where `n/∞ = 0`, then the low-pass truncation `Sₐ u` of
  `u ∈ \dot W^{s,p}` is a bounded function, with `‖Sₐ u‖_∞ ≤ C 2^{a (n/p - s)} ‖u‖`, because this
  holds in `\dot B^s_{p,∞} ⊇ \dot W^{s,p}`
  (`TauCeti.HomogeneousBesovSpace.exists_fourierMultiplierCLM_toDistr_eq_and_norm_le`). So
  `Sₐ u → 0` uniformly as `a → -∞`, and `u` lies in the space `𝓢'_h` of every bump function. So does
  `|D|^s u`, as an `Lᵖ` function with `p < ∞`. Hence `\dot W^{s,p}` does not depend on the bump
  function (`TauCeti.HomogeneousSobolevSpace.bumpEquiv`).

## Main declarations

* `TauCeti.HomogeneousSobolevSpace.exists_fourierMultiplierCLM_toDistr_eq_and_norm_le`: the
  low-pass truncations are bounded, by `C 2^{a (n/p - s)} ‖u‖`, when `s < n/p`.
* `TauCeti.HomogeneousSobolevSpace.toDistr_mem_vanishingAtLowFrequencies_of_lt`: then `u` vanishes
  at low frequencies for every bump function.
* `TauCeti.HomogeneousSobolevSpace.changeBump`: an element of `\dot W^{s,p}` for `φ` as an element
  for `φ'`.
* `TauCeti.HomogeneousSobolevSpace.bumpEquiv` and
  `TauCeti.HomogeneousSobolevSpace.bumpEquivOfEq`: change of the bump function, as linear
  isometric equivalences.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapters 1 and 2.
-/

public section

noncomputable section

open Filter Topology MeasureTheory FourierTransform Distribution Module
open scoped ENNReal SchwartzMap

namespace TauCeti

open TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace HomogeneousSobolevSpace

variable {φ φ' : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Low-pass truncations below the critical order -/

/-- **Low-pass truncations below the critical order.** Let `s < n/p`, where `n` is the dimension
of `E` and `n/∞ = 0`. There is `C` such that for every `u ∈ \dot W^{s,p}` and every `a ∈ ℤ` the
low-pass truncation of `u` at frequency `2^a` is a bounded function, of `L^∞` norm at most
`C 2^{a (n/p - s)} ‖u‖`. In particular the truncations tend to `0` uniformly as `a → -∞`. -/
theorem exists_fourierMultiplierCLM_toDistr_eq_and_norm_le (φ : ContDiffBump (0 : E))
    (hs : s < finrank ℝ E * p.toReal⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : HomogeneousSobolevSpace F φ s p) (a : ℤ),
      ∃ w : Lp F ∞ (volume : Measure E),
        fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u.toDistr = w ∧
          ‖w‖ ≤ C * 2 ^ ((finrank ℝ E * p.toReal⁻¹ - s) * a) * ‖u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_toHomogeneousBesovSpace_le F φ s
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    HomogeneousBesovSpace.exists_fourierMultiplierCLM_toDistr_eq_and_norm_le (F := F) φ hs
  refine ⟨C₂ * C₁, by positivity, fun u a ↦ ?_⟩
  obtain ⟨w, hw, hwn⟩ := hC₂ (toHomogeneousBesovSpace F φ s p u)
    (by simpa only [toDistr_toHomogeneousBesovSpace] using
      u.mem_vanishingAtLowFrequencies_toDistr) a
  rw [toDistr_toHomogeneousBesovSpace] at hw
  refine ⟨w, hw, hwn.trans ((mul_le_mul_of_nonneg_left (hC₁ u) (by positivity)).trans_eq ?_)⟩
  ring

/-- **Below the critical order, `u` vanishes at low frequencies for every bump function.** If
`s < n/p`, where `n` is the dimension of `E` and `n/∞ = 0`, then every `u ∈ \dot W^{s,p}`, for the
bump function `φ`, lies in the space `𝓢'_h` of every bump function `φ'`. -/
theorem toDistr_mem_vanishingAtLowFrequencies_of_lt (hs : s < finrank ℝ E * p.toReal⁻¹)
    (φ' : ContDiffBump (0 : E)) (u : HomogeneousSobolevSpace F φ s p) :
    u.toDistr ∈ vanishingAtLowFrequencies F φ' :=
  u.memHomogeneousBesov_toDistr.mem_vanishingAtLowFrequencies_of_bump (.inl hs)
    u.mem_vanishingAtLowFrequencies_toDistr φ'

/-- **For `p < ∞`, the Riesz derivative vanishes at low frequencies for every bump function.** On a
nontrivial space this holds for every `Lᵖ` function. -/
theorem rieszDeriv_mem_vanishingAtLowFrequencies_of_ne_top (hp : p ≠ ∞)
    (φ' : ContDiffBump (0 : E)) (u : HomogeneousSobolevSpace F φ s p) :
    (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ' := by
  rcases subsingleton_or_nontrivial E
  · rw [vanishingAtLowFrequencies_eq_of_subsingleton φ' φ]
    exact u.mem_vanishingAtLowFrequencies_rieszDeriv
  · exact (mem_vanishingAtLowFrequencies_iff φ').2
      (tendsto_fourierMultiplierCLM_two_zpow_atBot φ' hp _)

/-! ### Change of the bump function -/

/-- An element `u` of `\dot W^{s,p}` for the bump function `φ`, as an element for the bump function
`φ'`, when `u` and `|D|^s u` vanish at low frequencies for `φ'`. The distribution and its Riesz
derivative are unchanged. -/
def changeBump (u : HomogeneousSobolevSpace F φ s p)
    (hu : u.toDistr ∈ vanishingAtLowFrequencies F φ')
    (hu' : (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ') :
    HomogeneousSobolevSpace F φ' s p where
  toDistr := u.toDistr
  mem_vanishingAtLowFrequencies_toDistr := hu
  rieszDeriv := u.rieszDeriv
  mem_vanishingAtLowFrequencies_rieszDeriv := hu'
  homogeneousLittlewoodPaleyBlock_rieszDeriv i := by
    -- Both sides are the limit of `∑ⱼ P'ᵢ (|D|^s Pⱼ u) = ∑ⱼ |D|^s P'ᵢ (Pⱼ u)`.
    have h₁ := ((homogeneousLittlewoodPaleyBlock F φ' i).continuous.tendsto _).comp
      ((mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1
        u.mem_vanishingAtLowFrequencies_rieszDeriv)
    have h₂ := ((rieszDerivBlock F φ' s i).continuous.tendsto _).comp
      ((mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1
        u.mem_vanishingAtLowFrequencies_toDistr)
    refine tendsto_nhds_unique h₁ (h₂.congr fun ab ↦ ?_)
    simp only [Function.comp_apply, map_sum, u.homogeneousLittlewoodPaleyBlock_rieszDeriv,
      homogeneousLittlewoodPaleyBlock_rieszDerivBlock_eq]

@[simp]
theorem toDistr_changeBump (u : HomogeneousSobolevSpace F φ s p)
    (hu : u.toDistr ∈ vanishingAtLowFrequencies F φ')
    (hu' : (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ') :
    (u.changeBump hu hu').toDistr = u.toDistr := (rfl)

@[simp]
theorem rieszDeriv_changeBump (u : HomogeneousSobolevSpace F φ s p)
    (hu : u.toDistr ∈ vanishingAtLowFrequencies F φ')
    (hu' : (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ') :
    (u.changeBump hu hu').rieszDeriv = u.rieszDeriv := (rfl)

/-- Changing the bump function preserves the norm. -/
@[simp]
theorem norm_changeBump (u : HomogeneousSobolevSpace F φ s p)
    (hu : u.toDistr ∈ vanishingAtLowFrequencies F φ')
    (hu' : (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ') :
    ‖u.changeBump hu hu'‖ = ‖u‖ := by
  rw [← norm_rieszDeriv, rieszDeriv_changeBump, norm_rieszDeriv]

/-- The change of bump function as a linear isometric equivalence, when the elements of each of the
two spaces, and their Riesz derivatives, vanish at low frequencies for the other bump function. -/
private def bumpEquivOfForall
    (h : ∀ u : HomogeneousSobolevSpace F φ s p, u.toDistr ∈ vanishingAtLowFrequencies F φ' ∧
      (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ')
    (h' : ∀ u : HomogeneousSobolevSpace F φ' s p, u.toDistr ∈ vanishingAtLowFrequencies F φ ∧
      (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ) :
    HomogeneousSobolevSpace F φ s p ≃ₗᵢ[ℂ] HomogeneousSobolevSpace F φ' s p where
  toFun u := u.changeBump (h u).1 (h u).2
  invFun u := u.changeBump (h' u).1 (h' u).2
  map_add' u v := ext (by simp)
  map_smul' c u := ext (by simp)
  left_inv u := ext (by simp)
  right_inv u := ext (by simp)
  norm_map' u := u.norm_changeBump (h u).1 (h u).2

variable (F s p) in
/-- **Change of bump function for equal spaces `𝓢'_h`.** If `φ` and `φ'` define the same space
`𝓢'_h`, then the spaces `\dot W^{s,p}` built from them consist of the same distributions, with the
same Riesz derivatives and norms. This applies to `φ' = φ (2^k ·)`, by
`TemperedDistribution.vanishingAtLowFrequencies_eq_of_two_zpow_smul`. -/
def bumpEquivOfEq (h : vanishingAtLowFrequencies F φ = vanishingAtLowFrequencies F φ') :
    HomogeneousSobolevSpace F φ s p ≃ₗᵢ[ℂ] HomogeneousSobolevSpace F φ' s p :=
  bumpEquivOfForall
    (fun u ↦ ⟨h ▸ u.mem_vanishingAtLowFrequencies_toDistr,
      h ▸ u.mem_vanishingAtLowFrequencies_rieszDeriv⟩)
    fun u ↦ ⟨h ▸ u.mem_vanishingAtLowFrequencies_toDistr,
      h ▸ u.mem_vanishingAtLowFrequencies_rieszDeriv⟩

@[simp]
theorem toDistr_bumpEquivOfEq
    (h : vanishingAtLowFrequencies F φ = vanishingAtLowFrequencies F φ')
    (u : HomogeneousSobolevSpace F φ s p) : (bumpEquivOfEq F s p h u).toDistr = u.toDistr := (rfl)

@[simp]
theorem rieszDeriv_bumpEquivOfEq
    (h : vanishingAtLowFrequencies F φ = vanishingAtLowFrequencies F φ')
    (u : HomogeneousSobolevSpace F φ s p) :
    (bumpEquivOfEq F s p h u).rieszDeriv = u.rieszDeriv := (rfl)

/-- The inverse of the change of bump function is the change of bump function in the other
direction. -/
@[simp]
theorem bumpEquivOfEq_symm
    (h : vanishingAtLowFrequencies F φ = vanishingAtLowFrequencies F φ') :
    (bumpEquivOfEq F s p h).symm = bumpEquivOfEq F s p h.symm :=
  LinearIsometryEquiv.ext fun u ↦ (LinearIsometryEquiv.symm_apply_eq _).2 (ext (by simp))

variable (F φ φ') in
/-- **`\dot W^{s,p}` does not depend on the bump function, for `p < ∞` and `s < n/p`.** Here `n` is
the dimension of `E`. The spaces built from two bump functions `φ` and `φ'` consist of the same
distributions, with the same Riesz derivatives and norms. -/
def bumpEquiv (hp : p ≠ ∞) (hs : s < finrank ℝ E * p.toReal⁻¹) :
    HomogeneousSobolevSpace F φ s p ≃ₗᵢ[ℂ] HomogeneousSobolevSpace F φ' s p :=
  bumpEquivOfForall
    (fun u ↦ ⟨u.toDistr_mem_vanishingAtLowFrequencies_of_lt hs φ',
      u.rieszDeriv_mem_vanishingAtLowFrequencies_of_ne_top hp φ'⟩)
    fun u ↦ ⟨u.toDistr_mem_vanishingAtLowFrequencies_of_lt hs φ,
      u.rieszDeriv_mem_vanishingAtLowFrequencies_of_ne_top hp φ⟩

@[simp]
theorem toDistr_bumpEquiv (hp : p ≠ ∞) (hs : s < finrank ℝ E * p.toReal⁻¹)
    (u : HomogeneousSobolevSpace F φ s p) :
    (bumpEquiv F φ φ' hp hs u).toDistr = u.toDistr := (rfl)

@[simp]
theorem rieszDeriv_bumpEquiv (hp : p ≠ ∞) (hs : s < finrank ℝ E * p.toReal⁻¹)
    (u : HomogeneousSobolevSpace F φ s p) :
    (bumpEquiv F φ φ' hp hs u).rieszDeriv = u.rieszDeriv := (rfl)

/-- The inverse of the change of bump function is the change of bump function in the other
direction. -/
@[simp]
theorem bumpEquiv_symm (hp : p ≠ ∞) (hs : s < finrank ℝ E * p.toReal⁻¹) :
    (bumpEquiv F φ φ' hp hs).symm = bumpEquiv F φ' φ hp hs :=
  LinearIsometryEquiv.ext fun u ↦ (LinearIsometryEquiv.symm_apply_eq _).2 (ext (by simp))

end HomogeneousSobolevSpace

end TauCeti
