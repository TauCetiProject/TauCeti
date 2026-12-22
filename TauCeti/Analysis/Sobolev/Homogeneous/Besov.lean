/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Realization
public import TauCeti.Analysis.Sobolev.Homogeneous.Realized
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.RieszDeriv
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.Normed.Operator.CodRestrict

/-!
# The realised homogeneous Sobolev spaces between homogeneous Besov spaces

Let `n` be the dimension of `E`. This file compares the realised homogeneous Sobolev space
`\dot W^{s,p}` (`TauCeti.HomogeneousSobolevSpace`) with the homogeneous Besov spaces
(`TauCeti.HomogeneousBesovSpace`) of the same order and integrability:

`\dot B^s_{p,1} ⊆ \dot W^{s,p} ⊆ \dot B^s_{p,∞}`,

with bounded inclusions, and `\dot W^{s,2} = \dot B^s_{2,2}` with equivalent norms for functions
with values in a Hilbert space.

* **`\dot W^{s,p} ⊆ \dot B^s_{p,∞}`** for every real `s` and `1 ≤ p ≤ ∞`
  (`TauCeti.HomogeneousSobolevSpace.toHomogeneousBesovSpace`). The blocks are bounded on `Lᵖ`
  uniformly, so `|D|^s u ∈ Lᵖ` lies in `\dot B^0_{p,∞}`
  (`TauCeti.HomogeneousBesovSpace.exists_toDistr_eq_toTemperedDistribution_and_norm_le`), and
  `Pⱼ u = |D|^{-s} Pⱼ (|D|^s u)`.
* **`\dot B^s_{p,1} ⊆ \dot W^{s,p}`** for `s ≤ n / p`
  (`TauCeti.HomogeneousSobolevSpace.ofHomogeneousBesovSpace`). A class in the Besov space is
  represented by its realisation `∑ⱼ Pⱼ u ∈ 𝓢'_h` (`TauCeti.HomogeneousBesovSpace.realization`), and
  the series `∑ⱼ |D|^s Pⱼ u` converges absolutely in `Lᵖ` to its Riesz derivative.
* **`\dot W^{s,2} = \dot B^s_{2,2}`** for `s < n / 2`
  (`TauCeti.HomogeneousSobolevSpace.equivHomogeneousBesovSpace`). By Plancherel's theorem
  `∑ⱼ ‖Pⱼ g‖₂² ≤ C ‖g‖₂²`, which gives the inclusion of `\dot W^{s,2}` in `\dot B^s_{2,2}` for every
  `s`. Conversely the pieces `|D|^s Pⱼ u` are almost orthogonal in `L²`, so their series converges
  when the squares of their norms are summable. The homogeneous Besov seminorm vanishes on
  distributions with spectrum at the origin, so the equivalence is with the separation quotient.

In each case the element of `\dot W^{s,p}` attached to a Besov class is its realisation, and an
element of `\dot W^{s,p}` is sent to the class of its own distribution.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.3
  (homogeneous Besov spaces and their comparison with `Lᵖ` and with homogeneous Sobolev spaces).
-/

public section

noncomputable section

open MeasureTheory Distribution Filter Topology TemperedDistribution
open scoped ENNReal SchwartzMap InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.HomogeneousSobolevSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-! ### From Besov bounds on the Riesz derivative to Besov bounds -/

/-- If the Riesz derivative of `u ∈ \dot W^{s,p}` lies in `\dot B^0_{p,q}` with seminorm at most
`K ‖u‖`, then `u` lies in `\dot B^s_{p,q}` with seminorm at most `C K ‖u‖`, where `C` depends only
on `φ` and `s`. -/
private theorem exists_toDistr_eq_and_norm_le_of_rieszDeriv (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {K : ℝ}
      (u : HomogeneousSobolevSpace F φ s p),
      (∃ g : HomogeneousBesovSpace F φ 0 p q, g.toDistr = u.rieszDeriv ∧
        ‖g‖ ≤ K * ‖u.rieszDeriv‖) →
        ∃ v : HomogeneousBesovSpace F φ s p q, v.toDistr = u.toDistr ∧ ‖v‖ ≤ C * K * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := HomogeneousBesovSpace.exists_toDistr_eq_and_norm_le_of_rieszDerivBlock F φ
    (s := 0) (t := -s) (s' := s) (by ring)
  refine ⟨C, hC, fun u ⟨g, hg, hgn⟩ ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := h g u.toDistr fun j ↦ by
    rw [hg]
    exact (rieszDerivBlock_neg_eq_homogeneousLittlewoodPaleyBlock φ
      u.homogeneousLittlewoodPaleyBlock_rieszDeriv j).symm
  refine ⟨v, hv, hvn.trans ?_⟩
  rw [mul_assoc, ← norm_rieszDeriv]
  gcongr

/-! ### The inclusion in `\dot B^s_{p,∞}` -/

/-- `\dot W^{s,p} ⊆ \dot B^s_{p,∞}`, with a bound uniform in `p`. -/
private theorem exists_toDistr_eq_and_norm_le_top (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : HomogeneousSobolevSpace F φ s p),
      ∃ v : HomogeneousBesovSpace F φ s p ∞, v.toDistr = u.toDistr ∧ ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_toDistr_eq_and_norm_le_of_rieszDeriv (F := F) φ s
  obtain ⟨C₂, hC₂, h₂⟩ :=
    HomogeneousBesovSpace.exists_toDistr_eq_toTemperedDistribution_and_norm_le F φ
  exact ⟨C₁ * C₂, by positivity, fun u ↦ h₁ u (h₂ u.rieszDeriv)⟩

variable (F φ s p) in
/-- **The bounded inclusion `\dot W^{s,p} ⊆ \dot B^s_{p,∞}`**, for real `s` and `1 ≤ p ≤ ∞`. -/
def toHomogeneousBesovSpace :
    HomogeneousSobolevSpace F φ s p →L[ℂ] HomogeneousBesovSpace F φ s p ∞ :=
  (toDistrₗ F φ s p).mkContinuousCodRestrictOfInjective (HomogeneousBesovSpace.toDistrₗ F φ s p ∞)
    HomogeneousBesovSpace.toDistrₗ_injective <| by
      obtain ⟨C, -, h⟩ := exists_toDistr_eq_and_norm_le_top (F := F) φ s
      exact ⟨C, by simpa only [toDistrₗ_apply, HomogeneousBesovSpace.toDistrₗ_apply] using h⟩

@[simp]
theorem toDistr_toHomogeneousBesovSpace (u : HomogeneousSobolevSpace F φ s p) :
    (toHomogeneousBesovSpace F φ s p u).toDistr = u.toDistr :=
  (HomogeneousBesovSpace.toDistrₗ_apply _).symm.trans <|
    (LinearMap.apply_mkContinuousCodRestrictOfInjective _ _ _ _ u).trans (toDistrₗ_apply u)

/-- **`\dot W^{s,p} ⊆ \dot B^s_{p,∞}`.** Every element of `\dot W^{s,p}`, for real `s` and
`1 ≤ p ≤ ∞`, lies in the homogeneous Besov space `\dot B^s_{p,∞}`. The bounded inclusion is
`TauCeti.HomogeneousSobolevSpace.toHomogeneousBesovSpace`. -/
theorem memHomogeneousBesov_toDistr (u : HomogeneousSobolevSpace F φ s p) :
    u.toDistr.MemHomogeneousBesov φ s p ∞ :=
  toDistr_toHomogeneousBesovSpace u ▸ HomogeneousBesovSpace.memHomogeneousBesov_toDistr _

variable (F φ s) in
/-- The norm of the inclusion `\dot W^{s,p} ⊆ \dot B^s_{p,∞}` is bounded uniformly in `p`. -/
theorem exists_norm_toHomogeneousBesovSpace_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : HomogeneousSobolevSpace F φ s p),
      ‖toHomogeneousBesovSpace F φ s p u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_toDistr_eq_and_norm_le_top (F := F) φ s
  refine ⟨C, hC, fun {p} _ u ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := h u
  rwa [← HomogeneousBesovSpace.ext (hv.trans (toDistr_toHomogeneousBesovSpace u).symm)]

/-! ### Summing the Riesz derivatives of the blocks -/

/-- **The Riesz derivative as a series.** Let `v ∈ 𝓢'_h`, and suppose the pieces `|D|^s Pⱼ v` are
`Lᵖ` functions `fⱼ` whose series converges unconditionally in `Lᵖ` to `g`. Then `v` is an element of
`\dot W^{s,p}` with Riesz derivative `g`. -/
theorem exists_toDistr_eq_and_rieszDeriv_eq_of_hasSum {v : 𝓢'(E, F)}
    (hv : v ∈ vanishingAtLowFrequencies F φ) {f : ℤ → Lp F p (volume : Measure E)}
    (hf : ∀ j, rieszDerivBlock F φ s j v = f j) {g : Lp F p (volume : Measure E)}
    (hg : HasSum f g) :
    ∃ u : HomogeneousSobolevSpace F φ s p, u.toDistr = v ∧ u.rieszDeriv = g := by
  have hgmem : g ∈ vanishingAtLowFrequenciesLp F φ p :=
    (isClosed_vanishingAtLowFrequenciesLp φ).mem_of_tendsto hg <| .of_forall fun t ↦
      sum_mem fun j _ ↦ by
        rw [mem_vanishingAtLowFrequenciesLp, ← hf j]
        exact rieszDerivBlock_mem_vanishingAtLowFrequencies φ s j v
  refine ⟨⟨v, hv, g, (mem_vanishingAtLowFrequenciesLp φ).1 hgmem, fun i ↦ ?_⟩, rfl, rfl⟩
  -- `Pᵢ g = ∑ⱼ Pᵢ (|D|^s Pⱼ v) = ∑ⱼ |D|^s Pᵢ (Pⱼ v) = |D|^s Pᵢ v`.
  refine (hg.map (homogeneousLittlewoodPaleyBlock F φ i ∘L Lp.toTemperedDistributionCLM F volume p)
    (ContinuousLinearMap.continuous _)).unique ?_
  refine (hasSum_rieszDerivBlock_homogeneousLittlewoodPaleyBlock φ s i v).congr_fun fun j ↦ ?_
  rw [Function.comp_apply, ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply,
    ← hf, ← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm,
    rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq]

/-- **Summing the Riesz derivatives of the blocks of a Besov class.** For a Besov class
`u ∈ \dot B^s_{p,q}` below the critical regularity, the pieces `|D|^s Pⱼ u` form an `ℓ^q` sequence
`f` of `Lᵖ` functions of norm at most `C ‖u‖`. If its series converges in `Lᵖ` to `g`, then the
realisation of `u` is an element of `\dot W^{s,p}` with Riesz derivative `g`. -/
private theorem exists_lp_eq_rieszDerivBlock_and_forall_hasSum (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (hs : HomogeneousBesovSpace.RealizationCondition E s p q)
      (u : HomogeneousBesovSpace F φ s p q),
      ∃ f : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q, ‖f‖ ≤ C * ‖u‖ ∧
        (∀ j, (f j : 𝓢'(E, F)) = rieszDerivBlock F φ s j u.toDistr) ∧
        ∀ g, HasSum (fun j ↦ f j) g → ∃ w : HomogeneousSobolevSpace F φ s p,
          w.toDistr = HomogeneousBesovSpace.realization hs u ∧ w.rieszDeriv = g := by
  obtain ⟨C, hC, h⟩ := HomogeneousBesovSpace.exists_lp_eq_rieszDerivBlock_and_norm_le F φ s s
  refine ⟨C, hC, fun hs u ↦ ?_⟩
  obtain ⟨f, hf, hfn⟩ := h u
  simp only [sub_self, zero_mul, Real.rpow_zero, Complex.ofReal_one, one_smul] at hf
  refine ⟨f, hfn, hf, fun g hg ↦ exists_toDistr_eq_and_rieszDeriv_eq_of_hasSum
    (HomogeneousBesovSpace.realization_mem hs u) (fun j ↦ ?_) hg⟩
  -- The Riesz derivatives of the blocks do not see the difference of `u` and its realisation.
  rw [hf]
  refine (hasSum_rieszDerivBlock_homogeneousLittlewoodPaleyBlock φ s j _).unique ?_
  simpa only [homogeneousLittlewoodPaleyBlock_eq_of_isVanishingOn_fourier_sub φ
    (HomogeneousBesovSpace.isVanishingOn_fourier_toDistr_sub_realization hs u)] using
      hasSum_rieszDerivBlock_homogeneousLittlewoodPaleyBlock φ s j u.toDistr

/-! ### The inclusion of `\dot B^s_{p,1}` -/

private theorem exists_toDistr_eq_realization_and_norm_le (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)]
      (hs : HomogeneousBesovSpace.RealizationCondition E s p 1)
      (u : HomogeneousBesovSpace F φ s p 1), ∃ w : HomogeneousSobolevSpace F φ s p,
        w.toDistr = HomogeneousBesovSpace.realization hs u ∧ ‖w‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_lp_eq_rieszDerivBlock_and_forall_hasSum (F := F) φ s
  refine ⟨C, hC, fun hs u ↦ ?_⟩
  obtain ⟨f, hfn, -, hf⟩ := h hs u
  have hsum : Summable fun j ↦ ‖f j‖ := by simpa using (memℓp_gen_iff (by simp)).1 f.memℓp
  obtain ⟨w, hw, hwg⟩ := hf _ hsum.of_norm.hasSum
  refine ⟨w, hw, ?_⟩
  rw [← norm_rieszDeriv, hwg]
  refine (norm_tsum_le_tsum_norm hsum).trans (le_of_eq_of_le ?_ hfn)
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp

/-- **The bounded inclusion `\dot B^s_{p,1} ⊆ \dot W^{s,p}`** for `s ≤ n / p`, where `n` is the
dimension of `E` and `1/∞ = 0`: a Besov class is sent to its realisation `∑ⱼ Pⱼ u` in `𝓢'_h`, whose
Riesz derivative is the absolutely convergent series `∑ⱼ |D|^s Pⱼ u` in `Lᵖ`. -/
def ofHomogeneousBesovSpace (hs : HomogeneousBesovSpace.RealizationCondition E s p 1) :
    HomogeneousBesovSpace F φ s p 1 →L[ℂ] HomogeneousSobolevSpace F φ s p :=
  (HomogeneousBesovSpace.realization hs).mkContinuousCodRestrictOfInjective (toDistrₗ F φ s p)
    toDistrₗ_injective <| by
      obtain ⟨C, -, h⟩ := exists_toDistr_eq_realization_and_norm_le (F := F) φ s
      exact ⟨C, by simpa only [toDistrₗ_apply] using h hs⟩

@[simp]
theorem toDistr_ofHomogeneousBesovSpace (hs : HomogeneousBesovSpace.RealizationCondition E s p 1)
    (u : HomogeneousBesovSpace F φ s p 1) :
    (ofHomogeneousBesovSpace hs u).toDistr = HomogeneousBesovSpace.realization hs u :=
  (toDistrₗ_apply _).symm.trans (LinearMap.apply_mkContinuousCodRestrictOfInjective _ _ _ _ u)

/-! ### `\dot W^{s,2} = \dot B^s_{2,2}` -/

section Hilbert

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- `\dot W^{s,2} ⊆ \dot B^s_{2,2}` for every real `s`. -/
private theorem exists_toDistr_eq_and_norm_le_two (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, ∀ u : HomogeneousSobolevSpace G φ s 2,
      ∃ v : HomogeneousBesovSpace G φ s 2 2, v.toDistr = u.toDistr ∧ ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨C₁, -, h₁⟩ := exists_toDistr_eq_and_norm_le_of_rieszDeriv (F := G) φ s
  obtain ⟨C₂, -, h₂⟩ :=
    HomogeneousBesovSpace.exists_toDistr_eq_toTemperedDistribution_and_norm_le_two G φ
  exact ⟨C₁ * C₂, fun u ↦ h₁ u (h₂ u.rieszDeriv)⟩

variable (φ s G) in
/-- **The bounded inclusion `\dot W^{s,2} ⊆ \dot B^s_{2,2}`** for every real `s`, for functions with
values in a Hilbert space. For `s < n / 2` it is an isomorphism onto the separation quotient
(`TauCeti.HomogeneousSobolevSpace.equivHomogeneousBesovSpace`). -/
def toHomogeneousBesovSpaceTwo :
    HomogeneousSobolevSpace G φ s 2 →L[ℂ] HomogeneousBesovSpace G φ s 2 2 :=
  (toDistrₗ G φ s 2).mkContinuousCodRestrictOfInjective (HomogeneousBesovSpace.toDistrₗ G φ s 2 2)
    HomogeneousBesovSpace.toDistrₗ_injective <| by
      simpa only [toDistrₗ_apply, HomogeneousBesovSpace.toDistrₗ_apply] using
        exists_toDistr_eq_and_norm_le_two φ s

@[simp]
theorem toDistr_toHomogeneousBesovSpaceTwo (u : HomogeneousSobolevSpace G φ s 2) :
    (toHomogeneousBesovSpaceTwo φ s G u).toDistr = u.toDistr :=
  (HomogeneousBesovSpace.toDistrₗ_apply _).symm.trans <|
    (LinearMap.apply_mkContinuousCodRestrictOfInjective _ _ _ _ u).trans (toDistrₗ_apply u)

/-- **`\dot W^{s,2} ⊆ \dot B^s_{2,2}`** for every real `s`, for functions with values in a Hilbert
space. The bounded inclusion is `TauCeti.HomogeneousSobolevSpace.toHomogeneousBesovSpaceTwo`. -/
theorem memHomogeneousBesov_toDistr_two (u : HomogeneousSobolevSpace G φ s 2) :
    u.toDistr.MemHomogeneousBesov φ s 2 2 :=
  toDistr_toHomogeneousBesovSpaceTwo u ▸ HomogeneousBesovSpace.memHomogeneousBesov_toDistr _

/-- **The pieces `|D|^s Pⱼ u` are almost orthogonal in `L²`.** There is `N`, depending only on `φ`,
such that `⟪|D|^s Pⱼ u, |D|^s Pₖ u⟫ = 0` whenever `j + N ≤ k` and the pieces are `L²` functions. -/
private theorem exists_inner_eq_zero_of_eq_rieszDerivBlock (φ : ContDiffBump (0 : E)) :
    ∃ N : ℕ, ∀ (s : ℝ) (u : 𝓢'(E, G)) (f : ℤ → Lp G 2 (volume : Measure E)),
      (∀ j, (f j : 𝓢'(E, G)) = rieszDerivBlock G φ s j u) →
        ∀ j k : ℤ, j + N ≤ k → ⟪f j, f k⟫_ℂ = 0 := by
  obtain ⟨L, hL⟩ := exists_rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq_zero (F := G) φ
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  have hstar (j : ℤ) : star (m j) = m j := Lp.ext <| by
    filter_upwards [Lp.coeFn_star (m j), hm j] with ξ h₁ h₂
    rw [h₁, Pi.star_apply, h₂, Complex.star_def, Complex.conj_ofReal]
  refine ⟨2 * L, fun s u f hf j k hjk ↦ ?_⟩
  -- The block `Pᵢ` of the piece of index `l` is `|D|^s Pₗ (Pᵢ u)`.
  have hblock (i l : ℤ) : (Lp.fourierMultiplierCLM G (m i) (f l) : 𝓢'(E, G)) =
      rieszDerivBlock G φ s l (homogeneousLittlewoodPaleyBlock G φ i u) := by
    rw [← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hm i), hf,
      rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm]
  -- So the piece of index `j` is the sum of its blocks `Pᵢ` with `|i - j| < L`.
  have hsum : f j = ∑ i ∈ Finset.Ioo (j - L) (j + L), Lp.fourierMultiplierCLM G (m i) (f j) := by
    refine Lp.toTemperedDistribution_injective ?_
    dsimp only
    rw [Lp.toTemperedDistribution_sum, hf]
    simp_rw [hblock]
    exact (hasSum_rieszDerivBlock_homogeneousLittlewoodPaleyBlock φ s j u).unique
      (hasSum_sum_of_ne_finset_zero fun i hi ↦ hL s j i hi u)
  rw [hsum, sum_inner]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have h0 : Lp.fourierMultiplierCLM G (m i) (f k) = 0 := by
    refine Lp.toTemperedDistribution_injective ?_
    dsimp only
    rw [hblock, Lp.toTemperedDistribution_zero]
    refine hL s k i (fun hi' ↦ ?_) u
    rw [Finset.mem_Ioo] at hi hi'
    push_cast at hjk
    omega
  rw [← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_fourierMultiplierCLM, hstar, h0,
    inner_zero_right]

/-- `\dot B^s_{2,2} ⊆ \dot W^{s,2}` for `s < n / 2`, through the realisation of Besov classes. -/
private theorem exists_toDistr_eq_realization_and_norm_le_two (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, ∀ (hs : HomogeneousBesovSpace.RealizationCondition E s 2 2)
      (u : HomogeneousBesovSpace G φ s 2 2), ∃ w : HomogeneousSobolevSpace G φ s 2,
        w.toDistr = HomogeneousBesovSpace.realization hs u ∧ ‖w‖ ≤ C * ‖u‖ := by
  obtain ⟨C, -, h⟩ := exists_lp_eq_rieszDerivBlock_and_forall_hasSum (F := G) φ s
  obtain ⟨N, hN⟩ := exists_inner_eq_zero_of_eq_rieszDerivBlock (G := G) φ
  refine ⟨√N * C, fun hs u ↦ ?_⟩
  obtain ⟨f, hfn, hfu, hf⟩ := h hs u
  have hnorm : ‖f‖ ^ 2 = ∑' j, ‖f j‖ ^ 2 := by simpa using lp.norm_rpow_eq_tsum (by simp) f
  have hsq : Summable fun j ↦ ‖f j‖ ^ 2 := by simpa using (memℓp_gen_iff (by simp)).1 f.memℓp
  -- The pieces are almost orthogonal, so their series converges with a bound in `ℓ²`.
  have horth := hN s u.toDistr f hfu
  obtain ⟨w, hw, hwg⟩ := hf _ (summable_of_inner_eq_zero horth hsq).hasSum
  refine ⟨w, hw, ?_⟩
  have hle : ‖w‖ ≤ √N * ‖f‖ := by
    rw [← norm_rieszDeriv, hwg, ← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul N.cast_nonneg,
      hnorm]
    exact Real.le_sqrt_of_sq_le (norm_tsum_sq_le_mul_tsum_norm_sq_of_inner_eq_zero horth hsq)
  calc ‖w‖ ≤ √N * ‖f‖ := hle
    _ ≤ √N * (C * ‖u‖) := by gcongr
    _ = √N * C * ‖u‖ := (mul_assoc _ _ _).symm

/-- **The bounded inclusion `\dot B^s_{2,2} ⊆ \dot W^{s,2}`** for `s < n / 2`, where `n` is the
dimension of `E`, and functions with values in a Hilbert space: a Besov class is sent to its
realisation `∑ⱼ Pⱼ u` in `𝓢'_h`, whose Riesz derivative is the almost orthogonal series
`∑ⱼ |D|^s Pⱼ u` in `L²`. -/
def ofHomogeneousBesovSpaceTwo (hs : HomogeneousBesovSpace.RealizationCondition E s 2 2) :
    HomogeneousBesovSpace G φ s 2 2 →L[ℂ] HomogeneousSobolevSpace G φ s 2 :=
  (HomogeneousBesovSpace.realization hs).mkContinuousCodRestrictOfInjective (toDistrₗ G φ s 2)
    toDistrₗ_injective <| by
      obtain ⟨C, h⟩ := exists_toDistr_eq_realization_and_norm_le_two (G := G) φ s
      exact ⟨C, by simpa only [toDistrₗ_apply] using h hs⟩

@[simp]
theorem toDistr_ofHomogeneousBesovSpaceTwo
    (hs : HomogeneousBesovSpace.RealizationCondition E s 2 2)
    (u : HomogeneousBesovSpace G φ s 2 2) :
    (ofHomogeneousBesovSpaceTwo hs u).toDistr = HomogeneousBesovSpace.realization hs u :=
  (toDistrₗ_apply _).symm.trans (LinearMap.apply_mkContinuousCodRestrictOfInjective _ _ _ _ u)

/-- The realisation of a class in `\dot B^s_{2,2}`, as an element of `\dot W^{s,2}`, represents the
same class. -/
private theorem mk_toHomogeneousBesovSpaceTwo_ofHomogeneousBesovSpaceTwo
    (hs : HomogeneousBesovSpace.RealizationCondition E s 2 2)
    (u : HomogeneousBesovSpace G φ s 2 2) :
    SeparationQuotient.mk (toHomogeneousBesovSpaceTwo φ s G (ofHomogeneousBesovSpaceTwo hs u)) =
      SeparationQuotient.mk u := by
  rw [SeparationQuotient.mk_eq_mk, ← HomogeneousBesovSpace.realization_eq_realization_iff hs,
    HomogeneousBesovSpace.realization_eq_toDistr hs]
  · simp only [toDistr_toHomogeneousBesovSpaceTwo, toDistr_ofHomogeneousBesovSpaceTwo]
  · simp only [toDistr_toHomogeneousBesovSpaceTwo, toDistr_ofHomogeneousBesovSpaceTwo,
      HomogeneousBesovSpace.realization_mem]

/-- An element of `\dot W^{s,2}` is the realisation of its own Besov class. -/
private theorem ofHomogeneousBesovSpaceTwo_toHomogeneousBesovSpaceTwo
    (hs : HomogeneousBesovSpace.RealizationCondition E s 2 2)
    (u : HomogeneousSobolevSpace G φ s 2) :
    ofHomogeneousBesovSpaceTwo hs (toHomogeneousBesovSpaceTwo φ s G u) = u := by
  refine ext ?_
  rw [toDistr_ofHomogeneousBesovSpaceTwo, HomogeneousBesovSpace.realization_eq_toDistr hs,
    toDistr_toHomogeneousBesovSpaceTwo]
  rw [toDistr_toHomogeneousBesovSpaceTwo]
  exact u.mem_vanishingAtLowFrequencies_toDistr

/-- **`\dot W^{s,2} = \dot B^s_{2,2}` with equivalent norms**, for `s < n / 2`, where `n` is the
dimension of `E`, and functions with values in a Hilbert space. An element of `\dot W^{s,2}` is sent
to the class of its distribution, and the class of `u ∈ \dot B^s_{2,2}` to the realisation of `u`.
Classes are taken modulo distributions with spectrum at the origin, on which the Besov seminorm
vanishes. -/
def equivHomogeneousBesovSpace (hs : HomogeneousBesovSpace.RealizationCondition E s 2 2) :
    HomogeneousSobolevSpace G φ s 2 ≃L[ℂ]
      SeparationQuotient (HomogeneousBesovSpace G φ s 2 2) :=
  .ofContinuousLinearMap
    (SeparationQuotient.mkCLM ℂ (HomogeneousBesovSpace G φ s 2 2) ∘L
      toHomogeneousBesovSpaceTwo φ s G)
    (SeparationQuotient.liftCLM (ofHomogeneousBesovSpaceTwo hs) fun u v huv ↦ ext <| by
      rw [toDistr_ofHomogeneousBesovSpaceTwo, toDistr_ofHomogeneousBesovSpaceTwo]
      exact (HomogeneousBesovSpace.realization_eq_realization_iff hs u v).2 huv)
    (ContinuousLinearMap.ext fun x ↦ by
      obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        SeparationQuotient.liftCLM_mk, SeparationQuotient.mkCLM_apply,
        mk_toHomogeneousBesovSpaceTwo_ofHomogeneousBesovSpaceTwo])
    (ContinuousLinearMap.ext fun u ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        SeparationQuotient.mkCLM_apply, SeparationQuotient.liftCLM_mk,
        ofHomogeneousBesovSpaceTwo_toHomogeneousBesovSpaceTwo])

@[simp]
theorem equivHomogeneousBesovSpace_apply
    (hs : HomogeneousBesovSpace.RealizationCondition E s 2 2)
    (u : HomogeneousSobolevSpace G φ s 2) :
    equivHomogeneousBesovSpace hs u =
      SeparationQuotient.mk (toHomogeneousBesovSpaceTwo φ s G u) := (rfl)

@[simp]
theorem toDistr_equivHomogeneousBesovSpace_symm_mk
    (hs : HomogeneousBesovSpace.RealizationCondition E s 2 2)
    (u : HomogeneousBesovSpace G φ s 2 2) :
    ((equivHomogeneousBesovSpace hs).symm (SeparationQuotient.mk u)).toDistr =
      HomogeneousBesovSpace.realization hs u :=
  toDistr_ofHomogeneousBesovSpaceTwo hs u

end Hilbert

end TauCeti.HomogeneousSobolevSpace
