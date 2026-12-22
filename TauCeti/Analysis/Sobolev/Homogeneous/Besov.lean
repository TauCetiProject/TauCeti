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
import TauCeti.Analysis.Fourier.LittlewoodPaley.L2SquareFunction
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.RieszDeriv
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.Sobolev.Homogeneous.Complete
import TauCeti.MeasureTheory.Function.Lp.Norm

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
  uniformly, so `|D|^s u ∈ Lᵖ` lies in `\dot B^0_{p,∞}`, and `Pⱼ u = |D|^{-s} Pⱼ (|D|^s u)`.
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

/-- If the Riesz derivative of `u ∈ \dot W^{s,p}` lies in `\dot B^0_{p,q}`, then `u` lies in
`\dot B^s_{p,q}`, with a bound depending only on `φ` and `s`. -/
private theorem exists_toDistr_eq_and_norm_le_of_toDistr_eq_rieszDeriv (φ : ContDiffBump (0 : E))
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : HomogeneousSobolevSpace F φ s p) (g : HomogeneousBesovSpace F φ 0 p q),
      g.toDistr = u.rieszDeriv →
        ∃ v : HomogeneousBesovSpace F φ s p q, v.toDistr = u.toDistr ∧ ‖v‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC, h⟩ := HomogeneousBesovSpace.exists_toDistr_eq_and_norm_le_of_rieszDerivBlock F φ
    (s := 0) (t := -s) (s' := s) (by ring)
  refine ⟨C, hC, fun u g hg ↦ h g u.toDistr fun j ↦ ?_⟩
  rw [hg]
  exact (rieszDerivBlock_neg_eq_homogeneousLittlewoodPaleyBlock φ
    u.homogeneousLittlewoodPaleyBlock_rieszDeriv j).symm

/-- `Lᵖ ⊆ \dot B^0_{p,∞}`, with a bound depending only on `φ`: the blocks are bounded on `Lᵖ`
uniformly. -/
private theorem exists_toDistr_eq_toTemperedDistribution_and_norm_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F p (volume : Measure E)),
      ∃ v : HomogeneousBesovSpace F φ 0 p ∞, v.toDistr = f ∧ ‖v‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  refine ⟨max C 0, le_max_right _ _, fun {p} _ f ↦ ?_⟩
  choose g hg hgn using fun j ↦ hC j f
  have hle (j : ℤ) : 2 ^ ((0 : ℝ) * j) * ‖g j‖ ≤ max C 0 * ‖f‖ := by
    rw [zero_mul, Real.rpow_zero, one_mul]
    exact (hgn j).trans (by gcongr; exact le_max_left C 0)
  have hmem : (f : 𝓢'(E, F)).MemHomogeneousBesov φ 0 p ∞ := memHomogeneousBesov_iff.2 ⟨g, hg,
    memℓp_infty_iff.2 ⟨max C 0 * ‖f‖, by
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle j⟩⟩
  refine ⟨hmem.toHomogeneousBesovSpace, hmem.toDistr_toHomogeneousBesovSpace, ?_⟩
  rw [HomogeneousBesovSpace.norm_eq_ciSup]
  refine ciSup_le fun j ↦ ?_
  have hj : hmem.toHomogeneousBesovSpace.block j = g j :=
    Lp.toTemperedDistribution_injective <| by
      simp only [HomogeneousBesovSpace.coe_block,
        MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace, hg j]
  rw [hj]
  exact hle j

/-! ### The inclusion in `\dot B^s_{p,∞}` -/

private theorem exists_toDistr_eq_and_norm_le_top (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : HomogeneousSobolevSpace F φ s p),
      ∃ v : HomogeneousBesovSpace F φ s p ∞, v.toDistr = u.toDistr ∧ ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_toDistr_eq_and_norm_le_of_toDistr_eq_rieszDeriv (F := F) φ s
  obtain ⟨C₂, hC₂, h₂⟩ := exists_toDistr_eq_toTemperedDistribution_and_norm_le (F := F) φ
  refine ⟨C₁ * C₂, by positivity, fun u ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := h₂ u.rieszDeriv
  obtain ⟨v, hv, hvn⟩ := h₁ u g hg
  refine ⟨v, hv, hvn.trans ?_⟩
  rw [mul_assoc, ← norm_rieszDeriv]
  gcongr

/-- **`\dot W^{s,p} ⊆ \dot B^s_{p,∞}`.** Every element of `\dot W^{s,p}`, for real `s` and
`1 ≤ p ≤ ∞`, lies in the homogeneous Besov space `\dot B^s_{p,∞}`. The bounded inclusion is
`TauCeti.HomogeneousSobolevSpace.toHomogeneousBesovSpace`. -/
theorem memHomogeneousBesov_toDistr (u : HomogeneousSobolevSpace F φ s p) :
    u.toDistr.MemHomogeneousBesov φ s p ∞ := by
  obtain ⟨C, -, h⟩ := exists_toDistr_eq_and_norm_le_top (F := F) φ s
  obtain ⟨v, hv, -⟩ := h u
  exact hv ▸ HomogeneousBesovSpace.memHomogeneousBesov_toDistr v

variable (F φ s p) in
/-- **The bounded inclusion `\dot W^{s,p} ⊆ \dot B^s_{p,∞}`**, for real `s` and `1 ≤ p ≤ ∞`. -/
def toHomogeneousBesovSpace :
    HomogeneousSobolevSpace F φ s p →L[ℂ] HomogeneousBesovSpace F φ s p ∞ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := u.memHomogeneousBesov_toDistr.toHomogeneousBesovSpace
      map_add' _ _ := HomogeneousBesovSpace.ext <| by
        simp only [HomogeneousBesovSpace.toDistr_add,
          MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace, toDistr_add]
      map_smul' _ _ := HomogeneousBesovSpace.ext <| by
        simp only [HomogeneousBesovSpace.toDistr_smul, RingHom.id_apply,
          MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace, toDistr_smul] } <| by
    obtain ⟨C, -, h⟩ := exists_toDistr_eq_and_norm_le_top (F := F) φ s
    refine ⟨C, fun u ↦ ?_⟩
    obtain ⟨v, hv, hvn⟩ := h u
    rwa [HomogeneousBesovSpace.ext (hv.trans
      u.memHomogeneousBesov_toDistr.toDistr_toHomogeneousBesovSpace.symm)] at hvn

@[simp]
theorem toDistr_toHomogeneousBesovSpace (u : HomogeneousSobolevSpace F φ s p) :
    (toHomogeneousBesovSpace F φ s p u).toDistr = u.toDistr :=
  u.memHomogeneousBesov_toDistr.toDistr_toHomogeneousBesovSpace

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
  letI h := (exists_toDistr_eq_realization_and_norm_le (F := F) φ s).choose_spec.2 (p := p) hs
  LinearMap.mkContinuous
    { toFun u := (h u).choose
      map_add' u v := ext <| by
        rw [toDistr_add, (h (u + v)).choose_spec.1, (h u).choose_spec.1, (h v).choose_spec.1,
          map_add]
      map_smul' c u := ext <| by
        rw [toDistr_smul, (h (c • u)).choose_spec.1, (h u).choose_spec.1, map_smul,
          RingHom.id_apply] }
    _ fun u ↦ (h u).choose_spec.2

@[simp]
theorem toDistr_ofHomogeneousBesovSpace (hs : HomogeneousBesovSpace.RealizationCondition E s p 1)
    (u : HomogeneousBesovSpace F φ s p 1) :
    (ofHomogeneousBesovSpace hs u).toDistr = HomogeneousBesovSpace.realization hs u :=
  ((exists_toDistr_eq_realization_and_norm_le (F := F) φ s).choose_spec.2 hs u).choose_spec.1

/-! ### `\dot W^{s,2} = \dot B^s_{2,2}` -/

section Hilbert

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem le_sqrt_mul_of_sq_le {a b : ℝ} (hb : 0 ≤ b) {N : ℕ} (h : a ^ 2 ≤ N * b ^ 2) :
    a ≤ √N * b := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt N.cast_nonneg]

/-- `L² ⊆ \dot B^0_{2,2}`, with a bound depending only on `φ`, by Plancherel's theorem. -/
private theorem exists_toDistr_eq_toTemperedDistribution_and_norm_le_two
    (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp G 2 (volume : Measure E),
      ∃ v : HomogeneousBesovSpace G φ 0 2 2, v.toDistr = f ∧ ‖v‖ ≤ C * ‖f‖ := by
  obtain ⟨L, hL⟩ := φ.exists_sum_sq_littlewoodPaley_le
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  refine ⟨√L, Real.sqrt_nonneg _, fun f ↦ ?_⟩
  have hsum := φ.hasSum_norm_fourierMultiplierCLM_littlewoodPaley_sq hm f
  have hblock (j : ℤ) := homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hm j) f
  have hmem : (f : 𝓢'(E, G)).MemHomogeneousBesov φ 0 2 2 := memHomogeneousBesov_iff.2 ⟨_, hblock,
    (memℓp_gen_iff (by simp)).2 (by simpa using hsum.summable)⟩
  refine ⟨hmem.toHomogeneousBesovSpace, hmem.toDistr_toHomogeneousBesovSpace, ?_⟩
  have hj (j : ℤ) : hmem.toHomogeneousBesovSpace.block j = Lp.fourierMultiplierCLM G (m j) f :=
    HomogeneousBesovSpace.block_eq_fourierMultiplierCLM hmem.toDistr_toHomogeneousBesovSpace (hm j)
  refine le_sqrt_mul_of_sq_le (norm_nonneg _) ?_
  have hnorm := lp.norm_rpow_eq_tsum (by simp) hmem.toHomogeneousBesovSpace.weightedBlocks
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, HomogeneousBesovSpace.norm_weightedBlocks,
    HomogeneousBesovSpace.norm_weightedBlocks_apply, zero_mul, Real.rpow_zero, one_mul, hj] at hnorm
  rw [hnorm, hsum.tsum_eq, ← Lp.norm_fourier_eq f, Lp.norm_sq_eq_integral_of_ae_eq .rfl,
    ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ξ ↦ ?_) ?_ (.of_forall fun ξ ↦ ?_)
  · exact mul_nonneg ((φ.hasSum_sq_littlewoodPaley ξ).nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  · exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
      (Lp.memLp _)).const_mul _
  · dsimp only
    gcongr
    exact hasSum_le_of_sum_le (φ.hasSum_sq_littlewoodPaley ξ) fun t ↦ hL t ξ

/-- `\dot W^{s,2} ⊆ \dot B^s_{2,2}` for every real `s`. -/
private theorem exists_toDistr_eq_and_norm_le_two (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, ∀ u : HomogeneousSobolevSpace G φ s 2,
      ∃ v : HomogeneousBesovSpace G φ s 2 2, v.toDistr = u.toDistr ∧ ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_toDistr_eq_and_norm_le_of_toDistr_eq_rieszDeriv (F := G) φ s
  obtain ⟨C₂, -, h₂⟩ := exists_toDistr_eq_toTemperedDistribution_and_norm_le_two (G := G) φ
  refine ⟨C₁ * C₂, fun u ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := h₂ u.rieszDeriv
  obtain ⟨v, hv, hvn⟩ := h₁ u g hg
  refine ⟨v, hv, hvn.trans ?_⟩
  rw [mul_assoc, ← norm_rieszDeriv]
  gcongr

/-- **`\dot W^{s,2} ⊆ \dot B^s_{2,2}`** for every real `s`, for functions with values in a Hilbert
space. The bounded inclusion is `TauCeti.HomogeneousSobolevSpace.toHomogeneousBesovSpaceTwo`. -/
theorem memHomogeneousBesov_toDistr_two (u : HomogeneousSobolevSpace G φ s 2) :
    u.toDistr.MemHomogeneousBesov φ s 2 2 := by
  obtain ⟨C, h⟩ := exists_toDistr_eq_and_norm_le_two (G := G) φ s
  obtain ⟨v, hv, -⟩ := h u
  exact hv ▸ HomogeneousBesovSpace.memHomogeneousBesov_toDistr v

variable (φ s G) in
/-- **The bounded inclusion `\dot W^{s,2} ⊆ \dot B^s_{2,2}`** for every real `s`, for functions with
values in a Hilbert space. For `s < n / 2` it is an isomorphism onto the separation quotient
(`TauCeti.HomogeneousSobolevSpace.equivHomogeneousBesovSpace`). -/
def toHomogeneousBesovSpaceTwo :
    HomogeneousSobolevSpace G φ s 2 →L[ℂ] HomogeneousBesovSpace G φ s 2 2 :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := u.memHomogeneousBesov_toDistr_two.toHomogeneousBesovSpace
      map_add' _ _ := HomogeneousBesovSpace.ext <| by
        simp only [HomogeneousBesovSpace.toDistr_add,
          MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace, toDistr_add]
      map_smul' _ _ := HomogeneousBesovSpace.ext <| by
        simp only [HomogeneousBesovSpace.toDistr_smul, RingHom.id_apply,
          MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace, toDistr_smul] } <| by
    obtain ⟨C, h⟩ := exists_toDistr_eq_and_norm_le_two (G := G) φ s
    refine ⟨C, fun u ↦ ?_⟩
    obtain ⟨v, hv, hvn⟩ := h u
    rwa [HomogeneousBesovSpace.ext (hv.trans
      u.memHomogeneousBesov_toDistr_two.toDistr_toHomogeneousBesovSpace.symm)] at hvn

@[simp]
theorem toDistr_toHomogeneousBesovSpaceTwo (u : HomogeneousSobolevSpace G φ s 2) :
    (toHomogeneousBesovSpaceTwo φ s G u).toDistr = u.toDistr :=
  u.memHomogeneousBesov_toDistr_two.toDistr_toHomogeneousBesovSpace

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

/-- **Almost orthogonal series.** If `⟪vⱼ, vₖ⟫ = 0` for `j + N ≤ k` and `∑ⱼ ‖vⱼ‖² < ∞`, then `∑ⱼ vⱼ`
converges, with `‖∑ⱼ vⱼ‖² ≤ N ∑ⱼ ‖vⱼ‖²`. -/
private theorem exists_hasSum_and_norm_sq_le_of_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : ℤ → H} {N : ℕ}
    (hv : ∀ j k : ℤ, j + N ≤ k → ⟪v j, v k⟫_ℂ = 0) (hsum : Summable fun j ↦ ‖v j‖ ^ 2) :
    ∃ y, HasSum v y ∧ ‖y‖ ^ 2 ≤ N * ∑' j, ‖v j‖ ^ 2 := by
  have hle (t : Finset ℤ) : ‖∑ j ∈ t, v j‖ ^ 2 ≤ N * ∑ j ∈ t, ‖v j‖ ^ 2 :=
    norm_sum_sq_le_mul_sum_norm_sq_of_inner_eq_zero (𝕜 := ℂ) fun j _ k _ ↦ hv j k
  have hvsum : Summable v := by
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    obtain ⟨t, ht⟩ := summable_iff_vanishing_norm.1 hsum (ε ^ 2 / (N + 1)) (by positivity)
    refine ⟨t, fun t' ht' ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ((hle t').trans_lt ?_)⟩
    have h := (Real.le_norm_self _).trans_lt (ht t' ht')
    rw [lt_div_iff₀ (by positivity)] at h
    have h0 : 0 ≤ ∑ j ∈ t', ‖v j‖ ^ 2 := by positivity
    linarith
  refine ⟨_, hvsum.hasSum, le_of_tendsto ((hvsum.hasSum.norm).pow 2) (.of_forall fun t ↦ ?_)⟩
  exact (hle t).trans (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum t fun _ _ ↦ sq_nonneg _)
    N.cast_nonneg)

private theorem exists_toDistr_eq_realization_and_norm_le_two (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, ∀ (hs : HomogeneousBesovSpace.RealizationCondition E s 2 2)
      (u : HomogeneousBesovSpace G φ s 2 2), ∃ w : HomogeneousSobolevSpace G φ s 2,
        w.toDistr = HomogeneousBesovSpace.realization hs u ∧ ‖w‖ ≤ C * ‖u‖ := by
  obtain ⟨C, -, h⟩ := exists_lp_eq_rieszDerivBlock_and_forall_hasSum (F := G) φ s
  obtain ⟨N, hN⟩ := exists_inner_eq_zero_of_eq_rieszDerivBlock (G := G) φ
  refine ⟨√N * C, fun hs u ↦ ?_⟩
  obtain ⟨f, hfn, hfu, hf⟩ := h hs u
  have hnorm := lp.norm_rpow_eq_tsum (by simp) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at hnorm
  obtain ⟨y, hy, hyn⟩ := exists_hasSum_and_norm_sq_le_of_inner_eq_zero (hN s u.toDistr f hfu)
    (by simpa using (memℓp_gen_iff (by simp)).1 f.memℓp)
  obtain ⟨w, hw, hwg⟩ := hf y hy
  refine ⟨w, hw, ?_⟩
  rw [← norm_rieszDeriv, hwg, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hfn (Real.sqrt_nonneg _))
  rw [← hnorm] at hyn
  exact le_sqrt_mul_of_sq_le (norm_nonneg _) hyn

/-- **The bounded inclusion `\dot B^s_{2,2} ⊆ \dot W^{s,2}`** for `s < n / 2`, where `n` is the
dimension of `E`, and functions with values in a Hilbert space: a Besov class is sent to its
realisation `∑ⱼ Pⱼ u` in `𝓢'_h`, whose Riesz derivative is the almost orthogonal series
`∑ⱼ |D|^s Pⱼ u` in `L²`. -/
def ofHomogeneousBesovSpaceTwo (hs : HomogeneousBesovSpace.RealizationCondition E s 2 2) :
    HomogeneousBesovSpace G φ s 2 2 →L[ℂ] HomogeneousSobolevSpace G φ s 2 :=
  letI h := (exists_toDistr_eq_realization_and_norm_le_two (G := G) φ s).choose_spec hs
  LinearMap.mkContinuous
    { toFun u := (h u).choose
      map_add' u v := ext <| by
        rw [toDistr_add, (h (u + v)).choose_spec.1, (h u).choose_spec.1, (h v).choose_spec.1,
          map_add]
      map_smul' c u := ext <| by
        rw [toDistr_smul, (h (c • u)).choose_spec.1, (h u).choose_spec.1, map_smul,
          RingHom.id_apply] }
    _ fun u ↦ (h u).choose_spec.2

@[simp]
theorem toDistr_ofHomogeneousBesovSpaceTwo
    (hs : HomogeneousBesovSpace.RealizationCondition E s 2 2)
    (u : HomogeneousBesovSpace G φ s 2 2) :
    (ofHomogeneousBesovSpaceTwo hs u).toDistr = HomogeneousBesovSpace.realization hs u :=
  ((exists_toDistr_eq_realization_and_norm_le_two (G := G) φ s).choose_spec hs u).choose_spec.1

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
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        SeparationQuotient.liftCLM_mk, ContinuousLinearMap.comp_apply,
        SeparationQuotient.mkCLM_apply, SeparationQuotient.mk_eq_mk,
        ← HomogeneousBesovSpace.realization_eq_realization_iff hs,
        HomogeneousBesovSpace.realization_eq_toDistr hs _ (by
          rw [toDistr_toHomogeneousBesovSpaceTwo, toDistr_ofHomogeneousBesovSpaceTwo]
          exact HomogeneousBesovSpace.realization_mem hs u),
        toDistr_toHomogeneousBesovSpaceTwo, toDistr_ofHomogeneousBesovSpaceTwo])
    (ContinuousLinearMap.ext fun u ↦ ext <| by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, SeparationQuotient.mkCLM_apply,
        SeparationQuotient.liftCLM_mk, toDistr_ofHomogeneousBesovSpaceTwo,
        HomogeneousBesovSpace.realization_eq_toDistr hs _ (by
          rw [toDistr_toHomogeneousBesovSpaceTwo]
          exact u.mem_vanishingAtLowFrequencies_toDistr), toDistr_toHomogeneousBesovSpaceTwo])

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
