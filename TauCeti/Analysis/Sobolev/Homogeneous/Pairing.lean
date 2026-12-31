/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Conjugation
public import TauCeti.Analysis.Sobolev.Homogeneous.Realized
import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.LpReconstruction

/-!
# The pairing of the homogeneous Sobolev spaces `\dot H^s` and `\dot H^{-s}`

Let `G` be a complex Hilbert space and let `\dot H^s(E; G) = \dot W^{s,2}(E; G)` be the realised
homogeneous Sobolev space (`TauCeti.HomogeneousSobolevSpace G φ s 2`), with norm `‖|D|^s u‖_{L²}`.
The sesquilinear pairing of `u ∈ \dot H^s` with `F ∈ \dot H^{-s}` is

`⟪u, F⟫ = ∫ ⟪(|D|^s u) x, (|D|^{-s} F) x⟫ dx`.

This file proves that it extends the pairing of distributions with test functions: if `u` is the
Schwartz function `x ↦ ψ x • v`, then `⟪u, F⟫ = ⟪v, F (conj ψ)⟫`, for every real `s`
(`TauCeti.HomogeneousSobolevSpace.inner_rieszDeriv_eq_inner_toDistr_apply`).

For the proof, write `F = ∑ⱼ Pⱼ F` with `Pⱼ F = |D|^s Pⱼ (|D|^{-s} F)`. The operators `|D|^s Pⱼ` are
symmetric on `L²` (`TemperedDistribution.inner_eq_inner_of_eq_rieszDerivBlock`), so the pairing of
`u` with `Pⱼ F` is `⟪Pⱼ |D|^s u, |D|^{-s} F⟫`, and the blocks of `|D|^s u ∈ L²` sum to it in `L²`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 1
  (homogeneous Sobolev spaces).
-/

public section

noncomputable section

open Filter MeasureTheory TemperedDistribution Topology
open scoped ENNReal InnerProductSpace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

namespace TauCeti.HomogeneousSobolevSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ}

/-- **The pairing of `\dot H^s` and `\dot H^{-s}` is that of distributions with functions.** If
`u ∈ \dot H^s` is the Schwartz function `x ↦ ψ x • v`, then for every `F ∈ \dot H^{-s}`
`∫ ⟪|D|^s u, |D|^{-s} F⟫ = ⟪v, F (conj ψ)⟫`. -/
theorem inner_rieszDeriv_eq_inner_toDistr_apply {u : HomogeneousSobolevSpace G φ s 2}
    {ψ : 𝓢(E, ℂ)} {v : G} (hu : u.toDistr = (ψ.postcompCLM (.toSpanSingleton ℂ v)).toLp 2 volume)
    (F : HomogeneousSobolevSpace G φ (-s) 2) :
    ⟪u.rieszDeriv, F.rieszDeriv⟫_ℂ = ⟪v, F.toDistr (SchwartzMap.conjCLM ψ)⟫_ℂ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have hF : F = 0 := ext <| eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ
      F.mem_vanishingAtLowFrequencies_toDistr (zero_mem _) fun j ↦ by
        have h0 : (fun ξ : E ↦ (φ.littlewoodPaley j ξ : ℂ)) = fun _ ↦ 0 := funext fun ξ ↦ by
          rw [Subsingleton.elim ξ 0, φ.littlewoodPaley_apply_zero, Complex.ofReal_zero]
        rw [homogeneousLittlewoodPaleyBlock_apply, h0, fourierMultiplierCLM_const]
        simp
    simp [hF]
  obtain ⟨C, hC⟩ := exists_rieszDerivBlock_eq_and_norm_le (F := G) φ s
  -- `a j` is the block `Pⱼ F`, and `b j` is the block `Pⱼ` of `|D|^s u`.
  choose a ha _ using fun j : ℤ ↦ hC j F.rieszDeriv
  choose b hb _ using fun j : ℤ ↦ hC j ((ψ.postcompCLM (.toSpanSingleton ℂ v)).toLp 2 volume)
  have hF (j : ℤ) : homogeneousLittlewoodPaleyBlock G φ j F.toDistr = a j := by
    rw [homogeneousLittlewoodPaleyBlock_toDistr, neg_neg, ha]
  have hterm (j : ℤ) : ⟪b j, F.rieszDeriv⟫_ℂ =
      ⟪v, homogeneousLittlewoodPaleyBlock G φ j F.toDistr (SchwartzMap.conjCLM ψ)⟫_ℂ := by
    rw [inner_eq_inner_of_eq_rieszDerivBlock (hb j).symm (ha j).symm,
      SchwartzMap.inner_toLp_postcompCLM_toSpanSingleton, hF]
  have hleft : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.Ioc (-(M : ℤ)) M, ⟪b j, F.rieszDeriv⟫_ℂ) atTop
      (𝓝 ⟪u.rieszDeriv, F.rieszDeriv⟫_ℂ) := by
    simp only [← sum_inner]
    exact (tendsto_sum_Ioc_of_homogeneousLittlewoodPaleyBlock_eq φ ENNReal.one_lt_two
      ENNReal.ofNat_ne_top fun j ↦ by
        rw [u.homogeneousLittlewoodPaleyBlock_rieszDeriv, hu, hb]).inner tendsto_const_nhds
  refine tendsto_nhds_unique hleft ?_
  have hsum := ((mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1
    F.mem_vanishingAtLowFrequencies_toDistr).comp
      ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).prodMk
        (tendsto_natCast_atTop_atTop (R := ℤ)))
  have happ := ((continuous_const (y := v)).inner (𝕜 := ℂ)
    (PointwiseConvergenceCLM.evalCLM (.id ℂ) G (SchwartzMap.conjCLM ψ)).continuous).tendsto
      F.toDistr
      |>.comp hsum
  refine happ.congr fun M ↦ ?_
  simp only [hterm, Function.comp_apply]
  rw [map_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ rfl

end TauCeti.HomogeneousSobolevSpace
