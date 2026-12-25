/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Applying a continuous linear map to the values of homogeneous Besov distributions

A continuous linear map `L : F →L[ℂ] G` acts on `F`-valued tempered distributions by
`(L u) ψ = L (u ψ)`. It commutes with the homogeneous Littlewood–Paley blocks, so it induces a
bounded linear map `\dot B^s_{p,q}(E, F) →L[ℂ] \dot B^s_{p,q}(E, G)` of norm at most `‖L‖`. This is
the homogeneous counterpart of `TauCeti.BesovSpace.postcomp`.

## Main declarations

* `TemperedDistribution.MemHomogeneousBesov.postcomp`: `L` maps `\dot B^s_{p,q}(E, F)` into
  `\dot B^s_{p,q}(E, G)` at the level of tempered distributions.
* `TauCeti.HomogeneousBesovSpace.postcomp`: the induced operator, with
  `TauCeti.HomogeneousBesovSpace.norm_postcomp_le`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.3
  (homogeneous Besov spaces).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

variable {E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup H]
  [NormedSpace ℂ H] [CompleteSpace H] {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)]

namespace TemperedDistribution

/-- Applying a continuous linear map `L : F →L[ℂ] G` to the values of a tempered distribution in
`\dot B^s_{p,q}(E, F)` produces a tempered distribution in `\dot B^s_{p,q}(E, G)`. -/
theorem MemHomogeneousBesov.postcomp {u : 𝓢'(E, F)} (hu : u.MemHomogeneousBesov φ s p q)
    (L : F →L[ℂ] G) :
    MemHomogeneousBesov φ s p q (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L u : 𝓢'(E, G)) := by
  obtain ⟨f, hf, hmem⟩ := memHomogeneousBesov_iff.1 hu
  refine memHomogeneousBesov_iff.2 ⟨fun j ↦ L.compLp (f j),
    fun j ↦ homogeneousLittlewoodPaleyBlock_postcomp_eq_compLp L (hf j),
    (hmem.const_mul ‖L‖).mono fun j ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity), mul_left_comm]
  gcongr
  exact L.norm_compLp_le (f j)

end TemperedDistribution

namespace TauCeti.HomogeneousBesovSpace

open TemperedDistribution

variable [Fact (1 ≤ q)]

/-- The homogeneous Besov seminorm of `L ∘ u` is at most `‖L‖ ‖u‖`. -/
private theorem norm_postcomp_le_aux (L : F →L[ℂ] G) (u : HomogeneousBesovSpace F φ s p q) :
    ‖(u.memHomogeneousBesov_toDistr.postcomp L).toHomogeneousBesovSpace‖ ≤ ‖L‖ * ‖u‖ := by
  set v := (u.memHomogeneousBesov_toDistr.postcomp L).toHomogeneousBesovSpace
  have hv (j : ℤ) : v.block j = L.compLp (u.block j) := Lp.toTemperedDistribution_injective <| by
    dsimp only
    rw [coe_block, MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace,
      homogeneousLittlewoodPaleyBlock_postcomp_eq_compLp L (u.coe_block j).symm]
  have hle : ‖v.weightedBlocks‖ ≤ ‖((‖L‖ : ℝ) : ℂ) • u.weightedBlocks‖ := by
    refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun j ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Complex.norm_of_nonneg (norm_nonneg L),
      norm_weightedBlocks_apply, norm_weightedBlocks_apply, hv, mul_left_comm]
    gcongr
    exact L.norm_compLp_le _
  rwa [norm_smul, Complex.norm_of_nonneg (norm_nonneg L), norm_weightedBlocks,
    norm_weightedBlocks] at hle

variable (φ s p q) in
/-- The bounded operator `\dot B^s_{p,q}(E, F) →L[ℂ] \dot B^s_{p,q}(E, G)` induced by a continuous
linear map `L : F →L[ℂ] G` on the values. It sends `u` to the distribution `ψ ↦ L (u ψ)`, and has
operator norm at most `‖L‖`. -/
def postcomp (L : F →L[ℂ] G) :
    HomogeneousBesovSpace F φ s p q →L[ℂ] HomogeneousBesovSpace G φ s p q :=
  LinearMap.mkContinuous
    { toFun u := (u.memHomogeneousBesov_toDistr.postcomp L).toHomogeneousBesovSpace
      map_add' u v := ext <| by
        simp only [MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace, toDistr_add, map_add]
      map_smul' c u := ext <| by
        simp only [MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace, toDistr_smul, map_smul,
          RingHom.id_apply] }
    ‖L‖ (norm_postcomp_le_aux L)

@[simp]
theorem toDistr_postcomp (L : F →L[ℂ] G) (u : HomogeneousBesovSpace F φ s p q) :
    (postcomp φ s p q L u).toDistr =
      (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L u.toDistr : 𝓢'(E, G)) :=
  MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace _

theorem toDistr_postcomp_apply (L : F →L[ℂ] G) (u : HomogeneousBesovSpace F φ s p q)
    (ψ : 𝓢(E, ℂ)) : (postcomp φ s p q L u).toDistr ψ = L (u.toDistr ψ) := by
  rw [toDistr_postcomp, PointwiseConvergenceCLM.postcomp_apply_apply]

@[simp]
theorem block_postcomp (L : F →L[ℂ] G) (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (postcomp φ s p q L u).block j = L.compLp (u.block j) :=
  Lp.toTemperedDistribution_injective <|
    (coe_block (postcomp φ s p q L u) j).trans <| by
      rw [toDistr_postcomp]
      exact homogeneousLittlewoodPaleyBlock_postcomp_eq_compLp L (coe_block u j).symm

theorem norm_postcomp_apply_le (L : F →L[ℂ] G) (u : HomogeneousBesovSpace F φ s p q) :
    ‖postcomp φ s p q L u‖ ≤ ‖L‖ * ‖u‖ :=
  norm_postcomp_le_aux L u

theorem norm_postcomp_le (L : F →L[ℂ] G) : ‖postcomp φ s p q L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) (norm_postcomp_apply_le L)

@[simp]
theorem postcomp_id :
    postcomp φ s p q (ContinuousLinearMap.id ℂ F) = ContinuousLinearMap.id ℂ _ := by
  ext u : 1
  refine ext ?_
  ext ψ
  simp only [toDistr_postcomp_apply, ContinuousLinearMap.id_apply]

/-- The operator induced by `0` is `0`. -/
@[simp]
theorem postcomp_zero : postcomp φ s p q (0 : F →L[ℂ] G) = 0 := by
  ext u : 1
  refine ext ?_
  ext ψ
  simp only [toDistr_postcomp_apply, zero_apply, toDistr_zero]

theorem postcomp_add (L M : F →L[ℂ] G) :
    postcomp φ s p q (L + M) = postcomp φ s p q L + postcomp φ s p q M := by
  ext u : 1
  refine ext ?_
  ext ψ
  simp only [toDistr_postcomp_apply, add_apply, toDistr_add]

theorem postcomp_smul (c : ℂ) (L : F →L[ℂ] G) :
    postcomp φ s p q (c • L) = c • postcomp φ s p q L := by
  ext u : 1
  refine ext ?_
  ext ψ
  simp only [toDistr_postcomp_apply, smul_apply, toDistr_smul]

@[simp]
theorem postcomp_postcomp (L₁ : G →L[ℂ] H) (L₂ : F →L[ℂ] G)
    (u : HomogeneousBesovSpace F φ s p q) :
    postcomp φ s p q L₁ (postcomp φ s p q L₂ u) = postcomp φ s p q (L₁.comp L₂) u := by
  refine ext ?_
  ext ψ
  simp only [toDistr_postcomp_apply, ContinuousLinearMap.comp_apply]

theorem postcomp_comp (L₁ : G →L[ℂ] H) (L₂ : F →L[ℂ] G) :
    postcomp φ s p q (L₁.comp L₂) = (postcomp φ s p q L₁).comp (postcomp φ s p q L₂) := by
  ext u : 1
  exact (postcomp_postcomp L₁ L₂ u).symm

end TauCeti.HomogeneousBesovSpace
