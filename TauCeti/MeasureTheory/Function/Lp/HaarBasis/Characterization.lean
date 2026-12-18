/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Convergence
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Multiplier
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.PaleyWalsh
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# UMD characterized by the unconditional Haar decomposition

For a real or complex Banach fibre and a finite exponent at least one, the Haar
projections on the unit interval form an unconditional decomposition exactly when the
UMD cube constant is finite. When this holds, the norm of the bilinear multiplier map
from bounded scalar coefficients to operators on Bochner `Lᵖ` is exactly that constant.
The mean component is included, and multipliers may vary within a generation.

The operators are the existing `ProjectionFamily.Unconditional.multiplier`; no new
summation construction is needed. The connection to finite Haar polynomials uses the
coefficient identities, while the converse from unconditional convergence uses uniform
boundedness of the finite projections.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.1–4.2, pp. 273–290.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace TauCeti.unitInterval

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

private theorem haarProjection_phase_sum_ae_eq (s : Finset ℕ)
    (f : Lp E p (volume : Measure I)) (a : ℕ → 𝕜) :
    (∑ k ∈ s, a k • (haarProjectionFamily 𝕜 E p).component k f) =ᵐ[volume]
      fun x ↦ ∑ k ∈ s, haarFun k x • a k • haarCoeff f k := by
  refine (Lp.coeFn_fun_finsetSum s _).trans ?_
  filter_upwards [ae_all_iff.mpr fun k ↦
    Lp.coeFn_smul_ae_eq_of_ae_eq (a k) (haarProjection_ae_eq (𝕜 := 𝕜) k f)] with x hx
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa only [Pi.smul_apply, haarProjectionFamily_component,
      smul_comm (a k) (_ : ℝ)] using hx k

/-- Finite phase bounds on the actual Bochner Haar projections have exactly the
same admissible constants as the Paley–Walsh cube tests. The denominator is the
unweighted sum over the same finite set, including the mean if selected. -/
theorem _root_.TauCeti.UMD.cubeBound_iff_haarProjectionFamily_phase_bound (hp : p ≠ ∞) :
    UMD.CubeBound 𝕜 E p C ↔
      ∀ (s : Finset ℕ) (f : Lp E p (volume : Measure I)) (a : ℕ → 𝕜),
        (∀ k, ‖a k‖ = 1) →
        ‖∑ k ∈ s, a k • (haarProjectionFamily 𝕜 E p).component k f‖ ≤
          C * ‖(haarProjectionFamily 𝕜 E p).partialSum s f‖ := by
  constructor
  · intro hC s f a ha
    have h := hC.eLpNorm_sum_haarFun_smul_le Fact.out hp s (haarCoeff f) a
      (fun k _ ↦ (ha k).le)
    rw [← eLpNorm_congr_ae (haarProjection_phase_sum_ae_eq s f a),
      ← eLpNorm_congr_ae (haarProjectionFamily_partialSum_ae_eq (𝕜 := 𝕜) s f)] at h
    simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (by finiteness) h
  · intro hC
    apply UMD.cubeBound_of_haar_multiplier_bound
    intro s _ v a ha
    have hf : MemLp (fun x : I ↦ ∑ k ∈ s, haarFun k x • v k) p volume :=
      memLp_finsetSum s fun k _ ↦
        (memLp_haarFun ∞ k).smul (memLp_const (p := p) (v k))
    let f := hf.toLp _
    have hfrep : f =ᵐ[volume] fun x ↦ ∑ k ∈ s, haarFun k x • v k := hf.coeFn_toLp
    have hcoeff (k : ℕ) (hk : k ∈ s) : haarCoeff f k = v k := by
      rw [haarCoeff_congr_ae hf.coeFn_toLp,
        haarCoeff_sum s _ (fun j _ ↦
          ((memLp_haarFun 1 j).integrable le_rfl).smul_const _)]
      simp [haarCoeff_haarFun_smul, hk]
    let b : ℕ → 𝕜 := fun k ↦ if k ∈ s then a k else 1
    have hb (k : ℕ) : ‖b k‖ = 1 := by
      dsimp only [b]
      split_ifs with hk <;> simp [ha, hk]
    have hsum : (haarProjectionFamily 𝕜 E p).partialSum s f = f := by
      apply Lp.ext
      filter_upwards [haarProjectionFamily_partialSum_ae_eq (𝕜 := 𝕜) s f, hfrep]
        with x hx hfx
      rw [hx, hfx]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k hk]
    have hphase : (∑ k ∈ s, b k • (haarProjectionFamily 𝕜 E p).component k f) =ᵐ[volume]
        fun x ↦ ∑ k ∈ s, haarFun k x • a k • v k :=
      (haarProjection_phase_sum_ae_eq s f b).trans (.of_forall fun x ↦
        Finset.sum_congr rfl fun k hk ↦ by simp only [b, ite_eq_left hk, hcoeff k hk])
    have h := hC s f b hb
    rw [hsum] at h
    have he := ENNReal.ofReal_le_ofReal h
    simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hphase,
      eLpNorm_congr_ae hfrep] using he

/-- A Banach fibre has finite UMD cube constant exactly when its Haar projections on
the unit interval form an unconditional decomposition of Bochner `Lᵖ`. -/
theorem _root_.TauCeti.UMD.beta_ne_top_iff_haarProjectionFamily_unconditional (hp : p ≠ ∞) :
    UMD.beta 𝕜 E p ≠ ∞ ↔ (haarProjectionFamily 𝕜 E p).Unconditional := by
  constructor
  · intro h
    rw [ProjectionFamily.unconditional_iff]
    intro f
    simpa only [haarProjectionFamily_component] using
      (UMD.cubeBound_beta_toNNReal h).hasSum_haarProjection hp f
  · intro h
    obtain ⟨_, C, hC⟩ :=
      (haarProjectionFamily 𝕜 E p).unconditional_iff_dense_and_phase_bound.mp h
    exact UMD.beta_ne_top_iff.mpr
      ⟨C, (UMD.cubeBound_iff_haarProjectionFamily_phase_bound hp).mpr hC⟩

/-- The norm of the bounded Haar multiplier map and the UMD cube tests have exactly
the same admissible constants. The multiplier acts on arbitrary bounded coefficient
families, rather than only on finite polynomials. -/
theorem _root_.TauCeti.UMD.cubeBound_iff_norm_haarProjectionFamily_multiplier_le
    (hp : p ≠ ∞) (hD : (haarProjectionFamily 𝕜 E p).Unconditional) :
    UMD.CubeBound 𝕜 E p C ↔ ‖hD.multiplier‖ ≤ C :=
  (UMD.cubeBound_iff_haarProjectionFamily_phase_bound hp).trans
    hD.norm_multiplier_le_iff_phase_bound.symm

/-- The extended operator norm of the bilinear Haar multiplier map is exactly the
optimal UMD cube constant, including the zero fibre. -/
theorem enorm_haarProjectionFamily_multiplier (hp : p ≠ ∞)
    (hD : (haarProjectionFamily 𝕜 E p).Unconditional) :
    ‖hD.multiplier‖ₑ = UMD.beta 𝕜 E p := by
  have hfin := (UMD.beta_ne_top_iff_haarProjectionFamily_unconditional hp).mpr hD
  have hbound := (UMD.cubeBound_iff_norm_haarProjectionFamily_multiplier_le hp hD).mp
    (UMD.cubeBound_beta_toNNReal hfin)
  apply le_antisymm
  · rw [← ofReal_norm, ← ENNReal.coe_toNNReal hfin]
    exact ENNReal.ofReal_le_coe.mpr hbound
  · have hC : UMD.CubeBound 𝕜 E p ‖hD.multiplier‖₊ :=
      (UMD.cubeBound_iff_norm_haarProjectionFamily_multiplier_le hp hD).mpr le_rfl
    simpa only [eNorm_eq_nnNorm] using hC.beta_le

end TauCeti.unitInterval
