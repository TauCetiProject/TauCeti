/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity
import TauCeti.MeasureTheory.Function.Lp.BochnerDual

/-!
# The bidual norm of a finite coefficient space

Let `a i`, `i ∈ ι`, be finitely many scalar functions in `Lᵖ(μ)`, `1 ≤ p ≤ ∞`. Tuples `x : ι → X`
carry the coefficient norm `TauCeti.jointSumNorm a p μ x = ‖∑ i, a i • x i‖_{Lᵖ(μ; X)}`, and tuples
`f : ι → X⋆` of functionals carry the dual norm `TauCeti.jointDualNorm a p μ f` of the coefficient
functional `x ↦ ∑ i, f i (x i)`. A tuple `z : ι → X⋆⋆` of bidual vectors acts on tuples of
functionals by `f ↦ ∑ i, z i (f i)`. We show that the norm of this action with respect to
`TauCeti.jointDualNorm` is the coefficient norm `TauCeti.jointSumNorm a p μ z` of `z`, computed
in `Lᵖ(μ; X⋆⋆)`. Thus the coefficient norm on `X⋆⋆` is the norm dual to the dual coefficient
norm. When the coordinates have biorthogonal tests, the tuples of functionals with the norm
`TauCeti.jointDualNorm` are the dual of the finite coefficient space
(`TauCeti.BiorthogonalAt.finiteDualEquiv`), so this computes the bidual norm of that space.

Neither biorthogonality, independence nor completeness of `X` is needed, and both endpoint
exponents are included. The norm identity uses σ-finiteness of the measure, through the norming of
`Lᵖ(μ; X⋆⋆)` by simple functions.

## Main results

* `TauCeti.sum_apply_integral_smul`: bidual coefficients paired with the moments of an
  `X⋆`-valued function give the integral pairing with the coefficient sum in `X⋆⋆`.
* `TauCeti.enorm_sum_bidual_apply_le_jointDualNorm_mul_jointSumNorm`: Hölder's inequality for
  this pairing.
* `TauCeti.jointSumNorm_eq_iSup_jointDualNorm_le_one`: the coefficient norm of a bidual tuple is
  the supremum of its pairings with the tuples of functionals of dual norm at most one.

## Implementation notes

For the upper bound on the pairing, the principle of local reflexivity
(`TauCeti.exists_forall_mem_apply_eq_and_norm_sum_smul_le`) replaces the `z i` by vectors of `X`
with the same pairings with the `f i`, distorting the norms of linear combinations by at most
`1 + ε`. The resulting tuple
in `X` has coefficient norm at most `(1 + ε)` times that of `z`, and its pairing with `f` is
bounded by the dual norm. For the lower bound, simple `X⋆`-valued functions norm `Lᵖ(μ; X⋆⋆)`
(`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le`).
The moments `∫ a i • g dμ` of such a test function `g` form a tuple of functionals whose dual
norm is at most `‖g‖_{p'}`, by Hölder's inequality, and whose pairing with `z` is the integral
pairing of `g` with the coefficient sum of `z`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and its proof, pp. 29–33.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {Ω ι 𝕜 X : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {μ : Measure Ω} {p : ℝ≥0∞} [Fintype ι] {a : ι → Ω → 𝕜}

/-- Bidual coefficients paired with the moments `∫ a i • F dμ` of an `X⋆`-valued function `F`
give the integral pairing of `F` with the coefficient sum `∑ i, a i • z i` in `X⋆⋆`. -/
theorem sum_apply_integral_smul [Fact (1 ≤ p)] (ha : ∀ i, MemLp (a i) p μ)
    {F : Ω → StrongDual 𝕜 X} (hF : MemLp F p.conjExponent μ)
    (z : ι → StrongDual 𝕜 (StrongDual 𝕜 X)) :
    ∑ i, z i (∫ ω, a i ω • F ω ∂μ) = ∫ ω, (∑ i, a i ω • z i) (F ω) ∂μ := by
  have hint (i : ι) : Integrable (fun ω ↦ a i ω • F ω) μ := (ha i).integrable_smul hF
  have hpt (ω : Ω) : (∑ i, a i ω • z i) (F ω) = ∑ i, a i ω * z i (F ω) := by simp
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (z i).integral_comp_comm (hint i)]
    simp
  · exact ((z i).integrable_comp (hint i)).congr (ae_of_all _ fun ω ↦ by simp)

/-- **Hölder's inequality for bidual coefficients.** A tuple of functionals of finite dual norm
pairs with a tuple of bidual vectors to at most the product of the dual norm and the coefficient
norm of the bidual tuple. -/
theorem enorm_sum_bidual_apply_le_jointDualNorm_mul_jointSumNorm (ha : ∀ i, MemLp (a i) p μ)
    {f : ι → StrongDual 𝕜 X} (hf : jointDualNorm a p μ f ≠ ∞)
    (z : ι → StrongDual 𝕜 (StrongDual 𝕜 X)) :
    ‖∑ i, z i (f i)‖ₑ ≤ jointDualNorm a p μ f * jointSumNorm a p μ z := by
  set D := jointDualNorm a p μ f
  set J := jointSumNorm a p μ z with hJ_def
  have hJ : J ≠ ∞ := by
    rw [hJ_def, jointSumNorm_def]
    exact (memLp_sum_smul_const ha z).eLpNorm_ne_top
  -- Local reflexivity moves the bidual coefficients into `X` with distortion `1 + ε`, keeping
  -- their pairings with the functionals `f i`.
  have key (ε : ℝ) (hε : 0 < ε) : ‖∑ i, z i (f i)‖ₑ ≤ ENNReal.ofReal (1 + ε) * (D * J) := by
    have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
    obtain ⟨x, hxG, hx⟩ :=
      exists_forall_mem_apply_eq_and_norm_sum_smul_le z (Submodule.span 𝕜 (Set.range f)) hε
    have hfx : ∑ i, f i (x i) = ∑ i, z i (f i) :=
      Finset.sum_congr rfl fun i _ ↦ hxG i (f i) (Submodule.subset_span ⟨i, rfl⟩)
    have hxJ : jointSumNorm a p μ x ≤ ENNReal.ofReal (1 + ε) * J := by
      rw [hJ_def, jointSumNorm_def, jointSumNorm_def]
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (memLp_sum_smul_const ha _).aestronglyMeasurable (ae_of_all _ fun ω ↦ (hx _).2) p
    rw [← hfx]
    calc ‖∑ i, f i (x i)‖ₑ ≤ D * jointSumNorm a p μ x :=
          enorm_sum_apply_le_jointDualNorm_mul_jointSumNorm hf
            (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ) hxJ)
      _ ≤ D * (ENNReal.ofReal (1 + ε) * J) := by gcongr
      _ = ENNReal.ofReal (1 + ε) * (D * J) := by ring
  -- Let the distortion tend to zero.
  rcases eq_or_ne (D * J) ∞ with h | h
  · exact h ▸ le_top
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + ε) * (D * J)) (𝓝[>] 0) (𝓝 (D * J)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + ε)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun ε : ℝ ↦ ENNReal.ofReal (1 + ε) :=
        ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id :
          Continuous fun ε : ℝ ↦ 1 + ε)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr h)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- **The coefficient norm of a bidual tuple is a bidual norm.** For scalar coordinates
`a i ∈ Lᵖ(μ)`, `1 ≤ p ≤ ∞`, on a σ-finite measure space, the coefficient norm
`‖∑ i, a i • z i‖_{Lᵖ(μ; X⋆⋆)}` of a tuple `z` of bidual vectors is the supremum of
`‖∑ i, z i (f i)‖` over the tuples `f` of functionals with `TauCeti.jointDualNorm a p μ f ≤ 1`. -/
theorem jointSumNorm_eq_iSup_jointDualNorm_le_one [Fact (1 ≤ p)] [SigmaFinite μ]
    (ha : ∀ i, MemLp (a i) p μ) (z : ι → StrongDual 𝕜 (StrongDual 𝕜 X)) :
    jointSumNorm a p μ z =
      ⨆ (f : ι → StrongDual 𝕜 X) (_ : jointDualNorm a p μ f ≤ 1), ‖∑ i, z i (f i)‖ₑ := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ ?_)
  · -- Simple `X⋆`-valued functions norm the coefficient sum; their moments are admissible tuples.
    set S := ⨆ (f : ι → StrongDual 𝕜 X) (_ : jointDualNorm a p μ f ≤ 1), ‖∑ i, z i (f i)‖ₑ
    rw [jointSumNorm_def]
    refine (memLp_sum_smul_const ha z).aestronglyMeasurable
      |>.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p.conjExponent)
        fun g hg ↦ ?_
    have hgm : MemLp g p.conjExponent μ := by
      rcases eq_or_ne p.conjExponent ∞ with h | h
      · exact h ▸ g.memLp_top μ
      · exact (SimpleFunc.memLp_iff_integrable h).2 hg
    set c := eLpNorm g p.conjExponent μ
    have hc : c ≠ ∞ := hgm.eLpNorm_ne_top
    rcases eq_or_ne c 0 with h0 | h0
    · -- A test function of norm zero pairs to zero, by Hölder's inequality.
      refine (enorm_integral_clm_apply_le (p := p) (q := p.conjExponent)).trans ?_
      exact (mul_eq_zero_of_right _ h0).le.trans zero_le
    -- Normalize the test function to have norm one in `L^{p'}(μ; X⋆)`.
    obtain ⟨r, hr_def⟩ : ∃ r : 𝕜, r = ((c.toReal⁻¹ : ℝ) : 𝕜) := ⟨_, rfl⟩
    have hr : ‖r‖ₑ = c⁻¹ := by
      rw [hr_def, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 hc), ENNReal.ofReal_toReal hc]
    have hrg : MemLp (r • (g : Ω → StrongDual 𝕜 X)) p.conjExponent μ := hgm.const_smul r
    have hf : jointDualNorm a p μ (fun i ↦ ∫ ω, a i ω • (r • (g : Ω → StrongDual 𝕜 X)) ω ∂μ) ≤ 1 :=
      (jointDualNorm_le_eLpNorm ha hrg fun i ↦ rfl).trans_eq
        ((eLpNorm_const_smul r _ _ _).trans (by rw [hr, ENNReal.inv_mul_cancel h0 hc]))
    have h := le_iSup₂ (f := fun (f : ι → StrongDual 𝕜 X) (_ : jointDualNorm a p μ f ≤ 1) ↦
      ‖∑ i, z i (f i)‖ₑ) _ hf
    rw [sum_apply_integral_smul ha hrg z] at h
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, integral_const_mul, eNorm_mul, hr] at h
    calc _ = c * (c⁻¹ * ‖∫ ω, (∑ i, a i ω • z i) (g ω) ∂μ‖ₑ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hc, one_mul]
      _ ≤ c * S := by gcongr
      _ = S * c := mul_comm _ _
  · calc ‖∑ i, z i (f i)‖ₑ ≤ jointDualNorm a p μ f * jointSumNorm a p μ z :=
          enorm_sum_bidual_apply_le_jointDualNorm_mul_jointSumNorm ha
            (ne_top_of_le_ne_top ENNReal.one_ne_top hf) z
      _ ≤ jointSumNorm a p μ z := mul_le_of_le_one_left' hf

end TauCeti
