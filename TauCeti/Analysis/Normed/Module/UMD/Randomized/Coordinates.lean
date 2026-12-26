/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Stein
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Constants
public import TauCeti.Analysis.Normed.Module.SteinConstant
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField

/-!
# Coordinate Stein estimates for sign-invariant families

For a finite family of vectors whose scalar combinations have sign-invariant norms,
conditioning the scalar coefficients along an increasing filtration costs at most an
upper randomized UMD bound. The estimate retains the same constant, over both real
and complex scalars. No basis or spanning assumption is needed on the family.

The relative conditional-expectation formulation allows infinite measures and
coefficients in any finite `Lᵖ`, `p ≥ 1`. On probability spaces it gives the coordinate
Stein estimate from `L∞` to `L¹`. Applying it to distinct coordinates of a
1-unconditional family, in any prescribed order, bounds every coordinate Stein test. Hence the
Stein constant `TauCeti.steinConstant` of such a family is at most the optimal upper randomized
constant `TauCeti.UMD.betaRandom` at every finite exponent `p ≥ 1`.

The randomized estimate is
`TauCeti.UMD.RandomBound.rademacherELpNorm_le_of_isRelativeCondExp`.
Sign invariance identifies each of its randomized seminorms with its ordinary one.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Proposition 3.4 and equation (9).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 315–317.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {p : ℝ≥0∞} {C : ℝ≥0}

section FiniteFamily

variable {n : ℕ} (x : Fin n → E)
  (hx : ∀ (c : Fin n → 𝕜) (ε : Fin n → ℤˣ),
    ‖∑ i, ε i • c i • x i‖ = ‖∑ i, c i • x i‖)

include hx

/-- Conditioning the scalar coefficients of a sign-invariant finite family costs at most
the upper randomized UMD bound. Relative conditional expectations permit infinite measures;
only the conditioning levels must be sigma-finite. -/
theorem RandomBound.eLpNorm_sum_smul_le_of_isRelativeCondExp [SigmaFiniteFiltration μ F]
    (hC : RandomBound E true p C) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {a b : Fin n → Ω → 𝕜} (ha : ∀ i, MemLp (a i) p μ)
    (hb : ∀ i, IsRelativeCondExp (F.le i.val) μ (a i) (b i)) :
    eLpNorm (fun ω ↦ ∑ i, b i ω • x i) p μ ≤
      C * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p μ := by
  have hmem {c : Fin n → Ω → 𝕜} (hc : ∀ i, MemLp (c i) p μ) (i : Fin n) :
      MemLp (fun ω ↦ c i ω • x i) p μ :=
    (hc i).smul (memLp_top_const (x i))
  have hnorm {c : Fin n → Ω → 𝕜} (hc : ∀ i, MemLp (c i) p μ) :
      rademacherELpNorm (fun i ω ↦ c i ω • x i) p μ =
        eLpNorm (fun ω ↦ ∑ i, c i ω • x i) p μ := by
    have heq (ε : Fin n → ℤˣ) :
        eLpNorm (fun ω ↦ ∑ i, ε i • c i ω • x i) p μ =
          eLpNorm (fun ω ↦ ∑ i, c i ω • x i) p μ :=
      eLpNorm_congr_norm_ae
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          (hmem hc i).aestronglyMeasurable.const_smul (ε i))
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          (hmem hc i).aestronglyMeasurable)
        (.of_forall fun ω ↦ hx (fun i ↦ c i ω) ε)
    rw [rademacherELpNorm_def]
    simp only [heq]
    simp [eLpNorm_const, (zero_lt_one.trans_le hp).ne']
  have hb' (i : Fin n) : IsRelativeCondExp (F.le i.val) μ
      (fun ω ↦ a i ω • x i) (fun ω ↦ b i ω • x i) :=
    (hb i).clm_apply_of_forall ((ha i).sigmaIntegrable _ hp)
      (v := fun _ ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).restrictScalars ℝ)
      (fun _ ↦ stronglyMeasurable_const)
  have h := hC.rademacherELpNorm_le_of_isRelativeCondExp hp hp_top (hmem ha) hb'
  rwa [hnorm ha, hnorm (fun i ↦ (hb i).memLp hp (ha i))] at h

/-- On a finite measure space, conditioning the scalar coefficients of a sign-invariant
finite family obeys the same `Lᵖ` bound as randomized Stein's inequality. -/
theorem RandomBound.eLpNorm_sum_condExp_smul_le [IsFiniteMeasure μ]
    (hC : RandomBound E true p C) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {a : Fin n → Ω → 𝕜} (ha : ∀ i, MemLp (a i) p μ) :
    eLpNorm (fun ω ↦ ∑ i : Fin n, μ[a i | F i.val] ω • x i) p μ ≤
      C * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p μ := by
  exact hC.eLpNorm_sum_smul_le_of_isRelativeCondExp x hx hp hp_top ha
    (fun i ↦ (ha i).integrable hp |>.isRelativeCondExp_condExp)

/-- The coordinate Stein estimate from `L∞` to `L¹` on any probability space, with
constant equal to an upper randomized UMD bound at any finite exponent at least one.
The coefficient functions are arbitrary essentially bounded measurable functions. -/
theorem RandomBound.eLpNorm_one_sum_condExp_smul_le_eLpNorm_top
    [IsProbabilityMeasure μ]
    (hC : RandomBound E true p C) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {a : Fin n → Ω → 𝕜} (ha : ∀ i, MemLp (a i) ∞ μ) :
    eLpNorm (fun ω ↦ ∑ i : Fin n, μ[a i | F i.val] ω • x i) 1 μ ≤
      C * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) ∞ μ := by
  exact (eLpNorm_le_eLpNorm_of_exponent_le hp).trans
    ((hC.eLpNorm_sum_condExp_smul_le x hx hp hp_top
      (fun i ↦ (ha i).mono_exponent le_top)).trans
        (mul_le_mul' le_rfl (eLpNorm_le_eLpNorm_of_exponent_le le_top)))

end FiniteFamily

/-- An upper randomized bound at a finite exponent `p ≥ 1` is a Stein bound for every family
whose finite scalar combinations have sign-invariant norms. -/
theorem RandomBound.steinBound {ι : Type*} {x : ι → E}
    (hx : ∀ (s : Finset ι) (c : ι → 𝕜) (ε : ι → ℤˣ),
      ‖∑ i ∈ s, ε i • c i • x i‖ = ‖∑ i ∈ s, c i • x i‖)
    (hC : RandomBound E true p C) (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    SteinBound 𝕜 x C := by
  rw [steinBound_iff]
  intro Ω _ μ _ F n i a ha
  refine hC.eLpNorm_one_sum_condExp_smul_le_eLpNorm_top (x ∘ i) (fun c ε ↦ ?_) hp hp_top ha
  have hc (j : Fin n) : Function.extend i c 0 (i j) = c j := i.injective.extend_apply _ _ _
  have hε (j : Fin n) : Function.extend i ε 1 (i j) = ε j := i.injective.extend_apply _ _ _
  simpa only [Finset.sum_map, Finset.univ_map_embedding, hc, hε, Function.comp_apply] using
    hx (Finset.univ.map i) (Function.extend i c 0) (Function.extend i ε 1)

/-- **Stein constants of 1-unconditional families.** If the finite scalar combinations of a
family have sign-invariant norms, its Stein constant is at most the optimal upper randomized
UMD constant at every finite exponent `p ≥ 1`. -/
theorem steinConstant_le_betaRandom {ι : Type*} {x : ι → E}
    (hx : ∀ (s : Finset ι) (c : ι → 𝕜) (ε : ι → ℤˣ),
      ‖∑ i ∈ s, ε i • c i • x i‖ = ‖∑ i ∈ s, c i • x i‖)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    steinConstant 𝕜 x ≤ betaRandom E true p := by
  by_cases h : betaRandom E true p = ∞
  · simp [h]
  rw [← ENNReal.coe_toNNReal h]
  exact ((randomBound_betaRandom_toNNReal h).steinBound hx hp hp_top).steinConstant_le

end TauCeti.UMD
