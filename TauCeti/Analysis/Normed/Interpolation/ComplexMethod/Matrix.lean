/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp
public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.VectorValued
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map

/-!
# Scalar matrix bounds under complex interpolation

Let `(X₀, X₁)` be a compatible couple of complex normed spaces. A scalar matrix bounded from
`ℓ^{p₀}(X₀)` to `ℓ^{q₀}(X₀)` and from `ℓ^{p₁}(X₁)` to `ℓ^{q₁}(X₁)` acts on finite sums of
`[X₀, X₁]_θ` with the geometric mean of the endpoint bounds. Both the domain and codomain
exponents interpolate. Infinite endpoint exponents are allowed.

This estimate applies to the matrices of conditional differences and of their synthesis on
finite uniform probability spaces. It uses the isometric identification of complex interpolation
of finite sums and the exact interpolation theorem for maps of compatible couples.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  Theorems 4.1.2 and 5.1.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.5 (interpolation of martingale type and cotype).
-/

public noncomputable section

open Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V ι κ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} [Fintype ι] [Fintype κ]
  {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
  [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]

omit [T1Space V] in
/-- The two endpoint actions of a scalar matrix agree on the intersection of the finite-sum
couple, even when their domain and codomain exponents differ. -/
private theorem toPiLpCLM_compat (C : CompatibleCouple ℂ X₀ X₁ V) (a : Matrix κ ι ℂ)
    (x : (C.piLp ι p₀ p₁).inter) :
    ((C.piLp κ q₀ q₁).fstToSum.comp (a.toPiLpCLM X₀ p₀ q₀))
        ((C.piLp ι p₀ p₁).interFst x) =
      ((C.piLp κ q₀ q₁).sndToSum.comp (a.toPiLpCLM X₁ p₁ q₁))
        ((C.piLp ι p₀ p₁).interSnd x) := by
  apply (C.piLp κ q₀ q₁).sumSpace_ext
  ext j
  simp only [ContinuousLinearMap.comp_apply, sumSpaceEmbed_fstToSum,
    sumSpaceEmbed_sndToSum, piLp_embed₀_apply,
    piLp_embed₁_apply, Matrix.toPiLpCLM_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (a j i • ·)
  simpa only [piLp_embed₀_apply, piLp_embed₁_apply] using
    congrFun ((C.piLp ι p₀ p₁).embed₀_interFst x) i

omit [T1Space V] in
private theorem sumSpaceEmbed_sumLift_toPiLpCLM (C : CompatibleCouple ℂ X₀ X₁ V)
    (a : Matrix κ ι ℂ)
    (u : (C.piLp ι p₀ p₁).SumSpace) (j : κ) :
    (C.piLp κ q₀ q₁).sumSpaceEmbed
        ((C.piLp ι p₀ p₁).sumLift
          ((C.piLp κ q₀ q₁).fstToSum.comp (a.toPiLpCLM X₀ p₀ q₀))
          ((C.piLp κ q₀ q₁).sndToSum.comp (a.toPiLpCLM X₁ p₁ q₁))
          (toPiLpCLM_compat C a) u) j =
      ∑ i, a j i • (C.piLp ι p₀ p₁).sumSpaceEmbed u i := by
  obtain ⟨x₀, x₁, rfl⟩ := (C.piLp ι p₀ p₁).exists_fstToSum_add_sndToSum_eq u
  rw [map_add, (C.piLp ι p₀ p₁).sumLift_fstToSum,
    (C.piLp ι p₀ p₁).sumLift_sndToSum]
  simp [Finset.sum_add_distrib, smul_add]

namespace ComplexMethodSpace

variable {θ : ℝ} {p q : ℝ≥0∞}

/-- **Interpolation of scalar matrix bounds on finite vector-valued sums.** If the matrix `a`
maps `ℓ^{p₀}(X₀)` to `ℓ^{q₀}(X₀)` with bound `M₀` and `ℓ^{p₁}(X₁)` to `ℓ^{q₁}(X₁)` with bound
`M₁`, it maps `ℓᵖ([X₀, X₁]_θ)` to `ℓ^q([X₀, X₁]_θ)` with bound `M₀^(1-θ) M₁^θ`, where both
reciprocal exponents interpolate. The endpoint exponents may be infinite. -/
theorem norm_toPiLpCLM_le (C : CompatibleCouple ℂ X₀ X₁ V) (a : Matrix κ ι ℂ)
    (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ x, ‖a.toPiLpCLM X₀ p₀ q₀ x‖ ≤ M₀ * ‖x‖)
    (h₁ : ∀ x, ‖a.toPiLpCLM X₁ p₁ q₁ x‖ ≤ M₁ * ‖x‖)
    (x : PiLp p fun _ : ι ↦ C.ComplexMethodSpace θ) :
    ‖a.toPiLpCLM (C.ComplexMethodSpace θ) p q x‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖x‖ := by
  let : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hp⟩
  let : Fact (1 ≤ q) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hq⟩
  let h := fun u : (C.piLp ι p₀ p₁).inter ↦ by
    simpa only [ContinuousLinearMap.comp_apply] using
      toPiLpCLM_compat (q₀ := q₀) (q₁ := q₁) C a u
  let T := map θ (a.toPiLpCLM X₀ p₀ q₀) (a.toPiLpCLM X₁ p₁ q₁)
    h
  let e := piLpEquiv (C := C) (ι := ι) hθ hp
  let d := piLpEquiv (C := C) (ι := κ) hθ hq
  have heq : d.symm (T (e x)) = a.toPiLpCLM (C.ComplexMethodSpace θ) p q x := by
    ext j
    apply C.sumSpaceEmbed_injective
    simp only [d, piLpEquiv_symm_apply, PiLp.toLp_apply, toSum_piLpProj,
      sumSpaceEmbed_sumProj, T, Matrix.toPiLpCLM_apply,
      map_sum, map_smul]
    rw [toSum_map (C := C.piLp ι p₀ p₁) (D := C.piLp κ q₀ q₁)
      (a.toPiLpCLM X₀ p₀ q₀) (a.toPiLpCLM X₁ p₁ q₁) h]
    simp only [sumSpaceEmbed_sumLift_toPiLpCLM, e, piLpEquiv_apply,
      sumSpaceEmbed_toSum_ofPiLp]
  calc
    _ = ‖T (e x)‖ := by rw [← heq, d.symm.norm_map]
    _ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖e x‖ :=
      norm_map_le _ _ _ (Ioo_subset_Icc_self hθ) hM₀ hM₁ h₀ h₁ _
    _ = _ := by rw [e.norm_map]

end ComplexMethodSpace

end TauCeti.CompatibleCouple
