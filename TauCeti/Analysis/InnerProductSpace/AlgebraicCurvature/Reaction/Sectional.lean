/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Sectional
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.CurvatureOperator.Cone
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.ThreeDimensional

/-!
# Sectional curvature and the curvature reaction in dimension three

In dimension three the nonnegative sectional curvature cone equals the nonnegative
curvature operator cone. The reaction preserves this cone, giving a lower bound
at a null plane of a tensor shifted by constant curvature.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 4.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open LinearMap Module
open scoped RealInnerProductSpace

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- In dimension three, if `r + ε • constantCurvature V` has nonnegative sectional curvature,
the reaction on an orthonormal plane where this shifted tensor vanishes is bounded below by
`-ε (Scal(r) + 2ε)`. The constant-curvature tensor has sectional curvature one. -/
theorem IsAlgebraicCurvature.reactionTensor_apply_sectional_ge_of_shifted_eq_zero
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) (hV : finrank ℝ V = 3) (ε : ℝ)
    (hsec : ∀ u v, 0 ≤ (r + ε • constantCurvature V) ![u, v, u, v])
    {u v : V} (huv : Orthonormal ℝ ![u, v])
    (hzero : (r + ε • constantCurvature V) ![u, v, u, v] = 0) :
    -ε * (scalar r + 2 * ε) ≤ (FourTensor.reactionTensor r) ![u, v, u, v] := by
  have hQ : 0 ≤ FourTensor.reactionTensor (r + ε • constantCurvature V) ![u, v, u, v] := by
    let shifted : algebraicCurvatureSubmodule V :=
      ⟨r, mem_algebraicCurvatureSubmodule.mpr hr⟩ + ε • roundTensor V
    have hcone : shifted ∈ nonnegCurvatureOperatorCone V := by
      rw [← nonnegSectionalCurvatureCone_eq_nonnegCurvatureOperatorCone hV]
      exact mem_nonnegSectionalCurvatureCone.mpr (by simpa [shifted] using hsec)
    have hq := reactionTensor_mem_nonnegCurvatureOperatorCone hcone
    rw [← nonnegSectionalCurvatureCone_eq_nonnegCurvatureOperatorCone hV] at hq
    simpa [shifted] using mem_nonnegSectionalCurvatureCone.mp hq u v
  have hu : ‖u‖ = 1 := huv.1 0
  have hv : ‖v‖ = 1 := huv.1 1
  have huv₀ : ⟪u, v⟫ = 0 := huv.2 (by decide : (0 : Fin 2) ≠ 1)
  have hvu₀ : ⟪v, u⟫ = 0 := (real_inner_comm _ _).trans huv₀
  have hG := huv.constantCurvature_apply_self_eq_one
  have htrace := hr.ricci_add_ricci_eq_scalar_div_two_add_sectional hV huv
  rw [add_apply, smul_apply, hG, smul_eq_mul, mul_one] at hzero
  rw [reactionTensor_add, map_smul, reactionBilinear_constantCurvature_right hr,
    reactionTensor_smul_constantCurvature] at hQ
  simp only [add_apply, smul_apply, smul_eq_mul, kulkarniNomizu_apply, innerₗ_apply_apply,
    real_inner_self_eq_norm_sq, hu, hv, huv₀, hvu₀, one_pow, mul_one, mul_zero, sub_zero,
    hG, hV, Nat.cast_ofNat] at hQ
  nlinarith only [hQ, congrArg (fun x ↦ 2 * ε * x) htrace,
    congrArg (fun x ↦ 2 * ε * x) hzero]

/-- At any orthonormal plane attaining the minimum sectional curvature `k` in dimension
three, the reaction is bounded below by `k (Scal(r) - 2k)`. -/
theorem IsAlgebraicCurvature.reactionTensor_apply_sectional_ge_of_eq_sectionalMin
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) (hV : finrank ℝ V = 3)
    {u v : V} (huv : Orthonormal ℝ ![u, v])
    (hmin : r ![u, v, u, v] = sectionalMin r) :
    sectionalMin r * (scalar r - 2 * sectionalMin r) ≤
      (FourTensor.reactionTensor r) ![u, v, u, v] := by
  let k := sectionalMin r
  have hsec (a b : V) : 0 ≤ (r + -k • constantCurvature V) ![a, b, a, b] := by
    rw [add_apply, smul_apply, smul_eq_mul, constantCurvature_apply_self_eq_det_gram,
      neg_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (hr.sectionalMin_mul_det_gram_le_and_le_sectionalMax a b).1
  have hzero : (r + -k • constantCurvature V) ![u, v, u, v] = 0 := by
    rw [add_apply, smul_apply, smul_eq_mul, huv.constantCurvature_apply_self_eq_one,
      mul_one, hmin, add_neg_cancel]
  have h := hr.reactionTensor_apply_sectional_ge_of_shifted_eq_zero hV (-k) hsec huv hzero
  rw [neg_neg, mul_neg, ← sub_eq_add_neg] at h
  exact h

end TauCeti.FourTensor
