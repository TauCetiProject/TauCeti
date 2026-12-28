/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.ScalarCauchyRiemann
import TauCeti.Analysis.Sobolev.Strip.Pi
import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Diagonal Cauchy–Riemann operators on the strip

For a finite family `λ_j` of measurable bounded functions of `s`, the operator
`∂s + i ∂t - diag (λ s)` on functions on the strip `ℝ × [0, 1]` with values in `ι → ℂ` and real
boundary values is the direct sum of the scalar operators `∂s + i ∂t - λ_j(s)`,
`TauCeti.StripSobolev.scalarCauchyRiemann (λ j)`. This file proves the corresponding statement for
the realizations from `W^{1,2}` to `L²`: the spaces of tuples are products, and the operator acts on
each factor (`TauCeti.StripSobolev.exists_equiv_pi_jetOperator_diagonalCauchyRiemannJetCoeff`).

## Main definitions

* `TauCeti.StripSobolev.diagonalCauchyRiemannJetCoeff`: the coefficients of
  `∂s + i ∂t - diag (λ s)`.

## Main results

* `TauCeti.StripSobolev.exists_equiv_pi_jetOperator_diagonalCauchyRiemannJetCoeff`: the splitting.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C (real Cauchy–Riemann operators and direct sums).
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

local notation "ℓ" => Submodule.span ℝ {(1 : ℂ)}

variable {ι : Type*} [Fintype ι]

local notation "ℓι" => Submodule.pi (R := ℝ) (univ : Set ι) fun _ ↦ ℓ

/-- The coefficients of `∂s + i ∂t - diag (λ s)` on functions with values in `ι → ℂ`. -/
def diagonalCauchyRiemannJetCoeff (lam : ι → ℝ → ℝ) (z : ℝ × ℝ) :
    (ι → ℂ) × (ι → ℂ) × (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  firstOrderJetCoeff (LinearMap.toContinuousLinearMap
    (AlmostComplexStructure.ofComplexModule (ι → ℂ)).toLinearMap)
    (.pi fun j ↦ -lam j z.1 • .proj j)

/-- The operator `∂s + i ∂t - diag (λ s)` in coordinates. -/
@[simp]
theorem diagonalCauchyRiemannJetCoeff_apply (lam : ι → ℝ → ℝ) (z : ℝ × ℝ)
    (v : (ι → ℂ) × (ι → ℂ) × (ι → ℂ)) (j : ι) :
    diagonalCauchyRiemannJetCoeff lam z v j =
      v.2.1 j + Complex.I * v.2.2 j - lam j z.1 * v.1 j := by
  simp [diagonalCauchyRiemannJetCoeff, sub_eq_add_neg]

/-- The zeroth-order term of `∂s + i ∂t - diag (λ s)` as a sum over the coordinates. -/
private theorem pi_neg_smul_proj_eq_sum [DecidableEq ι] (lam : ι → ℝ → ℝ) (z : ℝ × ℝ) :
    (ContinuousLinearMap.pi fun j ↦ -lam j z.1 • .proj j : (ι → ℂ) →L[ℝ] (ι → ℂ)) =
      ∑ j, -lam j z.1 • (ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℂ) j).comp (.proj j) := by
  ext x i
  simp [Finset.sum_apply, Pi.single_apply]

/-- For measurable and bounded `λ` the coefficients of `∂s + i ∂t - diag (λ s)` are essentially
bounded. -/
theorem memLp_diagonalCauchyRiemannJetCoeff {lam : ι → ℝ → ℝ} (hlam : ∀ j, Measurable (lam j))
    {K : ℝ} (hK : ∀ j s, ‖lam j s‖ ≤ K) :
    MemLp (diagonalCauchyRiemannJetCoeff lam) ∞ stripMeasure := by
  classical
  refine memLp_top_firstOrderJetCoeff (memLp_top_const _) ?_
  simp only [pi_neg_smul_proj_eq_sum]
  refine memLp_top_of_bound
    (C := ∑ j, K * ‖(ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℂ) j).comp
      (.proj j : (ι → ℂ) →L[ℝ] ℂ)‖)
    (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((hlam j).comp measurable_fst).neg.aestronglyMeasurable.smul_const _)
    (.of_forall fun z ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, norm_neg]
  gcongr
  exact hK j _

/-- Square-integrable functions with values in `ι → ℂ` are families of square-integrable complex
functions: `MeasureTheory.Lp.piLpEquiv`, read with the sup norm on `ι → ℂ`. -/
private def piL2Equiv : (ι → Lp ℂ 2 stripMeasure) ≃L[ℝ] Lp (ι → ℂ) 2 stripMeasure :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ Lp ℂ 2 stripMeasure).symm.trans
    ((Lp.piLpEquiv 2 ℝ (fun _ : ι ↦ ℂ) stripMeasure).symm.toContinuousLinearEquiv.trans
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).compLpL 2 stripMeasure))

/-- The function with coordinates `x j` is computed pointwise almost everywhere. -/
private theorem coeFn_piL2Equiv (x : ι → Lp ℂ 2 stripMeasure) :
    piL2Equiv x =ᵐ[stripMeasure] fun z j ↦ x j z := by
  filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (e := PiLp.continuousLinearEquiv 2 ℝ
      fun _ : ι ↦ ℂ) ((Lp.piLpEquiv 2 ℝ (fun _ : ι ↦ ℂ) stripMeasure).symm (WithLp.toLp 2 x)),
    Lp.coeFn_piLpEquiv_symm (𝕜 := ℝ) (WithLp.toLp 2 x)] with z h₁ h₂
  rw [piL2Equiv, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    PiLp.coe_symm_continuousLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv, h₁, h₂,
    PiLp.coe_continuousLinearEquiv, WithLp.ofLp_toLp]

/-- **Splitting.** A function with values in `ι → ℂ` is a family of complex functions, for the
Sobolev spaces with real boundary values and for `L²`, and `∂s + i ∂t - diag (λ s)` acts on each of
them as `∂s + i ∂t - λ_j(s)`. -/
theorem exists_equiv_pi_jetOperator_diagonalCauchyRiemannJetCoeff {lam : ι → ℝ → ℝ}
    (hlam : ∀ j, Measurable (lam j)) {K : ℝ} (hK : ∀ j s, ‖lam j s‖ ≤ K) :
    ∃ (e : (ι → H1 ℓ ℓ) ≃L[ℝ] H1 ℓι ℓι)
      (G : (ι → Lp ℂ 2 stripMeasure) ≃L[ℝ] Lp (ι → ℂ) 2 stripMeasure),
      (∀ x, jetOperator 2 stripMeasure (diagonalCauchyRiemannJetCoeff lam)
        (e x : Lp _ 2 stripMeasure) = G fun j ↦ scalarCauchyRiemann (lam j) (x j)) ∧
      ∀ x, (fun z ↦ ((e x : Lp ((ι → ℂ) × (ι → ℂ) × (ι → ℂ)) 2 stripMeasure) z).1)
        =ᵐ[stripMeasure] fun z j ↦ valueL ℓ ℓ 2 (x j) z := by
  classical
  have he (x : ι → H1 ℓ ℓ) := coeFn_jetClosurePiEquiv x
  refine ⟨jetClosurePiEquiv 2 (fun _ ↦ ℓ) fun _ ↦ ℓ, piL2Equiv, fun x ↦ Lp.ext ?_, fun x ↦ ?_⟩
  · filter_upwards [coeFn_jetOperator (memLp_diagonalCauchyRiemannJetCoeff hlam hK)
      (jetClosurePiEquiv 2 (fun _ ↦ ℓ) (fun _ ↦ ℓ) x : Lp _ 2 stripMeasure),
      he x, coeFn_piL2Equiv fun j ↦ scalarCauchyRiemann (lam j) (x j),
      ae_all_iff.2 fun j ↦ coeFn_scalarCauchyRiemann (hlam j) (hK j) (x j)] with z h₁ h₂ h₃ h₄
    refine h₁.trans (.trans ?_ h₃.symm)
    funext j
    rw [h₂]
    exact (diagonalCauchyRiemannJetCoeff_apply lam z _ j).trans (h₄ j).symm
  · filter_upwards [he x, ae_all_iff.2 fun j ↦ coeFn_valueL (x j)] with z h₁ h₂
    exact (congrArg Prod.fst h₁).trans (funext fun j ↦ (h₂ j).symm)

end TauCeti.StripSobolev
