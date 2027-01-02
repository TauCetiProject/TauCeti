/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.ChernConnection
public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Osculation.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Coordinate.Metric
import Mathlib.LinearAlgebra.Basis.Fin
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.LinearAlgebra.BilinearForm.ContinuousProd

/-!
# A Hermitian metric without osculating holomorphic coordinates

On the open subset `1 + 2 Re z₂ > 0` of `ℂ²`, the Hermitian metric with matrix
`H = diag(1 + z₂ + conj z₂, 1)` satisfies `H(0) = 1`, but the exterior derivative of its
fundamental form does not vanish at `0`. So no holomorphic coordinates centred at `0` have
`dH(0) = 0`, whether or not `H(0) = 1` is required. This shows that the condition on `dω` in
`Bundle.ContMDiffRiemannianMetric.exists_mem_maximalAtlas_osculating_iff` cannot be omitted.

## Main definitions

* `TauCeti.stretchedMetric`: the metric.

## Main results

* `TauCeti.metricMatrix_stretchedMetric`: its matrix is `diag(1 + z₂ + conj z₂, 1)`.
* `TauCeti.mextDeriv_fundamentalForm_stretchedMetric_ne_zero`: `dω ≠ 0` at `0`.
* `TauCeti.not_isKahlerMetric_stretchedMetric`: the metric is not Kähler.
* `TauCeti.not_isTorsionFree_chernConnection_stretchedMetric`: its Chern connection has torsion.
* `TauCeti.not_forall_hasFDerivAt_metricMatrix_stretchedMetric`: in no holomorphic coordinates
  centred at `0` does the first derivative of the matrix vanish at `0`.
-/

public section

noncomputable section

open Bundle Bundle.ContMDiffRiemannianMetric Module Set TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

-- Keep instance search through the two layers of operator norms short.
private local instance : NormedAddCommGroup (ℂ × ℂ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (ℂ × ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The open subset `1 + 2 Re z₂ > 0` of `ℂ²`, on which `diag(1 + z₂ + conj z₂, 1)` is positive
definite. -/
def stretchedDomain : Opens (ℂ × ℂ) :=
  ⟨{z | 0 < 1 + 2 * z.2.re}, isOpen_lt continuous_const (by fun_prop)⟩

/-- Membership in the domain of the metric. -/
@[simp]
theorem mem_stretchedDomain {z : ℂ × ℂ} : z ∈ stretchedDomain ↔ 0 < 1 + 2 * z.2.re :=
  Iff.rfl

/-- The origin lies in the domain of the metric. -/
theorem zero_mem_stretchedDomain : (0 : ℂ × ℂ) ∈ stretchedDomain := by simp

/-- The real bilinear form `Re(conj u * v)` on `ℂ`. -/
private def rePairing : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ

private theorem rePairing_apply (u v : ℂ) : rePairing u v = (conj u * v).re := by
  rw [rePairing, innerSL_apply_apply, Complex.inner, mul_comm]

/-- The linear part `x ↦ 2 Re x₂ · Re(conj u₁ * v₁)` of the coefficients of the metric. -/
private def stretchedLinear : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
  (Complex.reCLM.comp (.snd ℝ ℂ ℂ)).smulRight
    ((2 : ℝ) • rePairing.bilinearComp (.fst ℝ ℂ ℂ) (.fst ℝ ℂ ℂ))

/-- The coefficients `(1 + 2 Re z₂) Re(conj u₁ * v₁) + Re(conj u₂ * v₂)` of the metric. -/
private def stretchedForm (z : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
  rePairing.prodForm rePairing + stretchedLinear z

private theorem stretchedLinear_apply (x u v : ℂ × ℂ) :
    stretchedLinear x u v = 2 * x.2.re * (conj u.1 * v.1).re := by
  simp [stretchedLinear, rePairing_apply]
  ring

private theorem stretchedForm_apply (z u v : ℂ × ℂ) :
    stretchedForm z u v =
      (1 + 2 * z.2.re) * (conj u.1 * v.1).re + (conj u.2 * v.2).re := by
  rw [stretchedForm, add_apply, add_apply, stretchedLinear_apply,
    ContinuousLinearMap.prodForm_apply, rePairing_apply, rePairing_apply]
  ring

private theorem hasFDerivAt_stretchedForm (z : ℂ × ℂ) :
    HasFDerivAt stretchedForm stretchedLinear z :=
  stretchedLinear.hasFDerivAt.const_add _

/-- The metric `(1 + 2 Re z₂) |dz₁|² + |dz₂|²` on the open subset `1 + 2 Re z₂ > 0` of `ℂ²`. Its
Hermitian matrix is `diag(1 + z₂ + conj z₂, 1)`. -/
def stretchedMetric : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ × ℂ) ∞ (ℂ × ℂ)
    (TangentSpace 𝓘(ℝ, ℂ × ℂ) : stretchedDomain → Type _) :=
  ofContDiffOnBilin (g := stretchedForm)
    (contDiff_const.add stretchedLinear.contDiff).contDiffOn
    (fun z _ u v ↦ by simp only [stretchedForm_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]; ring)
    (fun z hz v hv ↦ by
      rw [stretchedForm_apply, ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.ofReal_re]
      have hz := mem_stretchedDomain.1 hz
      rcases eq_or_ne v.1 0 with h | h
      · have h₂ : v.2 ≠ 0 := fun h' ↦ hv (Prod.ext h h')
        simpa [h] using h₂
      · exact add_pos_of_pos_of_nonneg (mul_pos hz (Complex.normSq_pos.2 h))
          (Complex.normSq_nonneg _))

/-- The metric pairs `u` and `v` at `z` to `(1 + 2 Re z₂) Re(conj u₁ * v₁) + Re(conj u₂ * v₂)`. -/
theorem stretchedMetric_inner (z : stretchedDomain) (u v : ℂ × ℂ) :
    stretchedMetric.inner z u v =
      (1 + 2 * (z : ℂ × ℂ).2.re) * (conj u.1 * v.1).re + (conj u.2 * v.2).re :=
  (ofContDiffOnBilin_inner _ _ _ z u v).trans (stretchedForm_apply _ u v)

/-- The metric is Hermitian. -/
theorem stretchedMetric_inner_I_smul (z : stretchedDomain) (u v : ℂ × ℂ) :
    stretchedMetric.inner z (Complex.I • u) (Complex.I • v) = stretchedMetric.inner z u v := by
  refine (stretchedMetric_inner z _ _).trans (.trans ?_ (stretchedMetric_inner z u v).symm)
  simp

/-- The preferred charts of the domain are its preferred extended charts, whose model with corners
is the identity. -/
private theorem coe_chartAt_stretchedDomain (p : stretchedDomain) :
    ⇑(chartAt (ℂ × ℂ) p) = extChartAt 𝓘(ℝ, ℂ × ℂ) p := by
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]

/-- The inverses of the preferred charts of the domain are those of its preferred extended charts,
whose model with corners is the identity. -/
private theorem coe_chartAt_stretchedDomain_symm (p : stretchedDomain) :
    ⇑(chartAt (ℂ × ℂ) p).symm = (extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm := by
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]

/-- In the preferred chart, the inclusion into `ℂ²`, the metric is given by its coefficients. -/
private theorem coordinateForm_stretchedMetric (p : stretchedDomain) {z : ℂ × ℂ}
    (hz : z ∈ stretchedDomain) :
    stretchedMetric.coordinateForm (chartAt (ℂ × ℂ) p).symm z = stretchedForm z := by
  have h (v : ℂ × ℂ) :
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (chartAt (ℂ × ℂ) p).symm z v = v := by
    rw [coe_chartAt_stretchedDomain_symm]
    exact stretchedDomain.mfderiv_extChartAt_opens_model_space_symm_apply p hz v
  have hz' : (((chartAt (ℂ × ℂ) p).symm z : stretchedDomain) : ℂ × ℂ) = z := by
    rw [coe_chartAt_stretchedDomain_symm, Opens.extChartAt_opens_model_space_symm_apply p hz]
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  refine (stretchedMetric.coordinateForm_apply (chartAt (ℂ × ℂ) p).symm z u v).trans ?_
  refine (ofContDiffOnBilin_inner _ _ _ _ _ _).trans ?_
  rw [hz']
  exact congrArg₂ (fun a b ↦ stretchedForm z a b) (h u) (h v)

/-- In the coordinates of `ℂ²` and the standard basis, the matrix of the metric is
`diag(1 + z₂ + conj z₂, 1)`. -/
theorem metricMatrix_stretchedMetric (p : stretchedDomain) {z : ℂ × ℂ}
    (hz : z ∈ stretchedDomain) :
    stretchedMetric.metricMatrix (Basis.finTwoProd ℂ) (chartAt (ℂ × ℂ) p).symm z =
      !![1 + z.2 + conj z.2, 0; 0, 1] := by
  ext j k
  rw [metricMatrix_apply, coordinateForm_stretchedMetric p hz, stretchedForm_apply,
    stretchedForm_apply]
  fin_cases j <;> fin_cases k <;> apply Complex.ext <;> simp [two_mul, add_assoc]

/-- The exterior derivative of the fundamental form does not vanish at the origin. -/
theorem mextDeriv_fundamentalForm_stretchedMetric_ne_zero :
    mextDeriv (stretchedMetric.fundamentalForm stretchedMetric_inner_I_smul).val
      ⟨0, zero_mem_stretchedDomain⟩ ≠ 0 := by
  let p : stretchedDomain := ⟨0, zero_mem_stretchedDomain⟩
  let c := chartAt (ℂ × ℂ) p
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ∞ stretchedDomain :=
    IsManifold.chart_mem_maximalAtlas p
  have hcp : c p = 0 :=
    (congrFun (coe_chartAt_stretchedDomain p) p).trans (stretchedDomain.extChartAt_opens_apply p p)
  have h0 : (0 : ℂ × ℂ) ∈ c.target := hcp ▸ mem_chart_target _ p
  have hp : c.symm 0 = p := by rw [← hcp]; exact c.left_inv (mem_chart_source _ p)
  have hd : fderiv ℝ (stretchedMetric.coordinateForm c.symm) 0 = stretchedLinear := by
    refine ((hasFDerivAt_stretchedForm 0).congr_of_eventuallyEq ?_).fderiv
    filter_upwards [stretchedDomain.isOpen.mem_nhds zero_mem_stretchedDomain] with z hz
    exact coordinateForm_stretchedMetric p hz
  intro h
  -- Evaluate the cyclic sum on `∂/∂x₂`, `∂/∂x₁`, `∂/∂y₁`.
  have := (stretchedMetric.mextDeriv_fundamentalForm_eq_zero_iff stretchedMetric_inner_I_smul
    hc h0).1 (hp ▸ h) (0, 1) (1, 0) (Complex.I, 0)
  rw [hd] at this
  simp [stretchedLinear_apply] at this

/-- The metric is not Kähler. -/
theorem not_isKahlerMetric_stretchedMetric : ¬ IsKahlerMetric stretchedMetric := fun h ↦
  mextDeriv_fundamentalForm_stretchedMetric_ne_zero
    (congrFun ((SmoothForm.isClosed_def _).1 h.isClosed_fundamentalForm) _)

/-- The Chern connection of the metric has torsion, so it is not the Levi-Civita connection. -/
theorem not_isTorsionFree_chernConnection_stretchedMetric :
    ¬ (stretchedMetric.chernConnection stretchedMetric_inner_I_smul).IsTorsionFree :=
  mt (isKahlerMetric_iff_isTorsionFree_chernConnection _).2 not_isKahlerMetric_stretchedMetric

/-- **No holomorphic coordinates osculate the metric at the origin.** In any holomorphic coordinates
centred at `0`, some entry of the matrix `H` of the metric does not have vanishing first derivative
at `0`. -/
theorem not_forall_hasFDerivAt_metricMatrix_stretchedMetric {ι : Type*}
    (b : Basis ι ℂ (ℂ × ℂ)) {e : OpenPartialHomeomorph stretchedDomain (ℂ × ℂ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ∞ stretchedDomain)
    (hp : ⟨0, zero_mem_stretchedDomain⟩ ∈ e.source) (h0 : e ⟨0, zero_mem_stretchedDomain⟩ = 0) :
    ¬ ∀ j k, HasFDerivAt (𝕜 := ℝ)
      (fun w ↦ stretchedMetric.metricMatrix b e.symm w j k) 0 0 := by
  intro h
  have ht : (0 : ℂ × ℂ) ∈ e.target := h0 ▸ e.map_source hp
  have hep : e.symm 0 = ⟨0, zero_mem_stretchedDomain⟩ :=
    (congrArg e.symm h0).symm.trans (e.left_inv hp)
  exact mextDeriv_fundamentalForm_stretchedMetric_ne_zero (hep ▸
    stretchedMetric.mextDeriv_fundamentalForm_eq_zero_of_hasFDerivAt_metricMatrix
      stretchedMetric_inner_I_smul b he ht h)

end TauCeti
