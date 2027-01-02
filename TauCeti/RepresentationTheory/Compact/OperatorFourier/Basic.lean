/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
public import TauCeti.MeasureTheory.Group.Convolution.Basic
public import TauCeti.RepresentationTheory.Compact.Integrated
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearEquiv
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.LeftRegular.Convolution
import TauCeti.RepresentationTheory.Invariants

/-!
# Operator-valued Fourier coefficients on a compact group

Let `G` be a compact group with normalized Haar measure and let `m` be a model of an irreducible
unitary representation of `G`. The **Fourier coefficient** of a function `f` at `m` is the operator

`m.fourierCoeff f = ∫ y, f y • m.rep y⁻¹ ∂haarProb G`

on the carrier of `m`. On a noncommutative group these operators replace the scalar coefficients
of `f` against characters. This file proves their formal properties: linearity, the bound by the
`L¹` norm, and the behaviour under translation, reflection, convolution and change of model.

With the inverse `y⁻¹` in the definition, convolution becomes composition in the reverse order.
Parseval's identity for functions in `L²(G)` is in
`TauCeti/RepresentationTheory/Compact/OperatorFourier/Parseval.lean`. Fourier inversion is in
`TauCeti/RepresentationTheory/Compact/OperatorFourier/Inversion.lean`: a convolution `f ⋆ g` of
functions in `L²(G)` is at every point `x` the sum over a skeleton of the unitary dual of
`dim m * trace (m.fourierCoeff g ∘ m.fourierCoeff f ∘ m.rep x)`. Both results need the scalar field
to be algebraically closed; the formal properties in this file do not.

## Main definitions

* `TauCeti.IrrepModel.fourierCoeff`: the operator-valued Fourier coefficient.

## Main statements

* `TauCeti.IrrepModel.norm_fourierCoeff_le`: `‖m.fourierCoeff f‖ ≤ ∫ ‖f‖`.
* `TauCeti.IrrepModel.fourierCoeff_comp_inv_mul` and
  `TauCeti.IrrepModel.fourierCoeff_comp_mul_right`: translating `f` composes its coefficient with
  an action operator. `TauCeti.IrrepModel.fourierCoeff_leftRegularLp` is the version for the left
  regular representation on `L²(G)`.
* `TauCeti.IrrepModel.fourierCoeff_conj_comp_inv`: the coefficient of `y ↦ conj (f y⁻¹)` is the
  adjoint of the coefficient of `f`.
* `TauCeti.IrrepModel.fourierCoeff_mconvolution`: the coefficient of `f ⋆ g` is
  `m.fourierCoeff g ∘ m.fourierCoeff f`, for integrable `f` and `g` on a group with measurable
  multiplication. `TauCeti.IrrepModel.fourierCoeff_mconvolution_of_memLp_two` is the version for
  `L²` functions on an arbitrary compact group.
* `TauCeti.IrrepModel.exists_fourierCoeff_eq_of_unitarilyEquivalent`: equivalent models have
  unitarily conjugate coefficients.
* `TauCeti.IrrepModel.fourierCoeff_one_eq_zero`: the coefficient of the constant function `1`
  vanishes at every nontrivial model.
* `TauCeti.IrrepModel.fourierCoeff_indicator_singleton`: the coefficient of the indicator of `{x}`
  is the mass of `x` times `m.rep x⁻¹`.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC (2016), §5.3.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti.IrrepModel

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **The operator-valued Fourier coefficient** `∫ y, f y • m.rep y⁻¹ ∂haarProb G` of a function
`f` on a compact group, at a model `m` of an irreducible unitary representation. -/
noncomputable def fourierCoeff (m : IrrepModel 𝕜 G) (f : G → 𝕜) :
    EuclideanSpace 𝕜 (Fin m.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin m.dim) :=
  ∫ y, f y • m.rep y⁻¹ ∂haarProb G

variable (m : IrrepModel 𝕜 G) {f g : G → 𝕜}

theorem fourierCoeff_def (f : G → 𝕜) :
    m.fourierCoeff f = ∫ y, f y • m.rep y⁻¹ ∂haarProb G :=
  (rfl)

/-- The integrand of the Fourier coefficient of an integrable function is integrable. -/
theorem integrable_smul_rep_inv (hf : Integrable f (haarProb G)) :
    Integrable (fun y ↦ f y • m.rep y⁻¹) (haarProb G) :=
  hf.smul_bdd_of_continuous 1 (m.continuous_rep.comp continuous_inv)
    (.of_forall fun y ↦ m.isUnitary.norm_le_one y⁻¹)

/-- The Fourier coefficient of an integrable function acts on a vector by integrating its orbit. -/
theorem fourierCoeff_apply (hf : Integrable f (haarProb G))
    (v : EuclideanSpace 𝕜 (Fin m.dim)) :
    m.fourierCoeff f v = ∫ y, f y • m.rep y⁻¹ v ∂haarProb G := by
  rw [fourierCoeff_def, ContinuousLinearMap.integral_apply (m.integrable_smul_rep_inv hf)]
  simp only [smul_apply]

/-- The matrix coefficients of a Fourier coefficient are integrals against matrix coefficients of
the model. -/
theorem inner_fourierCoeff_apply (hf : Integrable f (haarProb G))
    (w v : EuclideanSpace 𝕜 (Fin m.dim)) :
    ⟪w, m.fourierCoeff f v⟫_𝕜 = ∫ y, f y * ⟪w, m.rep y⁻¹ v⟫_𝕜 ∂haarProb G := by
  have hint : Integrable (fun y ↦ f y • m.rep y⁻¹ v) (haarProb G) := by
    simpa only [smul_apply] using (m.integrable_smul_rep_inv hf).apply_continuousLinearMap v
  rw [m.fourierCoeff_apply hf, ← integral_inner hint]
  simp only [inner_smul_right]

/-- For a continuous function the Fourier coefficient is the integrated operator of the reflected
function. -/
theorem fourierCoeff_eq_integratedOperator (F : C(G, 𝕜)) :
    m.fourierCoeff F =
      ContRepresentation.integratedOperator m.rep m.continuous_rep
        (F.comp ⟨Inv.inv, continuous_inv⟩) := by
  ext1 v
  rw [m.fourierCoeff_apply (integrable_continuousMap G F),
    ContRepresentation.integratedOperator_apply,
    ← integral_inv_eq_self (fun y ↦ F y • m.rep y⁻¹ v)]
  simp

/-! ### Linearity and the `L¹` bound -/

-- In the proofs below `simp` finds the module instance for `add_smul` and its analogues only when
-- the operator `m.rep _` is given explicitly.

/-- The Fourier coefficient only depends on the almost everywhere class of the function. -/
theorem fourierCoeff_congr_ae (h : f =ᵐ[haarProb G] g) : m.fourierCoeff f = m.fourierCoeff g := by
  simp only [fourierCoeff_def]
  exact integral_congr_ae (h.mono fun y hy ↦ by simp only [hy])

@[simp]
theorem fourierCoeff_zero : m.fourierCoeff (0 : G → 𝕜) = 0 := by
  simp only [fourierCoeff_def, Pi.zero_apply, zero_smul 𝕜 (m.rep _), integral_zero]

theorem fourierCoeff_add (hf : Integrable f (haarProb G)) (hg : Integrable g (haarProb G)) :
    m.fourierCoeff (f + g) = m.fourierCoeff f + m.fourierCoeff g := by
  simp only [fourierCoeff_def, Pi.add_apply, add_smul _ _ (m.rep _)]
  exact integral_add (m.integrable_smul_rep_inv hf) (m.integrable_smul_rep_inv hg)

theorem fourierCoeff_sub (hf : Integrable f (haarProb G)) (hg : Integrable g (haarProb G)) :
    m.fourierCoeff (f - g) = m.fourierCoeff f - m.fourierCoeff g := by
  simp only [fourierCoeff_def, Pi.sub_apply, sub_smul _ _ (m.rep _)]
  exact integral_sub (m.integrable_smul_rep_inv hf) (m.integrable_smul_rep_inv hg)

@[simp]
theorem fourierCoeff_neg (f : G → 𝕜) : m.fourierCoeff (-f) = -m.fourierCoeff f := by
  simp only [fourierCoeff_def, Pi.neg_apply, neg_smul _ (m.rep _), integral_neg]

@[simp]
theorem fourierCoeff_smul (c : 𝕜) (f : G → 𝕜) :
    m.fourierCoeff (c • f) = c • m.fourierCoeff f := by
  simp only [fourierCoeff_def, Pi.smul_apply, smul_assoc, integral_smul]

/-- **The Fourier coefficient is bounded by the `L¹` norm.** -/
theorem norm_fourierCoeff_le (f : G → 𝕜) : ‖m.fourierCoeff f‖ ≤ ∫ y, ‖f y‖ ∂haarProb G := by
  have : Nontrivial (EuclideanSpace 𝕜 (Fin m.dim)) :=
    Representation.IsIrreducible.nontrivial m.isIrreducible
  rw [fourierCoeff_def]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_))
  simp only [norm_smul, m.isUnitary.norm_eq_one, mul_one]

/-! ### Translation, reflection and change of model -/

/-- **Left translation.** The coefficient of `y ↦ f (x⁻¹ * y)` is the coefficient of `f` composed
on the right with `m.rep x⁻¹`. -/
@[simp]
theorem fourierCoeff_comp_inv_mul (f : G → 𝕜) (x : G) :
    m.fourierCoeff (fun y ↦ f (x⁻¹ * y)) = m.fourierCoeff f ∘L m.rep x⁻¹ := by
  let e := (m.isUnitary.toLinearIsometryEquiv x⁻¹).toContinuousLinearEquiv
  rw [fourierCoeff_def, ← integral_mul_left_eq_self _ x]
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans
    ((ContinuousLinearEquiv.integral_comp_comp (.refl 𝕜 _) e fun y ↦ f y • m.rep y⁻¹).trans ?_)
  all_goals
    ext1 v
    simp [e, fourierCoeff_def]

/-- The left regular representation composes Fourier coefficients on the right with the action of
the inverse. -/
@[simp]
theorem fourierCoeff_leftRegularLp (f : Lp 𝕜 2 (haarProb G)) (x : G) :
    m.fourierCoeff (leftRegularLp 𝕜 G x f) = m.fourierCoeff f ∘L m.rep x⁻¹ :=
  (m.fourierCoeff_congr_ae (coeFn_leftRegularLp x f)).trans (m.fourierCoeff_comp_inv_mul f x)

/-- **Right translation.** The coefficient of `y ↦ f (y * x)` is the coefficient of `f` composed
on the left with `m.rep x`. -/
@[simp]
theorem fourierCoeff_comp_mul_right (f : G → 𝕜) (x : G) :
    m.fourierCoeff (fun y ↦ f (y * x)) = m.rep x ∘L m.fourierCoeff f := by
  let e := (m.isUnitary.toLinearIsometryEquiv x).toContinuousLinearEquiv
  rw [fourierCoeff_def, ← integral_mul_right_eq_self _ x⁻¹]
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans
    ((ContinuousLinearEquiv.integral_comp_comp e (.refl 𝕜 _) fun y ↦ f y • m.rep y⁻¹).trans ?_)
  all_goals
    ext1 v
    simp [e, fourierCoeff_def]

/-- **Reflection.** The coefficient of `y ↦ conj (f y⁻¹)` is the adjoint of the coefficient
of `f`. -/
@[simp]
theorem fourierCoeff_conj_comp_inv (f : G → 𝕜) :
    m.fourierCoeff (fun y ↦ conj (f y⁻¹)) = ContinuousLinearMap.adjoint (m.fourierCoeff f) := by
  have h := (starL' ℝ : (EuclideanSpace 𝕜 (Fin m.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin m.dim)) ≃L[ℝ]
    _).integral_comp_comm (μ := haarProb G) fun y ↦ f y • m.rep y⁻¹
  simp only [starL'_apply, ← fourierCoeff_def] at h
  rw [← ContinuousLinearMap.star_eq_adjoint, fourierCoeff_def, ← integral_inv_eq_self]
  refine Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_)) h
  simp [ContinuousLinearMap.star_eq_adjoint, m.isUnitary.adjoint_eq_inv]

variable {m} in
/-- **Equivalent models have unitarily conjugate Fourier coefficients.** One isometry conjugates
the coefficients of every function. -/
theorem exists_fourierCoeff_eq_of_unitarilyEquivalent {m' : IrrepModel 𝕜 G}
    (h : m.rep.UnitarilyEquivalent m'.rep) :
    ∃ e : EuclideanSpace 𝕜 (Fin m.dim) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin m'.dim), ∀ f : G → 𝕜,
      m'.fourierCoeff f =
        (e : EuclideanSpace 𝕜 (Fin m.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin m'.dim)) ∘L
          m.fourierCoeff f ∘L
            (e.symm : EuclideanSpace 𝕜 (Fin m'.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin m.dim)) := by
  obtain ⟨e, he⟩ := ContRepresentation.unitarilyEquivalent_iff.1 h
  refine ⟨e, fun f ↦ ?_⟩
  simp only [fourierCoeff_def]
  refine Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_))
    (e.toContinuousLinearEquiv.integral_comp_comp e.symm.toContinuousLinearEquiv _)
  ext1 v
  simp [he]

variable {m} in
/-- Equivalent models have Fourier coefficients of the same operator norm. -/
theorem norm_fourierCoeff_eq_of_unitarilyEquivalent {m' : IrrepModel 𝕜 G}
    (h : m.rep.UnitarilyEquivalent m'.rep) (f : G → 𝕜) :
    ‖m'.fourierCoeff f‖ = ‖m.fourierCoeff f‖ := by
  obtain ⟨e, he⟩ := exists_fourierCoeff_eq_of_unitarilyEquivalent h
  rw [he]
  exact (e.toLinearIsometry.norm_toContinuousLinearMap_comp).trans
    (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e.symm)

variable {m} in
/-- Equivalent models have Fourier coefficients of the same Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_fourierCoeff_eq_of_unitarilyEquivalent {m' : IrrepModel 𝕜 G}
    (h : m.rep.UnitarilyEquivalent m'.rep) (f : G → 𝕜) :
    (m'.fourierCoeff f).hilbertSchmidtNorm = (m.fourierCoeff f).hilbertSchmidtNorm := by
  obtain ⟨e, he⟩ := exists_fourierCoeff_eq_of_unitarilyEquivalent h
  rw [he]
  exact ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp_coisometry _ e.norm_map _ _
    fun x ↦ by simp

/-! ### Convolution -/

/-- **Convolution becomes composition, in the reverse order.** For integrable functions on a
compact group with measurable multiplication, the coefficient of `f ⋆ g` is the coefficient of `g`
composed with that of `f`. -/
theorem fourierCoeff_mconvolution [MeasurableMul₂ G] (hf : Integrable f (haarProb G))
    (hg : Integrable g (haarProb G)) :
    m.fourierCoeff (f ⋆ₘ[haarProb G] g) = m.fourierCoeff g ∘L m.fourierCoeff f := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left 𝕜 fun w ↦ ?_
  have hc : Continuous fun x ↦ ⟪w, m.rep x⁻¹ v⟫_𝕜 :=
    continuous_const.inner ((m.continuous_rep.comp continuous_inv).clm_apply continuous_const)
  have hbdd : ∀ᵐ x ∂haarProb G, ‖⟪w, m.rep x⁻¹ v⟫_𝕜‖ ≤ ‖w‖ * ‖v‖ := .of_forall fun x ↦ by
    simpa only [m.isUnitary.norm_map] using norm_inner_le_norm (𝕜 := 𝕜) w (m.rep x⁻¹ v)
  rw [m.inner_fourierCoeff_apply (hf.mconvolution hg),
    integral_mconvolution_mul (hf.mconvolution_integrand_mul hg hc.aestronglyMeasurable hbdd),
    ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    m.inner_fourierCoeff_apply hf]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only
  rw [ContinuousLinearMap.adjoint_inner_left, m.inner_fourierCoeff_apply hg, mconvolution_def,
    ← integral_mul_left_eq_self _ y]
  simp [mul_comm]

/-- Convolving with a matrix coefficient of the model evaluates the Fourier coefficient. -/
private theorem convolutionCLM_inner_rep_apply (w v : EuclideanSpace 𝕜 (Fin m.dim)) {φ : C(G, 𝕜)}
    (hφ : ∀ x, φ x = ⟪w, m.rep x v⟫_𝕜) (hf : MemLp f 2 (haarProb G)) (z : G) :
    convolutionCLM φ (hf.toLp f) z = ⟪w, m.rep z (m.fourierCoeff f v)⟫_𝕜 := by
  have hz : ⟪w, m.rep z (m.fourierCoeff f v)⟫_𝕜 = ⟪m.rep z⁻¹ w, m.fourierCoeff f v⟫_𝕜 := by
    simpa using (m.isUnitary.inner_map_left z⁻¹ w (m.fourierCoeff f v)).symm
  rw [hz, m.inner_fourierCoeff_apply (hf.integrable one_le_two), convolutionCLM_apply_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy, hφ, mul_comm, m.isUnitary.inner_map_left z⁻¹, inv_inv, map_mul, mul_apply_eq_comp]

/-- **Convolution becomes composition, in the reverse order**, for `L²` functions on an arbitrary
compact group. -/
theorem fourierCoeff_mconvolution_of_memLp_two (hf : MemLp f 2 (haarProb G))
    (hg : MemLp g 2 (haarProb G)) :
    m.fourierCoeff (f ⋆ₘ[haarProb G] g) = m.fourierCoeff g ∘L m.fourierCoeff f := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left 𝕜 fun w ↦ ?_
  let φ : C(G, 𝕜) := ⟨fun x ↦ ⟪w, m.rep x v⟫_𝕜,
    continuous_const.inner (m.continuous_rep.clm_apply continuous_const)⟩
  have hφ (x : G) : φ x = ⟪w, m.rep x v⟫_𝕜 := rfl
  set F := hf.toLp f
  set g' := hg.conj_comp_inv.toLp _
  have hint : Integrable (fun x ↦ φ x • leftRegularLp 𝕜 G x F) (haarProb G) :=
    integrable_continuousMap G ⟨_, φ.continuous.smul (continuous_leftRegularLp_apply F)⟩
  calc ⟪w, m.fourierCoeff (f ⋆ₘ[haarProb G] g) v⟫_𝕜
      = ∫ x, (f ⋆ₘ[haarProb G] g) x * φ x⁻¹ ∂haarProb G := by
        simp only [hφ]
        exact m.inner_fourierCoeff_apply (integrable_continuousMap G
          ⟨_, hf.continuous_mconvolution hg⟩) w v
    _ = ∫ x, ⟪g', φ x • leftRegularLp 𝕜 G x F⟫_𝕜 ∂haarProb G := by
        rw [← integral_inv_eq_self]
        simp only [mconvolution_apply_eq_inner_leftRegular hf hg, Measure.leftRegular_apply,
          ← leftRegularLp_apply, inv_inv, inner_smul_right, mul_comm, F, g']
    _ = ⟪g', convolutionOperator φ F⟫_𝕜 := by
        rw [integral_inner hint, convolutionOperator_apply_eq_integral_leftRegularLp]
    _ = ∫ z, g z⁻¹ * ⟪w, m.rep z (m.fourierCoeff f v)⟫_𝕜 ∂haarProb G := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg.conj_comp_inv.coeFn_toLp, coeFn_convolutionOperator φ F] with z hz hzF
        rw [hz, hzF, convolutionCLM_inner_rep_apply m w v hφ hf z, RCLike.inner_apply,
          RCLike.conj_conj, mul_comm]
    _ = ⟪w, (m.fourierCoeff g ∘L m.fourierCoeff f) v⟫_𝕜 := by
        rw [ContinuousLinearMap.comp_apply, m.inner_fourierCoeff_apply (hg.integrable one_le_two),
          ← integral_inv_eq_self]
        simp only [inv_inv]

/-! ### Constants and point masses -/

/-- At a trivial model the Fourier coefficient is the integral. -/
theorem fourierCoeff_eq_integral_smul_one (hm : ∀ x, m.rep x = 1) (f : G → 𝕜) :
    m.fourierCoeff f = (∫ y, f y ∂haarProb G) • 1 := by
  simp only [fourierCoeff_def, hm]
  exact integral_smul_const f _

/-- The Fourier coefficient of the constant function `1` vanishes at every nontrivial model. -/
theorem fourierCoeff_one_eq_zero (hm : ∃ x, m.rep x ≠ 1) :
    m.fourierCoeff (1 : G → 𝕜) = 0 := by
  obtain ⟨x, hx⟩ := hm
  have hne : m.rep.toRepresentation ≠ Representation.trivial 𝕜 G _ := fun h ↦
    hx (ContinuousLinearMap.ext fun v ↦ by
      simpa only [ContRepresentation.toRepresentation_apply, Representation.trivial_apply,
        one_apply_eq_self] using congr($h x v))
  ext1 v
  rw [zero_apply, ← Submodule.mem_bot 𝕜, ← m.isIrreducible.invariants_eq_bot hne,
    Representation.mem_invariants]
  intro y
  -- Right translation fixes the constant function, so its coefficient has invariant range.
  have h := m.fourierCoeff_comp_mul_right (fun _ ↦ (1 : 𝕜)) y
  rw [← Pi.one_def] at h
  rw [ContRepresentation.toRepresentation_apply, ← ContinuousLinearMap.comp_apply, ← h]

/-- The Fourier coefficient of the indicator of a point `x` is the mass of `x` times the action
operator of `x⁻¹`. On a finite group the mass is `1 / |G|`. -/
theorem fourierCoeff_indicator_singleton [MeasurableSingletonClass G] (x : G) :
    m.fourierCoeff (Set.indicator {x} 1) = ((haarProb G).real {x} : 𝕜) • m.rep x⁻¹ := by
  have h (y : G) : ({x} : Set G).indicator (1 : G → 𝕜) y • m.rep y⁻¹ =
      ({x} : Set G).indicator (fun _ ↦ m.rep x⁻¹) y := by
    by_cases hy : y = x
    · simp [hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      exact zero_smul 𝕜 (m.rep y⁻¹)
  simp only [fourierCoeff_def, h]
  rw [integral_indicator_const _ (measurableSet_singleton x), RCLike.real_smul_eq_coe_smul (K := 𝕜)]

end TauCeti.IrrepModel
