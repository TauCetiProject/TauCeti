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
import TauCeti.RepresentationTheory.Invariants

/-!
# Operator-valued Fourier coefficients on a compact group

Let `G` be a compact group with normalized Haar measure and let `m` be a model of an irreducible
unitary representation of `G`. The **Fourier coefficient** of a function `f` at `m` is the operator

`m.fourierCoeff f = ∫ y, f y • m.rep y⁻¹ ∂haarProb G`

on the carrier of `m`. On a noncommutative group these operators replace the scalar coefficients
of `f` against characters. This file proves their formal properties: linearity, the bound by the
`L¹` norm, and the behaviour under translation, reflection, convolution and change of model.

With the inverse `y⁻¹` in the definition, `f` is recovered as the sum of
`dim m * trace (m.fourierCoeff f ∘ m.rep x)`, and convolution becomes composition in the reverse
order. Parseval's identity and Fourier inversion are in
`TauCeti/RepresentationTheory/Compact/OperatorFourier/Parseval.lean` and
`TauCeti/RepresentationTheory/Compact/OperatorFourier/Inversion.lean`.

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
  multiplication.
* `TauCeti.IrrepModel.exists_fourierCoeff_eq_of_unitarilyEquivalent`: equivalent models have
  unitarily conjugate coefficients.
* `TauCeti.IrrepModel.fourierCoeff_one_eq_zero`: the coefficient of the constant function `1`
  vanishes at every nontrivial model.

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

/-- The Fourier coefficient only depends on the almost everywhere class of the function. -/
theorem fourierCoeff_congr_ae (h : f =ᵐ[haarProb G] g) : m.fourierCoeff f = m.fourierCoeff g :=
  integral_congr_ae (h.mono fun y hy ↦ by simp only [hy])

@[simp]
theorem fourierCoeff_zero : m.fourierCoeff (0 : G → 𝕜) = 0 :=
  (integral_congr_ae (.of_forall fun y ↦ zero_smul 𝕜 (m.rep y⁻¹))).trans
    (integral_zero G _)

theorem fourierCoeff_add (hf : Integrable f (haarProb G)) (hg : Integrable g (haarProb G)) :
    m.fourierCoeff (f + g) = m.fourierCoeff f + m.fourierCoeff g :=
  (integral_congr_ae (.of_forall fun y ↦ add_smul (f y) (g y) (m.rep y⁻¹))).trans
    (integral_add (m.integrable_smul_rep_inv hf) (m.integrable_smul_rep_inv hg))

theorem fourierCoeff_sub (hf : Integrable f (haarProb G)) (hg : Integrable g (haarProb G)) :
    m.fourierCoeff (f - g) = m.fourierCoeff f - m.fourierCoeff g :=
  (integral_congr_ae (.of_forall fun y ↦ sub_smul (f y) (g y) (m.rep y⁻¹))).trans
    (integral_sub (m.integrable_smul_rep_inv hf) (m.integrable_smul_rep_inv hg))

@[simp]
theorem fourierCoeff_neg (f : G → 𝕜) : m.fourierCoeff (-f) = -m.fourierCoeff f :=
  (integral_congr_ae (.of_forall fun y ↦ neg_smul (f y) (m.rep y⁻¹))).trans (integral_neg _)

@[simp]
theorem fourierCoeff_smul (c : 𝕜) (f : G → 𝕜) :
    m.fourierCoeff (c • f) = c • m.fourierCoeff f :=
  (integral_congr_ae (.of_forall fun y ↦ smul_assoc c (f y) (m.rep y⁻¹))).trans
    (integral_smul c _)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Every action operator of a model has operator norm `1`. -/
@[simp]
theorem norm_rep_apply (x : G) : ‖m.rep x‖ = 1 := by
  have : Nontrivial (EuclideanSpace 𝕜 (Fin m.dim)) :=
    Representation.IsIrreducible.nontrivial m.isIrreducible
  exact ContinuousLinearMap.homothety_norm _ fun v ↦ by rw [m.isUnitary.norm_map, one_mul]

/-- **The Fourier coefficient is bounded by the `L¹` norm.** -/
theorem norm_fourierCoeff_le (f : G → 𝕜) : ‖m.fourierCoeff f‖ ≤ ∫ y, ‖f y‖ ∂haarProb G := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_))
  simp only [norm_smul, norm_rep_apply, mul_one]

/-! ### Translation, reflection and change of model -/

/-- Composing with linear equivalences on both sides commutes with the Haar integral of operators.
Unlike `ContinuousLinearMap.integral_comp_comp`, this needs no integrability, so the translation
rules below hold for every function. -/
private theorem integral_equiv_comp_comp_symm {V V' W W' : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup V'] [NormedSpace 𝕜 V']
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup W'] [NormedSpace 𝕜 W']
    [NormedSpace ℝ (V →L[𝕜] W)] [NormedSpace ℝ (V' →L[𝕜] W')]
    (a : V ≃L[𝕜] V') (b : W ≃L[𝕜] W') (F : G → V →L[𝕜] W) :
    ∫ y, (b : W →L[𝕜] W') ∘L F y ∘L (a.symm : V' →L[𝕜] V) ∂haarProb G =
      (b : W →L[𝕜] W') ∘L (∫ y, F y ∂haarProb G) ∘L (a.symm : V' →L[𝕜] V) :=
  (a.arrowCongr b).integral_comp_comm F

/-- The action operator of a group element, as a continuous linear equivalence. -/
private noncomputable def repEquiv (x : G) :
    EuclideanSpace 𝕜 (Fin m.dim) ≃L[𝕜] EuclideanSpace 𝕜 (Fin m.dim) :=
  ContinuousLinearEquiv.unitsEquiv 𝕜 _ (m.rep.toMonoidHom.toHomUnits x)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem coe_repEquiv (x : G) :
    (m.repEquiv x : EuclideanSpace 𝕜 (Fin m.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin m.dim)) = m.rep x :=
  (rfl)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem coe_repEquiv_symm (x : G) :
    ((m.repEquiv x).symm : EuclideanSpace 𝕜 (Fin m.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin m.dim)) =
      m.rep x⁻¹ :=
  (rfl)

/-- **Left translation.** The coefficient of `y ↦ f (x⁻¹ * y)` is the coefficient of `f` composed
on the right with `m.rep x⁻¹`. -/
theorem fourierCoeff_comp_inv_mul (f : G → 𝕜) (x : G) :
    m.fourierCoeff (fun y ↦ f (x⁻¹ * y)) = m.fourierCoeff f ∘L m.rep x⁻¹ := by
  have h := integral_equiv_comp_comp_symm (m.repEquiv x) (.refl 𝕜 _) fun y ↦ f y • m.rep y⁻¹
  rw [coe_repEquiv_symm] at h
  rw [fourierCoeff_def, ← integral_mul_left_eq_self _ x]
  refine Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_)) h
  ext1 v
  simp

/-- The left regular representation composes Fourier coefficients on the right with the action of
the inverse. -/
theorem fourierCoeff_leftRegularLp (f : Lp 𝕜 2 (haarProb G)) (x : G) :
    m.fourierCoeff (leftRegularLp 𝕜 G x f) = m.fourierCoeff f ∘L m.rep x⁻¹ :=
  (m.fourierCoeff_congr_ae (coeFn_leftRegularLp x f)).trans (m.fourierCoeff_comp_inv_mul f x)

/-- **Right translation.** The coefficient of `y ↦ f (y * x)` is the coefficient of `f` composed
on the left with `m.rep x`. -/
theorem fourierCoeff_comp_mul_right (f : G → 𝕜) (x : G) :
    m.fourierCoeff (fun y ↦ f (y * x)) = m.rep x ∘L m.fourierCoeff f := by
  have h := integral_equiv_comp_comp_symm (.refl 𝕜 _) (m.repEquiv x) fun y ↦ f y • m.rep y⁻¹
  rw [coe_repEquiv] at h
  rw [fourierCoeff_def, ← integral_mul_right_eq_self _ x⁻¹]
  refine Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_)) h
  ext1 v
  simp

/-- **Reflection.** The coefficient of `y ↦ conj (f y⁻¹)` is the adjoint of the coefficient
of `f`. -/
theorem fourierCoeff_conj_comp_inv (f : G → 𝕜) :
    m.fourierCoeff (fun y ↦ conj (f y⁻¹)) = ContinuousLinearMap.adjoint (m.fourierCoeff f) := by
  have h := (starL' ℝ : (EuclideanSpace 𝕜 (Fin m.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin m.dim)) ≃L[ℝ]
    _).integral_comp_comm (μ := haarProb G) fun y ↦ f y • m.rep y⁻¹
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
  refine Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_))
    (integral_equiv_comp_comp_symm e.toContinuousLinearEquiv e.toContinuousLinearEquiv
      fun y ↦ f y • m.rep y⁻¹)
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
    hx (ContinuousLinearMap.ext fun v ↦ congr($h x v))
  ext1 v
  rw [zero_apply, ← Submodule.mem_bot 𝕜, ← m.isIrreducible.invariants_eq_bot hne]
  -- Right translation fixes the constant function, so its coefficient has invariant range.
  exact fun y ↦ congr($(m.fourierCoeff_comp_mul_right (fun _ ↦ 1) y) v).symm

/-- The Fourier coefficient of the indicator of the identity is the mass of the identity times the
identity operator. On a finite group the mass is `1 / |G|`. -/
theorem fourierCoeff_indicator_singleton_one [MeasurableSingletonClass G] :
    m.fourierCoeff (Set.indicator {1} 1) = ((haarProb G).real {1} : 𝕜) • 1 := by
  have h (y : G) : ({1} : Set G).indicator (1 : G → 𝕜) y • m.rep y⁻¹ =
      ({1} : Set G).indicator (fun _ ↦ 1) y := by
    by_cases hy : y = 1
    · simp [hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      exact zero_smul 𝕜 (m.rep y⁻¹)
  simp only [fourierCoeff_def, h]
  rw [integral_indicator_const _ (measurableSet_singleton 1), RCLike.real_smul_eq_coe_smul (K := 𝕜)]

end TauCeti.IrrepModel
