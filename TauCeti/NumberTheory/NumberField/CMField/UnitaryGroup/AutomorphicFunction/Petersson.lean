/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.Analysis.InnerProductSpace.SesquilinearForm

/-!
# The Petersson product on adelic unitary groups

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with adelic
unitary group `G(s) = G_∞(s) × G_f`. This file defines the Petersson product of functions on
`G(s)` and the sesquilinear form it defines on bounded automorphic functions.

`G(s)` carries no distinguished measure here, so the measure is a parameter: a measure `ν` on
`G(s)`, meant to be the quotient measure of `Γ_V \ G(s)` (the cutoff measure
`MeasureTheory.Measure.cutoffMeasure` of the counting measure on the rational points and a Haar
measure on `G(s)`).

## Main definitions

* `TauCeti.adelicUnitaryGroup.petersson ν F F'`: the Petersson product `∫ conj F · F' dν`, and
  `TauCeti.FramedHermitianSpace.peterssonForm V ν`, the sesquilinear form it defines on bounded
  automorphic functions when `ν` is finite.
* `TauCeti.FramedHermitianSpace.peterssonCore V μ`: the Petersson product over `Γ_V \ G(s)` as a
  positive definite inner product on bounded automorphic functions.

## Main results

* `TauCeti.adelicUnitaryGroup.conj_petersson`, `TauCeti.adelicUnitaryGroup.petersson_self`: the
  Petersson product is conjugate symmetric and `⟨F, F⟩ = ∫ ‖F‖²`.
* `TauCeti.FramedHermitianSpace.peterssonForm_self_eq_zero_iff`: for finite `ν`, `⟨F, F⟩ = 0`
  exactly when `F` vanishes `ν`-almost everywhere.
* `TauCeti.FramedHermitianSpace.isSymm_peterssonForm`: the Petersson form is hermitian.
* `TauCeti.FramedHermitianSpace.peterssonForm_cutoffMeasure_self_eq_zero_iff` and
  `TauCeti.FramedHermitianSpace.re_peterssonForm_cutoffMeasure_self_pos`: definiteness and
  positivity over `Γ_V \ G(s)`.
* `TauCeti.FramedHermitianSpace.exists_basis_peterssonForm_orthonormal`: a finite-dimensional space
  of bounded automorphic functions has a basis that is orthonormal for the Petersson product.
* `TauCeti.FramedHermitianSpace.peterssonForm_boundedAutomorphicRepresentation`: right
  translation by `G_f` preserves the Petersson product over `Γ_V \ G(s)`, for the cutoff measure
  `Γ_V.cutoffMeasure μ` of a right invariant, left `Γ_V`-invariant `μ` with an orbit cutoff, when
  the cutoff measure is finite.
* `TauCeti.FramedHermitianSpace.peterssonForm_boundedAutomorphicRepresentation_right_of_mem`: right
  translation of `F'` by an element of `K` does not change `⟨F, F'⟩` if `F` has level `K`.
* `TauCeti.FramedHermitianSpace.peterssonForm_smoothAverage_of_mem`: averaging `F'` over a compact
  subgroup `K` of `G_f` does not change `⟨F, F'⟩` if `F` has level `K`.
* `TauCeti.FramedHermitianSpace.petersson_comp_mul_right`: for measurable `F`, `F'` invariant under
  left multiplication by `Γ_V` and `x ∈ G(s)`, `⟨F(· x), F'⟩ = ⟨F, F'(· x⁻¹)⟩` for the same cutoff
  measure: right translation by `x` is adjoint to right translation by `x⁻¹`.

## Attribution

Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6,
`src/Lib/Adelic/AutomorphicForms/Basic.lean` (`New.Space.petersson`), which descends from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0). Here the measure is a parameter.
`TauCeti.FramedHermitianSpace.peterssonForm_cutoffMeasure_self_eq_zero_iff` is the counterpart of
`New.Space.IsAutomorphic.eq_zero_of_petersson_self` in the same file, and the positive definite
product `TauCeti.FramedHermitianSpace.peterssonCore` is the counterpart of
`New.Space.peterssonCore` there, which is defined on the forms of a type. The use of an orthonormal
basis is adapted from `New.Space.volume_mul_trace_eq` in
`src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of the same repository.

`TauCeti.FramedHermitianSpace.petersson_comp_mul_right` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean`, declarations
`New.Space.integral_comp_mul_right` and `New.Space.IsAutomorphic.petersson_comp_mul_right`. Here
translation invariance over `Γ_V \ G(s)` is `MeasureTheory.identDistrib_cutoffMeasure_mul_right`.
-/

public section

noncomputable section

open BoundedContinuousFunction MeasureTheory NumberField
open scoped BoundedContinuousFunction ComplexConjugate

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

namespace adelicUnitaryGroup

variable [MeasurableSpace (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))

/-- The **Petersson product** `⟨F, F'⟩ = ∫ conj F(g) · F'(g) dν(g)` of two functions on `G(s)`
for a measure `ν` on `G(s)`. For left `Γ_V`-invariant `F` and `F'` and the quotient measure `ν`
of `Γ_V \ G(s)`, it is the Petersson product of automorphic functions. -/
def petersson (F F' : adelicUnitaryGroup E s → ℂ) : ℂ :=
  ∫ g, conj (F g) * F' g ∂ν

theorem petersson_def (F F' : adelicUnitaryGroup E s → ℂ) :
    petersson ν F F' = ∫ g, conj (F g) * F' g ∂ν :=
  (rfl)

/-- The Petersson product is conjugate symmetric: `conj ⟨F, F'⟩ = ⟨F', F⟩`. -/
theorem conj_petersson (F F' : adelicUnitaryGroup E s → ℂ) :
    conj (petersson ν F F') = petersson ν F' F := by
  simp only [petersson_def, ← integral_conj, map_mul, Complex.conj_conj, mul_comm]

/-- The Petersson product is additive in the first argument when both integrands are
integrable. -/
theorem petersson_add_left {F₁ F₂ F' : adelicUnitaryGroup E s → ℂ}
    (h₁ : Integrable (fun g ↦ conj (F₁ g) * F' g) ν)
    (h₂ : Integrable (fun g ↦ conj (F₂ g) * F' g) ν) :
    petersson ν (F₁ + F₂) F' = petersson ν F₁ F' + petersson ν F₂ F' := by
  simp only [petersson_def, Pi.add_apply, map_add, add_mul]
  exact integral_add h₁ h₂

/-- The Petersson product is additive in the second argument when both integrands are
integrable. -/
theorem petersson_add_right {F F₁ F₂ : adelicUnitaryGroup E s → ℂ}
    (h₁ : Integrable (fun g ↦ conj (F g) * F₁ g) ν)
    (h₂ : Integrable (fun g ↦ conj (F g) * F₂ g) ν) :
    petersson ν F (F₁ + F₂) = petersson ν F F₁ + petersson ν F F₂ := by
  simp only [petersson_def, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

/-- The Petersson product is conjugate homogeneous in the first argument:
`⟨c F, F'⟩ = conj c ⟨F, F'⟩`. -/
theorem petersson_smul_left (c : ℂ) (F F' : adelicUnitaryGroup E s → ℂ) :
    petersson ν (c • F) F' = conj c * petersson ν F F' := by
  simp only [petersson_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, integral_const_mul]

/-- The Petersson product is homogeneous in the second argument: `⟨F, c F'⟩ = c ⟨F, F'⟩`. -/
theorem petersson_smul_right (c : ℂ) (F F' : adelicUnitaryGroup E s → ℂ) :
    petersson ν F (c • F') = c * petersson ν F F' := by
  simp only [petersson_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- The Petersson product of a function with itself is `∫ ‖F‖²`. -/
theorem petersson_self (F : adelicUnitaryGroup E s → ℂ) :
    petersson ν F F = ((∫ g, ‖F g‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  simp only [petersson_def, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal]

/-- The Petersson product of a function with itself has nonnegative real part. -/
theorem re_petersson_self_nonneg (F : adelicUnitaryGroup E s → ℂ) :
    0 ≤ (petersson ν F F).re := by
  rw [petersson_self, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ by positivity

end adelicUnitaryGroup

namespace FramedHermitianSpace

variable (V : FramedHermitianSpace E s) [MeasurableSpace (adelicUnitaryGroup E s)]
  [OpensMeasurableSpace (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))
  [IsFiniteMeasure ν]

/-- For bounded automorphic `F` and `F'` and a finite measure `ν`, the integrand
`conj F · F'` of the Petersson product is integrable. -/
theorem integrable_conj_mul (F F' : V.BoundedAutomorphicFunction) :
    Integrable (fun g ↦ conj (F g) * F' g) ν :=
  ((star F.val * F'.val).integrable ν).congr (.of_forall fun g ↦ by simp)

/-- The **Petersson product** on bounded automorphic functions for a finite measure `ν` on
`G(s)`, as a sesquilinear form: conjugate linear in the first and linear in the second
argument. -/
def peterssonForm : V.BoundedAutomorphicFunction →ₗ⋆[ℂ] V.BoundedAutomorphicFunction →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun F F' ↦ adelicUnitaryGroup.petersson ν F F')
    (fun F₁ F₂ F' ↦ by
      rw [Submodule.coe_add, FunLike.coe_add]
      exact adelicUnitaryGroup.petersson_add_left ν (V.integrable_conj_mul ν F₁ F')
        (V.integrable_conj_mul ν F₂ F'))
    (fun c F F' ↦ by
      rw [Submodule.coe_smul, FunLike.coe_smul]
      exact adelicUnitaryGroup.petersson_smul_left ν c _ _)
    (fun F F₁ F₂ ↦ by
      rw [Submodule.coe_add, FunLike.coe_add]
      exact adelicUnitaryGroup.petersson_add_right ν (V.integrable_conj_mul ν F F₁)
        (V.integrable_conj_mul ν F F₂))
    (fun c F F' ↦ by
      rw [Submodule.coe_smul, FunLike.coe_smul]
      exact adelicUnitaryGroup.petersson_smul_right ν c _ _)

variable {V ν}

@[simp]
theorem peterssonForm_apply (F F' : V.BoundedAutomorphicFunction) :
    V.peterssonForm ν F F' = adelicUnitaryGroup.petersson ν F F' :=
  (rfl)

variable (V ν) in
/-- The Petersson form on bounded automorphic functions is hermitian. -/
theorem isSymm_peterssonForm : (V.peterssonForm ν).IsSymm :=
  ⟨fun F F' ↦ by simpa only [peterssonForm_apply] using adelicUnitaryGroup.conj_petersson ν F F'⟩

/-- For a finite measure `ν`, the Petersson product of a bounded automorphic function `F` with
itself vanishes exactly when `F` vanishes `ν`-almost everywhere. -/
theorem peterssonForm_self_eq_zero_iff (F : V.BoundedAutomorphicFunction) :
    V.peterssonForm ν F F = 0 ↔ (F : adelicUnitaryGroup E s → ℂ) =ᵐ[ν] 0 := by
  have hint : Integrable (fun g ↦ ‖F g‖ ^ 2) ν :=
    (V.integrable_conj_mul ν F F).norm.congr
      (Filter.Eventually.of_forall fun g ↦ by simp only [norm_mul, Complex.norm_conj, sq])
  rw [peterssonForm_apply, adelicUnitaryGroup.petersson_self, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint]
  simp [Filter.EventuallyEq]

-- `Γ_V` is countable with measurable singletons, so inversion on it is measurable. These are
-- stated directly, since instance search reaches them only slowly.
attribute [local instance] OpensMeasurableSpace.toMeasurableSingletonClass

omit [IsFiniteMeasure ν] in
private theorem measurableInv_rationalPoints [Countable V.rationalPoints] :
    MeasurableInv V.rationalPoints :=
  ⟨measurable_of_countable _⟩

attribute [local instance] measurableInv_rationalPoints

/-- **The Petersson product over `Γ_V \ G(s)` is definite.** The product taken against
`ν = Γ_V.cutoffMeasure μ`, for a measure `μ` on `G(s)` that is invariant under `Γ_V` and positive on
nonempty open sets and such that `ν` is finite: a bounded automorphic function `F` has `⟨F, F⟩ = 0`
exactly when `F = 0`. -/
theorem peterssonForm_cutoffMeasure_self_eq_zero_iff [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [μ.IsOpenPosMeasure] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)] (F : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F F = 0 ↔ F = 0 := by
  have : MeasurableSMul₂ V.rationalPoints (adelicUnitaryGroup E s) :=
    ⟨measurable_fst.subtypeVal.mul measurable_snd⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [peterssonForm_self_eq_zero_iff] at h
  have hU : IsOpen {g | F g ≠ 0} := isOpen_ne_fun F.continuous continuous_const
  -- unfold the indicator of the open set `F ≠ 0`, which is invariant under the rational points
  have h_null : μ {g | F g ≠ 0} = 0 := by
    rw [← lintegral_indicator_one hU.measurableSet,
      ← lintegral_cutoffMeasure_lintegral (ν := (Measure.count : Measure V.rationalPoints))
        (measurable_one.indicator hU.measurableSet)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h] with g hg
    simp [Set.indicator, Subgroup.smul_def, F.rationalPoint_mul (SetLike.coe_mem _), hg]
  have h_empty := (hU.measure_eq_zero_iff μ).1 h_null
  ext g
  simpa using Set.eq_empty_iff_forall_notMem.1 h_empty g

/-- **The Petersson product over `Γ_V \ G(s)` is positive.** The product taken against
`ν = Γ_V.cutoffMeasure μ`, for a measure `μ` on `G(s)` that is invariant under `Γ_V` and positive on
nonempty open sets and such that `ν` is finite: `⟨F, F⟩ > 0` for every nonzero bounded automorphic
function `F`. -/
theorem re_peterssonForm_cutoffMeasure_self_pos [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [μ.IsOpenPosMeasure] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)] {F : V.BoundedAutomorphicFunction}
    (hF : F ≠ 0) : 0 < (V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F F).re := by
  rw [peterssonForm_apply]
  refine (adelicUnitaryGroup.re_petersson_self_nonneg _ _).lt_of_ne' fun h ↦ hF ?_
  rw [adelicUnitaryGroup.petersson_self, Complex.ofReal_re] at h
  exact (peterssonForm_cutoffMeasure_self_eq_zero_iff (μ := μ) F).1
    (by rw [peterssonForm_apply, adelicUnitaryGroup.petersson_self, h, Complex.ofReal_zero])

variable (V) in
/-- **The Petersson inner product.** For a measure `μ` on `G(s)` that is invariant under `Γ_V` and
positive on nonempty open sets and such that `Γ_V.cutoffMeasure μ` is finite, the Petersson product
over `Γ_V \ G(s)` is a positive definite inner product on the bounded automorphic functions. It is
not an instance, as it depends on `μ` and its norm is not the supremum norm. Spaces of forms carry
its pullback `InnerProductSpace.Core.comap`. -/
@[instance_reducible]
def peterssonCore [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] (μ : Measure (adelicUnitaryGroup E s)) [SFinite μ]
    [μ.IsOpenPosMeasure] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)] :
    InnerProductSpace.Core ℂ V.BoundedAutomorphicFunction where
  inner F F' := V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F F'
  conj_inner_symm F F' := (V.isSymm_peterssonForm _).eq F' F
  re_inner_nonneg F := by
    rw [peterssonForm_apply]
    exact adelicUnitaryGroup.re_petersson_self_nonneg _ _
  add_left F₁ F₂ F' := by rw [map_add, LinearMap.add_apply]
  smul_left F F' c := by rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  definite F hF := (peterssonForm_cutoffMeasure_self_eq_zero_iff F).1 hF

/-- The inner product of `peterssonCore` is the Petersson form over `Γ_V \ G(s)`. -/
@[simp]
theorem peterssonCore_inner [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] (μ : Measure (adelicUnitaryGroup E s)) [SFinite μ]
    [μ.IsOpenPosMeasure] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)] (F F' : V.BoundedAutomorphicFunction) :
    (V.peterssonCore μ).inner F F' = V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F F' :=
  (rfl)

/-- **Orthonormal bases of automorphic functions.** Let `μ` be a measure on `G(s)` that is invariant
under `Γ_V` and positive on nonempty open sets and such that `Γ_V.cutoffMeasure μ` is finite. A
finite-dimensional space `W` of bounded automorphic functions has a basis that is orthonormal for
the Petersson product over `Γ_V \ G(s)`. -/
theorem exists_basis_peterssonForm_orthonormal [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] (μ : Measure (adelicUnitaryGroup E s)) [SFinite μ]
    [μ.IsOpenPosMeasure] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
    (W : Submodule ℂ V.BoundedAutomorphicFunction) [FiniteDimensional ℂ W] :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W, ∀ i j,
      V.peterssonForm (V.rationalPoints.cutoffMeasure μ) (b i).val (b j).val =
        if i = j then 1 else 0 := by
  simpa only [LinearMap.domRestrict₁₂_apply] using
    LinearMap.IsSymm.exists_basis_orthonormal (𝕜 := ℂ) (E := W)
      (h := (V.peterssonForm (V.rationalPoints.cutoffMeasure μ)).domRestrict₁₂ W W)
      ((V.isSymm_peterssonForm _).domRestrict W) fun v hv ↦ by
        simpa only [LinearMap.domRestrict₁₂_apply, RCLike.re_eq_complex_re] using
          re_peterssonForm_cutoffMeasure_self_pos (μ := μ) (Subtype.coe_ne_coe.2 hv)

/-- Right translation by `G_f` preserves the Petersson product over `Γ_V \ G(s)`: the product
taken against `ν = Γ_V.cutoffMeasure μ` (`Subgroup.cutoffMeasure`), the measure computing integrals
over `Γ_V \ G(s)`, for a right invariant `μ` on `G(s)` such that `ν` is finite. -/
theorem peterssonForm_boundedAutomorphicRepresentation [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [μ.IsMulRightInvariant] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)] (a : finiteAdelicUnitaryGroup E ι)
    (F F' : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure μ) (V.boundedAutomorphicRepresentation a F)
      (V.boundedAutomorphicRepresentation a F') =
      V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F F' := by
  simp only [peterssonForm_apply, adelicUnitaryGroup.petersson_def,
    coe_boundedAutomorphicRepresentation_apply, rightRegular_apply]
  have : MeasurableSMul₂ V.rationalPoints (adelicUnitaryGroup E s) :=
    ⟨measurable_fst.subtypeVal.mul measurable_snd⟩
  refine (identDistrib_cutoffMeasure_mul_right (adelicUnitaryGroup.ofFinite E s a)
    (by fun_prop : Measurable fun g ↦ conj (F g) * F' g) fun γ g ↦ ?_).integral_eq
  simp only [Subgroup.smul_def, smul_eq_mul, F.rationalPoint_mul γ.property,
    F'.rationalPoint_mul γ.property]

/-- Let `F` be a bounded automorphic function of level `K` and `k ∈ K`. Right translation of the
second argument by `k` does not change the Petersson product with `F` over `Γ_V \ G(s)`, taken
against `Γ_V.cutoffMeasure μ` for a right invariant `μ` on `G(s)` that is left invariant under
`Γ_V`, if this measure is finite. -/
theorem peterssonForm_boundedAutomorphicRepresentation_right_of_mem
    [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [μ.IsMulRightInvariant] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel K) {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ K) (F' : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F (V.boundedAutomorphicRepresentation k F') =
      V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F F' := by
  -- `k` fixes `F` and preserves the Petersson product
  have hkF : V.boundedAutomorphicRepresentation k F = F := by
    ext g
    simpa using (V.mem_boundedAutomorphicFunctionsOfLevel_iff _ _).1 hF k hk g
  simpa only [hkF] using peterssonForm_boundedAutomorphicRepresentation (μ := μ) k F F'

/-- **Averages over a level and the Petersson product.** Let `K` be a compact subgroup of `G_f` and
let `F` be a bounded automorphic function of level `K`. The Petersson product over `Γ_V \ G(s)` of
`F` with the average over `K` of the right translates of a bounded automorphic function `F'` is its
product with `F'`. The product is taken against `Γ_V.cutoffMeasure μ` for a right invariant `μ` on
`G(s)` that is left invariant under `Γ_V`, if this measure is finite. -/
theorem peterssonForm_smoothAverage_of_mem [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [μ.IsMulRightInvariant] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} [CompactSpace K]
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel K)
    (F' : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F
        (Representation.smoothAverage (V.boundedAutomorphicRepresentation.comp K.subtype)
          (hasUnitProOrder_of_algebra ℚ) F') =
      V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F F' := by
  refine Representation.map_smoothAverage_of_forall_apply_eq _ _ (V.peterssonForm _ F) fun k ↦ ?_
  simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype] using
    peterssonForm_boundedAutomorphicRepresentation_right_of_mem (μ := μ) hF k.property F'

/-- Right translation by `x` is adjoint to right translation by `x⁻¹` for the Petersson product
over `Γ_V \ G(s)`: `⟨F(· x), F'⟩ = ⟨F, F'(· x⁻¹)⟩` for measurable `F`, `F'` invariant under left
multiplication by `Γ_V`, the product taken against `Γ_V.cutoffMeasure μ` for a right invariant `μ`
on `G(s)`. No integrability is assumed: the Petersson product is a Bochner integral, and the two
integrands have the same law. -/
theorem petersson_comp_mul_right [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [μ.IsMulRightInvariant] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    {F F' : adelicUnitaryGroup E s → ℂ} (hF : Measurable F) (hF' : Measurable F')
    (hF_inv : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (hF'_inv : ∀ γ ∈ V.rationalPoints, ∀ g, F' (γ * g) = F' g) (x : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.petersson (V.rationalPoints.cutoffMeasure μ) (fun g ↦ F (g * x)) F' =
      adelicUnitaryGroup.petersson (V.rationalPoints.cutoffMeasure μ) F
        (fun g ↦ F' (g * x⁻¹)) := by
  have : MeasurableSMul₂ V.rationalPoints (adelicUnitaryGroup E s) :=
    ⟨measurable_fst.subtypeVal.mul measurable_snd⟩
  have hinv (γ : V.rationalPoints) (g : adelicUnitaryGroup E s) :
      conj (F (γ • g)) * F' (γ • g * x⁻¹) = conj (F g) * F' (g * x⁻¹) := by
    simp only [Subgroup.smul_def, smul_eq_mul, mul_assoc, hF_inv _ γ.property,
      hF'_inv _ γ.property]
  simpa only [adelicUnitaryGroup.petersson_def, mul_inv_cancel_right] using
    (identDistrib_cutoffMeasure_mul_right x
      (by fun_prop : Measurable fun g ↦ conj (F g) * F' (g * x⁻¹)) hinv).integral_eq

end FramedHermitianSpace

end TauCeti
