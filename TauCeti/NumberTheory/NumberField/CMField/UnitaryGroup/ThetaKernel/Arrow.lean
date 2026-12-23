/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType

/-!
# Arrows of a theta kernel: lifts of forms

Let `Θ = (ω, θ)` be a theta kernel for hermitian spaces `S` and `T`, with theta lift
`L_φ y (h) = ∫ θ (ω (g, h) φ) y(g) dν(g)` (`TauCeti.FramedHermitianSpace.ThetaKernel.lift`). A
datum `φ` is an *arrow* from `e` to `e'` if every form `y` of type `e` on `S` has rapid decay and
`L_φ y` is (the function of) a form of type `e'` on `T`. The lift by an arrow is then a linear map
from forms of type `e` to forms of type `e'`, and the transposition and adjointness of theta lifts
hold for forms of a type. On a subspace of arrows, the lift is bilinear in the datum and the form.

## Main definitions

* `TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow`: `φ` is an arrow from `e` to `e'`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.formLift`: the lift `y ↦ L_φ y` by an arrow,
  as a linear map between spaces of forms of a type.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.formLiftLinear`: on a subspace `M` of arrows,
  the bilinear map `(φ, y) ↦ L_φ y` from `M` and forms of type `e` to forms of type `e'`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.arrowLift`: the lift by an arbitrary datum, equal to
  `IsArrow.formLift` for an arrow and to `0` otherwise, so that lifts by data can be named before
  they are shown to be arrows.

## Main results

* `TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.hasRapidDecay`: forms of the source type of an
  arrow have rapid decay.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.omega_ofFinite`,
  `TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.toRepresentation_formLift`: over
  `Γ_S \ G(s)`, `ω (k, k') φ` is an arrow for finite points `k`, `k'`, and right translation of
  `L_φ y` by `k'` is `L_{ω (k, k') φ}` of the right translate of `y` by `k`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.toRepresentation_formLift_of_eq_smul`:
  if `ω (k, k') φ = c • φ'` for an arrow `φ'`, right translation of `L_φ y` by `k'` gives `c` times
  the lift by `φ'` of the right translate of `y` by `k`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.formLift_comp_formLift_of_eq_smul`: if a finite
  point of the middle group sends the data of two composable arrows to `c` and `d` times two other
  data, the composite of the lifts is `d c` times the composite of the lifts by the other data.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.integral_mul_formLift_swap`: if `φ` is also
  an arrow from `ε'` to `ε` for the kernel with the groups exchanged, `∫ z · L_φ y = ∫ y · L^t_φ z`
  for forms `y` of type `e` and `z` of type `ε'`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.peterssonForm_formLift`: if moreover
  `ε' = conj e'` and `e = conj ε`, then `⟨L_φ y, x⟩ = ⟨y, conj (L^t_φ (conj x))⟩` for forms `x` of
  type `e'`: the adjoint of the lift is the descent.

## Attribution

Ported from `New.formLift`, `New.IsArrow`, `New.conjForm`, `New.IsArrow.coe_formLift`,
`New.IsArrow.formRep_formLift`, `New.IsArrow.integral_mul_formLift_swap` and
`New.IsArrow.inner_formLift_adjoint` in `src/Lib/Weil/Lift.lean` of grh-lean at `72fead1`
(https://github.com/lsernau/grh-lean, Apache 2.0). Here the lift of forms is defined for each
arrow, rather than for all data through left inverses, and the measures are parameters;
`arrowLift` names a lift for every datum, as `New.formLift` did, but is `0` off the arrows.
`IsArrow.formLift_comp_formLift_of_eq_smul` is ported from `New.Exchange.formLift_comp_eq_smul` in
`src/New/Determinant/Exchange/OneSquare.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0).
-/

public section

noncomputable section

open MeasureTheory NumberField
open scoped ComplexConjugate

namespace TauCeti.FramedHermitianSpace

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {t : κ → ℤˣ}

/-! ### Arrows and the lift of forms -/

namespace ThetaKernel

variable {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] (Θ : ThetaKernel S T X)
  [MeasurableSpace (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  (μs : Measure (infiniteAdelicUnitaryGroup E s)) (μt : Measure (infiniteAdelicUnitaryGroup E t))
  (e : infiniteAdelicUnitaryGroup E s → ℂ) (e' : infiniteAdelicUnitaryGroup E t → ℂ)

/-- The datum `φ` is an **arrow** from `e` to `e'` for the theta kernel `Θ` and the measure `ν`:
every form `y` of type `e` on `S` has rapid decay, and its lift `L_φ y` is the function of a form
of type `e'` on `T`. -/
def IsArrow (φ : X) : Prop :=
  ∀ y : (S.formsOfType μs e).toSubmodule, S.HasRapidDecay (y.val : adelicUnitaryGroup E s → ℂ) ∧
    ∃ z : (T.formsOfType μt e').toSubmodule,
      (z.val : adelicUnitaryGroup E t → ℂ) = Θ.lift ν φ y.val

variable {Θ ν μs μt e e'} {φ : X}

/-- The defining property of an arrow, one form at a time. -/
theorem isArrow_iff : Θ.IsArrow ν μs μt e e' φ ↔
    ∀ y : (S.formsOfType μs e).toSubmodule, S.HasRapidDecay (y.val : adelicUnitaryGroup E s → ℂ) ∧
      ∃ z : (T.formsOfType μt e').toSubmodule,
        (z.val : adelicUnitaryGroup E t → ℂ) = Θ.lift ν φ y.val :=
  Iff.rfl

namespace IsArrow

variable [OpensMeasurableSpace (adelicUnitaryGroup E s)] [IsFiniteMeasure ν]

omit [OpensMeasurableSpace (adelicUnitaryGroup E s)] [IsFiniteMeasure ν] in
/-- If there is an arrow from `e` to `e'`, then every form of type `e` on `S` has rapid decay. -/
theorem hasRapidDecay (hφ : Θ.IsArrow ν μs μt e e' φ) (y : (S.formsOfType μs e).toSubmodule) :
    S.HasRapidDecay (y.val : adelicUnitaryGroup E s → ℂ) :=
  (hφ y).left

/-- The theta lift by an arrow is additive on forms of type `e`. -/
private theorem lift_add (hφ : Θ.IsArrow ν μs μt e e' φ) (y y' : (S.formsOfType μs e).toSubmodule)
    (h : adelicUnitaryGroup E t) :
    Θ.lift ν φ (y + y').val h = Θ.lift ν φ y.val h + Θ.lift ν φ y'.val h := by
  rw [Submodule.coe_add, Submodule.coe_add, FunLike.coe_add]
  exact Θ.lift_add ν φ
    (Θ.integrable_theta_omega_mul ν (hφ y).left y.val.continuous.aestronglyMeasurable φ h)
    (Θ.integrable_theta_omega_mul ν (hφ y').left y'.val.continuous.aestronglyMeasurable φ h)

/-- **The lift of forms by an arrow** `φ` from `e` to `e'`: the linear map `y ↦ L_φ y` from forms
of type `e` on `S` to forms of type `e'` on `T`. -/
def formLift (hφ : Θ.IsArrow ν μs μt e e' φ) :
    (S.formsOfType μs e).toSubmodule →ₗ[ℂ] (T.formsOfType μt e').toSubmodule where
  toFun y := (hφ y).right.choose
  map_add' y y' := Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ by
    simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
    rw [(hφ (y + y')).right.choose_spec, (hφ y).right.choose_spec,
      (hφ y').right.choose_spec, hφ.lift_add]
  map_smul' c y := Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ by
    simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [(hφ (c • y)).right.choose_spec, (hφ y).right.choose_spec, Submodule.coe_smul,
      Submodule.coe_smul, FunLike.coe_smul]
    exact Θ.lift_smul ν φ c _ h

/-- The function of the lift `hφ.formLift y` of a form by an arrow is the theta lift `L_φ y`. -/
@[simp]
theorem coe_formLift (hφ : Θ.IsArrow ν μs μt e e' φ) (y : (S.formsOfType μs e).toSubmodule) :
    ((hφ.formLift y).val : adelicUnitaryGroup E t → ℂ) = Θ.lift ν φ y.val :=
  (hφ y).right.choose_spec

/-- On a subspace consisting of arrows, the lift is bilinear in the datum and the form. -/
def formLiftLinear {M : Submodule ℂ X} (hM : ∀ φ : M, Θ.IsArrow ν μs μt e e' φ.val) :
    M →ₗ[ℂ] (S.formsOfType μs e).toSubmodule →ₗ[ℂ] (T.formsOfType μt e').toSubmodule where
  toFun φ := (hM φ).formLift
  map_add' φ ψ := by
    refine LinearMap.ext fun y ↦ Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ ?_
    simp only [LinearMap.add_apply, Submodule.coe_add, FunLike.coe_add, Pi.add_apply, coe_formLift]
    have hy := (hM φ y).left
    exact Θ.lift_add_datum ν
      (Θ.integrable_theta_omega_mul ν hy y.val.continuous.aestronglyMeasurable φ.val h)
      (Θ.integrable_theta_omega_mul ν hy y.val.continuous.aestronglyMeasurable ψ.val h)
  map_smul' c φ := by
    refine LinearMap.ext fun y ↦ Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ ?_
    simp only [RingHom.id_apply, LinearMap.smul_apply, Submodule.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, coe_formLift, lift_smul_datum]

@[simp]
theorem formLiftLinear_apply {M : Submodule ℂ X} (hM : ∀ φ : M, Θ.IsArrow ν μs μt e e' φ.val)
    (φ : M) : formLiftLinear hM φ = (hM φ).formLift := by rfl

end IsArrow

/-! ### Equivariance -/

section Equivariance

variable [OpensMeasurableSpace (adelicUnitaryGroup E s)] [MeasurableMul₂ (adelicUnitaryGroup E s)]
  [Countable S.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
  [μ.IsMulRightInvariant] [SMulInvariantMeasure S.rationalPoints (adelicUnitaryGroup E s) μ]
  [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]

omit [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)] in
/-- The lift by `ω (k, k') φ` of the right translate of `y` by a finite point `k` is the right
translate by `k'` of the lift of `y` by `φ`, over `Γ_S \ G(s)`. -/
theorem lift_omega_ofFinite (y : S.BoundedAutomorphicFunction) (k : finiteAdelicUnitaryGroup E ι)
    (k' : finiteAdelicUnitaryGroup E κ) (φ : X) (h : adelicUnitaryGroup E t) :
    Θ.lift (S.rationalPoints.cutoffMeasure μ)
        (Θ.ω (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E t k') φ)
        (S.boundedAutomorphicRepresentation k y) h =
      Θ.lift (S.rationalPoints.cutoffMeasure μ) φ y (h * adelicUnitaryGroup.ofFinite E t k') := by
  have hy : (S.boundedAutomorphicRepresentation k y : adelicUnitaryGroup E s → ℂ) =
      fun g ↦ y (g * adelicUnitaryGroup.ofFinite E s k) :=
    funext fun g ↦ boundedAutomorphicRepresentation_apply k y g
  rw [hy]
  exact Θ.lift_omega_comp_mul_right y.continuous.measurable (fun γ hγ g ↦ y.rationalPoint_mul hγ g)
    φ _ _ h

namespace IsArrow

/-- If `φ` is an arrow from `e` to `e'` over `Γ_S \ G(s)`, then so is `ω (k, k') φ` for finite
points `k` and `k'`. -/
theorem omega_ofFinite (hφ : Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e' φ)
    (k : finiteAdelicUnitaryGroup E ι) (k' : finiteAdelicUnitaryGroup E κ) :
    Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e'
      (Θ.ω (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E t k') φ) := by
  intro y
  refine ⟨(hφ y).left, ?_⟩
  -- `y` is the right translate by `k` of the form `y (· k⁻¹)` of type `e`.
  set Y := (S.formsOfType μs e).toRepresentation k⁻¹ y
  obtain ⟨z, hz⟩ := (hφ Y).right
  refine ⟨(T.formsOfType μt e').toRepresentation k' z, funext fun h ↦ ?_⟩
  have hY : S.boundedAutomorphicRepresentation k Y.val = y.val := by
    rw [Subrepresentation.coe_toRepresentation_apply, ← mul_apply_eq_comp, ← map_mul,
      mul_inv_cancel, map_one, one_apply_eq_self]
  rw [Subrepresentation.coe_toRepresentation_apply, boundedAutomorphicRepresentation_apply, hz,
    ← lift_omega_ofFinite, hY]

/-- **Equivariance of the lift of forms.** For an arrow `φ` over `Γ_S \ G(s)` and finite points
`k`, `k'`, the right translate by `k'` of `L_φ y` is `L_{ω (k, k') φ}` of the right translate of
`y` by `k`. -/
theorem toRepresentation_formLift [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    (hφ : Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e' φ)
    (k : finiteAdelicUnitaryGroup E ι) (k' : finiteAdelicUnitaryGroup E κ)
    (y : (S.formsOfType μs e).toSubmodule) :
    (T.formsOfType μt e').toRepresentation k' (hφ.formLift y) =
      (hφ.omega_ofFinite k k').formLift ((S.formsOfType μs e).toRepresentation k y) := by
  refine Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ ?_
  rw [Subrepresentation.coe_toRepresentation_apply, boundedAutomorphicRepresentation_apply,
    coe_formLift, coe_formLift, Subrepresentation.coe_toRepresentation_apply,
    lift_omega_ofFinite]

/-- If the finite pair `(k, k')` sends the arrow `φ` to `c` times an arrow `φ'`, the right translate
by `k'` of `L_φ y` is `c` times `L_φ'` of the right translate of `y` by `k`. For `φ' = φ`, the lift
intertwines the two finite actions up to the scalar `c`. -/
theorem toRepresentation_formLift_of_eq_smul [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    {φ' : X} (hφ : Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e' φ)
    (hφ' : Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e' φ')
    (k : finiteAdelicUnitaryGroup E ι) (k' : finiteAdelicUnitaryGroup E κ)
    (c : ℂ) (hω : Θ.ω (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E t k') φ =
      c • φ') (y : (S.formsOfType μs e).toSubmodule) :
    (T.formsOfType μt e').toRepresentation k' (hφ.formLift y) =
      c • hφ'.formLift ((S.formsOfType μs e).toRepresentation k y) := by
  rw [hφ.toRepresentation_formLift k k' y]
  refine Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ ?_
  simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coe_formLift]
  rw [hω, lift_smul_datum]

/-- **Moving a finite point of the middle group through a composite of lifts.** Let `φ`, `φ'` be
arrows from `e` to `e'` for a theta kernel of `S` and `T`, and `ψ`, `ψ'` arrows from `e'` to `e''`
for one of `T` and `R`. If a finite point `k` of the group of `T` sends `φ` to `c • φ'` and `ψ` to
`d • ψ'`, then `L_ψ ∘ L_φ = d c • L_ψ' ∘ L_φ'`. -/
theorem formLift_comp_formLift_of_eq_smul [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
    [MeasurableMul₂ (adelicUnitaryGroup E t)] [Countable T.rationalPoints]
    {μ' : Measure (adelicUnitaryGroup E t)} [SFinite μ'] [μ'.IsMulRightInvariant]
    [SMulInvariantMeasure T.rationalPoints (adelicUnitaryGroup E t) μ']
    [HasOrbitCutoff (Measure.count : Measure T.rationalPoints) (adelicUnitaryGroup E t)]
    [IsFiniteMeasure (T.rationalPoints.cutoffMeasure μ')]
    {l : Type*} [Fintype l] [DecidableEq l] {r : l → ℤˣ} {R : FramedHermitianSpace E r}
    [MeasurableSpace (infiniteAdelicUnitaryGroup E r)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E r)]
    {μr : Measure (infiniteAdelicUnitaryGroup E r)} {e'' : infiniteAdelicUnitaryGroup E r → ℂ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {Θ' : ThetaKernel T R Y}
    {φ' : X} {ψ ψ' : Y}
    (hφ : Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e' φ)
    (hφ' : Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e' φ')
    (hψ : Θ'.IsArrow (T.rationalPoints.cutoffMeasure μ') μt μr e' e'' ψ)
    (hψ' : Θ'.IsArrow (T.rationalPoints.cutoffMeasure μ') μt μr e' e'' ψ')
    (k : finiteAdelicUnitaryGroup E κ) {c d : ℂ}
    (hc : Θ.ω (1, adelicUnitaryGroup.ofFinite E t k) φ = c • φ')
    (hd : Θ'.ω (adelicUnitaryGroup.ofFinite E t k, 1) ψ = d • ψ') :
    hψ.formLift ∘ₗ hφ.formLift = (d * c) • (hψ'.formLift ∘ₗ hφ'.formLift) := by
  refine LinearMap.ext fun y ↦ ?_
  have h := hφ.toRepresentation_formLift_of_eq_smul hφ' 1 k c (by rwa [map_one]) y
  have h' := hψ.toRepresentation_formLift_of_eq_smul hψ' k 1 d (by rwa [map_one]) (hφ.formLift y)
  rw [map_one, one_apply_eq_self] at h h'
  rw [LinearMap.comp_apply, h', h, map_smul, smul_smul, LinearMap.smul_apply, LinearMap.comp_apply]

end IsArrow

end Equivariance

/-! ### Transposition and adjointness -/

namespace IsArrow

variable [OpensMeasurableSpace (adelicUnitaryGroup E s)] [IsFiniteMeasure ν]
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  {ν' : Measure (adelicUnitaryGroup E t)} [IsFiniteMeasure ν']
  {ε : infiniteAdelicUnitaryGroup E s → ℂ} {ε' : infiniteAdelicUnitaryGroup E t → ℂ}

/-- **Transposition for forms.** If `φ` is an arrow from `e` to `e'` and, for the kernel with the
groups exchanged, an arrow from `ε'` to `ε`, then `∫ z · L_φ y dν' = ∫ y · L^t_φ z dν` for forms
`y` of type `e` and `z` of type `ε'`. -/
theorem integral_mul_formLift_swap (hφ : Θ.IsArrow ν μs μt e e' φ)
    (hφ' : Θ.swap.IsArrow ν' μt μs ε' ε φ) (y : (S.formsOfType μs e).toSubmodule)
    (z : (T.formsOfType μt ε').toSubmodule) :
    ∫ h, z.val h * (hφ.formLift y).val h ∂ν' = ∫ g, y.val g * (hφ'.formLift z).val g ∂ν := by
  rw [hφ.coe_formLift, hφ'.coe_formLift]
  exact Θ.integral_mul_lift_eq_integral_mul_swap_lift ν ν' (hφ y).left
    y.val.continuous.aestronglyMeasurable (hφ' z).left z.val.continuous.aestronglyMeasurable φ

/-- **The adjoint of the lift of forms is the descent.** If `φ` is an arrow from `e` to `e'` and,
for the kernel with the groups exchanged, an arrow from `ε' = conj e'` to `ε` with
`e = conj ε`, then `⟨L_φ y, x⟩ = ⟨y, conj (L^t_φ (conj x))⟩` for the Petersson products of `ν'`
and `ν`, for forms `y` of type `e` and `x` of type `e'`. -/
theorem peterssonForm_formLift (hφ : Θ.IsArrow ν μs μt e e' φ)
    (hφ' : Θ.swap.IsArrow ν' μt μs ε' ε φ) (hε' : ε' = star e') (he : e = star ε)
    (y : (S.formsOfType μs e).toSubmodule) (x : (T.formsOfType μt e').toSubmodule) :
    T.peterssonForm ν' (hφ.formLift y).val x.val =
      S.peterssonForm ν y.val (conjForm he (hφ'.formLift (conjForm hε' x))).val := by
  have hx : T.HasRapidDecay (x.val : adelicUnitaryGroup E t → ℂ) :=
    (hφ' (conjForm hε' x)).left.of_norm_le fun h ↦ by simp
  have hD : ((conjForm he (hφ'.formLift (conjForm hε' x))).val : adelicUnitaryGroup E s → ℂ) =
      fun g ↦ conj (Θ.swap.lift ν' φ (fun h ↦ conj (x.val h)) g) := by
    rw [coe_conjForm, hφ'.coe_formLift, coe_conjForm]
  rw [peterssonForm_apply, peterssonForm_apply, hφ.coe_formLift, hD,
    ← adelicUnitaryGroup.conj_petersson,
    Θ.petersson_lift ν ν' (hφ y).left y.val.continuous.aestronglyMeasurable hx
      x.val.continuous.aestronglyMeasurable φ,
    adelicUnitaryGroup.conj_petersson]

end IsArrow


/-! ### The lift by an arbitrary datum -/

section ArrowLift

variable [OpensMeasurableSpace (adelicUnitaryGroup E s)] [IsFiniteMeasure ν]

variable (Θ ν μs μt e e') in
open scoped Classical in
/-- **The lift of forms by a datum** `φ`: the lift `IsArrow.formLift` from forms of type `e` on `S`
to forms of type `e'` on `T` when `φ` is an arrow from `e` to `e'`, and `0` otherwise. This names
the lift by a datum before it is shown to be an arrow. -/
def arrowLift (φ : X) :
    (S.formsOfType μs e).toSubmodule →ₗ[ℂ] (T.formsOfType μt e').toSubmodule :=
  if hφ : Θ.IsArrow ν μs μt e e' φ then hφ.formLift else 0

/-- For an arrow, `arrowLift` is the lift `IsArrow.formLift`. -/
@[simp] theorem arrowLift_of_isArrow (hφ : Θ.IsArrow ν μs μt e e' φ) :
    Θ.arrowLift ν μs μt e e' φ = hφ.formLift := by
  simp [arrowLift, hφ]

/-- For a datum that is not an arrow, `arrowLift` is `0`. -/
@[simp] theorem arrowLift_of_not_isArrow (hφ : ¬Θ.IsArrow ν μs μt e e' φ) :
    Θ.arrowLift ν μs μt e e' φ = 0 := by
  simp [arrowLift, hφ]

/-- For an arrow, the function of the lift `arrowLift` of a form is the theta lift `L_φ y`. -/
theorem coe_arrowLift_of_isArrow (hφ : Θ.IsArrow ν μs μt e e' φ)
    (y : (S.formsOfType μs e).toSubmodule) :
    ((Θ.arrowLift ν μs μt e e' φ y).val : adelicUnitaryGroup E t → ℂ) = Θ.lift ν φ y.val := by
  rw [arrowLift_of_isArrow hφ, IsArrow.coe_formLift]

end ArrowLift

end ThetaKernel

end TauCeti.FramedHermitianSpace
