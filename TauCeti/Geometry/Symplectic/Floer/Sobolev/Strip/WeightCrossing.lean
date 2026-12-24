/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Slice
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.ODE.BoundaryValue.WeightCrossing
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.ShiftTransversality
import TauCeti.Geometry.Symplectic.AlmostComplex.Rotation
import TauCeti.Geometry.Symplectic.Lagrangian.CompatibleMetric
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Transversality of `∂s + J ∂t - λ(s)` on the strip with Lagrangian boundary conditions

Let `V` be a finite-dimensional real inner product space with a symplectic form `ω` and an almost
complex structure `J` compatible with it, `ω(v, J w) = ⟪v, w⟫`, and let `L₀` and `L₁` be Lagrangian
subspaces, not necessarily transverse. Write `R_c = cos c + sin c J`. Let `λ` be a continuous
function of `s` with limits `c₋` at `-∞` and `c₊` at `∞`, such that `R_{c₋} L₁` and `R_{c₊} L₁` are
transverse to `L₀`. For `c₊ ≤ c₋` the operator `∂s + J ∂t - λ(s)` from
`W^{1,2}_L(ℝ × [0, 1], V)` to `L²(ℝ × [0, 1], V)` is onto, and the dimension of its kernel is

`∑ dim (L₀ ∩ R_c L₁)`, over `c ∈ (c₊, c₋)`.

Conjugating by a weight `exp w` with `w' = λ` turns `∂s + J ∂t` into `∂s + J ∂t - λ(s)`, so this
computes the operator `∂s + J ∂t` on sections with prescribed exponential growth or decay at the
two ends.

The operator `J ∂t` on paths from `L₀` to `L₁` is symmetric in `L²`, and the multiplicity of `c`
as an eigenvalue of it is `dim (L₀ ∩ R_c L₁)`: a path with `J w' = c w` is `t ↦ R_{-ct} w(0)`.
Slicing the strip identifies the operator with the trajectory operator of the path of shifts
`s ↦ J ∂t - λ(s)`, on the common domain of paths from `L₀` to `L₁`, and the statement is that of
`TauCeti.WeakDerivStep.surjective_familyDomainTrajectoryOperator_sub_smul`.

## Main results

In the namespace `TauCeti.StripSobolev`:

* `surjective_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL`: `∂s + J ∂t - λ(s)` is onto
  for `c₊ ≤ c₋`.
* `finrank_ker_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL_eq_finsum`: the dimension of
  its kernel.
* `exists_jetOperator_firstOrderJetCoeff_neg_smul_eq_zero`: for `v ∈ L₀ ∩ L₁` and `w' = λ` with
  `exp w` square integrable, the section `(s, t) ↦ exp (w s) v` is in the kernel.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §§4 and 7.
* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, §2.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set TopologicalSpace Real
open scoped ENNReal RealInnerProductSpace Topology

namespace TauCeti.StripSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- A finite-dimensional real inner product space is complete, as slicing needs. -/
local instance instCompleteSpaceStripWeightCrossing : CompleteSpace V :=
  FiniteDimensional.completeSpace ℝ V

/-! ### The asymptotic operator `J ∂t` and its eigenvalues -/

variable (J L₀ L₁) in
/-- The asymptotic operator `(w, w') ↦ J w'` on paths from `L₀` to `L₁`. -/
private def asymptoticOperator : PathSobolev.H1 L₀ L₁ →L[ℝ] Lp V 2 μ₁ :=
  ((LinearMap.toContinuousLinearMap J.toLinearMap).compLpL 2 μ₁).comp
    (PathSobolev.boundaryValueOperator L₀ L₁ 0)

/-- Two Lagrangian subspaces have complementary dimensions. -/
private theorem finrank_add_finrank_eq (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) :
    finrank ℝ L₀ + finrank ℝ L₁ = finrank ℝ V := by
  have h₀ := hL₀.two_mul_finrank
  have h₁ := hL₁.two_mul_finrank
  omega

/-- The inverse of `J` as a bounded operator is `-J`. -/
private theorem inverse_toContinuousLinearMap :
    (LinearMap.toContinuousLinearMap J.toLinearMap).inverse =
      -LinearMap.toContinuousLinearMap J.toLinearMap := by
  refine ContinuousLinearMap.inverse_eq ?_ ?_ <;> ext v <;> simp [J.apply_apply]

/-- The propagator at time one of `w' = -c J w` is the rotation `cos c - sin c J`. -/
private theorem dysonSeriesLeft_zero_add_smul_inverse (c : ℝ) :
    dysonSeriesLeft (fun _ : ℝ ↦ (0 : V →L[ℝ] V) +
        c • (LinearMap.toContinuousLinearMap J.toLinearMap).inverse) 1 =
      (-J).rotation (cos c, sin c) := by
  have h : (fun _ : ℝ ↦ (0 : V →L[ℝ] V) +
      c • (LinearMap.toContinuousLinearMap J.toLinearMap).inverse) =
      fun _ ↦ c • LinearMap.toContinuousLinearMap (-J).toLinearMap := by
    funext
    rw [inverse_toContinuousLinearMap]
    ext v
    simp
  rw [h, (-J).dysonSeriesLeft_smul_eq_rotation, mul_one]

/-- Rotating by `R_c` carries `R_c⁻¹ L₀ ∩ L₁` onto `L₀ ∩ R_c L₁`. -/
private theorem map_rotation_inf (c : ℝ) :
    (L₀.map ((-J).rotation (cos c, sin c) : V →ₗ[ℝ] V) ⊓ L₁).map
        (J.rotationEquiv (c := (cos c, sin c)) (cos_sq_add_sin_sq c)).toLinearEquiv.toLinearMap =
      L₀ ⊓ L₁.map (J.rotation (cos c, sin c) : V →ₗ[ℝ] V) := by
  set e := (J.rotationEquiv (c := (cos c, sin c)) (cos_sq_add_sin_sq c)).toLinearEquiv
  have he : (J.rotation (cos c, sin c) : V →ₗ[ℝ] V) = e :=
    LinearMap.ext fun v ↦ (J.rotationEquiv_apply _ v).symm
  have he' : ((-J).rotation (cos c, sin c) : V →ₗ[ℝ] V) = e.symm :=
    LinearMap.ext fun v ↦ (J.rotationEquiv_symm_apply _ v).symm
  rw [he, he', Submodule.map_inf _ e.injective, ← Submodule.map_comp]
  simp

omit [FiniteDimensional ℝ V] in
/-- The zero class in `L∞` is represented by the zero coefficient. -/
private theorem coeFn_zero_coefficient :
    (0 : Lp (V →L[ℝ] V) ∞ μ₁) =ᵐ[μ₁] fun _ ↦ (0 : V →L[ℝ] V) :=
  Lp.coeFn_zero _ _ _

omit [FiniteDimensional ℝ V] in
/-- The zero coefficient is `J`-symmetric. -/
private theorem ae_inner_zero_coefficient_apply :
    ∀ᵐ t ∂μ₁, ∀ u v : V, ⟪(0 : Lp (V →L[ℝ] V) ∞ μ₁) t u, J v⟫ =
      ⟪J u, (0 : Lp (V →L[ℝ] V) ∞ μ₁) t v⟫ :=
  coeFn_zero_coefficient.mono fun t ht u v ↦ by rw [ht]; simp

/-- **The multiplicity of an eigenvalue of `J ∂t`** on paths from `L₀` to `L₁` is the dimension of
the intersection of `L₀` with the rotated subspace `R_c L₁`. -/
private theorem finrank_ker_asymptoticOperator_sub_smul (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (c : ℝ) :
    finrank ℝ (asymptoticOperator J L₀ L₁ - c • PathSobolev.valueL L₀ L₁).ker =
      finrank ℝ ↥(L₀ ⊓ L₁.map (J.rotation (cos c, sin c) : V →ₗ[ℝ] V)) := by
  have h := PathSobolev.finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf
    (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    J.isInvertible_toContinuousLinearMap
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (finrank_add_finrank_eq hL₀ hL₁) coeFn_zero_coefficient continuous_const
    ae_inner_zero_coefficient_apply c
  rw [asymptoticOperator, h, dysonSeriesLeft_zero_add_smul_inverse, ← map_rotation_inf]
  exact (LinearEquiv.finrank_map_eq _ _).symm

/-- The shift `J ∂t - c` is invertible on paths from `L₀` to `L₁` when `R_c L₁` is transverse to
`L₀`. -/
private theorem isInvertible_asymptoticOperator_sub_smul (hL₀ : ω.IsLagrangian L₀)
    (hL₁ : ω.IsLagrangian L₁) {c : ℝ}
    (hc : Disjoint L₀ (L₁.map (J.rotation (cos c, sin c) : V →ₗ[ℝ] V))) :
    (asymptoticOperator J L₀ L₁ - c • PathSobolev.valueL L₀ L₁).IsInvertible := by
  refine (PathSobolev.isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff
    J.isInvertible_toContinuousLinearMap (finrank_add_finrank_eq hL₀ hL₁)
    coeFn_zero_coefficient continuous_const c).2 ?_
  rw [dysonSeriesLeft_zero_add_smul_inverse]
  rw [disjoint_iff, ← map_rotation_inf] at hc
  exact disjoint_iff.2 (Submodule.map_eq_bot_iff.1 hc)

/-- `J ∂t` is symmetric through the value map. -/
private theorem inner_asymptoticOperator_valueL (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (x y : PathSobolev.H1 L₀ L₁) :
    ⟪asymptoticOperator J L₀ L₁ x, PathSobolev.valueL L₀ L₁ y⟫ =
      ⟪PathSobolev.valueL L₀ L₁ x, asymptoticOperator J L₀ L₁ y⟫ :=
  PathSobolev.inner_compLpL_comp_boundaryValueOperator_valueL
    (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    ae_inner_zero_coefficient_apply x y

/-! ### The strip operator -/

/-- The `L∞` class of an affine family `s ↦ a - λ(s) • b` whose parameter has limits at `±∞`. -/
private theorem exists_ae_eq_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {lam : ℝ → ℝ} (hlam : Continuous lam) {cbot ctop : ℝ}
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop)) (a b : E) :
    ∃ A : Lp E ∞ μ, A =ᵐ[μ] fun s ↦ a - lam s • b := by
  have hcont : Continuous fun s ↦ a - lam s • b := by fun_prop
  exact ⟨_, (hcont.memLp_top_of_tendsto (tendsto_const_nhds.sub (hbot.smul_const b))
    (tendsto_const_nhds.sub (htop.smul_const b)) μ).coeFn_toLp⟩

variable (J) in
/-- The coefficient field `(v, v_s, v_t) ↦ v_s + J v_t - λ(s) v` of the operator
`∂s + J ∂t - λ(s)` on jets is essentially bounded. -/
theorem memLp_firstOrderJetCoeff_neg_smul {lam : ℝ → ℝ} (hlam : Continuous lam) {M : ℝ}
    (hM : ∀ s, ‖lam s‖ ≤ M) :
    MemLp (fun z : ℝ × ℝ ↦ firstOrderJetCoeff (LinearMap.toContinuousLinearMap J.toLinearMap)
      (-lam z.1 • ContinuousLinearMap.id ℝ V)) ∞ stripMeasure := by
  have h : (fun z : ℝ × ℝ ↦ firstOrderJetCoeff (LinearMap.toContinuousLinearMap J.toLinearMap)
      (-lam z.1 • ContinuousLinearMap.id ℝ V)) = fun z ↦
        firstOrderJetCoeff (LinearMap.toContinuousLinearMap J.toLinearMap) 0 -
          lam z.1 • ContinuousLinearMap.fst ℝ V (V × V) := by
    funext z
    ext v <;> simp [firstOrderJetCoeff_apply, sub_eq_add_neg]
  rw [h]
  have hlam' : MemLp (fun z : ℝ × ℝ ↦ lam z.1) ∞ stripMeasure :=
    memLp_top_of_bound (hlam.comp continuous_fst).aestronglyMeasurable M (.of_forall fun z ↦ hM z.1)
  exact (memLp_top_const _).sub (hlam'.continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ V (V × V))))

/-- `J ∂t - c = J (∂t + c J)` as an operator on paths from `L₀` to `L₁`. -/
private theorem asymptoticOperator_sub_smul_eq (c : ℝ) :
    asymptoticOperator J L₀ L₁ - c • PathSobolev.valueL L₀ L₁ =
      ((LinearMap.toContinuousLinearMap J.toLinearMap).compLpL 2 μ₁).comp
        (PathSobolev.boundaryValueOperator L₀ L₁
          (Lp.const ∞ μ₁ (-c • LinearMap.toContinuousLinearMap J.toLinearMap))) := by
  set Jc := LinearMap.toContinuousLinearMap J.toLinearMap
  ext1 x
  have hJJ (y : Lp V 2 μ₁) : Jc.compLpL 2 μ₁ (Jc.compLpL 2 μ₁ y) = -y := by
    refine Lp.ext ?_
    filter_upwards [Jc.coeFn_compLpL (p := 2) (μ := μ₁) (Jc.compLpL 2 μ₁ y),
      Jc.coeFn_compLpL (p := 2) (μ := μ₁) y, Lp.coeFn_neg y] with t h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp [Jc, J.apply_apply]
  simp only [asymptoticOperator, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    PathSobolev.boundaryValueOperator_apply, Lp.operatorMultiplication_const, map_zero,
    zero_apply, sub_zero, map_sub, ContinuousLinearMap.smul_compLpL, map_smul, hJJ, Jc]
  module

variable (J) in
/-- The coefficient field of `∂s + J ∂t - c` is that of `∂s + J (∂t + c J)`. -/
private theorem ae_firstOrderJetCoeff_neg_smul_apply (c : ℝ) :
    ∀ᵐ t ∂μ₁, ∀ v : V × V × V,
      firstOrderJetCoeff (LinearMap.toContinuousLinearMap J.toLinearMap)
          (-c • ContinuousLinearMap.id ℝ V) v =
        v.2.1 + LinearMap.toContinuousLinearMap J.toLinearMap (v.2.2 -
          Lp.const ∞ μ₁ (-c • LinearMap.toContinuousLinearMap J.toLinearMap) t v.1) := by
  filter_upwards [Lp.coeFn_const ∞ μ₁
    (-c • LinearMap.toContinuousLinearMap J.toLinearMap)] with t ht v
  rw [ht]
  simp [J.apply_apply]
  abel

/-- **The strip operator as a trajectory operator.** If `AL` is the `L∞` class of the operators
`J ∂t - λ(s)` on paths from `L₀` to `L₁`, slicing carries `∂s + J ∂t - λ(s)` on
`W^{1,2}_L(ℝ × [0, 1], V)` to the trajectory operator of `AL`. -/
private theorem sliceLpEquiv_comp_jetOperator_neg_smul {lam : ℝ → ℝ} (hlam : Continuous lam)
    {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    {AL : Lp (PathSobolev.H1 L₀ L₁ →L[ℝ] Lp V 2 μ₁) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ asymptoticOperator J L₀ L₁ - lam s • PathSobolev.valueL L₀ L₁) :
    (sliceLpEquiv (E := V) (p := 2)
        ENNReal.ofNat_ne_top).toLinearIsometry.toContinuousLinearMap.comp
          ((jetOperator 2 stripMeasure fun z ↦ firstOrderJetCoeff
            (LinearMap.toContinuousLinearMap J.toLinearMap)
            (-lam z.1 • ContinuousLinearMap.id ℝ V)).comp (H1 L₀ L₁).subtypeL) =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL L₀ L₁)
        AL).comp (sliceH1L L₀ L₁) := by
  obtain ⟨K, hK⟩ := hlam.exists_forall_norm_le_of_tendsto hbot htop
  exact sliceLpEquiv_comp_jetOperator_comp_subtypeL (memLp_firstOrderJetCoeff_neg_smul J hlam hK)
    (.of_forall fun s ↦ ae_firstOrderJetCoeff_neg_smul_apply J (lam s))
    (hAL.trans (.of_forall fun s ↦ asymptoticOperator_sub_smul_eq (lam s)))

section Main

variable (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁)
  {lam : ℝ → ℝ} (hlam : Continuous lam) {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
  (htop : Tendsto lam atTop (𝓝 ctop))
  (hcbot : Disjoint L₀ (L₁.map (J.rotation (cos cbot, sin cbot) : V →ₗ[ℝ] V)))
  (hctop : Disjoint L₀ (L₁.map (J.rotation (cos ctop, sin ctop) : V →ₗ[ℝ] V)))
  (hle : ctop ≤ cbot)
include hg hL₀ hL₁ hlam hbot htop hcbot hctop hle

/-- **The operator `∂s + J ∂t - λ(s)` is onto** on the strip with Lagrangian boundary conditions
`L₀` and `L₁`, when the limits `cbot` at `-∞` and `ctop` at `∞` of the continuous function `λ`
satisfy `ctop ≤ cbot` and the rotated subspaces `R_c L₁`, `R_c = cos c + sin c J`, are transverse
to `L₀` for both limits. -/
theorem surjective_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL :
    Surjective ((jetOperator 2 stripMeasure fun z ↦ firstOrderJetCoeff
      (LinearMap.toContinuousLinearMap J.toLinearMap)
      (-lam z.1 • ContinuousLinearMap.id ℝ V)).comp (H1 L₀ L₁).subtypeL) := by
  obtain ⟨AL, hAL⟩ := exists_ae_eq_sub_smul (μ := μ₀) hlam hbot htop (asymptoticOperator J L₀ L₁)
    (PathSobolev.valueL L₀ L₁)
  have h := sliceLpEquiv_comp_jetOperator_neg_smul hlam hbot htop hAL
  have hT := WeakDerivStep.surjective_familyDomainTrajectoryOperator_sub_smul
    (PathSobolev.isCompactOperator_valueL (F₀ := L₀) (F₁ := L₁))
    (inner_asymptoticOperator_valueL hg hL₀ hL₁) hlam hbot htop
    (isInvertible_asymptoticOperator_sub_smul hL₀ hL₁ hcbot)
    (isInvertible_asymptoticOperator_sub_smul hL₀ hL₁ hctop) hle hAL
  have hs := hT.comp (surjective_sliceH1L hg hL₀ hL₁)
  rw [← ContinuousLinearMap.coe_comp, ← h, ContinuousLinearMap.coe_comp] at hs
  exact (EquivLike.comp_surjective _ (sliceLpEquiv (E := V) (p := 2) ENNReal.ofNat_ne_top)).1 hs

/-- **The kernel of `∂s + J ∂t - λ(s)`.** When the limits `cbot` at `-∞` and `ctop` at `∞` of the
continuous function `λ` satisfy `ctop ≤ cbot` and the rotated subspaces `R_c L₁` are transverse to
`L₀` for both limits, the dimension of the kernel on the strip with Lagrangian boundary conditions
`L₀` and `L₁` is the sum of the dimensions of `L₀ ∩ R_c L₁` over `c ∈ (ctop, cbot)`. -/
theorem finrank_ker_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL_eq_finsum :
    (finrank ℝ ((jetOperator 2 stripMeasure fun z ↦ firstOrderJetCoeff
      (LinearMap.toContinuousLinearMap J.toLinearMap)
      (-lam z.1 • ContinuousLinearMap.id ℝ V)).comp (H1 L₀ L₁).subtypeL).ker : ℤ) =
      ∑ᶠ c ∈ Ioo ctop cbot,
        (finrank ℝ ↥(L₀ ⊓ L₁.map (J.rotation (cos c, sin c) : V →ₗ[ℝ] V)) : ℤ) := by
  obtain ⟨AL, hAL⟩ := exists_ae_eq_sub_smul (μ := μ₀) hlam hbot htop (asymptoticOperator J L₀ L₁)
    (PathSobolev.valueL L₀ L₁)
  have h := sliceLpEquiv_comp_jetOperator_neg_smul hlam hbot htop hAL
  have hT := WeakDerivStep.finrank_ker_familyDomainTrajectoryOperator_sub_smul_eq_finsum
    (PathSobolev.isCompactOperator_valueL (F₀ := L₀) (F₁ := L₁))
    (inner_asymptoticOperator_valueL hg hL₀ hL₁) hlam hbot htop
    (isInvertible_asymptoticOperator_sub_smul hL₀ hL₁ hcbot)
    (isInvertible_asymptoticOperator_sub_smul hL₀ hL₁ hctop) hle hAL
  simp only [finrank_ker_asymptoticOperator_sub_smul hg hL₀ hL₁] at hT
  rw [← hT, Nat.cast_inj]
  -- Slicing carries the kernel of the strip operator onto that of the trajectory operator.
  rw [← coe_sliceH1Equiv (surjective_sliceH1L hg hL₀ hL₁)] at h
  have hker := LinearMap.map_ker_eq_ker_of_comp_eq _
    (sliceH1Equiv (surjective_sliceH1L hg hL₀ hL₁)).toLinearEquiv.surjective
    (sliceLpEquiv (E := V) (p := 2) ENNReal.ofNat_ne_top).injective
    (congrArg ContinuousLinearMap.toLinearMap h.symm)
  rw [← hker, LinearEquiv.finrank_map_eq]

end Main

/-- For `v ∈ L₀ ∩ L₁`, the constant path at `v` is in the kernel of `J ∂t`. -/
private theorem exists_valueL_ae_eq_const_and_asymptoticOperator_eq_zero {v : V} (hv₀ : v ∈ L₀)
    (hv₁ : v ∈ L₁) : ∃ y : PathSobolev.H1 L₀ L₁,
      PathSobolev.valueL L₀ L₁ y =ᵐ[μ₁] (fun _ ↦ v) ∧ asymptoticOperator J L₀ L₁ y = 0 := by
  set y := PathSobolev.jetH1 L₀ L₁
    ⟨fun _ ↦ v, PathSobolev.mem_boundaryPath_iff.2 ⟨contDiff_const, hv₀, hv₁⟩⟩
  have hd : PathSobolev.derivL L₀ L₁ y = 0 := by
    rw [PathSobolev.derivL_jetH1]
    exact Lp.ext ((MemLp.coeFn_toLp _).trans (.trans (.of_forall fun t ↦ by simp)
      (Lp.coeFn_zero V 2 μ₁).symm))
  refine ⟨y, ?_, ?_⟩
  · rw [PathSobolev.valueL_jetH1]
    exact MemLp.coeFn_toLp _
  · rw [asymptoticOperator, ContinuousLinearMap.comp_apply,
      PathSobolev.boundaryValueOperator_apply, hd, map_zero, zero_apply, sub_zero, map_zero]

/-- For `y` in the kernel of `J ∂t` and `w' = λ` with `exp w` square integrable, the path
`s ↦ exp (w s) • y` is in the kernel of the trajectory operator of `J ∂t - λ(s)`. -/
private theorem exists_prev_ae_eq_exp_smul_and_familyDomainTrajectoryOperator_eq_zero
    {lam w : ℝ → ℝ} (hlam : Continuous lam) (hw : ∀ s, HasDerivAt w (lam s) s)
    (hw2 : MemLp (fun s ↦ rexp (w s)) 2) {AL : Lp (PathSobolev.H1 L₀ L₁ →L[ℝ] Lp V 2 μ₁) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ asymptoticOperator J L₀ L₁ - lam s • PathSobolev.valueL L₀ L₁)
    {y : PathSobolev.H1 L₀ L₁} (hBy : asymptoticOperator J L₀ L₁ y = 0) :
    ∃ u : WeakDerivStep volume ⊤ 2 ((PathSobolev.valueL L₀ L₁).compLpL 2 μ₀),
      WeakDerivStep.prev ((PathSobolev.valueL L₀ L₁).compLpL 2 μ₀) u =ᵐ[μ₀]
        (fun s ↦ rexp (w s) • y) ∧
      WeakDerivStep.familyDomainTrajectoryOperator (PathSobolev.valueL L₀ L₁) AL u = 0 := by
  have hP : MemLp (fun s ↦ rexp (w s) • y) 2 μ₀ := by
    simpa using hw2.continuousLinearMap_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight y)
  set P := hP.toLp _
  have hιP : (fun s ↦ rexp (w s) • PathSobolev.valueL L₀ L₁ y) =ᵐ[μ₀]
      (PathSobolev.valueL L₀ L₁).compLpL 2 μ₀ P := by
    filter_upwards [(PathSobolev.valueL L₀ L₁).coeFn_compLpL (p := 2) (μ := μ₀) P,
      hP.coeFn_toLp] with s h₁ h₂
    rw [h₁, h₂, map_smul]
  have hd (s : ℝ) : HasDerivAt (fun s ↦ rexp (w s) • PathSobolev.valueL L₀ L₁ y)
      ((rexp (w s) * lam s) • PathSobolev.valueL L₀ L₁ y) s :=
    (hw s).exp.smul_const _
  have hwc : Continuous w := Differentiable.continuous fun s ↦ (hw s).differentiableAt
  have hlocal {f : ℝ → Lp V 2 μ₁} (hf : Continuous f) :
      LocallyIntegrableOn f (⊤ : Opens ℝ) volume := hf.locallyIntegrable.locallyIntegrableOn _
  have hweak : HasWeakLineDerivOn volume (⊤ : Opens ℝ)
      (fun s ↦ rexp (w s) • PathSobolev.valueL L₀ L₁ y)
      (fun s ↦ (rexp (w s) * lam s) • PathSobolev.valueL L₀ L₁ y) 1 :=
    hasWeakLineDerivOn_of_hasLineDerivAt (hlocal (by fun_prop)) (hlocal (by fun_prop))
      fun s _ ↦ by simpa using (hd s).hasFDerivAt.hasLineDerivAt 1
  obtain ⟨u, hu, hu0⟩ :=
    WeakDerivStep.exists_prev_eq_and_familyDomainTrajectoryOperator_eq_of_hasWeakLineDerivOn
      (PathSobolev.valueL L₀ L₁) AL (x := P) (f := 0) ((hweak.congr_ae hιP).congr_ae_deriv (by
        filter_upwards [hAL, hP.coeFn_toLp, Lp.coeFn_zero (Lp V 2 μ₁) 2 μ₀] with s h₁ h₂ h₃
        rw [h₁, h₂, h₃]
        simp only [map_smul, sub_apply, hBy, smul_apply, Pi.zero_apply]
        module))
  exact ⟨u, hu ▸ hP.coeFn_toLp, hu0⟩

/-- **Solutions with constant direction.** For `v ∈ L₀ ∩ L₁` and `w' = λ`, the section
`(s, t) ↦ exp (w s) v` solves `∂s ξ + J ∂t ξ - λ(s) ξ = 0`. When `exp w` is square integrable, it
is the value of an element of the kernel on `W^{1,2}` sections of the strip. -/
theorem exists_jetOperator_firstOrderJetCoeff_neg_smul_eq_zero (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) {lam w : ℝ → ℝ} (hlam : Continuous lam)
    {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hw : ∀ s, HasDerivAt w (lam s) s) (hw2 : MemLp (fun s ↦ rexp (w s)) 2) {v : V}
    (hv₀ : v ∈ L₀) (hv₁ : v ∈ L₁) :
    ∃ x : H1 L₀ L₁, (jetOperator 2 stripMeasure fun z ↦ firstOrderJetCoeff
        (LinearMap.toContinuousLinearMap J.toLinearMap)
        (-lam z.1 • ContinuousLinearMap.id ℝ V)) (x : Lp (V × V × V) 2 stripMeasure) = 0 ∧
      valueL L₀ L₁ 2 x =ᵐ[stripMeasure] fun z ↦ rexp (w z.1) • v := by
  obtain ⟨AL, hAL⟩ := exists_ae_eq_sub_smul (μ := μ₀) hlam hbot htop (asymptoticOperator J L₀ L₁)
    (PathSobolev.valueL L₀ L₁)
  have h := sliceLpEquiv_comp_jetOperator_neg_smul hlam hbot htop hAL
  obtain ⟨y, hy, hBy⟩ :=
    exists_valueL_ae_eq_const_and_asymptoticOperator_eq_zero (J := J) hv₀ hv₁
  obtain ⟨u, hu, hu0⟩ :=
    exists_prev_ae_eq_exp_smul_and_familyDomainTrajectoryOperator_eq_zero hlam hw hw2 hAL hBy
  obtain ⟨x, hx⟩ := surjective_sliceH1L hg hL₀ hL₁ u
  refine ⟨x, ?_, ?_⟩
  · have hx' := congrArg (fun T ↦ T x) h
    simpa only [ContinuousLinearMap.comp_apply, hx, hu0, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.map_eq_zero_iff,
      Submodule.subtypeL_apply] using hx'
  · have hwc : Continuous w := Differentiable.continuous fun s ↦ (hw s).differentiableAt
    -- On almost every slice the value of `x` is `exp (w s) • v`.
    rw [Measure.ae_restrict_coe_opens_top volume] at hu
    have hae : ∀ᵐ s, ∀ᵐ t ∂μ₁, valueL L₀ L₁ 2 x (s, t) - rexp (w s) • v = 0 := by
      filter_upwards [ae_valueL_prev_sliceH1L x, hu,
        ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top (valueL L₀ L₁ 2 x)] with s h₁ h₂ h₃
      rw [hx, h₂, map_smul] at h₁
      filter_upwards [h₃, hy, Lp.coeFn_smul (rexp (w s)) (PathSobolev.valueL L₀ L₁ y)]
        with t k₁ k₂ k₃
      rw [← k₁, ← h₁, k₃, Pi.smul_apply, k₂, sub_self]
    have hmeas : AEStronglyMeasurable (fun z ↦ valueL L₀ L₁ 2 x z - rexp (w z.1) • v)
        stripMeasure :=
      (Lp.aestronglyMeasurable _).sub
        (Continuous.aestronglyMeasurable (by fun_prop))
    filter_upwards [ae_eq_zero_of_ae_ae_eq_zero hmeas (hae.mono fun s hs ↦ by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm])] with z hz
    exact sub_eq_zero.1 hz

end TauCeti.StripSobolev
