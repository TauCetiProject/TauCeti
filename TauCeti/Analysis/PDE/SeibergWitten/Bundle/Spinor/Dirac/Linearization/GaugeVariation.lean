/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothHalfSpinor.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Complexification

/-!
# The linearized Seiberg–Witten equations along the gauge action

On a Riemannian four-manifold with a `Spinᶜ` structure let `A` be a connection on the determinant
circle bundle and `ψ` a positive spinor. The infinitesimal gauge transformation by the imaginary
function `i f` varies `(A, ψ)` by `d₀ f = (-2 df, f i ψ)`. Since the Seiberg–Witten equations are
gauge invariant, their linearization at `(A, ψ)` sends this variation to

`(d₀* d₀ f, 0, f i D_A⁺ ψ)`,

so the curvature row vanishes, and the Dirac row vanishes as well at a solution of the Dirac
equation.

## Main definitions

* `TauCeti.SpinCStructure.gaugeVariation`: the variation of `(A, ψ)` along an infinitesimal gauge
  transformation.

## Main results

* `TauCeti.SpinCStructure.gaugeVariation_add`, `TauCeti.SpinCStructure.gaugeVariation_smul`: the
  variation is linear in the gauge function.
* `TauCeti.SpinCStructure.metricDual_gaugeVariation`: the variation is
  `TauCeti.SeibergWitten.gaugeDirection`, read with vector fields in place of one-forms.
* `TauCeti.SpinCStructure.curvatureRow_gaugeVariation`,
  `TauCeti.SpinCStructure.diracRow_gaugeVariation` and
  `TauCeti.SpinCStructure.gaugeFixedLinearization_gaugeVariation`: the linearization on
  infinitesimal gauge variations.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.6.
-/

public section

noncomputable section

open Bundle Manifold Module MeasureTheory CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- Smoothness of a section of `W^ε`. -/
local notation "Smooth[" ε "] " ψ => ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
  (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y))

/-! ### Variations along the gauge action -/

/-- **The variation of a configuration along the gauge action.** The infinitesimal action
`d₀ f = (-2 df, f i ψ)` of the imaginary function `i f` on a configuration with spinor `ψ`, as a
smooth one-form and a positive spinor. -/
def gaugeVariation (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (f : C^∞⟮IB, B; ℝ⟯) :
    SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) :=
  ((-2 : ℝ) • mextDerivₗ IB 0 (SmoothForm.ofFunction f), fun y ↦ f y • Complex.I • ψ y)

@[simp]
theorem gaugeVariation_fst (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (f : C^∞⟮IB, B; ℝ⟯) :
    (s.gaugeVariation ψ f).1 = (-2 : ℝ) • mextDerivₗ IB 0 (SmoothForm.ofFunction f) :=
  (rfl)

@[simp]
theorem gaugeVariation_snd (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (f : C^∞⟮IB, B; ℝ⟯) :
    (s.gaugeVariation ψ f).2 = fun y ↦ f y • Complex.I • ψ y :=
  (rfl)

/-- The variation along the gauge action is additive in the gauge function. -/
theorem gaugeVariation_add (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (f g : C^∞⟮IB, B; ℝ⟯) :
    s.gaugeVariation ψ (f + g) = s.gaugeVariation ψ f + s.gaugeVariation ψ g := by
  have h : SmoothForm.ofFunction (I := IB) (f + g) =
      SmoothForm.ofFunction f + SmoothForm.ofFunction g :=
    Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
      simp [ContMDiffMap.coe_add]
  refine Prod.ext ?_ (funext fun y ↦ ?_)
  · rw [Prod.fst_add, gaugeVariation_fst, gaugeVariation_fst, gaugeVariation_fst, h, map_add,
      smul_add]
  · simp only [Prod.snd_add, Pi.add_apply, gaugeVariation_snd, ContMDiffMap.coe_add, add_smul]

/-- The variation along the gauge action is homogeneous in the gauge function. -/
theorem gaugeVariation_smul (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (c : ℝ)
    (f : C^∞⟮IB, B; ℝ⟯) : s.gaugeVariation ψ (c • f) = c • s.gaugeVariation ψ f := by
  have h : SmoothForm.ofFunction (I := IB) (c • f) = c • SmoothForm.ofFunction f :=
    Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
      simp [ContMDiffMap.coe_smul]
  refine Prod.ext ?_ (funext fun y ↦ ?_)
  · rw [Prod.smul_fst, gaugeVariation_fst, gaugeVariation_fst, h, _root_.map_smul, smul_comm]
  · simp only [Prod.smul_snd, Pi.smul_apply, gaugeVariation_snd, ContMDiffMap.coe_smul,
      smul_eq_mul, mul_smul]

/-- The variation along the zero gauge function vanishes. -/
@[simp]
theorem gaugeVariation_zero (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) :
    s.gaugeVariation ψ 0 = 0 := by
  rw [← zero_smul ℝ (0 : C^∞⟮IB, B; ℝ⟯), gaugeVariation_smul, zero_smul]

/-- The variation of a smooth spinor along the gauge action of a smooth function is smooth. -/
theorem contMDiff_gaugeVariation_snd {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : Smooth[1] ψ) (f : C^∞⟮IB, B; ℝ⟯) : Smooth[1] (s.gaugeVariation ψ f).2 :=
  f.contMDiff.smul_section (s.contMDiff_I_smul_halfSpinorBundle hψ)

variable [FiniteDimensional ℝ EB]

/-- With its one-form read as a vector field, the variation along the gauge action is
`TauCeti.SeibergWitten.gaugeDirection`. -/
theorem metricDual_gaugeVariation (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (f : C^∞⟮IB, B; ℝ⟯) :
    (RoughForm.metricDual (s.gaugeVariation ψ f).1.val, (s.gaugeVariation ψ f).2) =
      SeibergWitten.gaugeDirection IB ψ f := by
  refine Prod.ext ?_ (funext fun x ↦ ?_)
  · rw [SeibergWitten.gaugeDirection_fst, gaugeVariation_fst, Submodule.coe_smul,
      RoughForm.metricDual_smul, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
      RoughForm.metricDual_mextDeriv_ofFunction]
  · rw [SeibergWitten.gaugeDirection_snd, gaugeVariation_snd]
    exact (Complex.coe_smul (f x) _).symm

variable [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceGaugeVariation (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- **The curvature row vanishes along the gauge action**: the curvature and the quadratic form `q`
are gauge invariant. -/
@[simp]
theorem curvatureRow_gaugeVariation (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (f : C^∞⟮IB, B; ℝ⟯) (x : B) : s.curvatureRow ψ (s.gaugeVariation ψ f) x = 0 := by
  have hd : mextDerivₗ IB 1 (s.gaugeVariation ψ f).1 = 0 := by
    rw [gaugeVariation_fst, _root_.map_smul, ← LinearMap.comp_apply, mextDerivₗ_comp_mextDerivₗ,
      LinearMap.zero_apply, smul_zero]
  -- `|q'(ψ, f i ψ)|² = f Re⟪i ψ, C(q'(ψ, f i ψ)) ψ⟫ / 2 = 0`.
  have hq : (s.twoFormEquiv hQ b x).symm (s.quadraticTwoFormPolarBundle o hQ b ρ hρ x (ψ x)
      ((s.gaugeVariation ψ f).2 x)) = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
    rw [inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle, gaugeVariation_snd,
      inner_smul_left_eq_smul, Complex.smul_re, re_inner_I_smul_cliffordRestriction_apply,
      smul_zero, zero_div]
  rw [curvatureRow_apply, hq, hd]
  simp

variable [T2Space B] [SigmaCompactSpace B] [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceGaugeVariation :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- The chiral Dirac operator `D_A⁺ : Γ(W⁺) → Γ(W⁻)`, over the Levi-Civita connection. -/
local notation "D⁺" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A'
  (leviCivitaConnection IB B) (Eq.refl (-(1 : ℂ))) (isMetricCompatible_leviCivitaConnection IB)

/-- The metric dual `θ♯` of a smooth one-form. -/
local notation:max θ "♯" => RoughForm.metricDual (Subtype.val θ)

/-- The scalar identity `i + (i / 2) (-2) = 0` behind the gauge covariance of the Dirac row. -/
private theorem I_smul_add_I_div_two_smul_neg_two_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] (z : E) :
    Complex.I • z + (Complex.I / 2) • (-2 : ℝ) • z = 0 := by
  rw [← algebraMap_smul ℂ (-2 : ℝ) z, smul_smul, ← add_smul]
  simp

/-- **The Dirac row along the gauge action** is `f i D_A⁺ ψ`: the Dirac equation is gauge
covariant. -/
theorem diracRow_gaugeVariation {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (f : C^∞⟮IB, B; ℝ⟯) {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) x) :
    s.diracRow hs A' ψ (s.gaugeVariation ψ f) x = f x • Complex.I • (D⁺) ψ x := by
  have hiψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (Complex.I • ψ y)) x := by
    simpa only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] using
      ((contMDiff_smulIEquiv_bundle (n := 1) x).mdifferentiableAt one_ne_zero).clm_bundle_apply hψ
  have h := s.halfSpinorDiracOperator_smul hs A' (leviCivitaConnection IB B) rfl
    (isMetricCompatible_leviCivitaConnection IB)
    ((f.contMDiff x).mdifferentiableAt (by simp)) hiψ
  have hθ : (s.gaugeVariation ψ f).1♯ x = (-2 : ℝ) • Manifold.mgradient IB f x := by
    have h' := congrFun (congrArg Prod.fst (s.metricDual_gaugeVariation ψ f)) x
    rwa [SeibergWitten.gaugeDirection_fst] at h'
  simp only [Pi.smul_def'] at h
  rw [diracRow_apply, hθ, gaugeVariation_snd, h]
  -- The two terms with `c(grad f) ψ` cancel.
  rw [s.halfSpinorDiracOperator_complex_smul hs A' _ rfl _ Complex.I hψ, _root_.map_smul,
    _root_.map_smul, LinearMap.smul_apply, add_assoc, I_smul_add_I_div_two_smul_neg_two_smul,
    add_zero]

/-- **The gauge-fixed linearization along the gauge action.** The linearization of the
Seiberg–Witten equations at `(A, ψ)` sends `d₀ f` to `(d₀* d₀ f, 0, f i D_A⁺ ψ)`. In particular its
last two rows vanish on `d₀ f` when `D_A⁺ ψ = 0`. -/
theorem gaugeFixedLinearization_gaugeVariation {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (f : C^∞⟮IB, B; ℝ⟯) {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) x) :
    s.gaugeFixedLinearization hs A' ψ (s.gaugeVariation ψ f) x =
      (SeibergWitten.gaugeAdjoint IB ψ (SeibergWitten.gaugeDirection IB ψ f) x, 0,
        f x • Complex.I • (D⁺) ψ x) := by
  rw [gaugeFixedLinearization_apply, metricDual_gaugeVariation, curvatureRow_gaugeVariation,
    s.diracRow_gaugeVariation hs f hψ]

end TauCeti.SpinCStructure
