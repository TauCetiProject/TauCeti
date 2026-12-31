/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.ChernConnection
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.TwistedDifferential
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.DdbarForm.Twisted
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexLinear
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection

/-!
# The curvature of a Hermitian holomorphic line bundle

Let `V` be a holomorphic line bundle over a complex manifold `M` with a smooth Hermitian metric, and
let `∇` be its Chern connection (`TauCeti.chernConnection`). With `J` the multiplication by `i`, the
triple `(V, J, ∇)` is a Hermitian line
(`TauCeti.isHermitianLine_chernConnection`), so its curvature is `R(u, v) = f(u, v) J` for the real
two-form `f = CovariantDerivative.lineCurvatureForm`; in complex terms the curvature is `Θ = i f`.

Near a point where a holomorphic section `σ` of `V` does not vanish,

`f = i∂∂bar log ‖σ‖²`

(`TauCeti.lineCurvatureForm_chernConnection_eq_ddbarForm`), that is `Θ = -∂∂bar log ‖σ‖²`. The
proof uses the phase form `⟪i σ, ∇σ⟫`, which is the twisted differential `-(1/2) d‖σ‖² ∘ j` of
`‖σ‖²` (`TauCeti.phaseForm_chernConnection`): for the unit section `σ / ‖σ‖` it is the twisted
differential of `log ‖σ‖²` (`TauCeti.phaseForm_chernConnection_inv_norm_smul`), its exterior
derivative is `f`, and `d(-(1/2) du ∘ j) = i∂∂bar u`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, §§12–13.
-/

public section

open Bundle Filter Module Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure (ofComplexManifold)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℂ F V]
  (hI : ∀ x (v w : V x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w)

/-- **The phase form of a holomorphic section** for the Chern connection is the twisted differential
of the square of its length: `⟪i σ, ∇_v σ⟫ = -(1/2) d‖σ‖² (j v)`. -/
theorem phaseForm_chernConnection [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]
    [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)] {σ : Π x : M, V x} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% σ) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (chernConnection E F V hI).phaseForm
        (fun y ↦ (Complex.smulIEquiv (V y)).toContinuousLinearMap) σ x v =
      (ofComplexManifold E M).twistedDifferential (fun y ↦ ‖σ y‖ ^ 2) x ![v] := by
  have hσ' := hσ.restrictScalars_section_modelWithCornersSelf ℝ
  have h := (isChernConnection_chernConnection hI).inner_apply hI
    (hσ'.const_smul_section Complex.I) hσ' v
  have h₀ : (fun y ↦ inner ℝ ((Complex.I • σ) y) (σ y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
    have := real_inner_I_smul_left (hI y) (σ y) (σ y)
    rw [real_inner_comm] at this
    simp only [Pi.smul_apply]
    rw [real_inner_comm]
    linarith
  have h₁ : (fun y ↦ inner ℝ (Complex.I • (Complex.I • σ) y) (σ y)) = -fun y ↦ ‖σ y‖ ^ 2 :=
    funext fun y ↦ by simp [Complex.I_smul_I_smul]
  have h₂ : dbarSection E F (Complex.I • σ) x = 0 :=
    (hσ.const_smul_section Complex.I).dbarSection_eq_zero
  rw [chernPairing_apply, h₀, h₁, h₂, hσ.dbarSection_eq_zero, mvfderiv_neg, mvfderiv_const] at h
  rw [CovariantDerivative.phaseForm_apply,
    SmoothAlmostComplexStructure.twistedDifferential_apply]
  simpa using h

/-- **The phase form of the unit section `σ / ‖σ‖`** of a holomorphic section `σ`, for the Chern
connection, is the twisted differential of `log ‖σ‖²`: `-(1/2) d(log ‖σ‖²) ∘ j`. -/
theorem phaseForm_chernConnection_inv_norm_smul [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]
    [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)] {σ : Π x : M, V x} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% σ) x) (hx : σ x ≠ 0)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (chernConnection E F V hI).phaseForm
        (fun y ↦ (Complex.smulIEquiv (V y)).toContinuousLinearMap) ((fun z ↦ ‖σ z‖⁻¹) • σ) x v =
      (ofComplexManifold E M).twistedDifferential (fun y ↦ Real.log (‖σ y‖ ^ 2)) x ![v] := by
  have hσd := hσ.restrictScalars_section_modelWithCornersSelf ℝ
  have hqd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ ‖σ z‖ ^ 2) x :=
    ((contMDiff_norm_sq_bundle 𝓘(ℝ, E) 1 F V).mdifferentiable one_ne_zero _).comp x hσd
  have hn : ‖σ x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hgd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ ‖σ z‖⁻¹) x := by
    have h := (((Real.hasDerivAt_sqrt (pow_ne_zero 2 hn)).differentiableAt.inv
      (Real.sqrt_ne_zero'.2 (by positivity))).mdifferentiableAt).comp x hqd
    simpa only [Function.comp_def, Pi.inv_apply, Real.sqrt_sq (norm_nonneg _)] using h
  have hphase := DFunLike.congr_fun ((chernConnection E F V hI).phaseForm_smul
    (fun y ↦ (Complex.smulIEquiv (V y)).toContinuousLinearMap) σ
    (fun a b ↦ by simpa using real_inner_I_smul_left (hI x) a b) hgd hσd) v
  rw [hphase, smul_apply, phaseForm_chernConnection hI hσ,
    show (fun z ↦ Real.log (‖σ z‖ ^ 2)) = Real.log ∘ fun z ↦ ‖σ z‖ ^ 2 from rfl,
    SmoothAlmostComplexStructure.twistedDifferential_comp _
      (g := fun z ↦ ‖σ z‖ ^ 2) (Real.hasDerivAt_log (pow_ne_zero 2 hn)) hqd, smul_apply, inv_pow]

section Curvature

variable [FiniteDimensional ℂ E] [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V]

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- **The Chern connection of a Hermitian holomorphic line bundle is unitary**: with multiplication
by `i` it is a Hermitian line. -/
theorem isHermitianLine_chernConnection (hF : finrank ℂ F = 1) :
    (chernConnection E F V hI).IsHermitianLine
      (fun y ↦ (Complex.smulIEquiv (V y)).toContinuousLinearMap) where
  finrank_eq_two := by rw [finrank_real_of_complex, hF]
  isMetricCompatible := (isChernConnection_chernConnection hI).isMetricCompatible
  contMDiff := contMDiff_smulIEquiv_bundle
  inner_apply_left x a b := by simpa using real_inner_I_smul_left (hI x) a b
  apply_apply x a := by simp [Complex.I_smul_I_smul]
  hom_eq_zero x := CovariantDerivative.hom_smulIEquiv_eq_zero _ fun _ hσ ↦
    (isChernConnection_chernConnection hI).apply_I_smul hσ

/-- **The curvature of a Hermitian holomorphic line bundle is `i∂∂bar log ‖σ‖²`.** If `σ` is a
section which is holomorphic near `x` with `σ x ≠ 0`, then the real curvature form `f` of the Chern
connection, for which the curvature is `Θ = i f`, is `i∂∂bar log ‖σ‖²` at `x`. -/
theorem lineCurvatureForm_chernConnection_eq_ddbarForm (hF : finrank ℂ F = 1)
    {σ : Π x : M, V x} {x : M}
    (hσ : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% σ) y)
    (hx : σ x ≠ 0) :
    (chernConnection E F V hI).lineCurvatureForm
        (fun y ↦ (Complex.smulIEquiv (V y)).toContinuousLinearMap) x =
      ddbarForm E (fun y ↦ Real.log (‖σ y‖ ^ 2)) x := by
  have hE : FiniteDimensional ℝ E := .complexToReal E
  have hL := isHermitianLine_chernConnection (E := E) hI hF
  set cov := chernConnection E F V hI
  have hσR : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% σ) y := by
    filter_upwards [hσ.eventually_nhds] with y hy
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      ((contMDiffAt_iff_eventually_mdifferentiableAt (n := ∞) (by simp)).2 hy).restrictScalars ℝ
  -- A globally smooth section `s` which agrees with `σ` near `x`, and its normalization `u`.
  obtain ⟨s, hs, hsσ⟩ : ∃ s : Π y, V y, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) ∧
      ∀ᶠ y in 𝓝 x, s y = σ y := by
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hσR
    obtain ⟨ρ, hρ, hρ₁⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
      (I := 𝓘(ℝ, E)) (n := ∞) (hWo.mem_nhds hxW)
    exact ⟨(ρ : M → ℝ) • σ, ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hWo hρ
      fun y hy ↦ (hW y hy).contMDiffWithinAt, hρ₁.mono fun y hy ↦ by simp [hy]⟩
  have hsx : s x ≠ 0 := by rwa [hsσ.self_of_nhds]
  obtain ⟨u, hu, N, hN, hxN, hNu⟩ :=
    VectorBundle.exists_contMDiff_eqOn_inv_norm_smul (IB := 𝓘(ℝ, E)) (F := F) hs hsx
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm _ u hL.contMDiff hu
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
    ((hsσ.eventually_nhds.and hσ).and (hN.mem_nhds hxN))
  have hq (y : M) (hy : y ∈ U) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z ↦ ‖σ z‖ ^ 2) y :=
    ((TauCeti.contMDiff_norm_sq_bundle 𝓘(ℝ, E) ∞ F V).comp hs).contMDiffAt.congr_of_eventuallyEq
      ((hU y hy).1.1.mono fun z hz ↦ by simp [hz])
  have hσ₀ (y : M) (hy : y ∈ U) : σ y ≠ 0 := (hU y hy).1.1.self_of_nhds ▸ (hNu y (hU y hy).2).1
  -- Near `x`, the phase form of `u` is the twisted differential of `log ‖σ‖²`.
  have hθU (y : M) (hy : y ∈ U) :
      θ.val y = (ofComplexManifold E M).twistedDifferential (fun z ↦ Real.log (‖σ z‖ ^ 2)) y := by
    obtain ⟨⟨hsy, hσy⟩, hyN⟩ := hU y hy
    have huσ : ∀ᶠ z in 𝓝 y, u z = ((fun z ↦ ‖σ z‖⁻¹) • σ) z := by
      filter_upwards [hsy, hN.mem_nhds hyN] with z hz hzN
      rw [(hNu z hzN).2, hz, Pi.smul_apply']
    have hcov : cov u y = cov ((fun z ↦ ‖σ z‖⁻¹) • σ) y :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
        (hu.mdifferentiableAt (by simp)) huσ
    ext v
    have hv : ![v 0] = v := FinVec.etaExpand_eq v
    rw [← hv, hθ, CovariantDerivative.phaseForm_apply, hcov, huσ.self_of_nhds,
      ← CovariantDerivative.phaseForm_apply (cov := cov)
        (J := fun y ↦ (Complex.smulIEquiv (V y)).toContinuousLinearMap),
      phaseForm_chernConnection_inv_norm_smul hI hσy (hσ₀ y hy)]
  rw [hL.lineCurvatureForm_eq_mextDeriv hu hUo (fun y hy ↦ ?_) θ hθ hxU,
    ddbarForm_eq_mextDeriv_twistedDifferential,
    mextDeriv_congr_of_eventuallyEq (eventually_of_mem (hUo.mem_nhds hxU) hθU)]
  · exact ((hq x hxU).log (by simpa using hσ₀ x hxU)).of_le (by simp)
  · rw [(hNu y (hU y hy).2).2]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hNu y (hU y hy).2).1

end Curvature

end TauCeti
