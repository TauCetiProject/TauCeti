/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.GaugeVariation
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothHalfSpinor.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The annihilator of the gauge row and the Dirac row at an irreducible solution

On a closed Riemannian four-manifold with a `Spinᶜ` structure let `A` be a connection on the
determinant circle bundle and `ψ` a smooth positive spinor. The linearization of the
Seiberg–Witten equations with its gauge-fixing condition has three rows. When the perturbation of
the curvature equation varies too, the curvature row is onto by itself, and whether the whole
operator is onto depends on the other two:

`(θ, φ) ↦ (d₀*(θ♯, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`,

where `d₀` is the infinitesimal gauge action at `ψ`. This file computes their smooth
`L²`-annihilator at an irreducible solution of the Dirac equation: if the manifold is connected,
`D_A⁺ ψ = 0` and `ψ` is not identically zero, then `(f, χ)` is orthogonal to the image exactly when

`f = 0`, `D_A⁻ χ = 0`, and `χ` vanishes wherever `ψ` does not

(`TauCeti.SpinCStructure.forall_integral_gaugeRow_add_diracRow_eq_zero_iff`). This part of the
argument does not use unique continuation, by which `ψ` is nonzero on a dense set
(`TauCeti.SpinCStructure.dense_setOf_ne_zero_of_halfSpinorDiracOperator_eq_zero`) and the last
condition forces `χ = 0`.

The proof tests on three kinds of variations.

* The Dirac row vanishes on the infinitesimal gauge variations `(-2 df, i f ψ)` of a solution, since
  the equation is gauge invariant (`TauCeti.SpinCStructure.diracRow_gaugeVariation`). On these the
  gauge row is `d₀* d₀`, which is onto the smooth functions as `ψ` is not identically zero. Hence
  `f = 0`.
* The variation `(0, D_A⁻ χ)` gives `∫ |D_A⁻ χ|² = 0`.
* The one-form dual to `Re⟪χ, c(·) (i ψ)⟫` gives `Re⟪χ x, c(v) (i ψ x)⟫ = 0` for all tangent vectors
  `v`, and `v ↦ c(v) (i ψ x)` is onto `W⁻ₓ` where `ψ x ≠ 0`.

## Main results

* `TauCeti.SpinCStructure.forall_integral_gaugeRow_add_diracRow_eq_zero_iff`: the annihilator.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6
  (transversality for generic perturbations of the curvature equation).
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with `b₊ = 1` and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832, Proposition 4.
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

variable [FiniteDimensional ℝ EB] [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [T2Space B] [SigmaCompactSpace B] [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceAnnihilator :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- The chiral Dirac operator `D_A⁺ : Γ(W⁺) → Γ(W⁻)`, over the Levi-Civita connection. -/
local notation "D⁺" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A'
  (leviCivitaConnection IB B) (Eq.refl (-(1 : ℂ))) (isMetricCompatible_leviCivitaConnection IB)

/-- The chiral Dirac operator `D_A⁻ : Γ(W⁻) → Γ(W⁺)`, over the Levi-Civita connection. -/
local notation "D⁻" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A'
  (leviCivitaConnection IB B) (Eq.symm (neg_neg (1 : ℂ)))
    (isMetricCompatible_leviCivitaConnection IB)

/-- The metric dual `θ♯` of a smooth one-form. -/
local notation:max θ "♯" => RoughForm.metricDual (Subtype.val θ)

/-! ### The annihilator of the gauge row and the Dirac row -/

variable [IB.Boundaryless] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

/-- The gauge component of an annihilator vanishes: test on the variations along the gauge
action. -/
private theorem eq_zero_of_forall_integral_gaugeRow_add_diracRow [PreconnectedSpace B]
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) (hψ₀ : ∃ x, ψ x ≠ 0)
    (hDψ : ∀ x, (D⁺) ψ x = 0) {f : B → ℝ} (hf : ContMDiff IB 𝓘(ℝ) ∞ f)
    {χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ (-1) y}
    (h : ∀ (θ : SmoothForm IB B ℝ 1) (φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y),
      (Smooth[1] φ) → ∫ x, (f x * SeibergWitten.gaugeAdjoint IB ψ (θ♯, φ) x +
        (⟪χ x, s.diracRow hs A' ψ (θ, φ) x⟫_ℂ).re) ∂riemannianVolume IB B = 0) : f = 0 := by
  have hψ' : ContMDiff IB 𝓘(ℝ) ∞ fun x ↦ ‖ψ x‖ ^ 2 :=
    (Complex.reCLM.contMDiff.comp (hψ.inner_associatedBundle (𝕜 := ℂ) hψ)).congr
      fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ x)).symm
  -- Solve `d₀* d₀ g = f`.
  obtain ⟨g, hg, -⟩ := SeibergWitten.existsUnique_gaugeAdjoint_smul_left_gaugeDirection_eq
    one_pos hψ' hψ₀ ⟨f, hf⟩
  have hint := h (s.gaugeVariation ψ g).1 (s.gaugeVariation ψ g).2
    (s.contMDiff_gaugeVariation_snd hψ g)
  simp only [one_smul, ContMDiffMap.coeFn_mk] at hg
  simp only [metricDual_gaugeVariation, hg, Prod.mk.eta,
    s.diracRow_gaugeVariation hs g ((hψ _).mdifferentiableAt (by simp)), hDψ, smul_zero,
    inner_zero_right, Complex.zero_re, add_zero] at hint
  have := isOpenPosMeasure_riemannianVolume (I := IB) (M := B)
  have h₀ := (hf.continuous.mul hf.continuous).eq_zero_of_integral_eq_zero_of_nonneg
    (fun x ↦ mul_self_nonneg _) hint
  exact funext fun x ↦ mul_self_eq_zero.1 (congrFun h₀ x)

/-- **The smooth annihilator of the gauge row and the Dirac row at an irreducible solution.** On a
closed connected Riemannian four-manifold let `ψ` be a smooth positive spinor with `D_A⁺ ψ = 0`
which does not vanish identically. A smooth function `f` and a smooth negative spinor `χ` are
together `L²`-orthogonal to

`(d₀*(θ♯, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

for every smooth variation `(θ, φ)` exactly when `f = 0`, `D_A⁻ χ = 0` and `χ` vanishes at every
point where `ψ` does not. The curvature equation is not used. -/
theorem forall_integral_gaugeRow_add_diracRow_eq_zero_iff [PreconnectedSpace B]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) (hψ₀ : ∃ x, ψ x ≠ 0)
    (hDψ : ∀ x, (D⁺) ψ x = 0) {f : B → ℝ} (hf : ContMDiff IB 𝓘(ℝ) ∞ f)
    {χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ (-1) y} (hχ : Smooth[-1] χ) :
    (∀ (θ : SmoothForm IB B ℝ 1) (φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y),
      (Smooth[1] φ) → ∫ x, (f x * SeibergWitten.gaugeAdjoint IB ψ (θ♯, φ) x +
        (⟪χ x, s.diracRow hs A' ψ (θ, φ) x⟫_ℂ).re) ∂riemannianVolume IB B = 0) ↔
      f = 0 ∧ (∀ x, (D⁻) χ x = 0) ∧ ∀ x, ψ x ≠ 0 → χ x = 0 := by
  -- `D_A⁻` is the formal adjoint of `D_A⁺`.
  have hadj {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hφ : Smooth[1] φ) :
      ∫ x, (⟪χ x, (D⁺) φ x⟫_ℂ).re ∂riemannianVolume IB B =
        ∫ x, (⟪φ x, (D⁻) χ x⟫_ℂ).re ∂riemannianVolume IB B :=
    (integral_congr_ae (.of_forall fun x ↦ inner_re_symm (𝕜 := ℂ) _ _)).trans
      (s.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_compactSpace hs A' rfl hA'
        hφ hχ)
  have := isOpenPosMeasure_riemannianVolume (I := IB) (M := B)
  constructor
  · intro h
    obtain rfl := s.eq_zero_of_forall_integral_gaugeRow_add_diracRow hs hψ hψ₀ hDψ hf h
    simp only [Pi.zero_apply, zero_mul, zero_add] at h
    refine ⟨rfl, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · -- Test on `(0, D_A⁻ χ)`.
      have hD : Smooth[1] ((D⁻) χ) := s.contMDiff_halfSpinorDiracOperator hs A'
        (leviCivitaConnection IB B) _ (isMetricCompatible_leviCivitaConnection IB) hA' hχ
      have h0 := h 0 _ hD
      simp only [diracRow_apply, ZeroMemClass.coe_zero, RoughForm.metricDual_zero, Pi.zero_apply,
        map_zero, LinearMap.zero_apply, smul_zero, add_zero, hadj hD] at h0
      exact (re_inner_self_nonpos (𝕜 := ℂ)).1 (congrFun
        ((s.continuous_re_inner_halfSpinorBundle hD hD).eq_zero_of_integral_eq_zero_of_nonneg
          (fun _ ↦ inner_self_nonneg (𝕜 := ℂ)) h0) x).le
    · -- Test on `(θ, 0)` for the one-form `θ = Re⟪χ, c(·) (i ψ)⟫`.
      obtain ⟨θ, hθ⟩ := s.exists_forall_inner_metricDual_eq_re_inner_cliffordMul hs
        (Eq.refl (-(1 : ℂ))) (s.contMDiff_I_smul_halfSpinorBundle hψ) hχ
      have hrow (y : B) : (⟪χ y, s.diracRow hs A' ψ (θ, 0) y⟫_ℂ).re = 2⁻¹ * ‖θ♯ y‖ ^ 2 := by
        rw [diracRow_apply, halfSpinorDiracOperator_zero, zero_add, ← real_inner_self_eq_norm_sq,
          hθ, _root_.map_smul]
        simp [inner_smul_right, Complex.mul_re]
      have h0 := h θ 0 (contMDiff_zeroSection ℝ _)
      simp only [hrow] at h0
      have hθ₀ := (continuous_const.mul ((θ.isSmoothForm.of_le (by simp)
        ).continuous_norm_metricDual.pow 2)).eq_zero_of_integral_eq_zero_of_nonneg
          (fun y ↦ mul_nonneg (by positivity) (sq_nonneg _)) h0
      have hθx : θ♯ x = 0 := by simpa using congrFun hθ₀ x
      exact s.eq_zero_of_forall_re_inner_cliffordMul_eq_zero rfl
        (by rwa [← positiveHalfSpinors_eq_eigenspace]) (smul_ne_zero Complex.I_ne_zero hx)
          fun v ↦ by rw [← hθ, hθx, inner_zero_left]
  · rintro ⟨rfl, hDχ, hχψ⟩ θ φ hφ
    have hrow (x : B) : (⟪χ x, s.diracRow hs A' ψ (θ, φ) x⟫_ℂ).re = (⟪χ x, (D⁺) φ x⟫_ℂ).re := by
      by_cases hx : ψ x = 0
      · simp only [diracRow_apply, hx, map_zero, smul_zero, add_zero]
      · rw [hχψ x hx, inner_zero_left, inner_zero_left]
    simp only [Pi.zero_apply, zero_mul, zero_add, hrow, hadj hφ, hDχ, inner_zero_right,
      Complex.zero_re, integral_zero]

end TauCeti.SpinCStructure
