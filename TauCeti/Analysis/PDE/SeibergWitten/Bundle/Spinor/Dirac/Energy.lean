/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Weitzenbock
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.ChernNumber
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Adjoint
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Energy

/-!
# Energy bounds for the Seiberg–Witten equations

Let `X` be a Riemannian four-manifold without boundary, `s` a smooth `Spinᶜ` structure on `TX`
whose half-spinor bundle `W⁺` has complex rank two, `A'` a connection form on the determinant
circle bundle of `s`, with curvature `F_A = i F`, and `∇_A` the `Spinᶜ` connection on `W⁺` over the
Levi-Civita connection. This file integrates the Weitzenböck formula for the Dirac operator
`D_A⁺` against the Riemannian volume, and bounds the energies of the smooth solutions of the
Seiberg–Witten equations

`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η`

on a closed `X` by constants which do not depend on the solution.

**The integrated formula.** For a compactly supported smooth `ψ`, pairing the Weitzenböck formula
`D_A⁻ D_A⁺ ψ = ∇_A^*∇_A ψ + (Scal / 4) ψ + C(F_A⁺) ψ / 2` with `ψ` and integrating by parts on both
sides gives `∫ |D_A⁺ ψ|² = ∫ |∇_A ψ|² + ∫ (Scal |ψ|² / 4 + Re⟪C(F_A⁺) ψ, ψ⟫ / 2)`. Under the
curvature equation `Re⟪C(F_A⁺) ψ, ψ⟫ = |ψ|⁴ / 2 + Re⟪C(η) ψ, ψ⟫`.

**The bounds.** If `2 √2 |η| - Scal ≤ C` and `K = max 0 C`, the zeroth-order terms of the formula
are at least `(|ψ|⁴ - K |ψ|²) / 4 ≥ -K² / 16`, so a solution has `∫ |∇_A ψ|² ≤ K² Vol(X) / 16`.
The curvature equation and Witten's bound `|ψ|² ≤ K` bound `F_A⁺` pointwise, and the first Chern
class of `s` controls the rest of the curvature, by
`∫ |F|² = 2 ∫ |F⁺|² - 4π² ⟨c₁(s) ⌣ c₁(s), [X]⟩`.

## Main results

* `TauCeti.SpinCStructure.integral_norm_halfSpinorDiracOperator_sq`: the integrated Weitzenböck
  formula.
* `TauCeti.SpinCStructure.integral_norm_halfSpinorDiracOperator_sq_of_selfDualPart_eq`: the
  integrated formula under the curvature equation.
* `TauCeti.SpinCStructure.`
  `integral_sum_norm_covariantDerivative_sq_le_of_halfSpinorDiracOperator_eq_zero`: the bound on
  `∫ |∇_A ψ|²` for solutions.
* `TauCeti.SpinCStructure.`
  `integral_inner_circleCurvature_self_le_of_halfSpinorDiracOperator_eq_zero`:
  the bound on `∫ |F|²` for solutions.

## References

* E. Witten, *Monopoles and four-manifolds*, Math. Res. Lett. 1 (1994), 769–796, §3.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.1–§5.3.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Theorem II.8.17 and Appendix D.
-/

public section

noncomputable section

open Bundle Manifold Module MeasureTheory CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace Real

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
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε ε' : ℂ}

section Weitzenbock

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceDiracEnergy :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

-- The tangent spaces have the dimension of the model space.
local instance fact_finrank_tangentSpace_diracEnergy (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The Hodge star of two-vectors of the tangent space at `x`, for the orientation induced by
`s`. -/
local notation "⋆[" s ", " x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (s : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace IB x))

/-- The `Spinᶜ` connection `∇_A` on `W⁺`, over the Levi-Civita connection. -/
local notation "∇⁺" => AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
  (SpinCStructure.connectionForm s hs (CovariantDerivative.orthonormalFrameConnectionForm
    (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection IB B)
      (isMetricCompatible_leviCivitaConnection IB)) A')

/-- The `Spinᶜ` connection on `W⁺` of a connection form is smooth. -/
local notation "smooth∇⁺" hA' => AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
  (F := o.HalfSpinModel hQ b ρ hρ 1) (SpinCStructure.isConnectionForm_connectionForm s hs _ A'
    (CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm
      (leviCivitaConnection IB B) (isMetricCompatible_leviCivitaConnection IB)) hA') ⊤

/-- The curvature two-form `F` of the determinant connection at `x`, `F_A = i F`
(`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`), as a two-vector `F♯` of the tangent
space. -/
local notation "F♯[" hA' ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (IsConnectionForm.circleCurvature hA') x)

/-! ### The integrated Weitzenböck formula -/

/-- **The integrated Weitzenböck formula.** Let `B` be a Riemannian four-manifold without boundary,
`s` a smooth `Spinᶜ` structure on `TB` whose half-spinor bundle `W⁺` has complex rank two, and `A'`
a connection form on its determinant circle bundle, with curvature `F_A = i F`. For a compactly
supported smooth section `ψ` of `W⁺` and orthonormal bases `eᵢ` of the tangent spaces,

`∫ |D_A⁺ ψ|² = ∫ ∑ᵢ |∇_(A, eᵢ) ψ|² + ∫ (Scal |ψ|² / 4 + Re⟪C(F_A⁺) ψ, ψ⟫ / 2)`,

where `C(F_A⁺) ψ = C(F♯) ψ`, since only the self-dual part of `F_A` acts on `W⁺`. -/
theorem integral_norm_halfSpinorDiracOperator_sq
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    (hψc : IsCompact (closure {x | ψ x ≠ 0}))
    {ι : Type*} [Fintype ι] (e : ∀ x : B, OrthonormalBasis ι ℝ (TangentSpace IB x)) :
    ∫ x, ‖s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
          (isMetricCompatible_leviCivitaConnection IB) ψ x‖ ^ 2 ∂riemannianVolume IB B =
      ∫ x, ∑ i, ‖(∇⁺) ψ x (e x i)‖ ^ 2 ∂riemannianVolume IB B +
        ∫ x, ((leviCivitaConnection IB B).scalarCurvature x * ‖ψ x‖ ^ 2 / 4 +
          (⟪s.cliffordRestriction o hQ b ρ hρ x F♯[hA', x] (ψ x), ψ x⟫_ℂ).re / 2)
            ∂riemannianVolume IB B := by
  have hLC := isMetricCompatible_leviCivitaConnection IB (M := B)
  have := smooth∇⁺ hA'
  let (δ : ℂ) : InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ δ) :=
    InnerProductSpace.complexToReal
  have hmet := AssociatedBundle.isMetricCompatible_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) (s.isConnectionForm_connectionForm hs _ A'
      ((leviCivitaConnection IB B).isConnectionForm_orthonormalFrameConnectionForm hLC) hA')
  -- `∫ |∇_A ψ|² = ∫ Re⟪∇_A*∇_A ψ, ψ⟫` and `∫ |D_A⁺ ψ|² = ∫ Re⟪D_A⁻ D_A⁺ ψ, ψ⟫`.
  have hB := hmet.integral_inner_roughLaplacian hψ hψ hψc
  simp only [(∇⁺).innerCovariantDerivative_eq_sum _ _ _ (e _), real_inner_self_eq_norm_sq] at hB
  have hDD := s.integral_re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_self hs A'
    (ε := 1) (ε' := -1) rfl hA' hψ hψc
  have hDψ := s.contMDiff_halfSpinorDiracOperator hs A' (leviCivitaConnection IB B)
    (neg_neg (1 : ℂ)).symm hLC hA' (s.contMDiff_halfSpinorDiracOperator hs A'
      (leviCivitaConnection IB B) (ε := 1) (ε' := -1) rfl hLC hA' hψ)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := ∞)
    (F := o.HalfSpinModel hQ b ρ hρ 1) (V := s.halfSpinorBundle o hQ b ρ hρ 1)
  have hint₁ := ContMDiff.integrable_inner_bundle (μ := riemannianVolume IB B) hDψ hψ (.inr hψc)
  have hint₂ := ContMDiff.integrable_inner_bundle (μ := riemannianVolume IB B)
    ((∇⁺).contMDiff_roughLaplacian (leviCivitaConnection IB B) ψ) hψ (.inr hψc)
  rw [← hDD, ← hB, ← sub_eq_iff_eq_add']
  simp only [inner_real_eq_re_inner ℂ, RCLike.re_to_complex] at hint₁ hint₂ ⊢
  rw [← integral_sub hint₁ hint₂]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hself : (⟪ψ x, ψ x⟫_ℂ).re = ‖ψ x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (ψ x)
  simp only [s.halfSpinorDiracOperator_halfSpinorDiracOperator_eq hs h₂ hA' hψ x, inner_add_left,
    Complex.add_re, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal, Complex.re_ofReal_mul, hself]
  ring

/-- **The integrated Weitzenböck formula under the curvature equation.** In the situation of
`TauCeti.SpinCStructure.integral_norm_halfSpinorDiracOperator_sq`, if `F_A⁺ = q(ψ) + η` then

`∫ |D_A⁺ ψ|² = ∫ ∑ᵢ |∇_(A, eᵢ) ψ|² +
  ∫ (Scal |ψ|² / 4 + |ψ|⁴ / 4 + Re⟪C(η) ψ, ψ⟫ / 2)`. -/
theorem integral_norm_halfSpinorDiracOperator_sq_of_selfDualPart_eq
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    (hψc : IsCompact (closure {x | ψ x ≠ 0}))
    {η : ∀ y : B, ⋀[ℝ]^2 (TangentSpace IB y)}
    (hF : ∀ y, (2 : ℝ)⁻¹ • (F♯[hA', y] + ⋆[s, y] F♯[hA', y]) =
      s.quadraticTwoForm o hQ b ρ hρ y (ψ y) + η y)
    {ι : Type*} [Fintype ι] (e : ∀ x : B, OrthonormalBasis ι ℝ (TangentSpace IB x)) :
    ∫ x, ‖s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
          (isMetricCompatible_leviCivitaConnection IB) ψ x‖ ^ 2 ∂riemannianVolume IB B =
      ∫ x, ∑ i, ‖(∇⁺) ψ x (e x i)‖ ^ 2 ∂riemannianVolume IB B +
        ∫ x, ((leviCivitaConnection IB B).scalarCurvature x * ‖ψ x‖ ^ 2 / 4 + ‖ψ x‖ ^ 4 / 4 +
          (⟪s.cliffordRestriction o hQ b ρ hρ x (η x) (ψ x), ψ x⟫_ℂ).re / 2)
            ∂riemannianVolume IB B := by
  rw [s.integral_norm_halfSpinorDiracOperator_sq hs h₂ hA' hψ hψc e]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hself : (⟪ψ x, ψ x⟫_ℂ).re = ‖ψ x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (ψ x)
  have hcoe : ((‖ψ x‖ : ℂ) ^ 2 / 2) = ((‖ψ x‖ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  simp only [s.cliffordRestriction_apply_of_selfDualPart_eq h₂ (hF x), inner_add_left,
    Complex.add_re, hcoe, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hself]
  ring

/-! ### Energy bounds on a closed four-manifold -/

/-- **The energy bound on the spinor.** Let `(A, ψ)` be a smooth solution of the Seiberg–Witten
equations `D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η` on a closed Riemannian four-manifold. If
`2 √2 |η| - Scal ≤ C` everywhere, then `∫ |∇_A ψ|² ≤ (max 0 C)² / 16 · Vol(B)`. -/
theorem integral_sum_norm_covariantDerivative_sq_le_of_halfSpinorDiracOperator_eq_zero
    [CompactSpace B]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    {η : ∀ y : B, ⋀[ℝ]^2 (TangentSpace IB y)}
    (hD : ∀ y, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
      (isMetricCompatible_leviCivitaConnection IB) ψ y = 0)
    (hF : ∀ y, (2 : ℝ)⁻¹ • (F♯[hA', y] + ⋆[s, y] F♯[hA', y]) =
      s.quadraticTwoForm o hQ b ρ hρ y (ψ y) + η y)
    {C : ℝ} (hC : ∀ y, 2 * √2 * ‖η y‖ - (leviCivitaConnection IB B).scalarCurvature y ≤ C)
    {ι : Type*} [Fintype ι] (e : ∀ x : B, OrthonormalBasis ι ℝ (TangentSpace IB x)) :
    ∫ x, ∑ i, ‖(∇⁺) ψ x (e x i)‖ ^ 2 ∂riemannianVolume IB B ≤
      max 0 C ^ 2 / 16 * riemannianTotalVolume IB B := by
  have h := s.integral_norm_halfSpinorDiracOperator_sq_of_selfDualPart_eq hs h₂ hA' hψ
    isClosed_closure.isCompact hF e
  simp only [hD, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero] at h
  rw [eq_neg_of_add_eq_zero_left h.symm, ← integral_neg, ← integral_const_riemannianVolume]
  -- The integrand is bounded pointwise by `(K f - f²) / 4 ≤ K² / 16`, `f = |ψ|²`, `K = max 0 C`.
  have hle (x : B) : -((leviCivitaConnection IB B).scalarCurvature x * ‖ψ x‖ ^ 2 / 4 +
      ‖ψ x‖ ^ 4 / 4 + (⟪s.cliffordRestriction o hQ b ρ hρ x (η x) (ψ x), ψ x⟫_ℂ).re / 2) ≤
        max 0 C ^ 2 / 16 := by
    have hη := neg_le_of_abs_le (s.abs_re_inner_cliffordRestriction_apply_self_le (η x) (ψ x))
    have hK := mul_le_mul_of_nonneg_right ((hC x).trans (le_max_right 0 C)) (sq_nonneg ‖ψ x‖)
    nlinarith [sq_nonneg (‖ψ x‖ ^ 2 - max 0 C / 2)]
  by_cases hint : Integrable (fun x ↦ -((leviCivitaConnection IB B).scalarCurvature x *
      ‖ψ x‖ ^ 2 / 4 + ‖ψ x‖ ^ 4 / 4 +
        (⟪s.cliffordRestriction o hQ b ρ hρ x (η x) (ψ x), ψ x⟫_ℂ).re / 2)) (riemannianVolume IB B)
  · exact integral_mono hint (integrable_const _) hle
  · rw [integral_undef hint]
    exact integral_nonneg fun _ ↦ by positivity

end Weitzenbock

/-! ### The energy bound on the curvature -/

section Curvature

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [CompactSpace B] [ConnectedSpace B] [ChartedSpace EB B] [MeasurableSpace B] [BorelSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

attribute [local instance] instIsContinuousRiemannianBundleTangentSpaceDiracEnergy
  fact_finrank_tangentSpace_diracEnergy

/-- The dimension of the model space of `B`, from the `Fact` assumption of the section. -/
local notation "hEB" => (Eq.trans
  (Eq.symm (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB))
  finrank_euclideanSpace_fin : finrank ℝ EB = 3 + 1)

-- The notations of the previous section, for the variables of this one.
/-- The Hodge star of two-vectors of the tangent space at `x`, for the orientation induced by
`s`. -/
local notation "⋆[" s ", " x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (s : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace IB x))

/-- The curvature two-form `F` of the determinant connection at `x`, `F_A = i F`
(`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`), as a two-vector `F♯` of the tangent
space. -/
local notation "F♯[" hA' ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (IsConnectionForm.circleCurvature hA') x)

/-- **The energy bound on the curvature.** Let `(A, ψ)` be a smooth solution of the Seiberg–Witten
equations `D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η` on a closed connected Riemannian four-manifold `X`,
oriented by `om` compatibly with the `Spinᶜ` structure `s`. If `2 √2 |η| - Scal ≤ C` and `|η| ≤ N`
everywhere, then the curvature `F_A = i F` satisfies

`∫ |F|² ≤ 2 (max 0 C / (2 √2) + N)² Vol(X) - 4π² ⟨c₁(s) ⌣ c₁(s), [X]⟩`.

The right side does not depend on the solution. -/
theorem integral_inner_circleCurvature_self_le_of_halfSpinorDiracOperator_eq_zero
    (om : Manifold.Orientation IB B (Fin (2 + 2)))
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    {η : ∀ y : B, ⋀[ℝ]^2 (TangentSpace IB y)}
    (hD : ∀ y, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
      (isMetricCompatible_leviCivitaConnection IB) ψ y = 0)
    (hF : ∀ y, (2 : ℝ)⁻¹ • (F♯[hA', y] + ⋆[s, y] F♯[hA', y]) =
      s.quadraticTwoForm o hQ b ρ hρ y (ψ y) + η y)
    {C N : ℝ} (hC : ∀ y, 2 * √2 * ‖η y‖ - (leviCivitaConnection IB B).scalarCurvature y ≤ C)
    (hN : ∀ y, ‖η y‖ ≤ N) :
    ∫ x, alternatingFormInner (TangentSpace IB x) 2 (hA'.circleCurvature.val x)
        (hA'.circleCurvature.val x) ∂riemannianVolume IB B ≤
      2 * ((max 0 C / (2 * √2) + N) ^ 2 * riemannianTotalVolume IB B) -
      4 * π ^ 2 * ((TopCat.of B).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((om.toHomologicalOrientation hEB).intFundamentalClass hEB)
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 s.firstChernClass)
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 s.firstChernClass) : ℤ) := by
  -- `|F⁺|²` is the square norm of the two-vector `(F♯ + ⋆F♯) / 2` of the curvature equation.
  have hsd (x : B) : alternatingFormInner (TangentSpace IB x) 2
      ((SmoothForm.selfDualPart om hA'.circleCurvature).val x)
      ((SmoothForm.selfDualPart om hA'.circleCurvature).val x) =
        ‖(2 : ℝ)⁻¹ • (F♯[hA', x] + ⋆[s, x] F♯[hA', x])‖ ^ 2 := by
    rw [← (alternatingFormEquiv (TangentSpace IB x) 2).apply_symm_apply
        ((SmoothForm.selfDualPart om hA'.circleCurvature).val x),
      alternatingFormInner_alternatingFormEquiv, real_inner_self_eq_norm_sq,
      SmoothForm.alternatingFormEquiv_symm_selfDualPart, ← hom x]
  rw [s.integral_inner_circleCurvature_self hEB om hA']
  gcongr
  refine integral_le_mul_riemannianTotalVolume (fun x ↦ ?_) fun x ↦ ?_ <;> rw [hsd x]
  · positivity
  · gcongr
    exact (s.norm_selfDualPart_curvature_le_of_halfSpinorDiracOperator_eq_zero hs h₂ hA' hψ hD hF
      hC x).trans (by gcongr; exact hN x)

end Curvature

end TauCeti.SpinCStructure
