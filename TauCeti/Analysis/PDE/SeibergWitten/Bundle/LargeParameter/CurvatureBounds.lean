/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Projection
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.LargeParameter.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ClosedManifold
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Symplectic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Norm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Bound

/-!
# Taubes's curvature bounds for solutions on a `Spinᶜ` structure

Let `M` be a closed four-manifold with a symplectic form `ω`, a compatible almost complex structure
`j` and the metric they define, and `s` a smooth `Spinᶜ` structure on the tangent bundle inducing
the orientation of `j`, with positive half-spinor bundle `W⁺`. This file bounds the curvature of the
solutions of the perturbed Seiberg–Witten equations

`D_A⁺ ψ = 0`,   `F_A⁺ = q(ψ) + F₀⁺ - (r / 4) ω + μ`

for a connection `A` on the determinant circle bundle and a section `ψ` of `W⁺`, where `F₀` is a
fixed real two-form and the forcing `μ` is bounded together with `∇μ` and `d d* μ`
(`TauCeti.SpinCStructure.IsLargeParameterSolution`). The curvatures are here real two-forms: the
curvature of `A` is `i F_A`. Put `F_a = (F_A - F₀) / 2`, and let `P` be the Clifford projection of
`ω` on `W⁺`, which for the canonical `Spinᶜ` structure, and its twists by line bundles, is the
projection to the canonical summand. For `r` large, with constants independent of `r`, `A`, `ψ`
and `μ`:

* the form `-F_a` and the functions `|P ψ| / √r` and `|ψ - P ψ| / √r` satisfy Taubes's coarse
  estimates (`TauCeti.SeibergWitten.IsCoarselyBounded`), if `F₀` is closed; the total defect energy
  is bounded, and `|P ψ|(x) ≤ |P ψ|(y) + C r dist(x, y)`;
* the refined bound `|F_a⁻| ≤ (r / (4 √2)) (1 - |ψ|² / r) + C`;
* the Hermitian curvature theorem `F_a(v, j v) ≤ C |v|²`. It says that the Hermitian part
  of `-F_a` is bounded below by `-C g`.

## The argument

If `F₀` is the curvature form of a connection `A₀` on the determinant circle bundle, then the
solution is, by
`TauCeti.SpinCStructure.IsLargeParameterSolution.`
`exists_mextDerivₗ_eq_and_isLargeParameterSolution`, a large-parameter solution on the spinor bundle
`W⁺ ⊕ W⁻` with the `Spinᶜ` connection of `A₀`, and the bounds are those of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Symplectic`. In general there is some
connection `A₀`, and `F₀` differs from `F_{A₀}` by a fixed smooth form, which is bounded with its
derivatives because `M` is compact. So a solution for `F₀` is one for `F_{A₀}` with a larger bounded
forcing, and `(F_A - F₀) / 2` differs from `(F_A - F_{A₀}) / 2` by a bounded form.

## Main results

* `TauCeti.SpinCStructure.exists_forall_isCoarselyBounded_circleCurvature`: the coarse estimates,
  the growth bound for `|P ψ|` and the bound on the total defect energy.
* `TauCeti.SpinCStructure.`
  `exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_circleCurvature_le`: the refined bound.
* `TauCeti.SpinCStructure.exists_forall_circleCurvature_apply_vecCons_self_apply_le`: the Hermitian
  curvature theorem.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(d) and Section 3 (Propositions 3.1, 3.2 and 3.4).
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup MeasureTheory Set
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
  CovariantDerivative
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

open TauCeti.Manifold TauCeti.SeibergWitten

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

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensional_curvatureBoundsModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm E (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E)]

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

-- The tangent spaces have the dimension of the model space.
local instance fact_finrank_tangentSpace_curvatureBounds (x : M) :
    Fact (finrank ℝ (TangentSpace I x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E).symm.trans
    finrank_euclideanSpace_fin⟩

variable (s : SpinCStructure E (fun x : M ↦ TangentSpace I x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A₀ : SmoothForm (I.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  {oX : Manifold.Orientation I M (Fin (2 + 2))} {j : SmoothAlmostComplexStructure I M}
  (hjo : j.IsCompatibleOrientation oX) {F₀ : SmoothForm I M ℝ 2}

/-- The chiral Dirac operator `D_A⁺`, over the Levi-Civita connection. -/
local notation "D⁺[" A "]" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A
  (leviCivitaConnection I M) rfl (isMetricCompatible_leviCivitaConnection I)

/-- The Kähler form `ω`. -/
local notation "ω[j]" => SmoothAlmostComplexStructure.kahlerTwoForm j
  (SmoothAlmostComplexStructure.IsCompatibleOrientation.inner_apply_apply hjo)

/-- The two-vector `Ω_x` representing `ω` at `x`. -/
local notation "Ω[" x "]" =>
  LinearEquiv.symm (alternatingFormEquiv (TangentSpace I x) 2) (Subtype.val ω[j] x)

/-- The `Spinᶜ` connection of `A₀` on the metric spinor bundle, over the Levi-Civita connection. -/
local notation "∇⁺⁻[" A₀ "]" => SpinCStructure.metricSpinorConnection o hQ b ρ hρ s hs A₀
  (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I)

/-- The projection of `W⁺ ⊕ W⁻` which is the Clifford projection of `ω` on `W⁺`. -/
local notation "Pˢ[" x "]" => SpinCStructure.spinorProjection o hQ b ρ hρ I s (fun y ↦ Ω[y]) x

/-- The Clifford projection `P_x(ω)` of the positive half-spinors at `x`, the orthogonal projection
of `W⁺_x` to the `2`-eigenspace of the Clifford map of `ω`. -/
local notation "P[" x "]" => SpinCStructure.cliffordProjection o hQ b ρ hρ s x Ω[x]

variable {s hjo} in
/-- **The curvature bounds on the spinor bundle.** The coarse estimates, the refined bound on
`(dθ)⁻` and the Hermitian curvature theorem for the large-parameter solutions `(θ, χ)` on the metric
spinor bundle, with one constant. -/
private theorem exists_forall_bounds_metricSpinorBundle [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M] (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) (hω : ω[j].IsClosed) (hA₀ : IsConnectionForm A₀) (p : ∀ x, s.P x) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
        {χ : ∀ x, s.metricSpinorBundle o hQ b ρ hρ I x},
      SeibergWitten.IsLargeParameterSolution o ρ oX ∇⁺⁻[A₀] (s.metricCliffordMul o hQ b ρ hρ I)
        (s.spinorComplexStructure o hQ b ρ hρ I) (fun x ↦ s.spinorFrame o hQ b ρ hρ I (p x)) ω[j] r
        Λ θ η χ →
      (IsCoarselyBounded hjo (-mextDerivₗ I 1 θ) (fun x ↦ ‖Pˢ[x] (χ x)‖)
          (fun x ↦ ‖χ x - Pˢ[x] (χ x)‖) r C ∧
        (∀ x y, ‖Pˢ[x] (χ x)‖ ≤ ‖Pˢ[y] (χ y)‖ + C * √r * dist x y) ∧
        defectMeasure (riemannianVolume I M) r (fun x ↦ ‖Pˢ[x] (χ x)‖)
          (fun x ↦ ‖χ x - Pˢ[x] (χ x)‖) univ ≤ ENNReal.ofReal C) ∧
      (∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart oX (mextDerivₗ I 1 θ)).val x)
          ((SmoothForm.antiSelfDualPart oX (mextDerivₗ I 1 θ)).val x)) ≤
        r / (4 * √2) * (1 - ‖χ x‖ ^ 2) + C) ∧
      ∀ x (v : TangentSpace I x), (mextDerivₗ I 1 θ).val x ![v, j x v] ≤ C * ‖v‖ ^ 2 := by
  have hLC := isMetricCompatible_leviCivitaConnection I (M := M)
  have : ContMDiffCovariantDerivative ∇⁺⁻[A₀] ∞ :=
    s.contMDiffCovariantDerivative_metricSpinorConnection hs (leviCivitaConnection I M) hLC hA₀
  have hcov := s.isMetricCompatible_metricSpinorConnection (o := o) (hQ := hQ) (b := b) (ρ := ρ)
    (hρ := hρ) hs (leviCivitaConnection I M) hLC hA₀
  have hcomp := isCliffordCompatible_iff _ _ _ |>.1 (s.isCliffordCompatible_metricSpinorConnection
    (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs A₀ (leviCivitaConnection I M) hLC)
  have hJp := s.hom_metricSpinorConnection_spinorComplexStructure_eq_zero (o := o) (hQ := hQ)
    (b := b) (ρ := ρ) (hρ := hρ) hs A₀ _ hLC
  have hΩ (x : M) := alternatingFormEquiv_symm_mem_selfDualForms (o := o) (b := b) (s := s) (hoX x)
    (SmoothForm.mem_selfDualForms.2 hjo.hodgeStar_kahlerTwoForm)
  have hΩ₂ (x : M) : ‖Ω[x]‖ ^ 2 = 2 := by
    rw [← ContinuousAlternatingMap.alternatingFormInner_self_eq_norm_sq,
      j.alternatingFormInner_kahlerTwoForm_self]
  have hτo (x : M) : Orientation.map (Fin (2 + 2)) (s.vectorFrame b (p x)).toLinearEquiv
      (oX.orientationAt x) = o := hoX x ▸ s.map_vectorFrame_fiberOrientation (p x)
  have hκc (x : M) := s.spinorFrame_metricCliffordMul (IB := I) (o := o) (b := b) (hQ := hQ)
    (hρ := hρ) (p x)
  have hκJ (x : M) := s.spinorFrame_spinorComplexStructure (IB := I) (o := o) (b := b) (hQ := hQ)
    (hρ := hρ) (p x)
  have hP := s.contMDiff_spinorProjection (o := o) (b := b) (hQ := hQ) (hρ := hρ) hs ω[j]
  have hPadj (x : M) := s.inner_spinorProjection_left_eq_right (IB := I) (o := o) (b := b)
    (hQ := hQ) (hρ := hρ) (fun y ↦ Ω[y]) (x := x)
  have hPP (x : M) := s.spinorProjection_spinorProjection (IB := I) (Ω := fun y ↦ Ω[y]) (hQ := hQ)
    (hρ := hρ) (hΩ x) (hΩ₂ x)
  have hPJ := s.spinorProjection_comp_spinorComplexStructure (IB := I) (o := o) (b := b) (hQ := hQ)
    (hρ := hρ) (fun y ↦ Ω[y])
  have hΩω x := s.inner_map_vectorFrame_alternatingFormEquiv_symm_ιMulti (b := b) (p x) (ω[j].val x)
  have hPκ (x : M) {ψ} {φ : positiveHalfSpinors o ρ}
      (h : s.spinorFrame o hQ b ρ hρ I (p x) ψ = φ) :=
    s.spinorFrame_spinorProjection (p x) (fun y ↦ Ω[y]) h
  obtain ⟨C₁, hC₁, r₁, hr₁, H₁⟩ := exists_forall_isCoarselyBounded_of_isLargeParameterSolution o hQ
    hρ hW hcov hcomp (s.mdifferentiableAt_metricCliffordMul hs) s.contMDiff_spinorComplexStructure
    hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω (fun x _ _ ↦ hPκ x) hΛ
  obtain ⟨C₂, hC₂, r₂, -, H₂⟩ :=
    exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_isLargeParameterSolution o hQ
      hρ hW hcov hcomp (s.mdifferentiableAt_metricCliffordMul hs) s.contMDiff_spinorComplexStructure
      hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω (fun x _ _ ↦ hPκ x) hΛ
  obtain ⟨C₃, hC₃, r₃, -, H₃⟩ :=
    exists_forall_apply_vecCons_self_apply_le_of_isLargeParameterSolution o hQ
      hρ hW hcov hcomp (s.mdifferentiableAt_metricCliffordMul hs) s.contMDiff_spinorComplexStructure
      hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω (fun x _ _ ↦ hPκ x) hΛ
  refine ⟨C₁ + C₂ + C₃, by positivity, max r₁ (max r₂ r₃), le_max_of_le_left hr₁,
    fun r hr θ η χ h ↦ ?_⟩
  obtain ⟨hr₁', hr₂', hr₃'⟩ := by simpa only [max_le_iff] using hr
  obtain ⟨hcb, hgrow, hmass⟩ := H₁ r hr₁' h
  refine ⟨⟨hcb.mono (by linarith) (by linarith), fun x y ↦ (hgrow x y).trans (by gcongr; linarith),
    hmass.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩,
    fun x ↦ (H₂ r hr₂' h x).trans (by linarith), fun x v ↦
      (H₃ r hr₃' h x v).trans (by gcongr; linarith)⟩

variable {s hs hjo} in
/-- The three curvature bounds for the solutions `(A, ψ)` on a `Spinᶜ` structure, with one
constant. -/
private theorem exists_forall_curvature_bounds [IsRiemannianManifold I M] [MeasurableSpace M]
    [BorelSpace M] (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) (hω : ω[j].IsClosed) (hA₀ : IsConnectionForm A₀) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {A} {hA : IsConnectionForm A} {μ : SmoothForm I M ℝ 2}
        {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x},
      s.IsLargeParameterSolution hs oX hA₀.circleCurvature ω[j] r Λ hA μ ψ →
      (IsCoarselyBounded hjo (-((2 : ℝ)⁻¹ • (hA.circleCurvature - hA₀.circleCurvature)))
          (fun x ↦ ‖P[x] (ψ x)‖ / √r) (fun x ↦ ‖ψ x - P[x] (ψ x)‖ / √r) r C ∧
        (∀ x y, ‖P[x] (ψ x)‖ ≤ ‖P[y] (ψ y)‖ + C * r * dist x y) ∧
        defectMeasure (riemannianVolume I M) r (fun x ↦ ‖P[x] (ψ x)‖ / √r)
          (fun x ↦ ‖ψ x - P[x] (ψ x)‖ / √r) univ ≤ ENNReal.ofReal C) ∧
      (∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart oX
            ((2 : ℝ)⁻¹ • (hA.circleCurvature - hA₀.circleCurvature))).val x)
          ((SmoothForm.antiSelfDualPart oX
            ((2 : ℝ)⁻¹ • (hA.circleCurvature - hA₀.circleCurvature))).val x)) ≤
        r / (4 * √2) * (1 - ‖ψ x‖ ^ 2 / r) + C) ∧
      ∀ x (v : TangentSpace I x),
        ((2 : ℝ)⁻¹ • (hA.circleCurvature - hA₀.circleCurvature)).val x ![v, j x v] ≤
          C * ‖v‖ ^ 2 := by
  let p (x : M) : s.P x := Classical.arbitrary _
  obtain ⟨C, hC, r₀, hr₀, H⟩ := s.exists_forall_bounds_metricSpinorBundle (hs := hs) (hjo := hjo)
    (hQ := hQ) (hρ := hρ) hW hoX hω hA₀ p hΛ
  refine ⟨C, hC, r₀, hr₀, fun r hr A hA μ ψ h ↦ ?_⟩
  have hr' : 0 < r := zero_lt_one.trans_le (hr₀.trans hr)
  obtain ⟨θ, hθ, hsol⟩ := h.exists_mextDerivₗ_eq_and_isLargeParameterSolution hr' p
  have hP (x : M) : P[x] ((√r)⁻¹ • ψ x) = (√r)⁻¹ • P[x] (ψ x) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), _root_.map_smul,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hn (x : M) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) : ‖(√r)⁻¹ • φ‖ = ‖φ‖ / √r := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg r), inv_mul_eq_div]
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩ := H r hr hsol
  simp only [spinorProjection_positiveSpinor, ← map_sub, LinearIsometry.norm_map, hP, ← smul_sub,
    hn] at h₁ h₂ h₃ h₄
  rw [hθ]
  refine ⟨⟨h₁, fun x y ↦ ?_, h₃⟩, fun x ↦ (h₄ x).trans_eq ?_, h₅⟩
  · have hs' := Real.sqrt_pos.2 hr'
    have := mul_le_mul_of_nonneg_right (h₂ x y) hs'.le
    rw [div_mul_cancel₀ _ hs'.ne', add_mul, div_mul_cancel₀ _ hs'.ne'] at this
    refine this.trans_eq ?_
    linear_combination C * dist x y * Real.mul_self_sqrt hr'.le
  · rw [div_pow, Real.sq_sqrt hr'.le]

omit [I.Boundaryless] [ContinuousFiberNorm E (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E)] in
/-- On a closed manifold a fixed smooth two-form `ν` is a bounded forcing: `ν`, `∇ν` and `d d* ν`
are bounded by one constant. -/
private theorem exists_forcing_bounds (oX : Manifold.Orientation I M (Fin (2 + 2)))
    (ν : SmoothForm I M ℝ 2) :
    ∃ Λ ≥ 0, (∀ x (u w : TangentSpace I x), |ν.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) ∧
      (∀ x (u w v : TangentSpace I x), |(leviCivitaConnection I M).derivBilinearTensor
        (SmoothBundleForm.toBilinearSection ν) x u w v| ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖) ∧
      ∀ x (u w : TangentSpace I x), |(mextDerivₗ I 1 (SmoothForm.codifferential oX rfl ν)).val x
        ![u, w]| ≤ Λ * ‖u‖ * ‖w‖ := by
  have hform (φ : SmoothForm I M ℝ 2) :
      ∃ C ≥ 0, ∀ x (u w : TangentSpace I x), |φ.val x ![u, w]| ≤ C * ‖u‖ * ‖w‖ := by
    obtain ⟨C, hC⟩ := (φ.isSmoothForm.of_le bot_le).exists_bound_norm_of_isCompact isCompact_univ
    refine ⟨C, C.coe_nonneg, fun x u w ↦ ?_⟩
    simpa [Fin.prod_univ_two, mul_assoc] using (φ.val x).le_of_opNorm_le (hC x trivial) ![u, w]
  obtain ⟨C₁, hC₁, h₁⟩ := hform ν
  obtain ⟨C₂, hC₂, h₂⟩ := (leviCivitaConnection I M).exists_abs_derivBilinearTensor_le_of_isCompact
    (SmoothBundleForm.toBilinearSection ν).contMDiff isCompact_univ
  obtain ⟨C₃, hC₃, h₃⟩ := hform (mextDerivₗ I 1 (SmoothForm.codifferential oX rfl ν))
  exact ⟨C₁ + C₂ + C₃, by positivity, fun x u w ↦ (h₁ x u w).trans (by gcongr; linarith),
    fun x u w v ↦ (h₂ x trivial u w v).trans (by gcongr; linarith),
    fun x u w ↦ (h₃ x u w).trans (by gcongr; linarith)⟩

/-- **Reduction to a reference connection.** For a two-form `F₀` there are a connection `A₀`, a
bound `B` for the form `(F_{A₀} - F₀) / 2`, and `Λ' ≥ 0` such that every solution for `F₀` with
forcing bounded by `Λ` is a solution for `F_{A₀}` with a forcing bounded by `Λ + Λ'`. -/
private theorem exists_isConnectionForm_and_forall_isLargeParameterSolution
    (oX : Manifold.Orientation I M (Fin (2 + 2))) (F₀ ω₀ : SmoothForm I M ℝ 2) :
    ∃ (A₀ : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P))
        (EuclideanSpace ℝ (Fin 1)) 1) (hA₀ : IsConnectionForm A₀) (B Λ' : ℝ), 0 ≤ Λ' ∧ 0 ≤ B ∧
      (∀ x, √(alternatingFormInner (TangentSpace I x) 2
        (((2 : ℝ)⁻¹ • (hA₀.circleCurvature - F₀)).val x)
        (((2 : ℝ)⁻¹ • (hA₀.circleCurvature - F₀)).val x)) ≤ B) ∧
      ∀ {r Λ : ℝ} {A} {hA : IsConnectionForm A} {μ : SmoothForm I M ℝ 2}
          {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x},
        s.IsLargeParameterSolution hs oX F₀ ω₀ r Λ hA μ ψ →
        s.IsLargeParameterSolution hs oX hA₀.circleCurvature ω₀ r (Λ + Λ') hA
          (μ + SmoothForm.selfDualPart oX (F₀ - hA₀.circleCurvature)) ψ := by
  obtain ⟨A₀, hA₀⟩ := exists_isConnectionForm (IB := I) (IG := 𝓡 1) (G := Circle)
    (P := spinCDetCircleBundle 4 hpos s.P)
  obtain ⟨B, hB⟩ := (((2 : ℝ)⁻¹ • (hA₀.circleCurvature - F₀)).isSmoothForm.of_le
    bot_le).exists_norm_alternatingFormEquiv_symm_le isCompact_univ (by simp)
  obtain ⟨Λ', hΛ', h₁, h₂, h₃⟩ := exists_forcing_bounds oX
    (SmoothForm.selfDualPart oX (F₀ - hA₀.circleCurvature))
  exact ⟨A₀, hA₀, B, Λ', hΛ', B.coe_nonneg, fun x ↦ by
    rw [ContinuousAlternatingMap.sqrt_alternatingFormInner_self]; exact hB x,
    fun h ↦ h.of_selfDualPart_sub _ h₁ h₂ h₃⟩

/-- **Taubes's coarse estimates for solutions on a `Spinᶜ` structure.** On a closed symplectic
four-manifold with a compatible metric, let `s` be a smooth `Spinᶜ` structure inducing the
orientation, `F₀` a fixed closed real two-form and `Λ ≥ 0`. There are constants `C` and `r₀` such
that for `r ≥ r₀` every solution `(A, ψ)` of `D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + F₀⁺ - (r / 4) ω + μ` with
forcing bounded by `Λ` has the following properties, for the Clifford projection `P` of `ω`. The
closed form `-(F_A - F₀) / 2` satisfies with `|P ψ| / √r` and `|ψ - P ψ| / √r` the coarse estimates
with constant `C`; the growth bound `|P ψ|(x) ≤ |P ψ|(y) + C r dist(x, y)` holds; and the total
defect energy `(1 / 4) ∫ |r - |ψ|²|` is at most `C`. -/
theorem exists_forall_isCoarselyBounded_circleCurvature [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M] (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) (hω : ω[j].IsClosed) (hF₀ : F₀.IsClosed) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {A} {hA : IsConnectionForm A} {μ : SmoothForm I M ℝ 2}
        {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x},
      s.IsLargeParameterSolution hs oX F₀ ω[j] r Λ hA μ ψ →
      IsCoarselyBounded hjo (-((2 : ℝ)⁻¹ • (hA.circleCurvature - F₀)))
          (fun x ↦ ‖P[x] (ψ x)‖ / √r) (fun x ↦ ‖ψ x - P[x] (ψ x)‖ / √r) r C ∧
        (∀ x y, ‖P[x] (ψ x)‖ ≤ ‖P[y] (ψ y)‖ + C * r * dist x y) ∧
        defectMeasure (riemannianVolume I M) r (fun x ↦ ‖P[x] (ψ x)‖ / √r)
          (fun x ↦ ‖ψ x - P[x] (ψ x)‖ / √r) univ ≤ ENNReal.ofReal C := by
  obtain ⟨A₀, hA₀, B, Λ', hΛ', hB₀, hB, href⟩ :=
    s.exists_isConnectionForm_and_forall_isLargeParameterSolution (o := o) (b := b) (hQ := hQ)
      (hρ := hρ) hs oX F₀ ω[j]
  obtain ⟨C, hC, r₀, hr₀, H⟩ := exists_forall_curvature_bounds (hs := hs) (hjo := hjo) (hQ := hQ)
    (hρ := hρ) hW hoX hω hA₀ (add_nonneg hΛ hΛ')
  refine ⟨C + B, by positivity, r₀, hr₀, fun r hr A hA μ ψ h ↦ ?_⟩
  have hr' : 0 ≤ r := zero_le_one.trans (hr₀.trans hr)
  obtain ⟨hcb, hgrow, hmass⟩ := (H r hr (href h)).1
  refine ⟨?_, fun x y ↦ (hgrow x y).trans (by gcongr; linarith),
    hmass.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have key := hcb.add hr' (F' := -((2 : ℝ)⁻¹ • (hA₀.circleCurvature - F₀))) (B := B)
    ((hA₀.isClosed_circleCurvature.sub hF₀).smul _).neg fun x ↦ by
      rw [ContinuousAlternatingMap.sqrt_alternatingFormInner_self, Submodule.coe_neg, Pi.neg_apply,
        map_neg, norm_neg, ← ContinuousAlternatingMap.sqrt_alternatingFormInner_self]
      exact hB x
  rwa [← neg_add, ← smul_add, sub_add_sub_cancel] at key

/-- **Taubes's refined bound on the anti-self-dual curvature, on a `Spinᶜ` structure.** On a closed
symplectic four-manifold with a compatible metric, let `s` be a smooth `Spinᶜ` structure inducing
the orientation, `F₀` a fixed real two-form and `Λ ≥ 0`. There are constants `C` and `r₀` such that
for `r ≥ r₀` every solution `(A, ψ)` of `D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + F₀⁺ - (r / 4) ω + μ` with
forcing bounded by `Λ` satisfies `|F_a⁻| ≤ (r / (4 √2)) (1 - |ψ|² / r) + C` on all of `M`, for
`F_a = (F_A - F₀) / 2`. -/
theorem exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_circleCurvature_le
    [IsRiemannianManifold I M] (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) (hω : ω[j].IsClosed) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {A} {hA : IsConnectionForm A} {μ : SmoothForm I M ℝ 2}
        {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x},
      s.IsLargeParameterSolution hs oX F₀ ω[j] r Λ hA μ ψ →
      ∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart oX ((2 : ℝ)⁻¹ • (hA.circleCurvature - F₀))).val x)
          ((SmoothForm.antiSelfDualPart oX ((2 : ℝ)⁻¹ • (hA.circleCurvature - F₀))).val x)) ≤
        r / (4 * √2) * (1 - ‖ψ x‖ ^ 2 / r) + C := by
  -- The proof uses the Riemannian volume, for which `M` gets its Borel σ-algebra.
  borelize M
  obtain ⟨A₀, hA₀, B, Λ', hΛ', hB₀, hB, href⟩ :=
    s.exists_isConnectionForm_and_forall_isLargeParameterSolution (o := o) (b := b) (hQ := hQ)
      (hρ := hρ) hs oX F₀ ω[j]
  obtain ⟨C, hC, r₀, hr₀, H⟩ := exists_forall_curvature_bounds (hs := hs) (hjo := hjo) (hQ := hQ)
    (hρ := hρ) hW hoX hω hA₀ (add_nonneg hΛ hΛ')
  refine ⟨C + B, by positivity, r₀, hr₀, fun r hr A hA μ ψ h x ↦ ?_⟩
  rw [← sub_add_sub_cancel hA.circleCurvature hA₀.circleCurvature F₀, smul_add, ← add_assoc]
  exact (SmoothForm.sqrt_alternatingFormInner_antiSelfDualPart_add_le _ _ _ x).trans
    (add_le_add ((H r hr (href h)).2.1 x) (hB x))

/-- **Taubes's Hermitian curvature theorem, on a `Spinᶜ` structure.** On a closed symplectic
four-manifold with a compatible almost complex structure `j` and metric, let `s` be a smooth `Spinᶜ`
structure inducing the orientation, `F₀` a fixed real two-form and `Λ ≥ 0`. There are constants `C`
and `r₀` such that for `r ≥ r₀` every solution `(A, ψ)` of `D_A⁺ ψ = 0`,
`F_A⁺ = q(ψ) + F₀⁺ - (r / 4) ω + μ` with forcing bounded by `Λ` satisfies `F_a(v, j v) ≤ C |v|²` for
all tangent vectors `v`, where `F_a = (F_A - F₀) / 2`. -/
theorem exists_forall_circleCurvature_apply_vecCons_self_apply_le
    [IsRiemannianManifold I M] (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) (hω : ω[j].IsClosed) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {A} {hA : IsConnectionForm A} {μ : SmoothForm I M ℝ 2}
        {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x},
      s.IsLargeParameterSolution hs oX F₀ ω[j] r Λ hA μ ψ →
      ∀ x (v : TangentSpace I x),
        ((2 : ℝ)⁻¹ • (hA.circleCurvature - F₀)).val x ![v, j x v] ≤ C * ‖v‖ ^ 2 := by
  -- The proof uses the Riemannian volume, for which `M` gets its Borel σ-algebra.
  borelize M
  obtain ⟨A₀, hA₀, B, Λ', hΛ', hB₀, hB, href⟩ :=
    s.exists_isConnectionForm_and_forall_isLargeParameterSolution (o := o) (b := b) (hQ := hQ)
      (hρ := hρ) hs oX F₀ ω[j]
  obtain ⟨C, hC, r₀, hr₀, H⟩ := exists_forall_curvature_bounds (hs := hs) (hjo := hjo) (hQ := hQ)
    (hρ := hρ) hW hoX hω hA₀ (add_nonneg hΛ hΛ')
  refine ⟨C + B, by positivity, r₀, hr₀, fun r hr A hA μ ψ h x v ↦ ?_⟩
  have hv : ‖j x v‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      hjo.inner_apply_apply, real_inner_self_eq_norm_sq]
  have hG : ((2 : ℝ)⁻¹ • (hA₀.circleCurvature - F₀)).val x ![v, j x v] ≤ B * ‖v‖ ^ 2 := by
    refine (le_abs_self _).trans ?_
    simpa [Fin.prod_univ_two, hv, sq] using
      (((2 : ℝ)⁻¹ • (hA₀.circleCurvature - F₀)).val x).le_of_opNorm_le
        ((ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self _).trans (hB x))
          ![v, j x v]
  rw [← sub_add_sub_cancel hA.circleCurvature hA₀.circleCurvature F₀, smul_add, add_mul]
  exact add_le_add ((H r hr (href h)).2.2 x v) hG

end TauCeti.SpinCStructure
