/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Projection
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.LargeParameter.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ClosedManifold
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Determinant
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Twist
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.LargeParameter.CurvatureBounds
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Curvature

/-!
# Taubes's curvature bounds for the connection on a label

Let `M` be a closed four-manifold with a symplectic form `ω`, a compatible almost complex structure
`j` and the metric they define, `s` a smooth `Spinᶜ` structure on the tangent bundle inducing the
orientation of `j`, and `A₀` a connection on its determinant circle bundle. Let `L` be a smooth
principal `U(1)`-bundle, the label, with Hermitian line `E = L ×_{U(1)} ℂ`. For the canonical
`Spinᶜ` structure `s = s_ω` and Taubes's canonical connection `A₀`, the solutions on the twist
`s ⊗ E` of

`D_A⁺ ψ = 0`,   `F_A⁺ = q(ψ) + F_{A₀}⁺ - (r / 4) ω + μ`

are those which Taubes's theorem `SW ⇒ Gr` turns into pseudo-holomorphic curves in the class
Poincaré dual to `c₁(E)`. The curvatures are here real two-forms: the curvature of `A` is `i F_A`.

Every connection on the determinant circle bundle of `s ⊗ E` is `A = A₀ + 2 a` for a unique
connection `a` on `L`
(`TauCeti.SpinCStructure.existsUnique_detConnectionForm_twistConnectionForm_eq`), and
`F_A = F_{A₀} + 2 F_a`. So the bounds of
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.LargeParameter.CurvatureBounds`, for the fixed two-form
`F₀ = F_{A₀}`, are bounds for the curvature `F_a` of the connection on the label. They hold for `r`
large, with constants that depend on `L` but not on `r`, `a`, `ψ` and `μ`. In particular
`F_a(v, j v) ≤ C |v|²`, so the closed forms `(2π)⁻¹ (-F_a)`, which represent `c₁(E)`, have Hermitian
parts bounded below by a fixed multiple of the metric.

## Main results

* `TauCeti.SpinCStructure.exists_forall_isCoarselyBounded_circleCurvature_twist`: Taubes's coarse
  estimates for `-F_a`, the growth bound for `|P ψ|` and the bound on the total defect energy.
* `TauCeti.SpinCStructure.`
  `exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_circleCurvature_twist_le`: the refined
  bound on `F_a⁻`.
* `TauCeti.SpinCStructure.exists_forall_circleCurvature_twist_apply_vecCons_self_apply_le`: the
  Hermitian curvature theorem for `F_a`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and Section 3 (Propositions 3.1, 3.2 and 3.4).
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
local instance finiteDimensional_twistCurvatureBoundsModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm E (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E)]

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

-- The tangent spaces have the dimension of the model space.
local instance fact_finrank_tangentSpace_twistCurvatureBounds (x : M) :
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
  (hjo : j.IsCompatibleOrientation oX)
  {L : M → Type} [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  [ContMDiffFiberBundle ∞ Circle L I (𝓡 1)]

/-- The determinant connection `A₀ + 2 a` of the twist. -/
local notation "tw(" A₀ ", " a ")" => SpinCStructure.detConnectionForm (SpinCStructure.twist _ _)
  (SpinCStructure.twistConnectionForm _ (SpinCStructure.connectionForm _ hs
    (orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I)) A₀) a)

/-- The Kähler form `ω`. -/
local notation "ω[j]" => SmoothAlmostComplexStructure.kahlerTwoForm j
  (SmoothAlmostComplexStructure.IsCompatibleOrientation.inner_apply_apply hjo)

/-- The two-vector `Ω_x` representing `ω` at `x`. -/
local notation "Ω[" x "]" =>
  LinearEquiv.symm (alternatingFormEquiv (TangentSpace I x) 2) (Subtype.val ω[j] x)

/-- The Clifford projection `P_x(ω)` of the positive half-spinors of the twist at `x`, the
orthogonal projection of `W⁺_x` to the `2`-eigenspace of the Clifford map of `ω`. -/
local notation "Pᴸ[" x "]" => SpinCStructure.cliffordProjection o hQ b ρ hρ
  (SpinCStructure.twist L s) x Ω[x]

variable {s} in
/-- For `A = A₀ + 2 a` the form `(F_A - F_{A₀}) / 2` is the curvature form `F_a` of `a`. -/
private theorem inv_two_smul_circleCurvature_sub_eq (hA₀ : IsConnectionForm A₀)
    {a : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1}
    (ha : IsConnectionForm a) (hA : IsConnectionForm tw(A₀, a)) :
    (2 : ℝ)⁻¹ • (hA.circleCurvature - hA₀.circleCurvature) = ha.circleCurvature := by
  rw [circleCurvature_detConnectionForm_twistConnectionForm hs
    (isConnectionForm_orthonormalFrameConnectionForm (V := EuclideanSpace ℝ (Fin 4))
      (E := fun x : M ↦ TangentSpace I x) (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I)) hA₀ ha hA, add_sub_cancel_left,
    inv_smul_smul₀ two_ne_zero]

/-- **Taubes's coarse estimates for the connection on the label.** On a closed symplectic
four-manifold with a compatible metric, let `s` be a smooth `Spinᶜ` structure inducing the
orientation, `A₀` a connection on its determinant circle bundle, `L` a smooth principal
`U(1)`-bundle with Hermitian line `E`, and `Λ ≥ 0`. There are constants `C` and `r₀` such that for
`r ≥ r₀` and every connection `a` on `L`, every solution `(A₀ + 2 a, ψ)` on `s ⊗ E` of
`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + F_{A₀}⁺ - (r / 4) ω + μ` with forcing bounded by `Λ` satisfies the
following, for the Clifford projection `P` of `ω`. The closed form `-F_a` satisfies with
`|P ψ| / √r` and `|ψ - P ψ| / √r` the coarse estimates with constant `C`; the growth bound
`|P ψ|(x) ≤ |P ψ|(y) + C r dist(x, y)` holds; and the total defect energy `(1 / 4) ∫ |r - |ψ|²|` is
at most `C`. -/
theorem exists_forall_isCoarselyBounded_circleCurvature_twist [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M] (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) (hω : ω[j].IsClosed) (hA₀ : IsConnectionForm A₀) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ {a : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1}
        (ha : IsConnectionForm a) {hA : IsConnectionForm tw(A₀, a)} {μ : SmoothForm I M ℝ 2}
        {ψ : ∀ x, (s.twist L).halfSpinorBundle o hQ b ρ hρ 1 x},
      (s.twist L).IsLargeParameterSolution (contMDiff_fiberwiseMap_frameFiber_twist L hs) oX
        hA₀.circleCurvature ω[j] r Λ hA μ ψ →
      IsCoarselyBounded hjo (-ha.circleCurvature)
          (fun x ↦ ‖Pᴸ[x] (ψ x)‖ / √r) (fun x ↦ ‖ψ x - Pᴸ[x] (ψ x)‖ / √r) r C ∧
        (∀ x y, ‖Pᴸ[x] (ψ x)‖ ≤ ‖Pᴸ[y] (ψ y)‖ + C * r * dist x y) ∧
        defectMeasure (riemannianVolume I M) r (fun x ↦ ‖Pᴸ[x] (ψ x)‖ / √r)
          (fun x ↦ ‖ψ x - Pᴸ[x] (ψ x)‖ / √r) univ ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, r₀, hr₀, H⟩ := (s.twist L).exists_forall_isCoarselyBounded_circleCurvature (o := o)
    (hQ := hQ) (b := b) (hρ := hρ) (contMDiff_fiberwiseMap_frameFiber_twist L hs) hjo hW
    (fun x ↦ (s.fiberOrientation_twist _ x).trans (hoX x)) hω hA₀.isClosed_circleCurvature hΛ
  refine ⟨C, hC, r₀, hr₀, fun r hr a ha hA μ ψ h ↦ ?_⟩
  rw [← inv_two_smul_circleCurvature_sub_eq hs hA₀ ha hA]
  exact H r hr h

/-- **Taubes's refined bound for the connection on the label.** On a closed symplectic
four-manifold with a compatible metric, let `s` be a smooth `Spinᶜ` structure inducing the
orientation, `A₀` a connection on its determinant circle bundle, `L` a smooth principal
`U(1)`-bundle with Hermitian line `E`, and `Λ ≥ 0`. There are constants `C` and `r₀` such that for
`r ≥ r₀` and every connection `a` on `L`, every solution `(A₀ + 2 a, ψ)` on `s ⊗ E` of
`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + F_{A₀}⁺ - (r / 4) ω + μ` with forcing bounded by `Λ` satisfies
`|F_a⁻| ≤ (r / (4 √2)) (1 - |ψ|² / r) + C` on all of `M`. -/
theorem exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_circleCurvature_twist_le
    [IsRiemannianManifold I M] (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) (hω : ω[j].IsClosed) (hA₀ : IsConnectionForm A₀) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ {a : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1}
        (ha : IsConnectionForm a) {hA : IsConnectionForm tw(A₀, a)} {μ : SmoothForm I M ℝ 2}
        {ψ : ∀ x, (s.twist L).halfSpinorBundle o hQ b ρ hρ 1 x},
      (s.twist L).IsLargeParameterSolution (contMDiff_fiberwiseMap_frameFiber_twist L hs) oX
        hA₀.circleCurvature ω[j] r Λ hA μ ψ →
      ∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart oX ha.circleCurvature).val x)
          ((SmoothForm.antiSelfDualPart oX ha.circleCurvature).val x)) ≤
        r / (4 * √2) * (1 - ‖ψ x‖ ^ 2 / r) + C := by
  obtain ⟨C, hC, r₀, hr₀, H⟩ :=
    (s.twist L).exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_circleCurvature_le
      (o := o) (hQ := hQ) (b := b) (hρ := hρ) (contMDiff_fiberwiseMap_frameFiber_twist L hs) hjo hW
      (fun x ↦ (s.fiberOrientation_twist _ x).trans (hoX x)) hω hΛ
  refine ⟨C, hC, r₀, hr₀, fun r hr a ha hA μ ψ h ↦ ?_⟩
  rw [← inv_two_smul_circleCurvature_sub_eq hs hA₀ ha hA]
  exact H r hr h

/-- **Taubes's Hermitian curvature theorem for the connection on the label.** On a closed symplectic
four-manifold with a compatible metric, let `s` be a smooth `Spinᶜ` structure inducing the
orientation, `A₀` a connection on its determinant circle bundle, `L` a smooth principal
`U(1)`-bundle with Hermitian line `E`, and `Λ ≥ 0`. There are constants `C` and `r₀` such that for
`r ≥ r₀` and every connection `a` on `L`, every solution `(A₀ + 2 a, ψ)` on `s ⊗ E` of
`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + F_{A₀}⁺ - (r / 4) ω + μ` with forcing bounded by `Λ` satisfies
`F_a(v, j v) ≤ C |v|²` for all tangent vectors `v`. -/
theorem exists_forall_circleCurvature_twist_apply_vecCons_self_apply_le
    [IsRiemannianManifold I M] (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) (hω : ω[j].IsClosed) (hA₀ : IsConnectionForm A₀) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ {a : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1}
        (ha : IsConnectionForm a) {hA : IsConnectionForm tw(A₀, a)} {μ : SmoothForm I M ℝ 2}
        {ψ : ∀ x, (s.twist L).halfSpinorBundle o hQ b ρ hρ 1 x},
      (s.twist L).IsLargeParameterSolution (contMDiff_fiberwiseMap_frameFiber_twist L hs) oX
        hA₀.circleCurvature ω[j] r Λ hA μ ψ →
      ∀ x (v : TangentSpace I x), ha.circleCurvature.val x ![v, j x v] ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, r₀, hr₀, H⟩ :=
    (s.twist L).exists_forall_circleCurvature_apply_vecCons_self_apply_le
      (o := o) (hQ := hQ) (b := b) (hρ := hρ) (contMDiff_fiberwiseMap_frameFiber_twist L hs) hjo hW
      (fun x ↦ (s.fiberOrientation_twist _ x).trans (hoX x)) hω hΛ
  refine ⟨C, hC, r₀, hr₀, fun r hr a ha hA μ ψ h ↦ ?_⟩
  rw [← inv_two_smul_circleCurvature_sub_eq hs hA₀ ha hA]
  exact H r hr h

end TauCeti.SpinCStructure
