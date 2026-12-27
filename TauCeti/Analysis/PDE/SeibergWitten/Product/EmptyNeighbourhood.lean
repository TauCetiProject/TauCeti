/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.ChernNumber
public import TauCeti.Analysis.PDE.SeibergWitten.Product.HalfSpinor
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
import TauCeti.Analysis.PDE.SeibergWitten.Product.Label
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Product
import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.AddCircleProd
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Curvature
import TauCeti.Geometry.Manifold.VectorField.AddCircle

/-!
# An empty neighbourhood of the zero perturbation for nonpullback labels on `(ℝ / pℤ) × Y`

Let `Y` be a closed connected oriented three-manifold and `X = (ℝ / pℤ) × Y`, with a Riemannian
metric for which the unit field `∂ₛ = (1, 0)` of the circle factor is parallel, such as a product
metric. Let `s` be a smooth `Spinᶜ` structure on `TX` with `c₁(s) = 2e - κ`, where `κ` is pulled
back from `Y`, and let `d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩` be the expected dimension of its Seiberg–Witten
moduli space. This file proves that if `d(e) ≥ 0` and `e` is not pulled back from `Y`, there is an
`ε > 0` such that the perturbed Seiberg–Witten equations

`D_A⁺ ψ = 0`, `F⁺ = q(ψ) + η`, `F_A = i F`,

have no smooth solution `(A, ψ)`, reducible or not, for any smooth two-form `η` with
`∫_X |η|² vol < ε` (`TauCeti.SpinCStructure.`
`exists_pos_forall_not_exists_halfSpinorDiracOperator_eq_zero_and_selfDualPart_eq_add`).

The case `η = 0` is `TauCeti.SpinCStructure.`
`not_exists_halfSpinorDiracOperator_eq_zero_and_selfDualPart_eq_of_notMem_range_snd`. Its extension
to small `η` is usually deduced from compactness of the moduli spaces. Here it follows from a direct
estimate, which needs only an `L²` bound on `η`. As there, the self-dual part is taken for the
product orientation of `X`, and the theorem does not need `s` to induce that orientation.

**The proof.** The integral identity of a solution along `∂ₛ` and `∫_X F ∧ F = 16 π² d(e) ≥ 0` give
`∫ |ι_{∂ₛ} F|² ≤ 4 ∫ |η|²`, so that

`(∫_X F ∧ α)² ≤ 16 ∫_X |η|² vol * ∫_X |α⁺|² vol`

for every two-form `α` with `ι_{∂ₛ} α = 0`
(`TauCeti.SpinCStructure.sq_integralTopForm_wedge_le_of_halfSpinorDiracOperator_eq_zero`). Since
`c₁(s)` is not pulled back from `Y`, there are a closed two-form `ζ` on `Y` and an integer `n ≠ 0`
with `∫_X F ∧ pr₂^* ζ = 2π n` for every connection
(`TauCeti.PrincipalBundle.exists_integralTopForm_wedge_curvaturePairing_mpullback_snd_eq`). For
`α = pr₂^* ζ` the estimate bounds `∫ |η|²` below by a positive constant.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem A.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §5.2.
-/

public section

noncomputable section

open Bundle Manifold Module MeasureTheory CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle CategoryTheory
  MonoidalCategory TauCeti.Manifold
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

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [CompactSpace Y]
  [PathConnectedSpace Y] [IsManifold I ∞ Y] {p : ℝ} [Fact (0 < p)]
  [RiemannianBundle (fun x : AddCircle p × Y ↦ TangentSpace (𝓘(ℝ).prod I) x)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) ∞ (ℝ × E)
    (fun x : AddCircle p × Y ↦ TangentSpace (𝓘(ℝ).prod I) x)]
  [ContinuousFiberNorm (ℝ × E) (fun x : AddCircle p × Y ↦ TangentSpace (𝓘(ℝ).prod I) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (ℝ × E))]
  (s : SpinCStructure (ℝ × E) (fun x : AddCircle p × Y ↦ TangentSpace (𝓘(ℝ).prod I) x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P (𝓘(ℝ).prod I) IC]
  (hs : ContMDiff ((𝓘(ℝ).prod I).prod IC) ((𝓘(ℝ).prod I).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {T : Π x : AddCircle p × Y, TangentSpace (𝓘(ℝ).prod I) x}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The classes in `H²((ℝ / pℤ) × Y; ℤ)` pulled back from `Y` along the projection. -/
local macro "range_pr₂^*[" p:term ", " Y:term "]" : term =>
  `(LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
    (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle $p))
      (TopCat.of $Y)) 2).hom)

variable [ChartedSpace E Y] [ChartedSpace (ℝ × E) (AddCircle p × Y)]
  {e κ : (TopCat.of (AddCircle p × Y)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) 2}

attribute [local instance 1100] ModuleCat.instLinear in
/-- **Nonpullback labels with `d(e) ≥ 0` have no Seiberg–Witten solutions for small perturbations.**
In the situation of `TauCeti.SpinCStructure.`
`not_exists_halfSpinorDiracOperator_eq_zero_and_selfDualPart_eq_of_notMem_range_snd`, if `e` is not
pulled back from `Y`, then there is an `ε > 0` such that for every smooth two-form `η` with
`∫_X |η|² vol < ε` the perturbed equations `D_A⁺ ψ = 0` and `F⁺ = q(ψ) + η` have no smooth solution
`(A', ψ)`, reducible or not. -/
theorem exists_pos_forall_not_exists_halfSpinorDiracOperator_eq_zero_and_selfDualPart_eq_add
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (oY : Manifold.Orientation I Y (Fin 3))
    (hT : ∀ x, T x = ((1 : ℝ), (0 : E)))
    (hTpar : ∀ x, leviCivitaConnection (𝓘(ℝ).prod I) (AddCircle p × Y) T x = 0)
    (hT1 : ∀ x, ‖T x‖ = 1)
    (hκ : κ ∈ range_pr₂^*[p, Y])
    (hl : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass =
      (2 : ℤ) • e - κ)
    (hd : 0 ≤
      (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod oY).toHomologicalOrientation hE).intFundamentalClass hE)
        e e -
      (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod oY).toHomologicalOrientation hE).intFundamentalClass hE)
        κ e)
    (he : e ∉ range_pr₂^*[p, Y]) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : SmoothForm (𝓘(ℝ).prod I) (AddCircle p × Y) ℝ 2,
      integralTopForm ((AddCircle.orientation p).prod oY)
        (fun x ↦ alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2 (η.val x) (η.val x) •
          riemannianVolumeForm ((AddCircle.orientation p).prod oY) x) < ε →
      ¬ ∃ (A' : SmoothForm ((𝓘(ℝ).prod I).prod (𝓡 1))
            (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P))
            (EuclideanSpace ℝ (Fin 1)) 1)
          (hA' : IsConnectionForm A') (ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x),
          ContMDiff (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
            (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x)) ∧
          (∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A'
            (leviCivitaConnection (𝓘(ℝ).prod I) (AddCircle p × Y)) rfl
            (isMetricCompatible_leviCivitaConnection _) ψ x = 0) ∧
          ∀ x, (SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod oY)
              hA'.circleCurvature).val x =
            alternatingFormEquiv (TangentSpace (𝓘(ℝ).prod I) x) 2
              (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)) + η.val x := by
  borelize (AddCircle p × Y)
  have hLC := (leviCivitaConnection (𝓘(ℝ).prod I)
    (AddCircle p × Y)).isConnectionForm_orthonormalFrameConnectionForm
      (isMetricCompatible_leviCivitaConnection _) (V := EuclideanSpace ℝ (Fin 4))
  have hβ := GroupLieAlgebra.bracketCLM_apply IC SpinC
  have hTs : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ (T% T) :=
    (AddCircle.contMDiff_totalSpaceMk_tangentSpaceProdEquiv_symm_one_zero p).congr fun x ↦
      congrArg (TotalSpace.mk x) ((hT x).trans (tangentSpaceProdEquiv_symm_apply x _).symm)
  have hc : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∉
      range_pr₂^*[p, Y] := fun h ↦
    he ((SeibergWitten.two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff hκ).1
      (hl ▸ h))
  rw [s.firstChernClass_eq_characterFirstChernClass] at hl hc
  -- A closed two-form `α = pr₂^* ζ` with `ι_T α = 0` and `∫_X F ∧ α = 2π n ≠ 0` for every
  -- connection.
  obtain ⟨ζ, n, hn, hζ⟩ :=
    PrincipalBundle.exists_integralTopForm_wedge_curvaturePairing_mpullback_snd_eq hE oY hβ _ hc
  obtain ⟨α, hα⟩ : ∃ α, α = (closedForms.mpullback (Prod.snd : AddCircle p × Y → Y)
    (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val := ⟨_, rfl⟩
  have hαT : RoughForm.interior T α.val = 0 := by
    rw [hα, closedForms.coe_mpullback, SmoothForm.coe_mpullback, show T = _ from funext hT]
    exact interior_mpullback_snd_eq_zero _
  rw [← hα] at hζ
  have hK := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg
    (m := 2 + 2) ((AddCircle.orientation p).prod oY)
    (SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod oY) α).val
  have hπn : 0 < (2 * Real.pi * n) ^ 2 := by positivity
  refine ⟨(2 * Real.pi * n) ^ 2 / (16 * (_ + 1)),
    div_pos hπn (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hK one_pos)), fun η hη ↦ ?_⟩
  rintro ⟨A', hA', ψ, hψ, hD, hF⟩
  have hA := s.isConnectionForm_connectionForm hs _ A' hLC hA'
  have hnonneg := SeibergWitten.integralTopForm_wedge_self_curvaturePairing_nonneg_addCircle_prod hE
    oY hβ hA _ hκ hl hd
  have hint := hζ _ hA
  rw [s.curvaturePairing_connectionForm_det hs hβ hLC hA'] at hnonneg hint
  have h := s.sq_integralTopForm_wedge_le_of_halfSpinorDiracOperator_eq_zero hs hA' hTs hTpar hT1
    ((AddCircle.orientation p).prod oY) (by simp [compactlySupportedForms_eq_top]) hψ
    isClosed_closure.isCompact hD (by simp [compactlySupportedForms_eq_top]) hF hnonneg (α := α)
    (by simp [compactlySupportedForms_eq_top]) hαT
  have hN := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg
    (m := 2 + 2) ((AddCircle.orientation p).prod oY) η.val
  rw [hint] at h
  rw [lt_div_iff₀ (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hK one_pos))] at hη
  linarith

end TauCeti.SpinCStructure
