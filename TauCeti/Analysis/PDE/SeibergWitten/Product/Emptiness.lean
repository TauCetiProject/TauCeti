/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.ChernNumber
public import TauCeti.Analysis.PDE.SeibergWitten.Product.HalfSpinor
public import TauCeti.Analysis.PDE.SeibergWitten.Product.Torsor
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
import TauCeti.Analysis.PDE.SeibergWitten.Product.Label
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine.AddCircleProd
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Curvature
import TauCeti.Geometry.Manifold.VectorField.AddCircle

/-!
# The unperturbed Seiberg–Witten equations of nonpullback labels on `(ℝ / pℤ) × Y`

Let `Y` be a closed connected oriented three-manifold and `X = (ℝ / pℤ) × Y`, with a Riemannian
metric for which the unit field `∂ₛ = (1, 0)` of the circle factor is parallel, such as a product
metric. Let `s` be a smooth `Spinᶜ` structure on `TX`, and write `c₁(s) = 2e - κ` with `κ` pulled
back from `Y`: if `s` is the twist by `e` of a `Spinᶜ` structure with first Chern class `-κ`, this
is the first Chern class of its determinant line. The expected dimension of the Seiberg–Witten
moduli space of `s` is then `d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩ = ⟨c₁(s)², [X]⟩ / 4`.

This file proves that if `d(e) ≥ 0` and `e` is not pulled back from `Y`, the unperturbed
Seiberg–Witten equations

`D_A⁺ ψ = 0`, `F⁺ = q(ψ)`, `F_A = i F`,

have no smooth solution `(A, ψ)`, reducible or not
(`TauCeti.SpinCStructure.not_exists_halfSpinorDiracOperator_eq_zero_of_notMem_range_snd`). Here `A`
is any smooth connection on the determinant circle bundle of `s`, `ψ` is a section of the positive
half-spinor bundle of `s`, and `D_A⁺` is the Dirac operator of `A` and the Levi-Civita connection.
No assumption is made on the curvature of the spinor bundle.

**The proof.** Since `d(e) ≥ 0`, Chern–Weil theory gives `∫_X F ∧ F = 16 π² d(e) ≥ 0`
(`TauCeti.SeibergWitten.integralTopForm_wedge_self_curvaturePairing_nonneg_addCircle_prod`), so the
energy identity of a solution along `∂ₛ` gives `ι_{∂ₛ} F = 0`
(`TauCeti.SpinCStructure.interior_circleCurvature_eq_zero_of_halfSpinorDiracOperator_eq_zero`). The
determinant line then has a connection without circle curvature, so `c₁(s) = 2e - κ` is pulled back
from `Y` as an integral class, and so is `e`, because `H¹(Y; ℤ)` is torsion-free. The connection `A`
itself need not descend to `Y`: its holonomy along the circles can be nontrivial.

## Main results

* `TauCeti.SpinCStructure.firstChernClass_mem_range_snd_of_halfSpinorDiracOperator_eq_zero`: the
  first Chern class of the `Spinᶜ` structure of a solution with `∫_X F ∧ F ≥ 0` is pulled back from
  `Y`.
* `TauCeti.SpinCStructure.mem_range_snd_of_halfSpinorDiracOperator_eq_zero`: the label `e` of a
  solution with `d(e) ≥ 0` is pulled back from `Y`.
* `TauCeti.SpinCStructure.not_exists_halfSpinorDiracOperator_eq_zero_of_notMem_range_snd`: the
  unperturbed equations of a label that is not pulled back, with `d(e) ≥ 0`, have no solution.
* `TauCeti.SpinCStructure.exists_twist_pullback_snd_equiv_of_halfSpinorDiracOperator_eq_zero`: the
  `Spinᶜ` structure of a solution with `d(e) ≥ 0` is `s₀ ⊗ pr₂^* Q` for any reference `s₀` with
  pulled-back first Chern class.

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
  {A' : SmoothForm ((𝓘(ℝ).prod I).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  {T : Π x : AddCircle p × Y, TangentSpace (𝓘(ℝ).prod I) x}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The classes in `H²((ℝ / pℤ) × Y; ℤ)` pulled back from `Y` along the projection. -/
local macro "range_pr₂^*[" p:term ", " Y:term "]" : term =>
  `(LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
    (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle $p))
      (TopCat.of $Y)) 2).hom)

attribute [local instance 1100] ModuleCat.instLinear in
include hs in
/-- **A `Spinᶜ` structure whose determinant connection has no circle curvature has a pulled-back
Chern class.** Let `s` be a smooth `Spinᶜ` structure on the tangent bundle of `(ℝ / pℤ) × Y`, with
`Y` closed and path-connected, and `A'` a connection form on its determinant circle bundle with
curvature `F_{A'} = i F`. If `ι_{∂ₛ} F = 0` for the unit field `∂ₛ = (1, 0)` of the circle factor,
then `c₁(s)` is pulled back from `Y`, two-torsion included. -/
theorem firstChernClass_mem_range_snd_of_interior_eq_zero
    (hA' : IsConnectionForm A')
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) hA'.circleCurvature.val = 0) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      range_pr₂^*[p, Y] := by
  have hω := s.isConnectionForm_connectionForm hs _ A'
    ((leviCivitaConnection (𝓘(ℝ).prod I)
      (AddCircle p × Y)).isConnectionForm_orthonormalFrameConnectionForm
        (isMetricCompatible_leviCivitaConnection _)) hA'
  have hβ := GroupLieAlgebra.bracketCLM_apply IC SpinC
  rw [s.firstChernClass_eq_characterFirstChernClass]
  open AssociatedBundle in
  refine uliftIntegralCohomologyEquiv_characterFirstChernClass_mem_range_snd_of_interior_eq_zero
    hβ hω _ ?_
  rwa [s.curvaturePairing_connectionForm_det hs hβ
    ((leviCivitaConnection (𝓘(ℝ).prod I)
      (AddCircle p × Y)).isConnectionForm_orthonormalFrameConnectionForm
        (isMetricCompatible_leviCivitaConnection _)) hA']

attribute [local instance 1100] ModuleCat.instLinear in
/-- **The `Spinᶜ` structure of an unperturbed Seiberg–Witten solution has a pulled-back Chern
class.** Let `Y` be closed and path-connected, with a Riemannian metric on the four-manifold
`X = (ℝ / pℤ) × Y` for which the unit field `∂ₛ = (1, 0)` of the circle factor is parallel, and let
`s` be a smooth `Spinᶜ` structure on `TX`. If a connection form `A'` on the determinant circle
bundle of `s`, with curvature `F_{A'} = i F` and `∫_X F ∧ F ≥ 0`, and a smooth positive half-spinor
`ψ` solve the unperturbed equations `D_A⁺ ψ = 0` and `F⁺ = q(ψ)`, then `c₁(s)` is pulled back from
`Y`, two-torsion included. -/
theorem firstChernClass_mem_range_snd_of_halfSpinorDiracOperator_eq_zero
    (hT : ∀ x, T x = ((1 : ℝ), (0 : E)))
    (hTpar : ∀ x, leviCivitaConnection (𝓘(ℝ).prod I) (AddCircle p × Y) T x = 0)
    (hT1 : ∀ x, ‖T x‖ = 1)
    (oX : Manifold.Orientation (𝓘(ℝ).prod I) (AddCircle p × Y) (Fin (2 + 2)))
    (hA' : IsConnectionForm A')
    {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x}
    (hψ : ContMDiff (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x)))
    (hD : ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A'
      (leviCivitaConnection (𝓘(ℝ).prod I) (AddCircle p × Y)) rfl
      (isMetricCompatible_leviCivitaConnection _) ψ x = 0)
    (hF : ∀ x, (SmoothForm.selfDualPart oX hA'.circleCurvature).val x =
      alternatingFormEquiv (TangentSpace (𝓘(ℝ).prod I) x) 2
        (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)))
    (hnonneg : 0 ≤ integralTopForm oX
      (RoughForm.wedge hA'.circleCurvature.val hA'.circleCurvature.val)) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      range_pr₂^*[p, Y] := by
  borelize (AddCircle p × Y)
  refine s.firstChernClass_mem_range_snd_of_interior_eq_zero hs hA' ?_
  have hTs : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ (T% T) :=
    (AddCircle.contMDiff_totalSpaceMk_tangentSpaceProdEquiv_symm_one_zero p).congr fun x ↦
      congrArg (TotalSpace.mk x) ((hT x).trans (tangentSpaceProdEquiv_symm_apply x _).symm)
  exact funext hT ▸ (s.interior_circleCurvature_eq_zero_of_halfSpinorDiracOperator_eq_zero hs hA'
    hTs hTpar hT1 oX (by simp [compactlySupportedForms_eq_top]) hψ isClosed_closure.isCompact hD hF
    hnonneg).1

section Label

variable [ChartedSpace E Y] [ChartedSpace (ℝ × E) (AddCircle p × Y)]
  {e κ : (TopCat.of (AddCircle p × Y)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) 2}

attribute [local instance 1100] ModuleCat.instLinear in
/-- **The label of an unperturbed Seiberg–Witten solution with `d(e) ≥ 0` is pulled back from
`Y`.** Let `Y` be a closed connected three-manifold oriented by `oY`, orient `X = (ℝ / pℤ) × Y` by
the circle direction followed by `oY`, and give `X` a Riemannian metric for which the unit field
`∂ₛ = (1, 0)` of the circle factor is parallel. Let `s` be a smooth `Spinᶜ` structure on `TX` with
`c₁(s) = 2e - κ`, where `κ` is pulled back from `Y` and `d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩ ≥ 0`. If a
connection form `A'` on the determinant circle bundle of `s`, with curvature `F_{A'} = i F`, and a
smooth positive half-spinor `ψ` satisfy `D_A⁺ ψ = 0` and `F⁺ = q(ψ)`, then `e` is pulled back from
`Y`, two-torsion included. -/
theorem mem_range_snd_of_halfSpinorDiracOperator_eq_zero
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
    (hA' : IsConnectionForm A')
    {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x}
    (hψ : ContMDiff (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x)))
    (hD : ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A'
      (leviCivitaConnection (𝓘(ℝ).prod I) (AddCircle p × Y)) rfl
      (isMetricCompatible_leviCivitaConnection _) ψ x = 0)
    (hF : ∀ x, (SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod oY)
        hA'.circleCurvature).val x =
      alternatingFormEquiv (TangentSpace (𝓘(ℝ).prod I) x) 2
        (s.quadraticTwoForm o hQ b ρ hρ x (ψ x))) :
    e ∈ range_pr₂^*[p, Y] := by
  have hLC := (leviCivitaConnection (𝓘(ℝ).prod I)
    (AddCircle p × Y)).isConnectionForm_orthonormalFrameConnectionForm
      (isMetricCompatible_leviCivitaConnection _) (V := EuclideanSpace ℝ (Fin 4))
  have hβ := GroupLieAlgebra.bracketCLM_apply IC SpinC
  have hl' := hl
  rw [s.firstChernClass_eq_characterFirstChernClass] at hl'
  have hnonneg := SeibergWitten.integralTopForm_wedge_self_curvaturePairing_nonneg_addCircle_prod hE
    oY hβ (s.isConnectionForm_connectionForm hs _ A' hLC hA') _ hκ hl' hd
  rw [s.curvaturePairing_connectionForm_det hs hβ hLC hA'] at hnonneg
  have h := s.firstChernClass_mem_range_snd_of_halfSpinorDiracOperator_eq_zero hs
    hT hTpar hT1 _ hA' hψ hD hF hnonneg
  rw [hl] at h
  exact (SeibergWitten.two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff hκ).1 h


attribute [local instance 1100] ModuleCat.instLinear in
/-- **The unperturbed Seiberg–Witten equations of a nonpullback label with `d(e) ≥ 0` have no
smooth solution.** Let `Y` be a closed connected three-manifold oriented by `oY`, with a Riemannian
metric on `X = (ℝ / pℤ) × Y` for which the unit field `∂ₛ = (1, 0)` of the circle factor is
parallel, and let `s` be a smooth `Spinᶜ` structure on `TX` with `c₁(s) = 2e - κ`, where `κ` is
pulled back from `Y` and `d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩ ≥ 0`. If `e` is not pulled back from `Y`, then
no connection form `A'` on the determinant circle bundle of `s`, with curvature `F_{A'} = i F`, and
smooth positive half-spinor `ψ` satisfy `D_A⁺ ψ = 0` and `F⁺ = q(ψ)`. -/
theorem not_exists_halfSpinorDiracOperator_eq_zero_of_notMem_range_snd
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
    ¬ ∃ (A' : SmoothForm ((𝓘(ℝ).prod I).prod (𝓡 1))
        (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
      (hA' : IsConnectionForm A') (ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x),
      ContMDiff (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
        (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x)) ∧
      (∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A'
        (leviCivitaConnection (𝓘(ℝ).prod I) (AddCircle p × Y)) rfl
        (isMetricCompatible_leviCivitaConnection _) ψ x = 0) ∧
      ∀ x, (SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod oY)
          hA'.circleCurvature).val x =
        alternatingFormEquiv (TangentSpace (𝓘(ℝ).prod I) x) 2
          (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)) := by
  rintro ⟨A', hA', ψ, hψ, hD, hF⟩
  exact he (s.mem_range_snd_of_halfSpinorDiracOperator_eq_zero hs hE oY hT hTpar hT1 hκ hl hd hA'
    hψ hD hF)

attribute [local instance 1100] ModuleCat.instLinear in
/-- **The `Spinᶜ` structure of an unperturbed Seiberg–Witten solution with `d(e) ≥ 0` is a twist by
a pulled-back circle bundle.** In the situation of
`TauCeti.SpinCStructure.mem_range_snd_of_halfSpinorDiracOperator_eq_zero`, let `s₀` be a `Spinᶜ`
structure on `TX` whose first Chern class is pulled back from `Y`, and which induces the same
orientation as `s`. If the unperturbed equations of `s` have a smooth solution, then
`s ≃ s₀ ⊗ pr₂^* Q` for a smooth principal circle bundle `Q` over `Y`. -/
theorem exists_twist_pullback_snd_equiv_of_halfSpinorDiracOperator_eq_zero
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
    (hA' : IsConnectionForm A')
    {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x}
    (hψ : ContMDiff (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x)))
    (hD : ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A'
      (leviCivitaConnection (𝓘(ℝ).prod I) (AddCircle p × Y)) rfl
      (isMetricCompatible_leviCivitaConnection _) ψ x = 0)
    (hF : ∀ x, (SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod oY)
        hA'.circleCurvature).val x =
      alternatingFormEquiv (TangentSpace (𝓘(ℝ).prod I) x) 2
        (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)))
    (s₀ : SpinCStructure (ℝ × E) (fun x : AddCircle p × Y ↦ TangentSpace (𝓘(ℝ).prod I) x) 4)
    (hs₀ : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s₀.firstChernClass ∈
      range_pr₂^*[p, Y])
    (o' : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4))
    (ho : ∀ x, s₀.fiberOrientation o' x = s.fiberOrientation o' x) :
    letI pr₂ : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯ := .snd
    ∃ (Q : Y → Type) (_ : TopologicalSpace (TotalSpace Circle Q))
      (_ : ∀ y, TopologicalSpace (Q y)) (_ : FiberBundle Circle Q)
      (_ : ∀ y, MulAction Circleᵐᵒᵖ (Q y)) (_ : PrincipalBundle Circle Q)
      (_ : ContMDiffFiberBundle ∞ Circle Q I (𝓡 1)) (_ : ∀ y, Nonempty (Q y)),
      Nonempty ((s₀.twist ((pr₂ : AddCircle p × Y → Y) *ᵖ Q)).Equiv s) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact H Y
  refine (firstChernClass_mem_range_iff_exists_twist_pullback_snd_equiv I o' s₀ s
    ((TopCat.uliftIntegralCohomologyEquiv_mem_range_singularCohomologyMap_iff _ _ 2 _).1 hs₀)
    ho).1 ((TopCat.uliftIntegralCohomologyEquiv_mem_range_singularCohomologyMap_iff _ _ 2 _).1 ?_)
  have he := s.mem_range_snd_of_halfSpinorDiracOperator_eq_zero hs hE oY hT hTpar hT1 hκ hl hd hA'
    hψ hD hF
  rw [hl]
  exact (SeibergWitten.two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff hκ).2 he

end Label

end TauCeti.SpinCStructure
