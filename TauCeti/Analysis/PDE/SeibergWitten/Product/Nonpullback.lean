/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.DiracEnergy
public import TauCeti.Analysis.PDE.SeibergWitten.Product.Torsor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Pairing
import TauCeti.Geometry.Manifold.VectorField.AddCircle

/-!
# Unperturbed Seiberg–Witten solutions on `(ℝ / pℤ) × Y` under a spinor curvature identity

Let `Y` be a closed connected three-manifold and `X = (ℝ / pℤ) × Y`, with a Riemannian metric for
which the unit vector field `∂ₛ = (1, 0)` of the circle factor is parallel, such as a product
metric. Let `(U, J_U)` be a Hermitian line over `X`, the determinant line of a `Spinᶜ` structure,
and suppose that `∫_X f₀ ∧ f₀ ≥ 0` for the real curvature form `f₀` of one unitary connection on
`U`, equivalently of every one
(`CovariantDerivative.IsHermitianLine.integralTopForm_lineCurvatureForm_wedge_self_eq`). By
Chern–Weil theory this integral is `4π² ⟨c₁(U)², [X]⟩`, which is not proved here.

The spinor bundle enters as a Clifford module bundle `V` with a metric connection `∇` compatible
with Clifford multiplication, whose curvature satisfies `R(∂ₛ, v) ψ = (1 / 2) f(∂ₛ, v) J ψ` on the
section `ψ`, where `f` is the real curvature form of a unitary connection `A` on `U`. For the spinor
bundle of the `Spinᶜ` structure, `J` is multiplication by `i` and `∇` is the connection induced by
`A` and the Levi-Civita connection; the identity for its curvature is a hypothesis here. It holds
on the half-spinor bundles
(`TauCeti.SpinCStructure.curvatureTensor_halfSpinorBundle_eq_circleCurvature_smul_of_cov_eq_zero`),
for which the corresponding result has no curvature hypothesis
(`TauCeti.SpinCStructure.`
`not_exists_halfSpinorDiracOperator_eq_zero_and_selfDualPart_eq_of_notMem_range_snd`).
The connection `A` and the section `ψ` are arbitrary, and no connection on `U` with curvature
vanishing along `∂ₛ` is assumed to exist.

This file shows that a solution `(A, ψ)` of the unperturbed Seiberg–Witten equations satisfying this
curvature identity, with `A` any unitary connection on `U`, forces the `Spinᶜ` structure to be
pulled back from `Y`:

* by the integrated energy identity, the real curvature form `f` of `A` has `ι_{∂ₛ} f = 0`
  (`TauCeti.SeibergWitten.interior_lineCurvatureForm_eq_zero_of_diracOperator_eq_zero`);
* so the first Chern class of `U` is pulled back from `Y`, every torsion class included, and with it
  the `Spinᶜ` structure
  (`TauCeti.SpinCStructure.exists_equiv_pullback_snd_of_interior_eq_zero`).

Equivalently, when `∫_X f₀ ∧ f₀ ≥ 0` and the first Chern class of `U` is not pulled back from `Y`,
the unperturbed equations have no smooth solution on any Clifford module bundle whose connection
satisfies the curvature identity above. The case `ψ = 0` of a reducible solution is included.

## Main results

* `TauCeti.SeibergWitten.interior_lineCurvatureForm_eq_zero_of_diracOperator_eq_zero`: over a closed
  oriented Riemannian four-manifold with a parallel unit field `T`, for a Hermitian line with
  `∫ f₀ ∧ f₀ ≥ 0`, the curvature form of a solution satisfying the curvature identity
  `R(T, v) σ = (1 / 2) f(T, v) J σ` has `ι_T f = 0`.
* `TauCeti.SeibergWitten.eulerClass_mem_range_singularCohomologyMap_snd_of_diracOperator_eq_zero`:
  over `(ℝ / pℤ) × Y`, the first Chern class of the determinant line of a solution satisfying the
  curvature identity `R(∂ₛ, v) σ = (1 / 2) f(∂ₛ, v) J σ` is pulled back from `Y`.
* `TauCeti.SeibergWitten.exists_diracOperator_ne_zero_of_notMem_range_singularCohomologyMap_snd`: if
  that class is not pulled back from `Y`, no section `σ` satisfying the curvature equation and the
  curvature identity `R(∂ₛ, v) σ = (1 / 2) f(∂ₛ, v) J σ` solves the Dirac equation.
* `TauCeti.SeibergWitten.exists_equiv_pullback_snd_of_diracOperator_eq_zero`: the `Spinᶜ` structure
  of a solution satisfying the same curvature identity is isomorphic to one pulled back from `Y`.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem A.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open Bundle CategoryTheory CovariantDerivative MonoidalCategory TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SeibergWitten

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  -- The spinor bundle.
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {V : M → Type*} [TopologicalSpace (TotalSpace G V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle G V] [VectorBundle ℝ G V] [ContMDiffVectorBundle ∞ G V I]
  [IsContMDiffRiemannianBundle I ∞ G V]
  {cov : _root_.CovariantDerivative I G V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {T : Π x : M, TangentSpace I x}
  {J : Π x : M, V x →L[ℝ] V x}
  -- The determinant line.
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {U : M → Type*} [TopologicalSpace (TotalSpace G' U)]
  [∀ x, NormedAddCommGroup (U x)] [∀ x, InnerProductSpace ℝ (U x)]
  [FiberBundle G' U] [VectorBundle ℝ G' U] [ContMDiffVectorBundle ∞ G' U I]
  [IsContMDiffRiemannianBundle I ∞ G' U]
  {covU covU₀ : _root_.CovariantDerivative I G' U} [ContMDiffCovariantDerivative covU ∞]
  [ContMDiffCovariantDerivative covU₀ ∞] {JU : Π x : M, U x →L[ℝ] U x}

/-- **The curvature of an unperturbed Seiberg–Witten solution has no component along a parallel unit
field.** Let `M` be a closed oriented Riemannian four-manifold with a parallel unit field `T`, and
`(U, J_U)` a Hermitian line over `M` with `∫_M f₀ ∧ f₀ ≥ 0` for the real curvature form `f₀` of some
unitary connection. Let `F` be the real curvature form of any unitary connection on `U`, `∇` a Dirac
connection on a Clifford module bundle and `σ` a smooth section with
`R(T, v) σ = (1 / 2) F(T, v) J σ`. If `σ` satisfies the curvature equation `F⁺ = q(σ)`, in the form
`⟪σ, c(T) c(v) J σ⟫ = 4 ⟨ds ∧ v♭, F⁺⟩` for `v ⊥ T` with `ds = ⟪T, ·⟫`, and the Dirac equation
`D σ = 0`, then `ι_T F = 0`. -/
theorem interior_lineCurvatureForm_eq_zero_of_diracOperator_eq_zero
    (hc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] G →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] G →L[ℝ] G)
        (E := fun y ↦ TangentSpace I y →L[ℝ] V y →L[ℝ] V y) x (c x)))
    (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
    (hcomp : ∀ (Z : Π y : M, TangentSpace I y) (τ : Π y : M, V y), CMDiff ∞ (T% Z) →
      CMDiff ∞ (T% τ) → ∀ x u, cov (fun y ↦ c y (Z y) (τ y)) x u =
        c x (leviCivitaConnection I M Z x u) (τ x) + c x (Z x) (cov τ x u))
    (hcov : cov.IsMetricCompatible)
    (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hTs : CMDiff ∞ (T% T)) (hTpar : ∀ x, leviCivitaConnection I M T x = 0)
    (hT1 : ∀ x, ‖T x‖ = 1) (hU : covU.IsHermitianLine JU) (hU₀ : covU₀.IsHermitianLine JU)
    (o : Manifold.Orientation I M (Fin (2 + 2)))
    (hpos : 0 ≤ integralTopForm o
      ((covU₀.lineCurvatureForm JU).wedge (covU₀.lineCurvatureForm JU)))
    {F : SmoothForm I M ℝ 2} (hF : F.val = covU.lineCurvatureForm JU)
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ))
    (hR : ∀ x (v : TangentSpace I x),
      cov.curvatureTensor x (T x) v (σ x) = (2⁻¹ * F.val x ![T x, v]) • J x (σ x))
    (hq : ∀ x (v : TangentSpace I x), ⟪v, T x⟫ = 0 →
      ⟪σ x, c x (T x) (c x v (J x (σ x)))⟫ = 4 * alternatingFormInner (TangentSpace I x) 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ (T x))).wedge
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
            (innerSL ℝ v)))
        ((SmoothForm.selfDualPart o F).val x))
    (hD : ∀ x, cov.diracOperator c σ x = 0) :
    RoughForm.interior T (covU.lineCurvatureForm JU) = 0 := by
  borelize M
  rw [hU.integralTopForm_lineCurvatureForm_wedge_self_eq hU₀ o, ← hF] at hpos
  rw [← hF]
  exact (interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero hc hskew hcomp
    hcov hcl hTs hTpar hT1 hσ isClosed_closure.isCompact o
    (by simp [compactlySupportedForms_eq_top]) hR hq hD hpos).1

end Closed

section Product

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [CompactSpace Y]
  [IsManifold I ∞ Y] {p : ℝ} [Fact (0 < p)]

variable [RiemannianBundle (fun x : AddCircle p × Y ↦ TangentSpace (𝓘(ℝ).prod I) x)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) ∞ (ℝ × E)
    (fun x : AddCircle p × Y ↦ TangentSpace (𝓘(ℝ).prod I) x)]
  -- The spinor bundle.
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {V : AddCircle p × Y → Type*} [TopologicalSpace (TotalSpace G V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle G V] [VectorBundle ℝ G V] [ContMDiffVectorBundle ∞ G V (𝓘(ℝ).prod I)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) ∞ G V]
  {cov : _root_.CovariantDerivative (𝓘(ℝ).prod I) G V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π x : AddCircle p × Y, TangentSpace (𝓘(ℝ).prod I) x →L[ℝ] V x →L[ℝ] V x}
  {T : Π x : AddCircle p × Y, TangentSpace (𝓘(ℝ).prod I) x}
  {J : Π x : AddCircle p × Y, V x →L[ℝ] V x}
  -- The determinant line.
  {G' : Type} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {U : AddCircle p × Y → Type} [TopologicalSpace (TotalSpace G' U)]
  [∀ x, NormedAddCommGroup (U x)] [∀ x, InnerProductSpace ℝ (U x)]
  [FiberBundle G' U] [VectorBundle ℝ G' U] [ContMDiffVectorBundle ∞ G' U (𝓘(ℝ).prod I)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) ∞ G' U]
  {covU covU₀ : _root_.CovariantDerivative (𝓘(ℝ).prod I) G' U}
  [ContMDiffCovariantDerivative covU ∞] [ContMDiffCovariantDerivative covU₀ ∞]
  {JU : Π x : AddCircle p × Y, U x →L[ℝ] U x}
  (hc : ContMDiff (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) →L[ℝ] G →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' ((ℝ × E) →L[ℝ] G →L[ℝ] G)
      (E := fun y ↦ TangentSpace (𝓘(ℝ).prod I) y →L[ℝ] V y →L[ℝ] V y) x (c x)))
  (hskew : ∀ x (v : TangentSpace (𝓘(ℝ).prod I) x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
  (hcomp : ∀ (Z : Π y : AddCircle p × Y, TangentSpace (𝓘(ℝ).prod I) y)
    (τ : Π y : AddCircle p × Y, V y),
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ (T% Z) →
    ContMDiff (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, G)) ∞ (T% τ) → ∀ x u,
      cov (fun y ↦ c y (Z y) (τ y)) x u =
        c x (leviCivitaConnection (𝓘(ℝ).prod I) (AddCircle p × Y) Z x u) (τ x) +
          c x (Z x) (cov τ x u))
  (hcov : cov.IsMetricCompatible)
  (hcl : ∀ x (v : TangentSpace (𝓘(ℝ).prod I) x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hT : ∀ x, T x = ((1 : ℝ), (0 : E)))
  (hTpar : ∀ x, leviCivitaConnection (𝓘(ℝ).prod I) (AddCircle p × Y) T x = 0)
  (hT1 : ∀ x, ‖T x‖ = 1)
  (hU : covU.IsHermitianLine JU) (hU₀ : covU₀.IsHermitianLine JU)
  (o : Manifold.Orientation (𝓘(ℝ).prod I) (AddCircle p × Y) (Fin (2 + 2)))
  (hpos : 0 ≤ integralTopForm o
    ((covU₀.lineCurvatureForm JU).wedge (covU₀.lineCurvatureForm JU)))
  {F : SmoothForm (𝓘(ℝ).prod I) (AddCircle p × Y) ℝ 2} (hF : F.val = covU.lineCurvatureForm JU)
  {σ : Π y : AddCircle p × Y, V y}
  (hσ : ContMDiff (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, G)) ∞ (T% σ))
  (hR : ∀ x (v : TangentSpace (𝓘(ℝ).prod I) x),
    cov.curvatureTensor x (T x) v (σ x) = (2⁻¹ * F.val x ![T x, v]) • J x (σ x))
  (hq : ∀ x (v : TangentSpace (𝓘(ℝ).prod I) x), ⟪v, T x⟫ = 0 →
    ⟪σ x, c x (T x) (c x v (J x (σ x)))⟫ =
      4 * alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓘(ℝ).prod I) x) ℝ (0 : Fin 1)
          (innerSL ℝ (T x))).wedge
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓘(ℝ).prod I) x) ℝ (0 : Fin 1)
            (innerSL ℝ v)))
        ((SmoothForm.selfDualPart o F).val x))
  (oU : VectorBundleOrientation G' U (Fin 2))
  (hJU : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (U x),
    b.toBasis.orientation = oU x ∧ JU x (b 0) = b 1)

include hc hskew hcomp hcov hcl hT hTpar hT1 hU₀ hpos hF hσ hR hq hJU

omit hJU in
include hU in
/-- The curvature form of an unperturbed Seiberg–Witten solution on `(ℝ / pℤ) × Y` has no component
along the circle direction `∂ₛ = (1, 0)`: the case `T = ∂ₛ` of
`TauCeti.SeibergWitten.interior_lineCurvatureForm_eq_zero_of_diracOperator_eq_zero`. -/
private theorem interior_one_zero_lineCurvatureForm_eq_zero
    (hD : ∀ x, cov.diracOperator c σ x = 0) :
    RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) (covU.lineCurvatureForm JU) = 0 :=
  funext hT ▸ interior_lineCurvatureForm_eq_zero_of_diracOperator_eq_zero hc hskew hcomp hcov hcl
    ((AddCircle.contMDiff_totalSpaceMk_tangentSpaceProdEquiv_symm_one_zero p).congr fun x ↦
      congrArg (TotalSpace.mk x) ((hT x).trans (tangentSpaceProdEquiv_symm_apply x _).symm))
    hTpar hT1 hU hU₀ o hpos hF hσ hR hq hD

attribute [local instance 1100] ModuleCat.instLinear in
/-- **The determinant class of an unperturbed Seiberg–Witten solution is pulled back from `Y`.** Let
`Y` be closed and path-connected, with `(ℝ / pℤ) × Y` an oriented four-manifold, with a Riemannian
metric for which the unit field `∂ₛ` of the circle factor is parallel. Let `(U, J_U)` be a Hermitian
line over `(ℝ / pℤ) × Y`, oriented by `oU` as a complex line, with `∫ f₀ ∧ f₀ ≥ 0` for the real
curvature form `f₀` of some unitary connection. Let `F` be the real curvature form of any unitary
connection on `U`, `∇` a Dirac connection on a Clifford module bundle and `σ` a smooth section with
`R(∂ₛ, v) σ = (1 / 2) F(∂ₛ, v) J σ` for the curvature `R` of `∇`. If `σ` and `F` satisfy the
curvature equation and `D σ = 0`, as in `TauCeti.SeibergWitten.`
`interior_lineCurvatureForm_eq_zero_of_diracOperator_eq_zero`, then the first Chern class of `U` is
pulled back from `Y` along the projection, two-torsion included. -/
theorem eulerClass_mem_range_singularCohomologyMap_snd_of_diracOperator_eq_zero
    [PathConnectedSpace Y] (hD : ∀ x, cov.diracOperator c σ x = 0) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
        (oU.eulerClass hU.finrank_eq_two) ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom :=
  open IsHermitianLine in
  uliftIntegralCohomologyEquiv_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
    hU oU hJU <| interior_one_zero_lineCurvatureForm_eq_zero hc hskew hcomp hcov hcl hT hTpar hT1
      hU hU₀ o hpos hF hσ hR hq hD

attribute [local instance 1100] ModuleCat.instLinear in
/-- **No unperturbed Seiberg–Witten solutions for a determinant class that is not pulled back.** Let
`(U, J_U)` be a Hermitian line over `(ℝ / pℤ) × Y` with `∫ f₀ ∧ f₀ ≥ 0`, as in
`TauCeti.SeibergWitten.eulerClass_mem_range_singularCohomologyMap_snd_of_diracOperator_eq_zero`,
whose first Chern class is not pulled back from `Y`. Let `F` be the real curvature form of any
unitary connection on `U`, `∇` a Dirac connection on a Clifford module bundle and `σ` a smooth
section with `R(∂ₛ, v) σ = (1 / 2) F(∂ₛ, v) J σ` for the curvature `R` of `∇`. If `σ` and `F`
satisfy the unperturbed curvature equation, then `σ` does not solve the Dirac equation of `∇`: `D σ`
is nonzero at some point. The curvature identity is the only link between `∇` and the connection on
`U`, and cannot be omitted. -/
theorem exists_diracOperator_ne_zero_of_notMem_range_singularCohomologyMap_snd
    [PathConnectedSpace Y]
    (h : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
        (oU.eulerClass hU.finrank_eq_two) ∉
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom) :
    ∃ x, cov.diracOperator c σ x ≠ 0 := by
  by_contra! hD
  exact h <| eulerClass_mem_range_singularCohomologyMap_snd_of_diracOperator_eq_zero hc hskew
    hcomp hcov hcl hT hTpar hT1 hU hU₀ o hpos hF hσ hR hq oU hJU hD

/-- **The `Spinᶜ` structure of an unperturbed Seiberg–Witten solution is pulled back from `Y`.** Let
`s` be a `Spinᶜ` structure on a vector bundle `W` over `Y`, and `t` a `Spinᶜ` structure on `pr₂^* W`
inducing the pulled-back orientation, whose first Chern class is that of the Hermitian line
`(U, J_U)` with `∫ f₀ ∧ f₀ ≥ 0`. Let `F` be the real curvature form of any unitary connection on
`U`, `∇` a Dirac connection on a Clifford module bundle and `σ` a smooth section with
`R(∂ₛ, v) σ = (1 / 2) F(∂ₛ, v) J σ` for the curvature `R` of `∇`. If `σ` and `F` satisfy the
curvature equation and `D σ = 0`, as in `TauCeti.SeibergWitten.`
`interior_lineCurvatureForm_eq_zero_of_diracOperator_eq_zero`, then `t` is isomorphic to the
pullback of a `Spinᶜ` structure on `W`.

For the half-spinor bundle of the `Spinᶜ` structure itself the curvature identity is a theorem, and
`TauCeti.SpinCStructure.exists_twist_pullback_snd_equiv_of_halfSpinorDiracOperator_eq_zero` needs no
such hypothesis. -/
theorem exists_equiv_pullback_snd_of_diracOperator_eq_zero [PathConnectedSpace Y]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {n : ℕ} [NeZero n]
    {W : Y → Type} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
    [TopologicalSpace (TotalSpace K W)] [FiberBundle K W] [VectorBundle ℝ K W]
    [ContinuousFiberNorm K W] (s : SpinCStructure K W n)
    (t : SpinCStructure K (⇑(.snd : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯) *ᵖ W) n)
    (oW : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
    (hst : ∀ x : AddCircle p × Y, t.fiberOrientation oW x = s.fiberOrientation oW x.2)
    (ht : oU.eulerClass hU.finrank_eq_two = t.firstChernClass)
    (hD : ∀ x, cov.diracOperator c σ x = 0) :
    ∃ t' : SpinCStructure K W n, Nonempty
      (t.Equiv (t'.pullback (.snd : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯))) :=
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact H Y
  SpinCStructure.exists_equiv_pullback_snd_of_interior_eq_zero I s t oW hst hU oU hJU
    (interior_one_zero_lineCurvatureForm_eq_zero hc hskew hcomp hcov hcl hT hTpar hT1 hU hU₀ o hpos
      hF hσ hR hq hD) ht

end Product

end TauCeti.SeibergWitten
