/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Weitzenbock
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCanonicalSpinor
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Dirac
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordProjection
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Complexification

/-!
# The canonical solution of Taubes's perturbed Seiberg–Witten equations

Let `B` be a Riemannian four-manifold with an orthogonal almost complex structure `j`, Kähler form
`ω(a, b) = ⟪j a, b⟫`, canonical `Spinᶜ` structure `s_ω` and canonical spinor `u₀`, the unit section
of `W⁺` spanning the line on which `ω` acts by its highest eigenvalue. The connections in this file
are over the Levi-Civita connection, and the curvature of a connection `A` on the determinant circle
bundle is `F_A = i F` for a real two-form `F` on `B`.

**Taubes's canonical connection** `A₀` is the connection on the determinant circle bundle for which
the covariant derivative of `u₀` has no component along `i u₀`: the phase form `⟪i u₀, ∇ u₀⟫`
vanishes (`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection`). It exists and is unique
(`TauCeti.OrthonormalFrameBundle.existsUnique_isCanonicalConnection`): two connections differ by an
imaginary one-form `i ϑ`, which changes the phase form of the unit spinor `u₀` by `ϑ / 2`.

**The canonical solution.** For `r ≥ 0` the perturbation is, in two-vectors,

`η_r = F_{A₀}⁺ - (r / 4) ω`

(`TauCeti.OrthonormalFrameBundle.canonicalPerturbation`), and the pair `(A₀, √r u₀)` solves the
Seiberg–Witten equations `D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η_r`:

* `D⁺_{A₀} u₀ = 0` when `ω` is closed
  (`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `halfSpinorDiracOperator_canonicalSpinor_eq_zero`), so `D⁺_{A₀} (√r u₀) = 0`
  (`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `halfSpinorDiracOperator_smul_canonicalSpinor_eq_zero`);
* `F_{A₀}⁺ = q(√r u₀) + η_r`, since `q(√r u₀) = (r / 4) ω`
  (`TauCeti.OrthonormalFrameBundle.`
  `selfDualPart_circleCurvature_eq_quadraticTwoForm_canonicalSpinor_add`).

## Main definitions

* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection`: Taubes's canonical connection.
* `TauCeti.OrthonormalFrameBundle.canonicalPerturbation`: the two-vector `F_A⁺ - (r / 4) ω`.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelCanonicalSolution {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
    {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
    {b : OrthonormalBasis (Fin 4) ℝ V} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) :=
  InnerProductSpace.complexToReal

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {j : SmoothAlmostComplexStructure IB B}
  (hj : ∀ x (v w : TangentSpace IB x), ⟪j x v, j x w⟫ = ⟪v, w⟫)
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ EB = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalCanonicalSolutionModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCanonicalSolution :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

-- The tangent spaces have the dimension of the model space.
local instance factFinrankTangentSpaceCanonicalSolution (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The canonical `Spinᶜ` structure of `(B, j)`, abbreviated in this file. -/
local notation "𝔰" => (canonicalSpinCStructure (F := EB) (E := fun x : B ↦ TangentSpace IB x)
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ :
    SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- The bundle `W⁺`, abbreviated in this file. -/
local notation "W⁺" => SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 𝔰

/-- The canonical spinor field `u₀`, abbreviated in this file. -/
local notation "𝔲[" u "]" => canonicalSpinor
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂
  o hQ b ρ hρ u

variable (u : o.HalfSpinModel hQ b ρ hρ 1)
  [ContMDiffFiberBundle ∞ SpinC
    (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal)
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1)

/-- The `Spinᶜ` connection `∇_A` on `W⁺`, over the Levi-Civita connection. -/
local notation "∇⁺[" A "]" => AssociatedBundle.covariantDerivative
  (F := Orientation.HalfSpinModel o hQ b ρ hρ 1)
  (SpinCStructure.connectionForm 𝔰 hs (CovariantDerivative.orthonormalFrameConnectionForm
    (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection IB B)
      (isMetricCompatible_leviCivitaConnection IB)) A)

/-- The chiral Dirac operator `D_A⁺`, over the Levi-Civita connection. -/
local notation "D⁺[" A "]" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ 𝔰 hs A
  (leviCivitaConnection IB B) rfl (isMetricCompatible_leviCivitaConnection IB)

/-- Multiplication by `i` on `W⁺`. -/
local notation "𝐢" =>
  fun y ↦ ContinuousLinearEquiv.toContinuousLinearMap (Complex.smulIEquiv (W⁺ y))

/-- The connection `A + i θ` on the determinant line. -/
local notation:65 A:65 " +ᵢ " θ:66 => A + SmoothForm.mpullback _
  (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
  (SmoothForm.mapCoeff realToCircleLieAlgebra θ)

/-- **Taubes's canonical connection** `A₀`: a connection form on the determinant circle bundle of
the canonical `Spinᶜ` structure of `(B, j)` for which the `Spinᶜ` covariant derivative of the
canonical spinor `u₀`, over the Levi-Civita connection, has no component along `i u₀`. For a unit
model spinor `u` on the canonical line there is exactly one
(`TauCeti.OrthonormalFrameBundle.existsUnique_isCanonicalConnection`). -/
structure IsCanonicalConnection : Prop where
  /-- `A₀` is a connection form. -/
  isConnectionForm : IsConnectionForm A'
  /-- The phase form `⟪i u₀, ∇ u₀⟫` vanishes. -/
  phaseForm_eq_zero (x : B) : (∇⁺[A']).phaseForm 𝐢 𝔲[u] x = 0

/-- The Hodge star of two-vectors of the tangent space at `x`, for the orientation induced by the
canonical `Spinᶜ` structure. -/
local notation "⋆[" x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace IB x))

/-- The curvature two-form `F` of the determinant connection at `x`, `F_A = i F`, as a
two-vector. -/
local notation "F♯[" hA' ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (IsConnectionForm.circleCurvature hA') x)

variable {A'} in
/-- **Taubes's perturbation** `η_r = F_A⁺ - (r / 4) ω` built from a connection `A` on the
determinant circle bundle, as a two-vector at `x`: `F_A⁺ = (F♯ + ⋆F♯) / 2` is the self-dual part of
the curvature two-form `F` of `A`, `F_A = i F`, and `ω` is the Kähler two-vector of `j`. For the
canonical connection `A = A₀` the curvature equation `F_A⁺ = q(ψ) + η_r` is solved by
`(A₀, √r u₀)`. -/
def canonicalPerturbation (hA' : IsConnectionForm A') (r : ℝ) (x : B) :
    ⋀[ℝ]^2 (TangentSpace IB x) :=
  (2 : ℝ)⁻¹ • (F♯[hA', x] + ⋆[x] F♯[hA', x]) - (r / 4) • (j.almostComplexStructureAt x).kahlerForm

omit [T2Space B] [SigmaCompactSpace B] [IsContMDiffRiemannianBundle IB ∞ EB
  (fun x : B ↦ TangentSpace IB x)] [Fact (finrank ℝ V = 4)] in
/-- Taubes's perturbation is `(F♯ + ⋆F♯) / 2 - (r / 4) ω`. -/
theorem canonicalPerturbation_def (hA' : IsConnectionForm A') (r : ℝ) (x : B) :
    canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA' r x =
      (2 : ℝ)⁻¹ • (F♯[hA', x] + ⋆[x] F♯[hA', x]) -
        (r / 4) • (j.almostComplexStructureAt x).kahlerForm :=
  (rfl)

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  (hu₁ : ‖u‖ = 1)

include hJV hu hu₁ in
/-- **Taubes's canonical connection exists and is unique**: for a unit model spinor `u` on the
canonical line of the model complex structure `JV`, exactly one connection form on the determinant
circle bundle has vanishing phase form `⟪i u₀, ∇ u₀⟫` on the canonical spinor. -/
theorem existsUnique_isCanonicalConnection :
    ∃! A₀, IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u hs A₀ := by
  have hLC := isMetricCompatible_leviCivitaConnection IB (M := B)
  have hsmooth := contMDiff_canonicalSpinor (IB := IB) (n := ∞)
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
  obtain ⟨A', hA'⟩ := exists_isConnectionForm (IB := IB) (IG := 𝓡 1) (G := Circle)
    (P := spinCDetCircleBundle 4 hpos (OrthonormalFrameLift.P 𝔰))
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) (SpinCStructure.isConnectionForm_connectionForm 𝔰 hs _ A'
      (CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm
        (leviCivitaConnection IB B) hLC) hA') ⊤
  obtain ⟨θ, hθ⟩ := (∇⁺[A']).exists_smoothForm_eq_phaseForm 𝐢 𝔲[u]
    contMDiff_smulIEquiv_bundle hsmooth
  have hA₀ : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u hs (A' +ᵢ ((-2 : ℝ) • θ)) :=
    ⟨hA'.add_mpullback_proj _, fun x ↦
      phaseForm_covariantDerivative_add_mpullback_proj_mapCoeff_canonicalSpinor_eq_zero
        _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hs A' (leviCivitaConnection IB B) hu₁ hLC θ (hθ x)⟩
  refine ⟨_, hA₀, fun A₁ hA₁ ↦ ?_⟩
  -- Another canonical connection is a translate of the first by a one-form `ϑ`, half of which is
  -- the difference of the two phase forms.
  obtain ⟨ϑ, rfl, -⟩ := (hA'.add_mpullback_proj
    (SmoothForm.mapCoeff realToCircleLieAlgebra ((-2 : ℝ) • θ))
    ).existsUnique_eq_add_mpullback_proj_mapCoeff hA₁.isConnectionForm
  have hϑ : ϑ = 0 := by
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    have h₁ := DFunLike.congr_fun (hA₁.phaseForm_eq_zero x) (v 0)
    have h₀' := DFunLike.congr_fun (hA₀.phaseForm_eq_zero x) (v 0)
    have hcov :=
      SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_eq_addOneForm
        𝔰 hs (CovariantDerivative.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4))
          (leviCivitaConnection IB B) hLC) (A' +ᵢ ((-2 : ℝ) • θ)) ϑ (o := o) (hQ := hQ) (b := b)
        (ρ := ρ) (hρ := hρ) (ε := 1) (J := 𝐢) (fun y ψ ↦ by simp)
    have hn : ‖(𝐢 x) (𝔲[u] x)‖ = 1 := by
      rw [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply, norm_smul, Complex.norm_I,
        one_mul, norm_canonicalSpinor, hu₁]
    replace h₁ := (congrArg (fun c ↦ c.phaseForm 𝐢 𝔲[u] x (v 0)) hcov).symm.trans h₁
    rw [CovariantDerivative.phaseForm_addOneForm_smulRightOneForm, h₀', hn] at h₁
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    simpa using h₁
  rw [hϑ]
  simp

variable {u A'} {hs}

omit [IB.Boundaryless] in
include hJV hu hu₁ in
/-- **Taubes's identity `D⁺_{A₀} u₀ = 0`**: when the Kähler form of `(B, j)` is closed, the
canonical spinor solves the Dirac equation of the canonical connection. -/
theorem IsCanonicalConnection.halfSpinorDiracOperator_canonicalSpinor_eq_zero
    (hA : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u hs A')
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hω : (j.kahlerTwoForm hj).IsClosed) (x : B) :
    D⁺[A'] 𝔲[u] x = 0 := by
  refine halfSpinorDiracOperator_canonicalSpinor_eq_zero_of_phaseForm_eq_zero _ _ hJ₀ hF e h₀ h₂ o
    hQ b ρ hρ hJV hu hs A' (leviCivitaConnection IB B) hW he hu₁
    (isMetricCompatible_leviCivitaConnection IB) hA.isConnectionForm ?_ ?_
    (φ := (j.kahlerTwoForm hj).val) ?_ ?_ ?_ (hA.phaseForm_eq_zero x)
  · rw [CovariantDerivative.torsion_leviCivitaConnection_eq_zero]; rfl
  · exact (j.contMDiff_tangentLinearIsometryEquiv hj x).mdifferentiableAt (by simp)
  · exact ((j.kahlerTwoForm hj).contMDiff x).mdifferentiableAt (by simp)
  · exact .of_forall fun y a c ↦ by simp [j.kahlerTwoForm_apply_two hj]
  · exact congrFun ((SmoothForm.isClosed_def _).1 hω) x

omit [IB.Boundaryless] in
include hJV hu hu₁ in
/-- **The Dirac equation of the canonical solution**: `D⁺_{A₀} (c u₀) = 0` for every real `c`, in
particular for `c = √r`. -/
theorem IsCanonicalConnection.halfSpinorDiracOperator_smul_canonicalSpinor_eq_zero
    (hA : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u hs A')
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hω : (j.kahlerTwoForm hj).IsClosed) (c : ℝ) (x : B) :
    D⁺[A'] (fun y ↦ (c : ℂ) • 𝔲[u] y) x = 0 := by
  have h := hA.halfSpinorDiracOperator_canonicalSpinor_eq_zero hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
    hu₁ hW he hω x
  have hc : (fun y ↦ (c : ℂ) • 𝔲[u] y) = c • 𝔲[u] :=
    funext fun y ↦ (RCLike.real_smul_eq_coe_smul (K := ℂ) c (𝔲[u] y)).symm
  rw [hc, SpinCStructure.halfSpinorDiracOperator_const_smul _ _ _ _ _ _ c
    ((contMDiff_canonicalSpinor (IB := IB) (n := ∞) _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
      x).mdifferentiableAt (by simp)), h, smul_zero]

omit [T2Space B] [SigmaCompactSpace B] [IsContMDiffRiemannianBundle IB ∞ EB
  (fun x : B ↦ TangentSpace IB x)] in
include hJV hu hu₁ in
/-- **The curvature equation of the canonical solution**: `F_A⁺ = q(√r u₀) + η_r` for
`η_r = F_A⁺ - (r / 4) ω`, since `q(√r u₀) = (r / 4) ω`. With
`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
`halfSpinorDiracOperator_smul_canonicalSpinor_eq_zero`, for `A = A₀` the canonical connection, the
pair `(A₀, √r u₀)` solves the Seiberg–Witten equations perturbed by `η_r`. -/
theorem selfDualPart_circleCurvature_eq_quadraticTwoForm_canonicalSpinor_add
    (hA' : IsConnectionForm A') (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o) {r : ℝ} (hr : 0 ≤ r) (x : B) :
    (2 : ℝ)⁻¹ • (F♯[hA', x] + ⋆[x] F♯[hA', x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ 𝔰 x (((√r : ℝ) : ℂ) • 𝔲[u] x) +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA' r x := by
  have hkl : 2 + 2 = finrank ℝ V := (Fact.out : finrank ℝ V = 4).symm
  have hself : o.hodgeStar hkl JV.kahlerForm = JV.kahlerForm :=
    AlmostComplexStructure.hodgeStar_kahlerForm
      (h₀ := by rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hJV, h₀])
      (h₂ := by rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hJV, h₂]) hkl he
  rw [canonicalPerturbation_def, SpinCStructure.quadraticTwoForm_smul,
    quadraticTwoForm_canonicalSpinor (JV := JV) _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
      hself hW x (Jx := j.almostComplexStructureAt x) (fun v ↦ by simp), hu₁, smul_smul]
  have : ‖((√r : ℝ) : ℂ)‖ ^ 2 * (1 ^ 2 / 4) = r / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]; ring
  rw [this, add_sub_cancel]

end TauCeti.OrthonormalFrameBundle
