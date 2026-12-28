/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Solution
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordProjection
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.ProjectedCurvature
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.LargeParameter
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.Rigidity
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import TauCeti.Geometry.Symplectic.Manifold.Orientation

/-!
# Uniqueness of the canonical solution at large parameter

Let `(B, g, j)` be a compact Riemannian four-manifold with an orthogonal almost complex structure
whose Kähler form `ω` is closed, with its canonical `Spinᶜ` structure `s_ω`, canonical spinor `u₀`
and Taubes's canonical connection `A₀` on the determinant circle bundle
(`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection`). For the perturbation
`η_r = F_{A₀}⁺ - (r / 4) ω` (`TauCeti.OrthonormalFrameBundle.canonicalPerturbation`), the pair
`(A₀, √r u₀)` solves the Seiberg–Witten equations

`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η_r`

(`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Solution`). This file proves Taubes's theorem
that for large `r` it is the only smooth solution up to gauge: there is `r₀` such that for `r ≥ r₀`
every smooth solution `(A, ψ)` is `(A₀ - 2 v⁻¹ dv, v √r u₀)` for a smooth `v : B → U(1)`
(`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.exists_forall_ge_exists_gauge_eq`).

## The proof

Write `r = t²`, `A = A₀ + 2 i θ` for a real one-form `θ`, and `ψ = t χ`. The `Spinᶜ` connection of
`A` is `∇_{A₀} + θ ⊗ i`. Split `χ = α u₀ + β` with `α = ⟪u₀, χ⟫`. The equations give

* `|χ|² ≤ 1 + 4 K / r`, by the maximum principle, where `K` bounds `F_{A₀}` and the scalar
  curvature;
* the projected Weitzenböck equation
  `∇*∇ χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + R χ = 0`, where `R = Scal / 4 + C(F_{A₀}) / 2` does
  not depend on `r`, while `∇*∇ u₀ + R u₀ = 0` because `D⁺_{A₀} u₀ = 0`;
* `|∂bar_θ α| ≤ |∇ β|`, the Dirac equation projected to the canonical line;
* `⟨ω, -dθ⟩ / 2 = (r / 8) (1 - |α|² + |β|²)`, the curvature equation contracted with `ω`.

By rigidity (`TauCeti.SeibergWitten.eq_zero_and_norm_eq_one_of_roughLaplacian_add_eq_zero`), for
large `r` they force `β = 0`, `|α| = 1` and `dα + i θ α = 0`. So `v = α` is the gauge
transformation.

## Smoothness assumptions

As in `TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Solution`, the principal bundle of `s_ω`
and its frame map `hs` are assumed smooth. Taubes's 1994 paper does not make these assumptions, and
the library does not yet prove them, although `j` is smooth here. The module docstring of
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Dirac` explains why.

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
local instance instInnerProductSpaceRealHalfSpinModelCanonicalUniqueness {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
    {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
    {b : OrthonormalBasis (Fin 4) ℝ V} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) :=
  InnerProductSpace.complexToReal

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

/-! ### Algebra of the splitting `χ = α u₀ + β` -/

section Algebra

variable {Y : Type*}

/-- The splitting `χ = (Re α) u₀ + (Im α) i u₀ + β`, with `v = χ`, `w = u₀` and `a = α`. -/
private theorem re_smul_add_im_smul_add_sub [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y]
    [IsScalarTower ℝ ℂ Y] (a : ℂ) (v w : Y) :
    a.re • w + a.im • Complex.I • w + (v - a • w) = v := by
  conv_lhs => rw [← Complex.re_add_im a]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_im]
  push_cast
  module

variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {v w : Y}

/-- The coefficient of `w` along a unit vector is bounded by the norm of `w`. -/
private theorem norm_inner_sq_le {C : ℝ} (hv : ‖v‖ = 1) (hw : ‖w‖ ^ 2 ≤ C) :
    ‖⟪v, w⟫_ℂ‖ ^ 2 ≤ C := by
  refine le_trans ?_ hw
  have h := norm_inner_le_norm (𝕜 := ℂ) v w
  rw [hv, one_mul] at h
  gcongr

/-- The complement `w - ⟪v, w⟫ v` of a unit vector `v` is orthogonal to `v` and `i v` for the real
inner product. -/
private theorem real_inner_sub_inner_smul_eq_zero [InnerProductSpace ℝ Y] (hv : ‖v‖ = 1) :
    ⟪v, w - ⟪v, w⟫_ℂ • v⟫ = 0 ∧ ⟪Complex.I • v, w - ⟪v, w⟫_ℂ • v⟫ = 0 := by
  have h : ⟪v, w - ⟪v, w⟫_ℂ • v⟫_ℂ = 0 := inner_sub_inner_smul_self_eq_zero hv w
  rw [inner_real_eq_re_inner ℂ, inner_real_eq_re_inner ℂ, inner_smul_left, h, mul_zero, map_zero,
    and_self]

end Algebra

/-! ### Curvature, bounds and gauge transformations -/

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-- The connection `A + i θ` on the determinant line. -/
local notation:65 A:65 " +ᵢ " θ:66 => A + SmoothForm.mpullback _
  (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
  (SmoothForm.mapCoeff realToCircleLieAlgebra θ)

/-- Translating a circle connection by `i θ` changes its real curvature form by `dθ`. -/
private theorem circleCurvature_eq_add_mextDerivₗ {P : B → Type*}
    [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
    [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
    [IB.Boundaryless] (hA : IsConnectionForm A) (θ : SmoothForm IB B ℝ 1)
    (hA' : IsConnectionForm (A +ᵢ θ)) :
    hA'.circleCurvature = hA.circleCurvature + mextDerivₗ IB 1 θ := by
  have hL : ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1)).comp
      realToCircleLieAlgebra = .id ℝ ℝ := by
    refine ContinuousLinearMap.ext_ring ?_
    rw [ContinuousLinearMap.comp_apply, realToCircleLieAlgebra_apply]
    exact (ContinuousMonoidHom.groupLieAlgebraWeight_id_apply _).trans
      imCircleLieAlgebra_mfderiv_circleExp
  rw [eq_comm, hA'.eq_circleCurvature_iff, ← hA'.mpullback_proj_circleCurvature, map_add,
    hA.circleCurvature_def, hA'.circleCurvature_def,
    hA.mpullback_proj_curvaturePairing_eq_mextDerivₗ,
    hA'.mpullback_proj_curvaturePairing_eq_mextDerivₗ, ← SmoothForm.mextDerivₗ_mpullback, map_add,
    map_add, SmoothForm.mpullback_mapCoeff, SmoothForm.mapCoeff_mapCoeff, hL,
    SmoothForm.mapCoeff_id, LinearMap.id_apply]

/-! ### The equations over the canonical `Spinᶜ` structure -/

variable [FiniteDimensional ℝ EB] [IB.Boundaryless] [T2Space B] [CompactSpace B]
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
local instance finiteDimensionalCanonicalUniquenessModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCanonicalUniqueness :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

-- The tangent spaces have the dimension of the model space.
local instance factFinrankTangentSpaceCanonicalUniqueness (x : B) :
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

variable {u A'} {hs} {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  (hu₁ : ‖u‖ = 1)
  (hA : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u hs A')
  (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (he : (e.map b.repr.symm).toBasis.orientation = o)

omit [IB.Boundaryless] in
/-- The `Spinᶜ` connection of `A' + 2 i θ` is `∇_{A'} + θ ⊗ i`. -/
private theorem covariantDerivative_translate (θ : SmoothForm IB B ℝ 1) :
    ∇⁺[A' +ᵢ ((2 : ℝ) • θ)] = (∇⁺[A']).addOneForm (CovariantDerivative.smulRightOneForm θ 𝐢) := by
  have h :=
    SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_eq_addOneForm
    𝔰 hs (CovariantDerivative.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4))
      (leviCivitaConnection IB B) (isMetricCompatible_leviCivitaConnection IB)) A' ((2 : ℝ) • θ)
    (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) (ε := 1) (J := 𝐢) (fun y ψ ↦ by simp)
  rwa [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul] at h

omit [IB.Boundaryless] in
/-- The `Spinᶜ` connection form over the Levi-Civita connection is a connection form. -/
private theorem isConnectionForm_connection (hA' : IsConnectionForm A') :
    IsConnectionForm (SpinCStructure.connectionForm 𝔰 hs
      (CovariantDerivative.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4))
        (leviCivitaConnection IB B) (isMetricCompatible_leviCivitaConnection IB)) A') :=
  SpinCStructure.isConnectionForm_connectionForm 𝔰 hs _ A'
    (by apply CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm) hA'

omit [IB.Boundaryless] in
/-- The `Spinᶜ` connection on `W⁺` is smooth. -/
private theorem contMDiffCovariantDerivative_connection (hA' : IsConnectionForm A') :
    CovariantDerivative.ContMDiffCovariantDerivative (∇⁺[A']) ∞ :=
  AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) (isConnectionForm_connection hj hJ₀ hF e h₀ h₂ hA') ⊤

omit [IB.Boundaryless] in
/-- The `Spinᶜ` connection on `W⁺` is a metric connection. -/
private theorem isMetricCompatible_connection (hA' : IsConnectionForm A') :
    (∇⁺[A']).IsMetricCompatible :=
  AssociatedBundle.isMetricCompatible_covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
    (isConnectionForm_connection hj hJ₀ hF e h₀ h₂ hA')

include hJV hu hu₁ hA hW he in
/-- **The projected Weitzenböck equation** of a solution `(A₀ + 2 i θ, t χ)`:
`∇*∇ χ + (t² / 4) (|χ|² - 1) χ + (t² / 2) (χ - α u₀) + R χ = 0`, where `α = ⟪u₀, χ⟫` and `R` is the
curvature term of `A₀`. -/
private theorem roughLaplacian_add_eq_zero_of_isSolution (θ : SmoothForm IB B ℝ 1) {t : ℝ}
    (ht : 0 < t) {χ : ∀ y, W⁺ y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (χ y)))
    (hA' : IsConnectionForm (A' +ᵢ ((2 : ℝ) • θ)))
    (hD : ∀ y, D⁺[A' +ᵢ ((2 : ℝ) • θ)] (t • χ) y = 0) {x : B}
    (hcurv : (2 : ℝ)⁻¹ • (F♯[hA', x] + ⋆[x] F♯[hA', x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ 𝔰 x (t • χ x) +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA.isConnectionForm (t ^ 2) x) :
    haveI := CovariantDerivative.contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (contMDiffCovariantDerivative_connection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs)
        hA.isConnectionForm) θ contMDiff_smulIEquiv_bundle
    ((∇⁺[A']).addOneForm (CovariantDerivative.smulRightOneForm θ 𝐢)).roughLaplacian
        (leviCivitaConnection IB B) χ x +
      (t ^ 2 / 4 * (‖χ x‖ ^ 2 - 1)) • χ x +
        (t ^ 2 / 2) • (χ x - ⟪𝔲[u] x, χ x⟫_ℂ • 𝔲[u] x) +
          SpinCStructure.weitzenbockTerm o hQ b ρ hρ 𝔰 x F♯[hA.isConnectionForm, x] (χ x) = 0 := by
  rw [canonicalPerturbation_def] at hcurv
  have h := SpinCStructure.roughLaplacian_add_weitzenbockTerm_eq_zero_of_selfDualPart_eq 𝔰 hs hW hA'
    ht.ne' hχ hD hcurv
  simp only [covariantDerivative_translate hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs) (A' := A') θ]
    at h
  rwa [cliffordProjection_kahlerForm_apply _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁
    (hodgeStar_kahlerForm_model e h₀ h₂ o b hJV he) hW (Jx := j.almostComplexStructureAt x)
    (fun v ↦ by simp)] at h

omit [T2Space B] [CompactSpace B] in
include hJV hu hu₁ hW he in
/-- **The curvature equation contracted with `ω`**, for a solution `(A₀ + 2 i θ, t χ)`:
`⟨ω, -dθ⟩ / 2 = (t² / 8) (1 - |α|² + |β|²)`. -/
private theorem inner_kahlerTwoForm_neg_mextDeriv_div_two_eq (hA₀ : IsConnectionForm A')
    (θ : SmoothForm IB B ℝ 1) {t : ℝ} (ht : 0 < t) {χ : ∀ y, W⁺ y}
    (hA' : IsConnectionForm (A' +ᵢ ((2 : ℝ) • θ))) {x : B}
    (hcurv : (2 : ℝ)⁻¹ • (F♯[hA', x] + ⋆[x] F♯[hA', x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ 𝔰 x (t • χ x) +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀ (t ^ 2) x) :
    alternatingFormInner (TangentSpace IB x) 2 ((j.kahlerTwoForm hj).val x)
        (-mextDeriv θ.val x) / 2 =
      t ^ 2 / 8 * (1 - ‖⟪𝔲[u] x, χ x⟫_ℂ‖ ^ 2 + ‖χ x - ⟪𝔲[u] x, χ x⟫_ℂ • 𝔲[u] x‖ ^ 2) := by
  have hself := hodgeStar_kahlerForm_model e h₀ h₂ o b hJV he
  have hJx (v : TangentSpace IB x) :
      j.almostComplexStructureAt x v = j.tangentLinearIsometryEquiv hj x v := by simp
  set G := (alternatingFormEquiv (TangentSpace IB x) 2).symm (-mextDeriv θ.val x) with hGdef
  have hFA : F♯[hA', x] = F♯[hA₀, x] - (2 : ℝ) • G := by
    rw [circleCurvature_eq_add_mextDerivₗ hA₀ _ hA', hGdef, ← _root_.map_smul, ← map_sub]
    congr 1
    simp [mextDerivₗ_apply]
  have hG : G + ⋆[x] G = (t ^ 2 / 4) • (j.almostComplexStructureAt x).kahlerForm -
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ 𝔰 x (t • χ x) := by
    rw [canonicalPerturbation_def, hFA, map_sub, _root_.map_smul] at hcurv
    linear_combination (norm := module) -hcurv
  -- The curvature lemma is stated for the spinor `√r χ` with `r = t²`, and a perturbation `η = 0`.
  have hq : t • χ x = ((√(t ^ 2) : ℝ) : ℂ) • χ x := by
    rw [Real.sqrt_sq ht.le, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  rw [hq, ← sub_zero (_ - _)] at hG
  have h := SpinCStructure.inner_div_two_eq_of_add_hodgeStar_eq 𝔰
    (hodgeStar_kahlerForm _ _ hJ₀ hF e h₀ h₂ o b hJV hself hJx)
    (norm_kahlerForm_sq_eq_two hF hJx) (sq_nonneg t) hG
  rw [norm_cliffordProjection_kahlerForm_apply _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hself hW
      hJx,
    cliffordProjection_neg_kahlerForm_apply _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hself hW hJx,
    inner_zero_right, zero_div, sub_zero] at h
  rw [← h, alternatingFormInner_apply, SmoothAlmostComplexStructure.kahlerTwoForm_apply,
    LinearEquiv.symm_apply_apply]

include hW in
/-- **The maximum principle** for a solution `(A₀ + 2 i θ, t χ)`: `|χ|² ≤ 1 + 4 K / t²`. -/
private theorem norm_sq_le_of_isSolution (θ : SmoothForm IB B ℝ 1) {t K : ℝ} (ht : 0 < t)
    (hK : ∀ x : B, ‖F♯[hA.isConnectionForm, x]‖ ≤ K ∧
      |(leviCivitaConnection IB B).scalarCurvature x| ≤ K) {χ : ∀ y, W⁺ y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (χ y)))
    (hA₁ : IsConnectionForm (A' +ᵢ ((2 : ℝ) • θ)))
    (hD : ∀ y, D⁺[A' +ᵢ ((2 : ℝ) • θ)] (t • χ) y = 0)
    (hcurv : ∀ x, (2 : ℝ)⁻¹ • (F♯[hA₁, x] + ⋆[x] F♯[hA₁, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ 𝔰 x (t • χ x) +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA.isConnectionForm (t ^ 2) x) (x : B) :
    ‖χ x‖ ^ 2 ≤ 1 + 4 * K / t ^ 2 :=
  SpinCStructure.norm_sq_le_one_add_of_selfDualPart_eq 𝔰 hs hW hA₁ ht.ne' hχ hD
    (fun y ↦ norm_kahlerForm_sq_eq_two (Jx := j.almostComplexStructureAt y)
      (J := j.tangentLinearIsometryEquiv hj) hF fun v ↦ by simp)
    hK (fun x ↦ (hcurv x).trans (by rw [canonicalPerturbation_def])) x

include hJV hu hu₁ hA hW he in
/-- **Rigidity of a solution** `(A₀ + 2 i θ, t χ)` at large `t²`: `χ = α u₀` with `|α| = 1` and
`dα + i θ α = 0`, for `α = ⟪u₀, χ⟫`. -/
private theorem eq_inner_smul_and_norm_inner_eq_one_of_isSolution
    (hω : (j.kahlerTwoForm hj).IsClosed) (θ : SmoothForm IB B ℝ 1) {t K c₀ c : ℝ} (ht : 0 < t)
    (hK : ∀ x : B, ‖F♯[hA.isConnectionForm, x]‖ ≤ K ∧
      |(leviCivitaConnection IB B).scalarCurvature x| ≤ K)
    (hc₀ : ∀ x, ‖∇⁺[A'] 𝔲[u] x‖ ≤ c₀) (hc : 4 * finrank ℝ EB * c₀ + K ≤ c)
    (hcE : finrank ℝ EB ≤ c) (hrK : 2 * c ^ 2 * (16 * c ^ 2 + 4 * K) ≤ t ^ 2) {χ : ∀ y, W⁺ y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (χ y)))
    (hA₁ : IsConnectionForm (A' +ᵢ ((2 : ℝ) • θ)))
    (hD : ∀ y, D⁺[A' +ᵢ ((2 : ℝ) • θ)] (t • χ) y = 0)
    (hcurv : ∀ x, (2 : ℝ)⁻¹ • (F♯[hA₁, x] + ⋆[x] F♯[hA₁, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ 𝔰 x (t • χ x) +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA.isConnectionForm (t ^ 2) x) (x : B) :
    χ x = ⟪𝔲[u] x, χ x⟫_ℂ • 𝔲[u] x ∧ ‖⟪𝔲[u] x, χ x⟫_ℂ‖ = 1 ∧
      (CovariantDerivative.addOneForm (CovariantDerivative.trivial (I := IB) (M := B) ℂ)
        (CovariantDerivative.smulRightOneForm θ (Trivial.complexStructure B)))
          (fun y ↦ ⟪𝔲[u] y, χ y⟫_ℂ) x = 0 := by
  have := contMDiffCovariantDerivative_connection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs)
    hA.isConnectionForm
  have hun (y : B) : ‖𝔲[u] y‖ = 1 := by rw [norm_canonicalSpinor, hu₁]
  have hα := ContMDiff.inner_canonicalSpinor _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hχ
  have hβ := ContMDiff.sub_inner_canonicalSpinor_smul _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hχ
  set α : B → ℂ := fun y ↦ ⟪𝔲[u] y, χ y⟫_ℂ -- Taubes's splitting `χ = α u₀ + β`
  set β : ∀ y, W⁺ y := fun y ↦ χ y - α y • 𝔲[u] y
  have hsp (y : B) : (α y).re • 𝔲[u] y + (α y).im • 𝐢 y (𝔲[u] y) + β y = χ y := by
    rw [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply]
    exact re_smul_add_im_smul_add_sub (α y) (χ y) (𝔲[u] y)
  have hsp' : (fun y ↦ (α y).re) • 𝔲[u] + (fun y ↦ (α y).im) • (fun y ↦ 𝐢 y (𝔲[u] y)) + β = χ :=
    funext hsp
  have hαβ (y : B) : ⟪𝔲[u] y, β y⟫ = 0 ∧ ⟪𝐢 y (𝔲[u] y), β y⟫ = 0 := by
    rw [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply]
    exact real_inner_sub_inner_smul_eq_zero (hun y)
  have hαs (y : B) := add_eq_of_eq_sub' (Complex.sq_norm_sub_sq_re (α y)).symm
  have hvac := eq_zero_and_norm_eq_one_of_roughLaplacian_add_eq_zero (cov := ∇⁺[A']) (J := 𝐢)
    (R := fun y ↦ SpinCStructure.weitzenbockTerm o hQ b ρ hρ 𝔰 y F♯[hA.isConnectionForm, y])
    (u := 𝔲[u]) (β := β) (f := fun y ↦ (α y).re) (g := fun y ↦ (α y).im) (r := t ^ 2) θ _
    (SmoothAlmostComplexStructure.isCompatibleOrientation_orientation
      (j.compatible_kahlerTwoForm hj).isNondegenerate hF (j.inner_eq_eval₂_kahlerTwoForm hj)) hω
    (isMetricCompatible_connection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hA.isConnectionForm)
    contMDiff_smulIEquiv_bundle (funext (AssociatedBundle.hom_smulIEquiv_eq_zero _))
    (fun y a c ↦ by simp [inner_real_eq_re_inner ℂ, inner_smul_left, inner_smul_right])
    (fun y a ↦ by simp [smul_smul]) (contMDiff_canonicalSpinor (IB := IB) (n := ∞) _ _ hJ₀ hF e h₀
      h₂ o hQ b ρ hρ hJV hu) hun
    (fun y ↦ by simp [SpinCStructure.weitzenbockTerm_apply, smul_comm Complex.I])
    (SpinCStructure.roughLaplacian_add_weitzenbockTerm_eq_zero 𝔰 hs hW hA.isConnectionForm
      (contMDiff_canonicalSpinor (IB := IB) (n := ∞) _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu)
      (hA.halfSpinorDiracOperator_canonicalSpinor_eq_zero hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁
        hW he hω)) hc₀
    (fun y ↦ SpinCStructure.norm_weitzenbockTerm_le o hQ b ρ hρ 𝔰 (hK y).1 (hK y).2) hc hcE
    (mul_nonneg zero_le_four ((norm_nonneg _).trans (hK x).1)) hrK
    (Complex.reCLM.contDiff.contMDiff.comp hα) (Complex.imCLM.contDiff.contMDiff.comp hα) hβ
    (fun y ↦ (hαβ y).1) (fun y ↦ (hαβ y).2) (fun y ↦ (hαs y).trans_le (norm_inner_sq_le (hun y)
      (norm_sq_le_of_isSolution hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hA hW θ ht hK hχ hA₁ hD hcurv y)))
    (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) x
  · exact ⟨sub_eq_zero.1 hvac.1, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      ((hαs x).symm.trans hvac.2.1), hvac.2.2⟩
  · rw [hsp', hsp]
    exact roughLaplacian_add_eq_zero_of_isSolution hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hA hW he
      θ ht hχ hA₁ hD (hcurv y)
  · rw [← covariantDerivative_translate hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs) (A' := A') θ]
    exact hA.norm_covariantDBar_le hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW he hω θ
      ((hα y).mdifferentiableAt (by simp)) ((hβ y).mdifferentiableAt (by simp))
      (fun y ↦ re_smul_add_im_smul_add_sub (α y) (χ y) (𝔲[u] y))
      ((smul_eq_zero.1 ((SpinCStructure.halfSpinorDiracOperator_const_smul _ _ _ _ _ _ t
        ((hχ y).mdifferentiableAt (by simp))).symm.trans (hD y))).resolve_left ht.ne')
  · simpa only [hαs] using inner_kahlerTwoForm_neg_mextDeriv_div_two_eq hj hJ₀ hF e h₀ h₂ o hQ b ρ
      hρ hJV hu hu₁ hW he hA.isConnectionForm θ ht hA₁ (hcurv y)

omit [IB.Boundaryless] in
include hJV hu hA in
/-- On a compact manifold `∇_{A₀} u₀` is bounded. -/
private theorem exists_norm_covariantDerivative_canonicalSpinor_le :
    ∃ c₀, ∀ x, ‖∇⁺[A'] 𝔲[u] x‖ ≤ c₀ := by
  have := contMDiffCovariantDerivative_connection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs)
    hA.isConnectionForm
  exact CovariantDerivative.exists_norm_covariantDerivative_le _
    (contMDiff_canonicalSpinor (IB := IB) (n := ∞) _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu)

include hJV hu hu₁ hA hW he in
/-- A solution `(A₀ + 2 i θ, t χ)` at large `t²` is a gauge transform of `(A₀, t u₀)`. -/
private theorem exists_gauge_of_isSolution
    (hω : (j.kahlerTwoForm hj).IsClosed) (θ : SmoothForm IB B ℝ 1) {t K c₀ c : ℝ} (ht : 0 < t)
    (hK : ∀ x : B, ‖F♯[hA.isConnectionForm, x]‖ ≤ K ∧
      |(leviCivitaConnection IB B).scalarCurvature x| ≤ K)
    (hc₀ : ∀ x, ‖∇⁺[A'] 𝔲[u] x‖ ≤ c₀) (hc : 4 * finrank ℝ EB * c₀ + K ≤ c)
    (hcE : finrank ℝ EB ≤ c) (hrK : 2 * c ^ 2 * (16 * c ^ 2 + 4 * K) ≤ t ^ 2) {χ : ∀ y, W⁺ y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (χ y)))
    (hA₁ : IsConnectionForm (A' +ᵢ ((2 : ℝ) • θ)))
    (hD : ∀ y, D⁺[A' +ᵢ ((2 : ℝ) • θ)] (t • χ) y = 0)
    (hcurv : ∀ x, (2 : ℝ)⁻¹ • (F♯[hA₁, x] + ⋆[x] F♯[hA₁, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ 𝔰 x (t • χ x) +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA.isConnectionForm (t ^ 2) x) :
    ∃ v : C^∞⟮IB, B; 𝓡 1, Circle⟯, (2 : ℝ) • θ = (-2 : ℝ) • v.circleLogDeriv ∧
      ∀ x, χ x = (v x : ℂ) • 𝔲[u] x := by
  have hvac := eq_inner_smul_and_norm_inner_eq_one_of_isSolution hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV
    hu hu₁ hA hW he hω θ ht hK hc₀ hc hcE hrK hχ hA₁ hD hcurv
  -- The coefficient `α = ⟪u₀, χ⟫` is the gauge transformation.
  obtain ⟨v, hv, hθv⟩ :=
    CovariantDerivative.exists_coe_eq_and_circleLogDeriv_eq_neg_of_trivial_addOneForm_eq_zero
      (ContMDiff.inner_canonicalSpinor _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hχ)
      (fun x ↦ (hvac x).2.1) θ (fun x ↦ (hvac x).2.2)
  exact ⟨v, by rw [hθv, smul_neg, neg_smul, neg_neg], fun x ↦ (hvac x).1.trans (by rw [hv])⟩

include hJV hu hu₁ hA hW he in
/-- **Taubes's uniqueness theorem for the canonical solution.** Let `(B, g, j)` be a compact
Riemannian four-manifold with an orthogonal almost complex structure whose Kähler form is closed,
`A₀` the canonical connection on the determinant circle bundle of the canonical `Spinᶜ` structure,
and `u₀` the canonical spinor. There is `r₀` such that for every `r ≥ r₀`, every smooth solution
`(A, ψ)` of

`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η_r`, with `η_r = F_{A₀}⁺ - (r / 4) ω`,

is gauge equivalent to the canonical solution `(A₀, √r u₀)`: there is a smooth `v : B → U(1)` with
`A = A₀ - 2 v⁻¹ dv` and `ψ = v √r u₀`. In the statement `v⁻¹ dv = i λ` for the real one-form
`λ = v.circleLogDeriv`, and `-2 i λ` is pulled back to the determinant circle bundle.

The pair `(A₀, √r u₀)` is itself a solution, by
`IsCanonicalConnection.halfSpinorDiracOperator_smul_canonicalSpinor_eq_zero` and
`selfDualPart_circleCurvature_eq_quadraticTwoForm_canonicalSpinor_add`.

The principal bundle of the canonical `Spinᶜ` structure and its frame map `hs` are assumed smooth,
which the library does not yet prove; see the module docstring. -/
theorem IsCanonicalConnection.exists_forall_ge_exists_gauge_eq
    (hω : (j.kahlerTwoForm hj).IsClosed) :
    ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → ∀ A₁ (hA₁ : IsConnectionForm A₁) (ψ : ∀ y, W⁺ y),
      ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) →
      (∀ x, D⁺[A₁] ψ x = 0) →
      (∀ x, (2 : ℝ)⁻¹ • (F♯[hA₁, x] + ⋆[x] F♯[hA₁, x]) =
        SpinCStructure.quadraticTwoForm o hQ b ρ hρ 𝔰 x (ψ x) +
          canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA.isConnectionForm r x) →
      ∃ v : C^∞⟮IB, B; 𝓡 1, Circle⟯, A₁ = A' +ᵢ ((-2 : ℝ) • v.circleLogDeriv) ∧
        ∀ x, ψ x = (v x : ℂ) • ((√r : ℝ) : ℂ) • 𝔲[u] x := by
  obtain ⟨K, hK⟩ := hA.isConnectionForm.exists_norm_circleCurvature_le
  obtain ⟨c₀, hc₀⟩ :=
    exists_norm_covariantDerivative_canonicalSpinor_le hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hA
  set c : ℝ := max (4 * finrank ℝ EB * c₀ + K) (finrank ℝ EB)
  refine ⟨max 1 (2 * c ^ 2 * (16 * c ^ 2 + 4 * K)), fun r hr A₁ hA₁ ψ hψ hD hcurv ↦ ?_⟩
  obtain ⟨hr1, hrK⟩ := max_le_iff.1 hr
  -- Normalize: `r = t²`, `A₁ = A₀ + 2 i θ` and `ψ = t χ`.
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 2 = r :=
    ⟨√r, Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  obtain ⟨ϑ, rfl, -⟩ := hA.isConnectionForm.existsUnique_eq_add_mpullback_proj_mapCoeff hA₁
  obtain ⟨θ, rfl⟩ : ∃ θ : SmoothForm IB B ℝ 1, ϑ = (2 : ℝ) • θ :=
    ⟨(2 : ℝ)⁻¹ • ϑ, (smul_inv_smul₀ two_ne_zero ϑ).symm⟩
  obtain ⟨χ, rfl⟩ : ∃ χ : ∀ y, W⁺ y, ψ = t • χ :=
    ⟨t⁻¹ • ψ, (smul_inv_smul₀ ht.ne' ψ).symm⟩
  have hχ := hψ.const_smul_section (a := t⁻¹)
  rw [inv_smul_smul₀ ht.ne'] at hχ
  obtain ⟨v, hθv, hv⟩ := exists_gauge_of_isSolution hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hA hW
    he hω θ ht hK hc₀ (le_max_left _ _) (le_max_right _ _) hrK hχ hA₁ hD hcurv
  refine ⟨v, by rw [hθv], fun x ↦ ?_⟩
  rw [Real.sqrt_sq ht.le, smul_comm, ← hv, Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.ofReal_eq_complex_ofReal]

end TauCeti.OrthonormalFrameBundle
