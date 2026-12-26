/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Solution
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Dirac
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordProjection
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.ProjectedCurvature
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.Rigidity
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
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

/-- Division of the Weitzenböck equation of `t χ` by `t`, with `v = χ`, `w = u₀` and `a = α`. -/
private theorem vectorEquation_of_smul [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y]
    [IsScalarTower ℝ ℂ Y] {Δ C v w : Y} {a : ℂ} {n κ t : ℝ} (ht : t ≠ 0)
    (h : t • Δ + (κ / 4) • t • v + (t ^ 2 * n ^ 2 / 4) • t • v +
      (2 : ℝ)⁻¹ • (t • C - (t ^ 2 / 4) • ((4 * (t * a)) • w - (2 : ℂ) • t • v)) = 0) :
    Δ + (t ^ 2 / 4 * (n ^ 2 - 1)) • v + (t ^ 2 / 2) • (v - a • w) +
      ((κ / 4) • v + (2 : ℝ)⁻¹ • C) = 0 := by
  refine (smul_eq_zero.1 ?_).resolve_left ht
  rw [← h]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  push_cast
  module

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

/-- The remainder `β` is complex orthogonal to `u₀`: its real inner products with `u₀` and `i u₀`
vanish. -/
private theorem re_inner_sub_inner_smul_eq_zero (hv : ‖v‖ = 1) :
    (⟪v, w - ⟪v, w⟫_ℂ • v⟫_ℂ).re = 0 ∧ (⟪Complex.I • v, w - ⟪v, w⟫_ℂ • v⟫_ℂ).re = 0 := by
  have h : ⟪v, w - ⟪v, w⟫_ℂ • v⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one hv, mul_one, sub_self]
  rw [inner_smul_left, h, mul_zero]
  exact ⟨rfl, rfl⟩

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

/-- If `α` has norm one and `dα + i θ α = 0`, then `α` is a smooth map to the circle, and
translating the determinant connection by `2 i θ` is the action of the gauge transformation `α`. -/
private theorem exists_eq_coe_and_neg_two_smul_circleLogDeriv_eq {α : B → ℂ}
    (hα : ContMDiff IB 𝓘(ℝ, ℂ) ∞ α) (hα₁ : ∀ x, ‖α x‖ = 1) (θ : SmoothForm IB B ℝ 1)
    (hθ : ∀ x, (CovariantDerivative.addOneForm (CovariantDerivative.trivial (I := IB) (M := B) ℂ)
      (CovariantDerivative.smulRightOneForm θ (Trivial.complexStructure B))) α x = 0) :
    ∃ v : C^∞⟮IB, B; 𝓡 1, Circle⟯, (∀ x, (v x : ℂ) = α x) ∧
      (2 : ℝ) • θ = (-2 : ℝ) • v.circleLogDeriv := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let v : C^∞⟮IB, B; 𝓡 1, Circle⟯ :=
    ⟨fun x ↦ ⟨α x, mem_sphere_zero_iff_norm.2 (hα₁ x)⟩, hα.codRestrict_sphere _⟩
  refine ⟨v, fun x ↦ rfl, ?_⟩
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  have hw : w = ![w 0] := by ext i; fin_cases i; rfl
  have hx : α x ≠ 0 := norm_ne_zero_iff.1 (by rw [hα₁]; exact one_ne_zero)
  have h := DFunLike.congr_fun (hθ x) (w 0)
  rw [CovariantDerivative.trivial_addOneForm_smulRightOneForm_complexStructure_apply, ← hw] at h
  have hd : mvfderiv IB α x (w 0) = -(Complex.I * θ.val x w * α x) := eq_neg_of_add_eq_zero_left h
  have hv : v.circleLogDeriv.val x w = -θ.val x w := by
    rw [ContMDiffMap.circleLogDeriv_apply, mlogDeriv_apply]
    change ((α x)⁻¹ * mvfderiv IB α x (w 0)).im = _
    rw [hd, mul_neg, mul_comm (Complex.I * _), inv_mul_cancel_left₀ hx]
    simp
  simp [hv]

/-! ### The equations over the canonical `Spinᶜ` structure -/

variable [FiniteDimensional ℝ EB] [IB.Boundaryless] [T2Space B] [SigmaCompactSpace B]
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


/-- The zeroth-order term `R = Scal / 4 + C(F_{A₀}) / 2` of the projected Weitzenböck equation. -/
private def zerothOrder (hA' : IsConnectionForm A') (x : B) : W⁺ x →L[ℝ] W⁺ x :=
  ((leviCivitaConnection IB B).scalarCurvature x / 4) • ContinuousLinearMap.id ℝ (W⁺ x) +
    (2 : ℝ)⁻¹ • (SpinCStructure.cliffordRestriction o hQ b ρ hρ 𝔰 x F♯[hA', x]).restrictScalars ℝ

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
/-- The canonical spinor satisfies `∇*∇ u₀ + R u₀ = 0`, since `D⁺_{A₀} u₀ = 0`. -/
private theorem roughLaplacian_canonicalSpinor_add_eq_zero
    (hω : (j.kahlerTwoForm hj).IsClosed) (x : B) :
    haveI := contMDiffCovariantDerivative_connection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs)
      hA.isConnectionForm
    (∇⁺[A']).roughLaplacian (leviCivitaConnection IB B) 𝔲[u] x +
      zerothOrder hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hA.isConnectionForm x (𝔲[u] x) = 0 := by
  have h := SpinCStructure.halfSpinorDiracOperator_halfSpinorDiracOperator_eq (o := o) (hQ := hQ)
    (b := b) (ρ := ρ) (hρ := hρ) 𝔰 hs hW hA.isConnectionForm
    (contMDiff_canonicalSpinor _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu) x
  rw [funext (hA.halfSpinorDiracOperator_canonicalSpinor_eq_zero hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV
    hu hu₁ hW he hω), SpinCStructure.halfSpinorDiracOperator_def] at h
  have h0 := h.symm.trans (CovariantDerivative.diracOperator_zero _ _ x)
  simpa [zerothOrder, add_assoc] using h0

include hJV h₀ h₂ he in
/-- The model Kähler two-vector is self-dual. -/
private theorem hodgeStar_kahlerForm_model (hkl : 2 + 2 = finrank ℝ V) :
    o.hodgeStar hkl JV.kahlerForm = JV.kahlerForm :=
  AlmostComplexStructure.hodgeStar_kahlerForm
    (h₀ := by rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hJV, h₀])
    (h₂ := by rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hJV, h₂]) hkl he

omit [T2Space B] [SigmaCompactSpace B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)] in
include hJV hu hu₁ hW he in
/-- Clifford multiplication by the perturbation:
`C(η_r) φ = C(F_{A₀}) φ - (r / 4) (4 ⟪u₀, φ⟫ u₀ - 2 φ)`. -/
private theorem cliffordRestriction_canonicalPerturbation_apply (hA' : IsConnectionForm A') (r : ℝ)
    {x : B} (φ : W⁺ x) :
    SpinCStructure.cliffordRestriction o hQ b ρ hρ 𝔰 x
        (canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA' r x) φ =
      SpinCStructure.cliffordRestriction o hQ b ρ hρ 𝔰 x F♯[hA', x] φ -
        (r / 4) • ((4 * ⟪𝔲[u] x, φ⟫_ℂ) • 𝔲[u] x - (2 : ℂ) • φ) := by
  rw [canonicalPerturbation_def, map_sub, _root_.map_smul, _root_.map_smul, map_add,
    SpinCStructure.cliffordRestriction_hodgeStar, sub_apply, smul_apply, smul_apply, add_apply,
    cliffordRestriction_kahlerForm_apply _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁
      (hodgeStar_kahlerForm_model e h₀ h₂ o b hJV he _) hW (Jx := j.almostComplexStructureAt x)
      (fun v ↦ by simp), ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

include hJV hu hu₁ hA hW he in
/-- **The projected Weitzenböck equation** of a solution `(A₀ + 2 i θ, t χ)`:
`∇*∇ χ + (t² / 4) (|χ|² - 1) χ + (t² / 2) (χ - α u₀) + R χ = 0`, where `α = ⟪u₀, χ⟫`. -/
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
          zerothOrder hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hA.isConnectionForm x (χ x) = 0 := by
  have h := SpinCStructure.halfSpinorDiracOperator_halfSpinorDiracOperator_eq_of_selfDualPart_eq
    (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) 𝔰 hs hW hA'
    (ψ := t • χ) (hχ.const_smul_section (a := t)) hcurv
  rw [funext hD, SpinCStructure.halfSpinorDiracOperator_def] at h
  replace h := h.symm.trans (CovariantDerivative.diracOperator_zero _ _ x)
  have hcov := covariantDerivative_translate hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs) (A' := A') θ
  simp only [hcov] at h
  rw [CovariantDerivative.roughLaplacian_const_smul] at h
  rw [cliffordRestriction_canonicalPerturbation_apply hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW
    he] at h
  have hin : ⟪𝔲[u] x, (t • χ) x⟫_ℂ = t * ⟪𝔲[u] x, χ x⟫_ℂ := by
    rw [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
    rfl
  have hno : ‖(t • χ) x‖ ^ 2 = t ^ 2 * ‖χ x‖ ^ 2 := by
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hC : SpinCStructure.cliffordRestriction o hQ b ρ hρ 𝔰 x F♯[hA.isConnectionForm, x]
      ((t • χ) x) = t • SpinCStructure.cliffordRestriction o hQ b ρ hρ 𝔰 x
        F♯[hA.isConnectionForm, x] (χ x) := by
    rw [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), _root_.map_smul,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [hin, hno, hC] at h
  exact vectorEquation_of_smul ht.ne' h

omit [T2Space B] [SigmaCompactSpace B] in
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
    (Fact.out : finrank ℝ V = 4).symm
  have hJx (v : TangentSpace IB x) :
      j.almostComplexStructureAt x v = j.tangentLinearIsometryEquiv hj x v := by simp
  set G := (alternatingFormEquiv (TangentSpace IB x) 2).symm (-mextDeriv θ.val x) with hGdef
  have hFA : F♯[hA', x] = F♯[hA₀, x] - (2 : ℝ) • G := by
    rw [circleCurvature_eq_add_mextDerivₗ hA₀ _ hA', hGdef, ← _root_.map_smul, ← map_sub]
    congr 1
    simp [mextDerivₗ_apply]
  have hG : G + ⋆[x] G = (t ^ 2 / 4) • (j.almostComplexStructureAt x).kahlerForm -
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ 𝔰 x (((√(t ^ 2) : ℝ) : ℂ) • χ x) - 0 := by
    rw [canonicalPerturbation_def, hFA, map_sub, _root_.map_smul] at hcurv
    have hq : ((√(t ^ 2) : ℝ) : ℂ) • χ x = t • χ x := by
      rw [Real.sqrt_sq ht.le, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    rw [hq, sub_zero, eq_sub_iff_add_eq, ← sub_eq_zero]
    rw [← sub_eq_zero] at hcurv
    rw [← neg_eq_zero, ← hcurv]
    module
  have h := SpinCStructure.inner_div_two_eq_of_add_hodgeStar_eq 𝔰
    (hodgeStar_kahlerForm _ _ hJ₀ hF e h₀ h₂ o b hJV hself hJx)
    (norm_kahlerForm_sq_eq_two hF hJx) (sq_nonneg t) hG
  rw [norm_cliffordProjection_kahlerForm_apply _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hself hW
      hJx,
    cliffordProjection_neg_kahlerForm_apply _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hself hW hJx,
    inner_zero_right, zero_div, sub_zero] at h
  rw [← h, alternatingFormInner_apply, SmoothAlmostComplexStructure.kahlerTwoForm_apply,
    LinearEquiv.symm_apply_apply]

omit [SigmaCompactSpace B] in
/-- On a compact manifold the curvature of a connection and the scalar curvature are bounded. -/
private theorem exists_norm_curvature_le [CompactSpace B] (hA₀ : IsConnectionForm A') :
    ∃ K, 0 ≤ K ∧ ∀ x : B, ‖F♯[hA₀, x]‖ ≤ K ∧
      |(leviCivitaConnection IB B).scalarCurvature x| ≤ K := by
  have : IsManifold IB (∞ + 1) B := by simpa using (inferInstance : IsManifold IB ∞ B)
  have h₁ : Continuous fun x : B ↦ ‖F♯[hA₀, x]‖ := by
    simp only [← ContinuousAlternatingMap.sqrt_alternatingFormInner_self]
    exact (hA₀.circleCurvature.isSmoothForm.contMDiff_alternatingFormInner (n := ∞)
      hA₀.circleCurvature.isSmoothForm).continuous.sqrt
  have hS : ContMDiff IB 𝓘(ℝ) ∞ fun x : B ↦ (leviCivitaConnection IB B).scalarCurvature x :=
    (leviCivitaConnection IB B).contMDiff_scalarCurvature
  have h₂ : Continuous fun x : B ↦ |(leviCivitaConnection IB B).scalarCurvature x| :=
    hS.continuous.abs
  obtain ⟨K₁, hK₁⟩ := (isCompact_range h₁).bddAbove
  obtain ⟨K₂, hK₂⟩ := (isCompact_range h₂).bddAbove
  exact ⟨max (max K₁ K₂) 0, le_max_right _ _, fun x ↦
    ⟨(hK₁ ⟨x, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hK₂ ⟨x, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩

omit [SigmaCompactSpace B] in
/-- A bound for the curvatures bounds the zeroth-order term `R`. -/
private theorem norm_zerothOrder_le (hA₀ : IsConnectionForm A') {K : ℝ} {x : B}
    (hK : ‖F♯[hA₀, x]‖ ≤ K) (hK' : |(leviCivitaConnection IB B).scalarCurvature x| ≤ K) :
    ‖zerothOrder hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hA₀ x‖ ≤ K := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hK
  refine ContinuousLinearMap.opNorm_le_bound _ hK₀ fun φ ↦ ?_
  have h := SpinCStructure.norm_cliffordRestriction_apply_le (o := o) (hQ := hQ) (b := b) (ρ := ρ)
    (hρ := hρ) 𝔰 F♯[hA₀, x] φ
  have h2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  calc _ ≤ ‖((leviCivitaConnection IB B).scalarCurvature x / 4) • φ‖ +
        ‖(2 : ℝ)⁻¹ • SpinCStructure.cliffordRestriction o hQ b ρ hρ 𝔰 x F♯[hA₀, x] φ‖ :=
        norm_add_le _ _
    _ ≤ K / 4 * ‖φ‖ + 2⁻¹ * (3 / 2 * K * ‖φ‖) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (four_pos (α := ℝ)),
          Real.norm_of_nonneg (inv_nonneg.2 zero_le_two)]
        gcongr
        exact h.trans (by gcongr)
    _ = K * ‖φ‖ := by ring

include hW in
/-- **The maximum principle** for a solution `(A₁, t χ)`: `|χ|² ≤ 1 + 4 K / t²`. -/
private theorem norm_sq_le_of_isSolution [CompactSpace B] (hA₀ : IsConnectionForm A')
    {A₁ : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P))
      (EuclideanSpace ℝ (Fin 1)) 1}
    (hA₁ : IsConnectionForm A₁) {t K : ℝ} (ht : 0 < t) (hK₀ : 0 ≤ K)
    (hK : ∀ x : B, ‖F♯[hA₀, x]‖ ≤ K ∧ |(leviCivitaConnection IB B).scalarCurvature x| ≤ K)
    {χ : ∀ y, W⁺ y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (χ y)))
    (hD : ∀ y, D⁺[A₁] (t • χ) y = 0)
    (hcurv : ∀ x, (2 : ℝ)⁻¹ • (F♯[hA₁, x] + ⋆[x] F♯[hA₁, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ 𝔰 x (t • χ x) +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀ (t ^ 2) x) (x : B) :
    ‖χ x‖ ^ 2 ≤ 1 + 4 * K / t ^ 2 := by
  have hη (y : B) : 2 * √2 * ‖canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀ (t ^ 2) y‖ -
      (leviCivitaConnection IB B).scalarCurvature y ≤ t ^ 2 + 4 * K := by
    have hJx (v : TangentSpace IB y) :
        j.almostComplexStructureAt y v = j.tangentLinearIsometryEquiv hj y v := by simp
    have hn : ‖(j.almostComplexStructureAt y).kahlerForm‖ = √2 := by
      rw [← norm_kahlerForm_sq_eq_two hF hJx, Real.sqrt_sq (norm_nonneg _)]
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have h2' : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hle : ‖canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀ (t ^ 2) y‖ ≤
        K + t ^ 2 / 4 * √2 := by
      rw [canonicalPerturbation_def]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 zero_le_two)]
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.2 zero_le_two)).trans ?_
        rw [Orientation.norm_hodgeStar]
        linarith [(hK y).1]
      · rw [norm_smul, hn, Real.norm_of_nonneg (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * √2)
    have h₂ := neg_le_of_abs_le (hK y).2
    nlinarith
  have h := SpinCStructure.norm_sq_le_max_of_halfSpinorDiracOperator_eq_zero (o := o) (hQ := hQ)
    (b := b) (ρ := ρ) (hρ := hρ) 𝔰 hs hW hA₁ (ψ := t • χ) (hχ.const_smul_section (a := t)) hD hcurv
    hη x
  rw [max_eq_right (by positivity), Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h
  rw [← sub_nonneg]
  have ht2 : 0 < t ^ 2 := by positivity
  have : 1 + 4 * K / t ^ 2 - ‖χ x‖ ^ 2 = (t ^ 2 + 4 * K - t ^ 2 * ‖χ x‖ ^ 2) / t ^ 2 := by
    field_simp
  rw [this]
  exact div_nonneg (by linarith) ht2.le

omit [IB.Boundaryless] in
include hJV hu hu₁ hA hW he in
/-- **The projected Dirac equation**: if `D⁺_{A₀ + 2 i θ} χ = 0` at `x` for `χ = α u₀ + β`, then
`|∂bar_θ α| ≤ |∇ β|` at `x`. -/
private theorem norm_covariantDBar_le (hω : (j.kahlerTwoForm hj).IsClosed) (θ : SmoothForm IB B ℝ 1)
    {α : B → ℂ} (hα : ContMDiff IB 𝓘(ℝ, ℂ) ∞ α) {β : ∀ y, W⁺ y}
    (hβ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (β y))) {χ : ∀ y, W⁺ y}
    (hχ : ∀ y, (α y).re • 𝔲[u] y + (α y).im • Complex.I • 𝔲[u] y + β y = χ y) {x : B}
    (hD : D⁺[A' +ᵢ ((2 : ℝ) • θ)] χ x = 0) :
    ‖(CovariantDerivative.addOneForm (CovariantDerivative.trivial (I := IB) (M := B) ℂ)
      (CovariantDerivative.smulRightOneForm θ (Trivial.complexStructure B))).covariantDBar
        (Trivial.complexStructure B) j α x‖ ≤
      √(((∇⁺[A']).addOneForm (CovariantDerivative.smulRightOneForm θ 𝐢)).innerCovariantDerivative
        β β x) := by
  obtain rfl : (fun y ↦ (α y).re) • 𝔲[u] + (fun y ↦ (α y).im) • (fun y ↦ Complex.I • 𝔲[u] y) + β =
    χ := funext hχ
  have hαd := (hα x).mdifferentiableAt (by simp)
  have hre (w : TangentSpace IB x) : mvfderiv IB (fun y ↦ (α y).re) x w = (mvfderiv IB α x w).re :=
    Complex.reCLM.mvfderiv_comp_apply hαd w
  have him (w : TangentSpace IB x) : mvfderiv IB (fun y ↦ (α y).im) x w = (mvfderiv IB α x w).im :=
    Complex.imCLM.mvfderiv_comp_apply hαd w
  set L : TangentSpace IB x →L[ℝ] ℂ :=
    (CovariantDerivative.addOneForm (CovariantDerivative.trivial (I := IB) (M := B) ℂ)
      (CovariantDerivative.smulRightOneForm θ (Trivial.complexStructure B))) α x
  have hL (w : TangentSpace IB x) : L w = mvfderiv IB α x w + Complex.I * θ.val x ![w] * α x :=
    CovariantDerivative.trivial_addOneForm_smulRightOneForm_complexStructure_apply θ α x w
  let e' : OrthonormalBasis (Fin 4) ℝ (TangentSpace IB x) :=
    (stdOrthonormalBasis ℝ (TangentSpace IB x)).reindex (finCongr Fact.out)
  refine (norm_le_sqrt_sum_norm_sq_of_halfSpinorDiracOperator_add_eq_zero _ _ hJ₀ hF e h₀ h₂ o hQ b
    ρ hρ hJV hu hs A' (leviCivitaConnection IB B) hW he hu₁
    (isMetricCompatible_leviCivitaConnection IB) hA.isConnectionForm ?_ ?_
    (φ := (j.kahlerTwoForm hj).val) (f := fun y ↦ (α y).re) (g := fun y ↦ (α y).im)
    ?_ ?_ ?_ (hA.phaseForm_eq_zero x) θ
    (Complex.reCLM.contDiff.contMDiff.comp hα x |>.mdifferentiableAt (by simp))
    (Complex.imCLM.contDiff.contMDiff.comp hα x |>.mdifferentiableAt (by simp))
    ((hβ x).mdifferentiableAt (by simp)) hD (L := L) (fun w ↦ ?_) (fun w ↦ ?_) e').trans
      (le_of_eq ?_)
  · rw [CovariantDerivative.torsion_leviCivitaConnection_eq_zero]; rfl
  · exact (j.contMDiff_tangentLinearIsometryEquiv hj x).mdifferentiableAt (by simp)
  · exact ((j.kahlerTwoForm hj).contMDiff x).mdifferentiableAt (by simp)
  · exact .of_forall fun y a c ↦ by simp [j.kahlerTwoForm_apply_two hj]
  · exact congrFun ((SmoothForm.isClosed_def _).1 hω) x
  · rw [hL, hre, him]
    apply Complex.ext <;> simp
    ring
  · rw [CovariantDerivative.covariantDBar_trivial_addOneForm_smulRightOneForm_apply, hL, hL]
    simp
  · rw [CovariantDerivative.innerCovariantDerivative_eq_sum _ _ _ _ e',
      covariantDerivative_translate]
    simp only [real_inner_self_eq_norm_sq]

omit [IB.Boundaryless] [T2Space B] [SigmaCompactSpace B]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] in
/-- `j` is compatible with the symplectic orientation of its Kähler form. -/
private theorem isCompatibleOrientation_orientation :
    j.IsCompatibleOrientation ((SmoothAlmostComplexStructure.compatible_kahlerTwoForm hj
      ).isNondegenerate.orientation hF : Manifold.Orientation IB B (Fin (2 + 2))) :=
  SmoothAlmostComplexStructure.isCompatibleOrientation_of_symplectic _ _
    (SmoothAlmostComplexStructure.inner_eq_eval₂_kahlerTwoForm hj)
    fun x ↦ (SmoothTwoForm.IsNondegenerate.orientationAt_orientation _ hF x).symm

include hJV hu hu₁ hA hW he in
/-- **Rigidity of a solution** `(A₀ + 2 i θ, t χ)` at large `t²`: `χ = α u₀` with `|α| = 1` and
`dα + i θ α = 0`, for `α = ⟪u₀, χ⟫`. -/
private theorem eq_inner_smul_and_norm_inner_eq_one_of_isSolution [CompactSpace B]
    (hω : (j.kahlerTwoForm hj).IsClosed) (θ : SmoothForm IB B ℝ 1) {t K c₀ c : ℝ} (ht : 0 < t)
    (hK₀ : 0 ≤ K)
    (hK : ∀ x : B, ‖F♯[hA.isConnectionForm, x]‖ ≤ K ∧
      |(leviCivitaConnection IB B).scalarCurvature x| ≤ K)
    (hc₀ : ∀ x, ‖∇⁺[A'] 𝔲[u] x‖ ≤ c₀) (hc : 4 * finrank ℝ EB * c₀ + K ≤ c)
    (hcE : finrank ℝ EB ≤ c) (hr8 : 8 ≤ t ^ 2) (hcr : 16 * c ≤ t ^ 2)
    (hrK : 2 * c ^ 2 * (16 * c ^ 2 + 4 * K) ≤ t ^ 2) {χ : ∀ y, W⁺ y}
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
  have hJc := j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj
  have hJ₂ := j.tangentLinearIsometryEquiv_apply_apply hj
  have hus :=
    contMDiff_canonicalSpinor (IB := IB) (n := ∞) hJc hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
  have hun (y : B) : ‖𝔲[u] y‖ = 1 := by rw [norm_canonicalSpinor, hu₁]
  -- Taubes's splitting `χ = α u₀ + β`.
  have hα := ContMDiff.inner_canonicalSpinor hJc hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hχ
  have hβ := ContMDiff.sub_inner_canonicalSpinor_smul hJc hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hχ
  set α : B → ℂ := fun y ↦ ⟪𝔲[u] y, χ y⟫_ℂ
  set β : ∀ y, W⁺ y := fun y ↦ χ y - α y • 𝔲[u] y
  have hsp (y : B) : (α y).re • 𝔲[u] y + (α y).im • 𝐢 y (𝔲[u] y) + β y = χ y := by
    rw [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply]
    exact re_smul_add_im_smul_add_sub (α y) (χ y) (𝔲[u] y)
  have hsp' : (fun y ↦ (α y).re) • 𝔲[u] + (fun y ↦ (α y).im) • (fun y ↦ 𝐢 y (𝔲[u] y)) + β = χ :=
    funext hsp
  have hαβ (y : B) : ⟪𝔲[u] y, β y⟫ = 0 ∧ ⟪𝐢 y (𝔲[u] y), β y⟫ = 0 := by
    rw [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply]
    exact re_inner_sub_inner_smul_eq_zero (w := χ y) (hun y)
  have hαs (y : B) : (α y).re ^ 2 + (α y).im ^ 2 = ‖α y‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hvac := eq_zero_and_norm_eq_one_of_roughLaplacian_add_eq_zero (cov := ∇⁺[A']) (J := 𝐢)
    (R := zerothOrder hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hA.isConnectionForm) (u := 𝔲[u]) (β := β)
    (f := fun y ↦ (α y).re) (g := fun y ↦ (α y).im) (c₀ := c₀) (K := K) (K₁ := 4 * K) (c := c)
    (r := t ^ 2) θ _ (isCompatibleOrientation_orientation hj hF) hω
    (isMetricCompatible_connection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hA.isConnectionForm)
    contMDiff_smulIEquiv_bundle (funext (AssociatedBundle.hom_smulIEquiv_eq_zero _))
    (fun y a c ↦ by simp [inner_real_eq_re_inner ℂ, inner_smul_left, inner_smul_right])
    (fun y a ↦ by simp [smul_smul]) hus hun (fun y ↦ by simp [zerothOrder, smul_comm Complex.I])
    (roughLaplacian_canonicalSpinor_add_eq_zero hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hA hW he
      hω) hc₀ (fun y ↦ norm_zerothOrder_le hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hA.isConnectionForm
        (hK y).1 (hK y).2) hc hcE hr8 hcr (by positivity) hrK
    (Complex.reCLM.contDiff.contMDiff.comp hα) (Complex.imCLM.contDiff.contMDiff.comp hα) hβ
    (fun y ↦ (hαβ y).1) (fun y ↦ (hαβ y).2)
    (fun y ↦ (hαs y).trans_le (norm_inner_sq_le (hun y) (norm_sq_le_of_isSolution hj hJ₀ hF e h₀ h₂
      o hQ b ρ hρ hW hA.isConnectionForm hA₁ ht hK₀ hK hχ hD hcurv y)))
    (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) x
  · exact ⟨sub_eq_zero.1 hvac.1, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      ((hαs x).symm.trans hvac.2.1), hvac.2.2⟩
  · rw [hsp', hsp]
    exact roughLaplacian_add_eq_zero_of_isSolution hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hA hW he
      θ ht hχ hA₁ hD (hcurv y)
  · exact norm_covariantDBar_le hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hA hW he hω θ hα hβ
      (fun y ↦ re_smul_add_im_smul_add_sub (α y) (χ y) (𝔲[u] y))
      ((smul_eq_zero.1 ((SpinCStructure.halfSpinorDiracOperator_const_smul _ _ _ _ _ _ t
        ((hχ y).mdifferentiableAt (by simp))).symm.trans (hD y))).resolve_left ht.ne')
  · rw [hαs]
    exact inner_kahlerTwoForm_neg_mextDeriv_div_two_eq hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW
      he hA.isConnectionForm θ ht hA₁ (hcurv y)

omit [IB.Boundaryless] in
include hJV hu hA in
/-- On a compact manifold `∇_{A₀} u₀` is bounded. -/
private theorem exists_norm_covariantDerivative_canonicalSpinor_le [CompactSpace B] :
    ∃ c₀, ∀ x, ‖∇⁺[A'] 𝔲[u] x‖ ≤ c₀ := by
  have := contMDiffCovariantDerivative_connection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs)
    hA.isConnectionForm
  exact CovariantDerivative.exists_norm_covariantDerivative_le _
    (contMDiff_canonicalSpinor (IB := IB) (n := ∞) _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu)

include hJV hu hu₁ hA hW he in
/-- A solution `(A₀ + 2 i θ, t χ)` at large `t²` is a gauge transform of `(A₀, t u₀)`. -/
private theorem exists_gauge_of_isSolution [CompactSpace B]
    (hω : (j.kahlerTwoForm hj).IsClosed) (θ : SmoothForm IB B ℝ 1) {t K c₀ c : ℝ} (ht : 0 < t)
    (hK₀ : 0 ≤ K)
    (hK : ∀ x : B, ‖F♯[hA.isConnectionForm, x]‖ ≤ K ∧
      |(leviCivitaConnection IB B).scalarCurvature x| ≤ K)
    (hc₀ : ∀ x, ‖∇⁺[A'] 𝔲[u] x‖ ≤ c₀) (hc : 4 * finrank ℝ EB * c₀ + K ≤ c)
    (hcE : finrank ℝ EB ≤ c) (hr8 : 8 ≤ t ^ 2) (hcr : 16 * c ≤ t ^ 2)
    (hrK : 2 * c ^ 2 * (16 * c ^ 2 + 4 * K) ≤ t ^ 2) {χ : ∀ y, W⁺ y}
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
    hu hu₁ hA hW he hω θ ht hK₀ hK hc₀ hc hcE hr8 hcr hrK hχ hA₁ hD hcurv
  -- The coefficient `α = ⟪u₀, χ⟫` is the gauge transformation.
  obtain ⟨v, hv, hθv⟩ := exists_eq_coe_and_neg_two_smul_circleLogDeriv_eq
    (ContMDiff.inner_canonicalSpinor _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hχ)
    (fun x ↦ (hvac x).2.1) θ (fun x ↦ (hvac x).2.2)
  exact ⟨v, hθv, fun x ↦ (hvac x).1.trans (by rw [hv])⟩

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
`selfDualPart_circleCurvature_eq_quadraticTwoForm_canonicalSpinor_add`. -/
theorem IsCanonicalConnection.exists_forall_ge_exists_gauge_eq [CompactSpace B]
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
  obtain ⟨K, hK₀, hK⟩ := exists_norm_curvature_le hj hJ₀ hF e h₀ h₂ hA.isConnectionForm
  obtain ⟨c₀, hc₀⟩ :=
    exists_norm_covariantDerivative_canonicalSpinor_le hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hA
  set c : ℝ := max (4 * finrank ℝ EB * c₀ + K) (finrank ℝ EB)
  refine ⟨max (max 8 (16 * c)) (2 * c ^ 2 * (16 * c ^ 2 + 4 * K)),
    fun r hr A₁ hA₁ ψ hψ hD hcurv ↦ ?_⟩
  obtain ⟨⟨hr8, hcr⟩, hrK⟩ := (max_le_iff.trans (and_congr_left' max_le_iff)).1 hr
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
    he hω θ ht hK₀ hK hc₀ (le_max_left _ _) (le_max_right _ _) hr8 hcr hrK hχ hA₁ hD hcurv
  refine ⟨v, by rw [hθv], fun x ↦ ?_⟩
  rw [Real.sqrt_sq ht.le, smul_comm, ← hv, Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

end TauCeti.OrthonormalFrameBundle
