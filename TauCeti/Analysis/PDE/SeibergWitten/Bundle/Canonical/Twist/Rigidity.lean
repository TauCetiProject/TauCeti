/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Twist
public import TauCeti.Geometry.Manifold.SmoothSingular.Area
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.LargeParameter
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Twist
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.Label
import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.PoincareDual
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine.Circle
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Twist

/-!
# Large-parameter solutions on `s_ω ⊗ E` for a label of nonpositive area

Let `(X, g, j)` be a closed connected Riemannian four-manifold with an orthogonal almost complex
structure whose Kähler form `ω` is closed, `s_ω` its canonical `Spinᶜ` structure, `u₀` the canonical
spinor and `A₀` Taubes's canonical connection
(`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection`). For a circle bundle `L` with Hermitian
line `E = L ×_{U(1)} ℂ`, Taubes studies the Seiberg–Witten equations

`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η_r`, `η_r = F_{A₀}⁺ - (r / 4) ω`

on the twist `s_ω ⊗ E`. This file proves that at large `r` a label `E` with `∫_{PD(c₁(E))} ω ≤ 0`
has no solution except the vacuum, and the vacuum exists only for `c₁(E) = 0`: there is `r₀`,
independent of `E`, such that for `r ≥ r₀` every smooth solution is `A = A₀ + 2 a`,
`ψ = √r (u₀ ⊗ α)` with `|α| = 1` and `∇_a α = 0`
(`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
`exists_forall_ge_eq_vacuum_twist_of_areaHom_nonpos`). In particular `α` trivializes `E`. So there
are no solutions when `c₁(E) ≠ 0` has nonpositive area, and none when `c₁(E)` is a nonzero torsion
class, on which `ω` vanishes. The torsion case is not visible to real cohomology: `c₁(E)` is the
integral class, and it vanishes because `α` is a nowhere zero section.

## The proof

Write `r = t²` and `ψ = t χ`. By `TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Twist`,
`A = A₀ + 2 a` and `χ = u₀ ⊗ α + β` with `P_α β = 0`, and the Dirac and curvature equations project
to `|∂bar_a α| ≤ |∇_A β|` and `⟪ω, -F_a⟫ / 2 = (r / 8) (1 - |α|² + |β|²)`. The other inputs are

* the Weitzenböck formula for `χ`,
  `∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + R χ = 0`, where `R = Scal / 4 + C(F_{A₀}) / 2` acts on
  the spinor factor of `W⁺(s_ω) ⊗ E` and satisfies `∇*∇u₀ + R u₀ = 0`;
* the maximum principle `|χ|² ≤ 1 + 4 K / r`, where `K` bounds `F_{A₀}` and the scalar curvature;
* the tensor product `W⁺(s_ω) × E → W⁺(s_ω ⊗ E)`, which is parallel for `∇_{A₀}`, `∇_a` and `∇_A`;
* the Chern–Weil formula `⟨[-F_a], [ω]⟩ = 2π ∫_{PD(c₁(E))} ω`.

They are the hypotheses of `TauCeti.SeibergWitten.eq_zero_and_norm_eq_one_of_parallelProduct`, which
gives `β = 0`, `|α| = 1` and `∇_a α = 0`. The threshold depends only on `K`, a bound for `∇_{A₀} u₀`
and the dimension, so not on `E`.

For the trivial label, uniqueness up to gauge is
`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.exists_forall_ge_exists_gauge_eq`.

## Main results

* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_eq_vacuum_twist_of_areaHom_nonpos`: at large `r` a solution on a label of
  nonpositive area is the vacuum, and `c₁(E) = 0`.
* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_not_exists_solution_twist_of_areaHom_nonpos`: there is no solution if
  `c₁(E) ≠ 0` has nonpositive area.
* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_not_exists_solution_twist_of_isOfFinAddOrder`: there is no solution if
  `c₁(E)` is a nonzero torsion class.

## Smoothness assumptions

As in `TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Solution`, the principal bundle of `s_ω`
and its frame map `hs` are assumed smooth. Taubes's 1994 paper does not make these assumptions, and
the library does not yet prove them, although `j` is smooth here. The module docstring of
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Dirac` explains why.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822, Section 2.
* C. H. Taubes, *More constraints on symplectic forms from Seiberg–Witten invariants*, Math. Res.
  Lett. 2 (1995), 9–13.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and §2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace TensorProduct
  TauCeti.ModuleTopology Real

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelCanonicalTwistRigidity {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
    {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
    {b : OrthonormalBasis (Fin 4) ℝ V} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) :=
  InnerProductSpace.complexToReal

-- Cohomology with unit coefficients, in which Poincaré duality is stated, has the `ℤ`-linear
-- structure `ModuleCat.instLinear`; instance search would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

/-- The Poincaré dual in `H₂(X; ℤ)` of a class of `H²(X; ℤ)`, for the orientation `o` of `X`. -/
local notation "PD[" hE ", " o "](" u ")" =>
  HomologicalOrientation.secondPoincareDualEquiv
    (Manifold.Orientation.toHomologicalOrientation hE o) hE rfl
      (TopCat.uliftIntegralCohomologyEquiv (TopCat.of _) 2 u)

/-- The first Chern class `c₁(E)` of the Hermitian line `E = L ×_{U(1)} ℂ`. -/
local notation "c₁E[" L "]" =>
  lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)

/-! ### The tensor product as a parallel bilinear map -/

namespace TauCeti.SpinCStructure

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  {s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  {L : B → Type} [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCanonicalTwistRigidity :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

variable (s L) in
/-- The tensor product `(φ, z) ↦ φ ⊗ z` as a real bilinear map from `W⁺(s) × E` to the positive
half-spinors of the twist. -/
private def twistTmul (x : B) :
    s.halfSpinorBundle o hQ b ρ hρ 1 x →ₗ[ℝ] AssociatedBundle Circle L ℂ x →ₗ[ℝ]
      (s.twist L).halfSpinorBundle o hQ b ρ hρ 1 x :=
  LinearMap.mk₂ ℝ (fun φ z ↦ (s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 x).symm (φ ⊗ₜ[ℂ] z))
    (fun φ φ' z ↦ by rw [TensorProduct.add_tmul, map_add])
    (fun c φ z ↦ by
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), ← TensorProduct.smul_tmul',
        _root_.map_smul])
    (fun φ z z' ↦ by rw [TensorProduct.tmul_add, map_add])
    (fun c φ z ↦ by
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), TensorProduct.tmul_smul, _root_.map_smul])

omit [FiniteDimensional ℝ EB] [T2Space B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)] in
private theorem twistTmul_apply (x : B) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x)
    (z : AssociatedBundle Circle L ℂ x) :
    twistTmul s L o hQ b ρ hρ x φ z =
      (s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 x).symm (φ ⊗ₜ[ℂ] z) :=
  LinearMap.mk₂_apply ..

/-- **The curvature term of a twist acts on the spinor factor**: `R_G (φ ⊗ z) = (R_G φ) ⊗ z` for
every two-vector `G`, as Clifford multiplication does. -/
private theorem weitzenbockTerm_twist_twistTmul (x : B) (G : ⋀[ℝ]^2 (TangentSpace IB x))
    (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) (z : AssociatedBundle Circle L ℂ x) :
    (s.twist L).weitzenbockTerm o hQ b ρ hρ x G (twistTmul s L o hQ b ρ hρ x φ z) =
      twistTmul s L o hQ b ρ hρ x (s.weitzenbockTerm o hQ b ρ hρ x G φ) z := by
  rw [weitzenbockTerm_apply, weitzenbockTerm_apply, map_add, LinearMap.add_apply, _root_.map_smul,
    _root_.map_smul, LinearMap.smul_apply, LinearMap.smul_apply, twistTmul_apply, twistTmul_apply,
    cliffordRestriction_twist_halfSpinorBundleTwistEquiv_symm_tmul]

variable [SigmaCompactSpace B] [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A₀ : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  {a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1}

/-- The Levi-Civita connection form on the orthonormal frames, abbreviated in this file. -/
local notation "fr" => CovariantDerivative.orthonormalFrameConnectionForm
  (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection IB B)
    (isMetricCompatible_leviCivitaConnection IB)

/-- The determinant connection `A + 2 a` of the twist, abbreviated in this file. -/
local notation "tw(" A ", " a ")" => SpinCStructure.detConnectionForm
  (SpinCStructure.twist _ _)
  (SpinCStructure.twistConnectionForm _ (SpinCStructure.connectionForm _ hs fr A) a)

/-- **The Leibniz rule for `φ ⊗ σ`** and the `Spinᶜ` connection of `A₀ + 2 a` on the twist, over the
Levi-Civita connection. -/
private theorem covariantDerivative_twistTmul (hA₀ : IsConnectionForm A₀) (ha : IsConnectionForm a)
    {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} {σ : ∀ y, AssociatedBundle Circle L ℂ y}
    (hφ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (φ y)))
    (hσ : ContMDiff IB (IB.prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (σ y))) (x : B)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
        ((s.twist L).connectionForm (contMDiff_fiberwiseMap_frameFiber_twist L hs) fr tw(A₀, a))
        (fun y ↦ twistTmul s L o hQ b ρ hρ y (φ y) (σ y)) x v =
      twistTmul s L o hQ b ρ hρ x (AssociatedBundle.covariantDerivative
          (F := o.HalfSpinModel hQ b ρ hρ 1) (s.connectionForm hs fr A₀) φ x v) (σ x) +
        twistTmul s L o hQ b ρ hρ x (φ x)
          (AssociatedBundle.covariantDerivative (F := ℂ) a σ x v) := by
  have hfr := CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm
    (V := EuclideanSpace ℝ (Fin 4)) (E := fun x : B ↦ TangentSpace IB x)
    (leviCivitaConnection IB B) (isMetricCompatible_leviCivitaConnection IB)
  simp only [twistTmul_apply]
  rw [← twistConnectionForm_connectionForm ha hs hfr hA₀, ← map_add]
  exact covariantDerivative_halfSpinorBundleTwistEquiv_symm_tmul o hQ b ρ hρ 1
    (s.isConnectionForm_connectionForm hs _ A₀ hfr hA₀) ha ((hφ x).mdifferentiableAt (by simp))
    ((hσ x).mdifferentiableAt (by simp)) v

end TauCeti.SpinCStructure

/-! ### Solutions on the twist of the canonical `Spinᶜ` structure -/

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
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
local instance finiteDimensionalCanonicalTwistRigidityModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance factFinrankTangentSpaceCanonicalTwistRigidity (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The canonical `Spinᶜ` structure of `(B, j)`, abbreviated in this file. -/
local notation "𝔰" => (canonicalSpinCStructure (F := EB) (E := fun x : B ↦ TangentSpace IB x)
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ :
    SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- The canonical spinor field `u₀`, abbreviated in this file. -/
local notation "𝔲[" u "]" => canonicalSpinor
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂
  o hQ b ρ hρ u

variable {u : o.HalfSpinModel hQ b ρ hρ 1}
  {L : B → Type} [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- The tensor product `φ ⊗ z` in `W⁺(s_ω ⊗ E)`, as a real bilinear map. -/
local notation "𝔱[" L ", " x "]" => SpinCStructure.twistTmul 𝔰 L o hQ b ρ hρ x

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  (hu₁ : ‖u‖ = 1)
  (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (he : (e.map b.repr.symm).toBasis.orientation = o)

omit [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)] in
include hJV hu hu₁ hW he in
/-- `P_α` fixes `u₀ ⊗ E`. -/
private theorem cliffordProjection_twistTmul_canonicalSpinor (x : B)
    (z : AssociatedBundle Circle L ℂ x) :
    SpinCStructure.cliffordProjection o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
      (j.almostComplexStructureAt x).kahlerForm (𝔱[L, x] (𝔲[u] x) z) = 𝔱[L, x] (𝔲[u] x) z := by
  rw [SpinCStructure.twistTmul_apply]
  exact cliffordProjection_twist_kahlerForm_canonicalSpinor_tmul _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ L
    hJV hu hu₁ (fun v ↦ by simp) (hodgeStar_kahlerForm_model e h₀ h₂ o b hJV he) hW z

omit [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)] in
include hJV hu hu₁ hW he in
/-- The kernel of `P_α` is orthogonal to `u₀ ⊗ E`. -/
private theorem inner_twistTmul_canonicalSpinor_eq_zero {x : B}
    (z : AssociatedBundle Circle L ℂ x)
    {β : SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) x}
    (hβ : SpinCStructure.cliffordProjection o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
      (j.almostComplexStructureAt x).kahlerForm β = 0) :
    ⟪𝔱[L, x] (𝔲[u] x) z, β⟫ = 0 := by
  have hP := SpinCStructure.isSelfAdjoint_cliffordProjection (o := o) (hQ := hQ) (b := b) (ρ := ρ)
    (hρ := hρ) (SpinCStructure.twist L 𝔰) (j.almostComplexStructureAt x).kahlerForm
  rw [inner_real_eq_re_inner ℂ, ← cliffordProjection_twistTmul_canonicalSpinor hj hJ₀ hF e h₀ h₂ o
    hQ b ρ hρ hJV hu hu₁ hW he, ← hP.adjoint_eq, ContinuousLinearMap.adjoint_inner_left, hβ,
    inner_zero_right, map_zero]

variable [T2Space B] [CompactSpace B] [IB.Boundaryless]
  [ContMDiffFiberBundle ∞ SpinC
    (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P IB IC]
  {hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal)
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).frameFiber)}
  {A₀ : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}
  [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)]
  {a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1}
  (hA₀ : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u hs A₀)

/-- The Levi-Civita connection form on the orthonormal frames, abbreviated in this file. -/
local notation "fr" => CovariantDerivative.orthonormalFrameConnectionForm
  (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection IB B)
    (isMetricCompatible_leviCivitaConnection IB)

/-- The determinant connection `A + 2 a` of the twist, abbreviated in this file. -/
local notation "tw(" A ", " a ")" => SpinCStructure.detConnectionForm
  (SpinCStructure.twist _ _)
  (SpinCStructure.twistConnectionForm _ (SpinCStructure.connectionForm _ hs fr A) a)

/-- The chiral Dirac operator `D_A⁺` of the twist by `L`, over the Levi-Civita connection. -/
local notation "Dᴸ[" L ", " A "]" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ
  (SpinCStructure.twist L 𝔰) (SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L hs) A
  (leviCivitaConnection IB B) rfl (isMetricCompatible_leviCivitaConnection IB)

/-- The `Spinᶜ` connection `∇_A` on the positive half-spinors of the canonical structure. -/
local notation "∇⁺[" A "]" => AssociatedBundle.covariantDerivative
  (F := Orientation.HalfSpinModel o hQ b ρ hρ 1) (SpinCStructure.connectionForm 𝔰 hs fr A)

/-- The `Spinᶜ` connection `∇_A` on the positive half-spinors of the twist, over the Levi-Civita
connection. -/
local notation "∇ᴸ[" L ", " A "]" => AssociatedBundle.covariantDerivative
  (F := Orientation.HalfSpinModel o hQ b ρ hρ 1)
  (SpinCStructure.connectionForm (SpinCStructure.twist L 𝔰)
    (SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L hs) fr A)

/-- The Hodge star of two-vectors of the tangent space at `x`, for the orientation induced by the
canonical `Spinᶜ` structure. -/
local notation "⋆[" x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace IB x))

/-- The Hodge star for the orientation induced by the twist. -/
local notation "⋆ᴸ[" L ", " x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation
    (SpinCStructure.twist L 𝔰 : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace IB x))

/-- The curvature two-form `F` of a circle connection at `x`, `F_A = i F`, as a two-vector. -/
local notation "F♯[" hA ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (IsConnectionForm.circleCurvature hA) x)

omit [IB.Boundaryless] in
/-- The `Spinᶜ` connection on `W⁺` of a connection form is smooth. -/
private theorem contMDiffCovariantDerivative_connection (hA₀ : IsConnectionForm A₀) :
    CovariantDerivative.ContMDiffCovariantDerivative (∇⁺[A₀]) ∞ :=
  AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) (SpinCStructure.isConnectionForm_connectionForm 𝔰 hs _ A₀
      (by apply CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm) hA₀) ⊤

variable {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
    (SpinCStructure.twist L
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂)).P))
    (EuclideanSpace ℝ (Fin 1)) 1}

omit [IB.Boundaryless] in
/-- The `Spinᶜ` connection form of the twist is a connection form. -/
private theorem isConnectionForm_twistConnection (hA : IsConnectionForm A) :
    IsConnectionForm (SpinCStructure.connectionForm (SpinCStructure.twist L 𝔰)
      (SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L hs) fr A) :=
  SpinCStructure.isConnectionForm_connectionForm _ _ _ A
    (by apply CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm) hA

omit [IB.Boundaryless] in
/-- The `Spinᶜ` connection on `W⁺` of the twist is smooth. -/
private theorem contMDiffCovariantDerivative_twistConnection (hA : IsConnectionForm A) :
    CovariantDerivative.ContMDiffCovariantDerivative (∇ᴸ[L, A]) ∞ :=
  AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1)
    (isConnectionForm_twistConnection hj hJ₀ hF e h₀ h₂ (hs := hs) hA) ⊤

omit [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)] in
include hJV hu hu₁ hA₀ hW he in
/-- **The canonical spinor cancels its curvature term on the twist**:
`(∇*∇u₀) ⊗ z + R (u₀ ⊗ z) = 0` for the curvature term `R` of `A₀`, because `D⁺_{A₀} u₀ = 0`. -/
private theorem twistTmul_roughLaplacian_canonicalSpinor_add (hω : (j.kahlerTwoForm hj).IsClosed)
    (x : B) (z : AssociatedBundle Circle L ℂ x) :
    haveI := contMDiffCovariantDerivative_connection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs)
      hA₀.isConnectionForm
    𝔱[L, x] ((∇⁺[A₀]).roughLaplacian (leviCivitaConnection IB B) 𝔲[u] x) z +
      SpinCStructure.weitzenbockTerm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
        F♯[hA₀.isConnectionForm, x] (𝔱[L, x] (𝔲[u] x) z) = 0 := by
  have h := SpinCStructure.roughLaplacian_add_weitzenbockTerm_eq_zero 𝔰 hs hW hA₀.isConnectionForm
    (contMDiff_canonicalSpinor (IB := IB) (n := ∞) _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu)
    (hA₀.halfSpinorDiracOperator_canonicalSpinor_eq_zero hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁
      hW he hω) x
  rw [SpinCStructure.weitzenbockTerm_twist_twistTmul, ← LinearMap.add_apply, ← map_add, h, map_zero,
    LinearMap.zero_apply]

omit [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)] [T2Space B]
  [CompactSpace B] in
/-- Taubes's curvature equation on the twist, with the Hodge star of the orientation induced by the
twist, which is that of `s_ω`. -/
private theorem selfDualPart_twist_eq (hA₀ : IsConnectionForm A₀) (hA : IsConnectionForm A)
    {r : ℝ} {x : B}
    {ψ : SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) x}
    (hcurv : (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆[x] F♯[hA, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x ψ +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀ r x) :
    (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆ᴸ[L, x] F♯[hA, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x ψ +
        ((2 : ℝ)⁻¹ • (F♯[hA₀, x] + ⋆ᴸ[L, x] F♯[hA₀, x]) -
          (r / 4) • (j.almostComplexStructureAt x).kahlerForm) := by
  rw [canonicalPerturbation_def] at hcurv
  rwa [SpinCStructure.fiberOrientation_twist]

include hJV hu hu₁ hW he in
/-- **The vector equation on the twist** of a solution `(A, t χ)` with `χ = u₀ ⊗ z + β` at `x`:
`∇*∇χ + (t² / 4) (|χ|² - 1) χ + (t² / 2) β + R χ = 0` for the curvature term `R` of `A₀`. -/
private theorem roughLaplacian_add_eq_zero_of_isSolution_twist (hA₀ : IsConnectionForm A₀)
    (hA : IsConnectionForm A) {t : ℝ} (ht : t ≠ 0)
    {χ : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (χ y)))
    (hD : ∀ y, Dᴸ[L, A] (t • χ) y = 0) {x : B} {z : AssociatedBundle Circle L ℂ x}
    {β : SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) x}
    (hχx : χ x = 𝔱[L, x] (𝔲[u] x) z + β)
    (hβ : SpinCStructure.cliffordProjection o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
      (j.almostComplexStructureAt x).kahlerForm β = 0)
    (hcurv : (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆[x] F♯[hA, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x (t • χ x) +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀ (t ^ 2) x) :
    haveI := contMDiffCovariantDerivative_twistConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs)
      hA
    (∇ᴸ[L, A]).roughLaplacian (leviCivitaConnection IB B) χ x +
      (t ^ 2 / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (t ^ 2 / 2) • β +
        SpinCStructure.weitzenbockTerm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x F♯[hA₀, x] (χ x) =
          0 := by
  have h := SpinCStructure.roughLaplacian_add_weitzenbockTerm_eq_zero_of_selfDualPart_eq
    (SpinCStructure.twist L 𝔰) (SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L hs) hW hA
    ht hχ hD (selfDualPart_twist_eq hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hA₀ hA hcurv)
  have hP : SpinCStructure.cliffordProjection o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
      (j.almostComplexStructureAt x).kahlerForm (χ x) = 𝔱[L, x] (𝔲[u] x) z := by
    rw [hχx, map_add, cliffordProjection_twistTmul_canonicalSpinor hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ
      hJV hu hu₁ hW he, hβ]
    exact add_zero _
  rw [hP, show χ x - 𝔱[L, x] (𝔲[u] x) z = β from sub_eq_iff_eq_add'.2 hχx] at h
  exact h

include hJV hu hu₁ hW he in
/-- **The maximum principle on the twist**: for a solution `(A, t χ)` with `χ = u₀ ⊗ z + β` at `x`,
`|z|² ≤ |χ|² ≤ 1 + 4 K / t²`. -/
private theorem norm_sq_le_one_add_of_isSolution_twist (hA₀ : IsConnectionForm A₀)
    (hA : IsConnectionForm A) {t K : ℝ} (ht : t ≠ 0)
    (hK : ∀ x : B, ‖F♯[hA₀, x]‖ ≤ K ∧ |(leviCivitaConnection IB B).scalarCurvature x| ≤ K)
    {χ : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (χ y)))
    (hD : ∀ y, Dᴸ[L, A] (t • χ) y = 0)
    (hcurv : ∀ x, (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆[x] F♯[hA, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x (t • χ x) +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀ (t ^ 2) x)
    {x : B} {z : AssociatedBundle Circle L ℂ x}
    {β : SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) x}
    (hχx : χ x = 𝔱[L, x] (𝔲[u] x) z + β)
    (hβ : SpinCStructure.cliffordProjection o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
      (j.almostComplexStructureAt x).kahlerForm β = 0) :
    ‖z‖ ^ 2 ≤ 1 + 4 * K / t ^ 2 := by
  refine le_trans ?_ (SpinCStructure.norm_sq_le_one_add_of_selfDualPart_eq
    (SpinCStructure.twist L 𝔰) (SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L hs) hW hA
    ht hχ hD
    (fun y ↦ norm_kahlerForm_sq_eq_two (J := j.tangentLinearIsometryEquiv hj) hF fun v ↦ by simp) hK
    (fun y ↦ selfDualPart_twist_eq hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hA₀ hA (hcurv y)) x)
  rw [hχx, norm_add_sq_real, inner_twistTmul_canonicalSpinor_eq_zero hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ
    hJV hu hu₁ hW he z hβ, SpinCStructure.twistTmul_apply,
    SpinCStructure.norm_halfSpinorBundleTwistEquiv_symm_tmul, norm_canonicalSpinor, hu₁]
  linarith [sq_nonneg ‖β‖]

variable [ConnectedSpace B] [ChartedSpace EB B]

omit [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] in
/-- **The area of a label by Chern–Weil**: `⟨[-F_a], [σ]⟩ = 2π ∫_{PD(c₁(E))} σ` for a connection `a`
on `L` with curvature `i F_a`. -/
private theorem poincarePairing_neg_circleCurvature_eq (hE : finrank ℝ EB = 3 + 1)
    (oX : Manifold.Orientation IB B (Fin (2 + 2))) (ha : IsConnectionForm a)
    (σ : closedForms IB B 2) (hσ : σ.val ∈ compactlySupportedClosedForms IB B 2)
    (hG : -ha.circleCurvature ∈ closedForms IB B 2) :
    poincarePairing IB B oX (deRhamCohomology.mk IB 2 ⟨_, hG⟩)
        (compactlySupportedDeRhamCohomology.mk IB 2 ⟨σ.val, hσ⟩) =
      2 * π * areaHom σ PD[hE, oX](c₁E[L]) := by
  have h := ha.integralTopForm_wedge_circleCurvature_eq_neg_mul_areaHom hE oX σ
  rw [← SmoothForm.coe_wedge, ← SmoothForm.integralTopFormₗ_apply] at h
  rw [poincarePairing_mk, ← SmoothForm.coe_wedge, ← SmoothForm.integralTopFormₗ_apply, map_neg,
    LinearMap.neg_apply, map_neg]
  exact neg_eq_iff_eq_neg.2 h

include hJV hu hu₁ hA₀ hW he in
/-- **Rigidity of the projected equations** at large `t²` on a label `E` of nonpositive area: if
`(A₀ + 2 a, t χ)` is a solution and `χ = u₀ ⊗ α + β` satisfies the projected equations, then
`β = 0`, `|α| = 1` and `∇_a α = 0`. -/
private theorem eq_zero_and_norm_eq_one_of_isSolution_twist
    (hω : (j.kahlerTwoForm hj).IsClosed) {oX : Manifold.Orientation IB B (Fin (2 + 2))}
    (hjo : j.IsCompatibleOrientation oX)
    (harea : areaHom ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩ PD[hF, oX](c₁E[L]) ≤ 0)
    {t K c₀ c : ℝ} (ht : 0 < t)
    (hK : ∀ x : B, ‖F♯[hA₀.isConnectionForm, x]‖ ≤ K ∧
      |(leviCivitaConnection IB B).scalarCurvature x| ≤ K)
    (hc₀ : ∀ x, ‖∇⁺[A₀] 𝔲[u] x‖ ≤ c₀) (hc : 2 * finrank ℝ EB * c₀ + K ≤ c)
    (hcE : finrank ℝ EB ≤ c) (hrK : 2 * c ^ 2 * (16 * c ^ 2 + 4 * K) ≤ t ^ 2)
    (ha : IsConnectionForm a) (hA : IsConnectionForm tw(A₀, a))
    {χ : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (χ y)))
    (hD : ∀ y, Dᴸ[L, tw(A₀, a)] (t • χ) y = 0)
    (hcurv : ∀ x, (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆[x] F♯[hA, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x (t • χ x) +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀.isConnectionForm (t ^ 2) x)
    {α : ∀ y, AssociatedBundle Circle L ℂ y}
    {β : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y}
    (hα : ContMDiff IB (IB.prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (α y)))
    (hβ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (β y)))
    (hsp : ∀ y, χ y = 𝔱[L, y] (𝔲[u] y) (α y) + β y)
    (hPβ : ∀ x, SpinCStructure.cliffordProjection o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
      (j.almostComplexStructureAt x).kahlerForm (β x) = 0)
    (hdbar : ∀ x, ‖(AssociatedBundle.covariantDerivative (F := ℂ) a).covariantDBar
        (fun y ↦ ContinuousLinearEquiv.toContinuousLinearMap
          (Complex.smulIEquiv (AssociatedBundle Circle L ℂ y))) j α x‖ ≤
      √((∇ᴸ[L, tw(A₀, a)]).innerCovariantDerivative β β x))
    (hω' : ∀ x, ⟪(j.almostComplexStructureAt x).kahlerForm, -F♯[ha, x]⟫_ℝ / 2 =
      t ^ 2 / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2)) (x : B) :
    β x = 0 ∧ ‖α x‖ = 1 ∧ AssociatedBundle.covariantDerivative (F := ℂ) a α x = 0 := by
  have := contMDiffCovariantDerivative_connection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs)
    hA₀.isConnectionForm
  have := contMDiffCovariantDerivative_twistConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs) hA
  have : ContMDiffVectorBundle ∞ ℂ (AssociatedBundle Circle L ℂ) IB :=
    AssociatedBundle.contMDiffVectorBundle (𝓡 1)
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative (F := ℂ) ha ⊤
  have hTn (x : B) (φ) (z : AssociatedBundle Circle L ℂ x) : ‖𝔱[L, x] φ z‖ = ‖φ‖ * ‖z‖ := by
    rw [SpinCStructure.twistTmul_apply, SpinCStructure.norm_halfSpinorBundleTwistEquiv_symm_tmul]
  refine eq_zero_and_norm_eq_one_of_parallelProduct (T := fun x ↦ 𝔱[L, x])
    (covS := ∇⁺[A₀]) (cov := ∇ᴸ[L, tw(A₀, a)]) (c₀ := c₀) (K := K) (K₁ := 4 * K) (c := c)
    (r := t ^ 2) (covL := AssociatedBundle.covariantDerivative (F := ℂ) a)
    (R := fun x ↦ SpinCStructure.weitzenbockTerm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x
      F♯[hA₀.isConnectionForm, x]) (u := 𝔲[u]) (α := α) (β := β)
    (fun hs' ht' x ↦ by
      simp only [SpinCStructure.twistTmul_apply]
      exact SpinCStructure.contMDiffAt_halfSpinorBundleTwistEquiv_symm_tmul o hQ b ρ hρ 1
        (hs' x) (ht' x))
    (fun hs' ht' ↦ SpinCStructure.covariantDerivative_twistTmul o hQ b ρ hρ hs hA₀.isConnectionForm
      ha hs' ht')
    (AssociatedBundle.isHermitianLine_covariantDerivative_circle ha) (G := -ha.circleCurvature)
    (by rw [AssociatedBundle.lineCurvatureForm_covariantDerivative_circle ha]; rfl) oX hjo hω
    (AssociatedBundle.isMetricCompatible_covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
      (isConnectionForm_twistConnection hj hJ₀ hF e h₀ h₂ (hs := hs) hA))
    (contMDiff_canonicalSpinor (IB := IB) (n := ∞) _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu) hα hβ
    (fun x φ z ↦ (hTn x φ z).le) (fun x z ↦ by rw [hTn, norm_canonicalSpinor, hu₁, one_mul])
    (fun x z ↦ inner_twistTmul_canonicalSpinor_eq_zero hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW
      he z (hPβ x)) hc₀
    (fun x ↦ SpinCStructure.norm_weitzenbockTerm_le o hQ b ρ hρ _ (hK x).1 (hK x).2) hc hcE
    (mul_nonneg zero_le_four ((abs_nonneg _).trans (hK (Classical.arbitrary B)).2)) hrK
    (fun x ↦ twistTmul_roughLaplacian_canonicalSpinor_add hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁
      hW he hA₀ hω x (α x))
    (fun x ↦ norm_sq_le_one_add_of_isSolution_twist hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW he
      (hs := hs) hA₀.isConnectionForm hA ht.ne' hK hχ hD hcurv (hsp x) (hPβ x))
    (fun x ↦ ?_) hdbar (fun x ↦ ?_)
    ((poincarePairing_neg_circleCurvature_eq hF oX ha ⟨_, hω.mem_closedForms⟩ _ _).trans_le
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) harea)) x
  · simp only [← hsp]
    exact roughLaplacian_add_eq_zero_of_isSolution_twist hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW
      he (hs := hs) hA₀.isConnectionForm hA ht.ne' hχ hD (hsp x) (hPβ x) (hcurv x)
  · rw [← hω' x, alternatingFormInner_apply,
      SmoothAlmostComplexStructure.alternatingFormEquiv_symm_kahlerTwoForm, Submodule.coe_neg,
      Pi.neg_apply, map_neg]

include hJV hu hu₁ hA₀ hW he in
/-- **Rigidity of a solution** `(A, t χ)` on `s_ω ⊗ E` at large `t²`, for a label `E` of
nonpositive area. -/
private theorem exists_eq_twistTmul_canonicalSpinor_of_isSolution_twist
    (hω : (j.kahlerTwoForm hj).IsClosed) {oX : Manifold.Orientation IB B (Fin (2 + 2))}
    (hjo : j.IsCompatibleOrientation oX)
    (harea : areaHom ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩ PD[hF, oX](c₁E[L]) ≤ 0)
    {t K c₀ c : ℝ} (ht : 0 < t)
    (hK : ∀ x : B, ‖F♯[hA₀.isConnectionForm, x]‖ ≤ K ∧
      |(leviCivitaConnection IB B).scalarCurvature x| ≤ K)
    (hc₀ : ∀ x, ‖∇⁺[A₀] 𝔲[u] x‖ ≤ c₀) (hc : 2 * finrank ℝ EB * c₀ + K ≤ c)
    (hcE : finrank ℝ EB ≤ c) (hrK : 2 * c ^ 2 * (16 * c ^ 2 + 4 * K) ≤ t ^ 2)
    (hA : IsConnectionForm A)
    {χ : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (χ y)))
    (hD : ∀ y, Dᴸ[L, A] (t • χ) y = 0)
    (hcurv : ∀ x, (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆[x] F♯[hA, x]) =
      SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x (t • χ x) +
        canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀.isConnectionForm (t ^ 2) x) :
    ∃ (a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1)
      (_ : IsConnectionForm a) (α : ∀ y, AssociatedBundle Circle L ℂ y),
      tw(A₀, a) = A ∧
      ContMDiff IB (IB.prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (α y)) ∧
      ∀ x, χ x = 𝔱[L, x] (𝔲[u] x) (α x) ∧ ‖α x‖ = 1 ∧
        AssociatedBundle.covariantDerivative (F := ℂ) a α x = 0 := by
  have hq (x : B) : ((√(t ^ 2) : ℝ) : ℂ) • χ x = t • χ x := by
    rw [Real.sqrt_sq ht.le, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  obtain ⟨a, ha, α, β, rfl, hα, hβ, h⟩ := hA₀.exists_projected_equations_twist hj hJ₀ hF e h₀ h₂ o
    hQ b ρ hρ hJV hu hu₁ hW he hω hA (sq_nonneg t) hχ (ζ := 0) (fun y ↦
      (smul_eq_zero.1 ((SpinCStructure.halfSpinorDiracOperator_const_smul _ _ _ _ _ _ t
        ((hχ y).mdifferentiableAt (by simp))).symm.trans (hD y))).resolve_left ht.ne')
    (fun x ↦ by rw [hq]; exact (hcurv x).trans (add_zero _).symm)
  have hsp (y : B) : χ y = 𝔱[L, y] (𝔲[u] y) (α y) + β y := by
    rw [SpinCStructure.twistTmul_apply]; exact (h y).1
  have key := eq_zero_and_norm_eq_one_of_isSolution_twist hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁
    hW he hA₀ hω hjo harea ht hK hc₀ hc hcE hrK ha hA hχ hD hcurv hα hβ hsp (fun x ↦ (h x).2.1)
    (fun x ↦ (h x).2.2.1) (fun x ↦ (h x).2.2.2.trans (by
      rw [Pi.zero_apply, inner_zero_right, zero_div, sub_zero]))
  exact ⟨a, ha, α, rfl, hα, fun x ↦ ⟨by rw [hsp x, (key x).1]; exact add_zero _, (key x).2⟩⟩

include hJV hu hu₁ hA₀ hW he in
/-- **On a label of nonpositive area the only large-parameter solution is the vacuum.** Let
`(X, g, j)` be a closed connected Riemannian four-manifold with an orthogonal almost complex
structure and closed Kähler form `ω`, oriented compatibly with `j`, and `A₀` the canonical
connection of its canonical `Spinᶜ` structure `s_ω`. There is `r₀ > 0` such that for every `r ≥ r₀`
and every Hermitian line `E = L ×_{U(1)} ℂ` with `∫_{PD(c₁(E))} ω ≤ 0`, a smooth solution
`(A, ψ)` of

`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η_r`, `η_r = F_{A₀}⁺ - (r / 4) ω`

on `s_ω ⊗ E` is `A = A₀ + 2 a`, `ψ = √r (u₀ ⊗ α)` for a connection `a` on `L` and a smooth section
`α` of `E` with `|α| = 1` and `∇_a α = 0`. In particular the integral class `c₁(E)` vanishes. The
threshold `r₀` does not depend on `E`.

The principal bundle of `s_ω` and its frame map are assumed smooth, which the library does not yet
prove; see the module docstring. -/
theorem IsCanonicalConnection.exists_forall_ge_eq_vacuum_twist_of_areaHom_nonpos
    (hω : (j.kahlerTwoForm hj).IsClosed) :
    ∃ r₀ > 0, ∀ r ≥ r₀, ∀ (oX : Manifold.Orientation IB B (Fin (2 + 2))),
      j.IsCompatibleOrientation oX →
      ∀ (L : B → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
        [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
        [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)],
      areaHom ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩ PD[hF, oX](c₁E[L]) ≤ 0 →
      ∀ (A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
          (SpinCStructure.twist L 𝔰).P)) (EuclideanSpace ℝ (Fin 1)) 1) (hA : IsConnectionForm A)
        (ψ : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y),
      ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) →
      (∀ x, Dᴸ[L, A] ψ x = 0) →
      (∀ x, (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆[x] F♯[hA, x]) =
        SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x (ψ x) +
          canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀.isConnectionForm r x) →
      c₁E[L] = 0 ∧
      ∃ (a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1)
        (_ : IsConnectionForm a) (α : ∀ y, AssociatedBundle Circle L ℂ y),
        tw(A₀, a) = A ∧
        ContMDiff IB (IB.prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (α y)) ∧
        ∀ x, ψ x = √r • (SpinCStructure.halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 𝔰 x).symm
            (𝔲[u] x ⊗ₜ[ℂ] α x) ∧ ‖α x‖ = 1 ∧
          AssociatedBundle.covariantDerivative (F := ℂ) a α x = 0 := by
  have := contMDiffCovariantDerivative_connection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ (hs := hs)
    hA₀.isConnectionForm
  obtain ⟨K, hK⟩ := hA₀.isConnectionForm.exists_norm_circleCurvature_le
  obtain ⟨c₀, hc₀⟩ := CovariantDerivative.exists_norm_covariantDerivative_le (∇⁺[A₀])
    (contMDiff_canonicalSpinor (IB := IB) (n := ∞) _ _ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu)
  set c : ℝ := max (2 * finrank ℝ EB * c₀ + K) (finrank ℝ EB)
  refine ⟨max 1 (2 * c ^ 2 * (16 * c ^ 2 + 4 * K)), by positivity,
    fun r hr oX hjo L _ _ _ _ _ _ harea A hA ψ hψ hD hcurv ↦ ?_⟩
  have hr₀ : 0 < r := one_pos.trans_le ((le_max_left _ _).trans hr)
  have ht : 0 < √r := Real.sqrt_pos.2 hr₀
  have hsm : √r • ((√r)⁻¹ • ψ) = ψ := smul_inv_smul₀ ht.ne' ψ
  obtain ⟨a, ha, α, haA, hα, h⟩ := exists_eq_twistTmul_canonicalSpinor_of_isSolution_twist hj hJ₀ hF
    e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW he hA₀ hω hjo harea ht hK hc₀ (le_max_left _ _)
    (le_max_right _ _) (by rw [Real.sq_sqrt hr₀.le]; exact (le_max_right _ _).trans hr) hA
    (χ := (√r)⁻¹ • ψ) (hψ.const_smul_section (a := (√r)⁻¹)) (by rwa [hsm])
    (fun x ↦ by
      rw [show √r • ((√r)⁻¹ • ψ) x = ψ x from congrFun hsm x, Real.sq_sqrt hr₀.le]; exact hcurv x)
  have hne (x : B) : α x ≠ 0 := fun h0 ↦
    one_ne_zero ((h x).2.1.symm.trans ((congrArg norm h0).trans
      (norm_zero (E := AssociatedBundle Circle L ℂ x))))
  refine ⟨?_, a, ha, α, haA, hα, fun x ↦ ⟨?_, (h x).2⟩⟩
  · rw [lineFirstChernClass_def]
    exact complexEulerClass_eq_zero_of_forall_ne_zero ℂ _ (finrank_self ℂ) hα.continuous hne
  · rw [← SpinCStructure.twistTmul_apply, ← (h x).1]
    exact (congrFun hsm x).symm

include hJV hu hu₁ hA₀ hW he in
/-- **No large-parameter solutions on a nontrivial label of nonpositive area.** In the setting of
`exists_forall_ge_eq_vacuum_twist_of_areaHom_nonpos`, there is `r₀ > 0`, independent of the label,
such that for `r ≥ r₀` the Seiberg–Witten equations on `s_ω ⊗ E` with Taubes's perturbation `η_r`
have no smooth solution if `∫_{PD(c₁(E))} ω ≤ 0` and `c₁(E) ≠ 0`.

The principal bundle of `s_ω` and its frame map are assumed smooth, which the library does not yet
prove; see the module docstring. -/
theorem IsCanonicalConnection.exists_forall_ge_not_exists_solution_twist_of_areaHom_nonpos
    (hω : (j.kahlerTwoForm hj).IsClosed) :
    ∃ r₀ > 0, ∀ r ≥ r₀, ∀ (oX : Manifold.Orientation IB B (Fin (2 + 2))),
      j.IsCompatibleOrientation oX →
      ∀ (L : B → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
        [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
        [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)],
      areaHom ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩ PD[hF, oX](c₁E[L]) ≤ 0 → c₁E[L] ≠ 0 →
      ¬ ∃ (A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
          (SpinCStructure.twist L 𝔰).P)) (EuclideanSpace ℝ (Fin 1)) 1) (hA : IsConnectionForm A)
        (ψ : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y),
        ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
          (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) ∧
        (∀ x, Dᴸ[L, A] ψ x = 0) ∧
        ∀ x, (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆[x] F♯[hA, x]) =
          SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x (ψ x) +
            canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀.isConnectionForm r x := by
  obtain ⟨r₀, hr₀, h⟩ := hA₀.exists_forall_ge_eq_vacuum_twist_of_areaHom_nonpos hj hJ₀ hF e h₀ h₂ o
    hQ b ρ hρ hJV hu hu₁ hW he hω
  refine ⟨r₀, hr₀, fun r hr oX hjo L _ _ _ _ _ _ harea hc hsol ↦ ?_⟩
  obtain ⟨A, hA, ψ, hψ, hD, hcurv⟩ := hsol
  exact hc (h r hr oX hjo L harea A hA ψ hψ hD hcurv).1

include hJV hu hu₁ hA₀ hW he in
/-- **No large-parameter solutions on a nonzero torsion label.** In the setting of
`exists_forall_ge_eq_vacuum_twist_of_areaHom_nonpos`, there is `r₀ > 0`, independent of the label,
such that for `r ≥ r₀` the Seiberg–Witten equations on `s_ω ⊗ E` with Taubes's perturbation `η_r`
have no smooth solution if `c₁(E)` is a nonzero torsion class of `H²(X; ℤ)`. Every real pairing of
such a class vanishes, as for the trivial label, which does have solutions.

The principal bundle of `s_ω` and its frame map are assumed smooth, which the library does not yet
prove; see the module docstring. -/
theorem IsCanonicalConnection.exists_forall_ge_not_exists_solution_twist_of_isOfFinAddOrder
    (hω : (j.kahlerTwoForm hj).IsClosed) :
    ∃ r₀ > 0, ∀ r ≥ r₀, ∀ (oX : Manifold.Orientation IB B (Fin (2 + 2))),
      j.IsCompatibleOrientation oX →
      ∀ (L : B → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
        [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
        [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)],
      IsOfFinAddOrder c₁E[L] → c₁E[L] ≠ 0 →
      ¬ ∃ (A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
          (SpinCStructure.twist L 𝔰).P)) (EuclideanSpace ℝ (Fin 1)) 1) (hA : IsConnectionForm A)
        (ψ : ∀ y, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 (SpinCStructure.twist L 𝔰) y),
        ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
          (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) ∧
        (∀ x, Dᴸ[L, A] ψ x = 0) ∧
        ∀ x, (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆[x] F♯[hA, x]) =
          SpinCStructure.quadraticTwoForm o hQ b ρ hρ (SpinCStructure.twist L 𝔰) x (ψ x) +
            canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA₀.isConnectionForm r x := by
  obtain ⟨r₀, hr₀, h⟩ := hA₀.exists_forall_ge_not_exists_solution_twist_of_areaHom_nonpos hj hJ₀
    hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW he hω
  refine ⟨r₀, hr₀, fun r hr oX hjo L _ _ _ _ _ _ hfin hc ↦ h r hr oX hjo L (le_of_eq ?_) hc⟩
  -- The area is additive with real values, so it vanishes on torsion classes.
  obtain ⟨n, hn, hn₀⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hfin
  refine (smul_eq_zero.1 (?_ : n • _ = (0 : ℝ))).resolve_left hn.ne'
  rw [← map_nsmul, ← map_nsmul, ← map_nsmul, hn₀, map_zero, map_zero, map_zero]

end TauCeti.OrthonormalFrameBundle
