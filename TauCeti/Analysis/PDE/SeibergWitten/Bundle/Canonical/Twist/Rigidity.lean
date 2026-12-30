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
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Twist.AreaBound
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.AreaBound
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine.Circle
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric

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

The energy of a solution `A = A₀ + 2 a`, `ψ = √r (u₀ ⊗ α + β)` at large `r` is bounded by the area
of the label (`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
`exists_forall_ge_energy_le_areaHom`):

`∫ |∇_a α|² + (r / 2) ∫ (1 - |α|²)² ≤ 4π ∫_{PD(c₁(E))} ω`,
`∫ |∇_A β|² + (r / 8) ∫ |β|² ≤ (C / r) ∫_{PD(c₁(E))} ω`.

If the area is nonpositive, both energies vanish, so `β = 0`, `|α| = 1` and `∇_a α = 0`. The
threshold is that of the energy bound, which does not depend on `E`.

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
  {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  (hu₁ : ‖u‖ = 1)
  (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (he : (e.map b.repr.symm).toBasis.orientation = o)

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
  (hA₀ : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u hs A₀)

/-- The Levi-Civita connection form on the orthonormal frames, abbreviated in this file. -/
local notation "fr" => CovariantDerivative.orthonormalFrameConnectionForm
  (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection IB B)
    (isMetricCompatible_leviCivitaConnection IB)

/-- The determinant connection `A + 2 a` of the twist, abbreviated in this file. -/
local notation "tw(" A ", " a ")" => SpinCStructure.detConnectionForm
  (SpinCStructure.twist _ _)
  (SpinCStructure.twistConnectionForm _ (SpinCStructure.connectionForm _ hs fr A) a)

/-- The `Spinᶜ` connection on `W⁺` of the twist by `L` and a connection form is smooth. -/
local notation "smooth∇ᴸ[" L ", " hA "]" =>
  SpinCStructure.contMDiffCovariantDerivative_connectionForm o hQ b ρ hρ 1
    (SpinCStructure.twist L 𝔰) (SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L hs) _ _
    (isMetricCompatible_leviCivitaConnection IB) hA

/-- The chiral Dirac operator `D_A⁺` of the twist by `L`, over the Levi-Civita connection. -/
local notation "Dᴸ[" L ", " A "]" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ
  (SpinCStructure.twist L 𝔰) (SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L hs) A
  (leviCivitaConnection IB B) rfl (isMetricCompatible_leviCivitaConnection IB)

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

/-- The curvature two-form `F` of a circle connection at `x`, `F_A = i F`, as a two-vector. -/
local notation "F♯[" hA ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (IsConnectionForm.circleCurvature hA) x)

variable [ConnectedSpace B] [ChartedSpace EB B]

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
  borelize B
  obtain ⟨C, hC, r₀, hr₀, h⟩ := hA₀.exists_forall_ge_energy_le_areaHom hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ
    hJV hu hu₁ hW he hω
  refine ⟨r₀, hr₀, fun r hr oX hjo L _ _ _ _ _ _ harea A hA ψ hψ hD hcurv ↦ ?_⟩
  have hr' : 0 < r := hr₀.trans_le hr
  obtain ⟨a, ha, α, β, haA, hα, hβ, hsp, h₁, h₂, -⟩ := h r hr oX hjo L A hA ψ hψ hD hcurv
  have := smooth∇ᴸ[L, hA]
  have : ContMDiffVectorBundle ∞ ℂ (AssociatedBundle Circle L ℂ) IB :=
    AssociatedBundle.contMDiffVectorBundle (𝓡 1)
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative (F := ℂ) ha ⊤
  have hvac := eq_zero_and_norm_eq_one_of_integral_innerCovariantDerivative_add_nonpos
    (covL := AssociatedBundle.covariantDerivative (F := ℂ) a) (cov := ∇ᴸ[L, A]) hr' hα hβ
    (h₁.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) harea))
    (h₂.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) harea))
  have hne (x : B) : α x ≠ 0 := fun h0 ↦
    one_ne_zero ((hvac x).2.1.symm.trans ((congrArg norm h0).trans
      (norm_zero (E := AssociatedBundle Circle L ℂ x))))
  refine ⟨?_, a, ha, α, haA, hα, fun x ↦ ⟨?_, (hvac x).2⟩⟩
  · rw [lineFirstChernClass_def]
    exact complexEulerClass_eq_zero_of_forall_ne_zero ℂ _ (finrank_self ℂ) hα.continuous hne
  · rw [(hsp x).1, (hvac x).1]
    exact congrArg (√r • ·) (add_zero _)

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
  -- The area is additive with values in the torsion-free group `ℝ`, so it vanishes on torsion
  -- classes.
  exact ((areaHom _).isOfFinAddOrder ((HomologicalOrientation.secondPoincareDualEquiv _ hF rfl
    ).toLinearMap.toAddMonoidHom.isOfFinAddOrder ((TopCat.uliftIntegralCohomologyEquiv _ 2
      ).toLinearMap.toAddMonoidHom.isOfFinAddOrder hfin))).eq_zero'

end TauCeti.OrthonormalFrameBundle
