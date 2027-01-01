/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Count
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Twist.Rigidity
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Perturbation
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count.Twist

/-!
# `SW = Gr` on labels of nonpositive area

Let `(X, g, j)` be a closed Riemannian four-manifold with an orthogonal almost complex structure
whose Kähler form `ω` is closed. Let `s_ω` be its canonical `Spinᶜ` structure and `A₀` Taubes's
canonical connection (`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection`). For a Hermitian line
`E`, Taubes's theorem `SW = Gr` compares two integers:

* the signed count of the gauge classes of solutions of the Seiberg–Witten equations of `s_ω ⊗ E`
  with perturbation `F_{A₀} - (r / 4) ω`, for large `r`
  (`TauCeti.SpinCStructure.canonicalMonopoleCount`);
* the weighted count of the embedded `j`-holomorphic curves in the class Poincaré dual to `c₁(E)`
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount`).

Both are taken here without point constraints. This file proves that they agree in the range where
the symplectic area of the label is not positive.

* If `c₁(E) = 0`, both counts are `1`. The line `E` is trivial, so `s_ω ⊗ E` is smoothly equivalent
  to `s_ω` and has the same count
  (`TauCeti.SpinCStructure.canonicalMonopoleCount_twist_eq_of_lineFirstChernClass_eq_zero`). For
  `s_ω` the canonical solution is the only one up to gauge and has sign `1`, and the empty
  configuration is the only one in the class `0`.
* If `c₁(E) ≠ 0` and `∫_{PD(c₁(E))} ω ≤ 0`, both counts are `0`, because there is nothing to count.
  The energy of a solution is bounded by the area of its label, which excludes solutions for large
  `r`, and a pseudoholomorphic curve has positive area. This includes the nonzero torsion classes,
  which have area zero.

The threshold for `r` does not depend on `E`. The counts are those for the metric `g` and the
perturbations of Taubes's ray; it is not proved here that they are invariants of `X`.

## Main results

* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_canonicalMonopoleCount_eq_taubesCount_zero`: the two counts agree for `s_ω`
  itself and the class `0`.
* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_isEmpty_monopoleModuli_twist_of_areaHom_nonpos`: for large `r` and every
  orientation compatible with `j`, the solution quotient of a label of nonpositive area with
  `c₁(E) ≠ 0` is empty. It holds on every compact manifold without boundary.
* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_canonicalMonopoleCount_twist_eq_taubesCount_of_areaHom_nonpos`: the two counts
  agree for every label of nonpositive area.

## References

* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* C. H. Taubes, *More constraints on symplectic forms from Seiberg–Witten invariants*, Math. Res.
  Lett. 2 (1995), 9–13.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)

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

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

/-! ### The solution quotient on a compact manifold -/

section General

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [CompactSpace B] [ChartedSpace EB B]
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
local instance finiteDimensionalCanonicalTwistModuliModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceCanonicalTwistModuli (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

variable {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}
  {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)

/-- The canonical `Spinᶜ` structure of `(B, j)`, abbreviated in this section. -/
local notation "𝔰" => (canonicalSpinCStructure (F := EB) (E := fun x : B ↦ TangentSpace IB x)
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ :
    SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- The frame map of the twist by `L` of the canonical `Spinᶜ` structure is smooth. -/
local notation "h𝔰ᴸ[" L "]" => SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L
  (SmoothAlmostComplexStructure.contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure _ hj hJ₀
    hF e h₀ h₂)

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelCanonicalTwistModuli {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) := InnerProductSpace.complexToReal

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCanonicalTwistModuli :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceCanonicalTwistModuli :
    IsContMDiffRiemannianBundle IB 1 EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

include hJV hu in
/-- **The solution quotient of a nontrivial label of nonpositive area is empty.** Let `(X, g, j)` be
a closed Riemannian four-manifold with an orthogonal almost complex structure whose Kähler form `ω`
is closed, with its canonical `Spinᶜ` structure `s_ω` and Taubes's canonical connection `A₀`. There
is `r₀ > 0` such that for all `r ≥ r₀`, every orientation of `X` compatible with `j` and every
Hermitian line `E = L ×_{U(1)} ℂ` with `c₁(E) ≠ 0` and `∫_{PD(c₁(E))} ω ≤ 0`, the Seiberg–Witten
equations of `s_ω ⊗ E` with perturbation `F_{A₀} - (r / 4) ω` have no solution. -/
theorem IsCanonicalConnection.exists_forall_ge_isEmpty_monopoleModuli_twist_of_areaHom_nonpos
    (hA : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u A') (hu₁ : ‖u‖ = 1)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hω : (j.kahlerTwoForm hj).IsClosed) :
    ∃ r₀ > (0 : ℝ), ∀ r ≥ r₀, ∀ (oX : Manifold.Orientation IB B (Fin (2 + 2))),
      j.IsCompatibleOrientation oX →
      ∀ (L : B → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
        [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
        [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)],
      areaHom ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩ PD[hF, oX](c₁E[L]) ≤ 0 → c₁E[L] ≠ 0 →
      IsEmpty (SpinCStructure.MonopoleModuli o hQ b ρ hρ h𝔰ᴸ[L]
        (isMetricCompatible_leviCivitaConnection (M := B) IB)
        (hA.isConnectionForm.circleCurvature - (r / 4) • j.kahlerTwoForm hj)) := by
  obtain ⟨r₀, hr₀, h⟩ := hA.exists_forall_ge_not_exists_solution_twist_of_areaHom_nonpos hj hJ₀
    hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW he hω
  refine ⟨r₀, hr₀, fun r hr oX hjo L _ _ _ _ _ _ harea hc ↦ ⟨fun m ↦ ?_⟩⟩
  obtain ⟨⟨c, hsol⟩, -⟩ := Quotient.exists_rep m
  obtain ⟨hcurv, hD⟩ := (isSolution_circleCurvature_sub_smul_kahlerTwoForm_iff hj hJ₀ hF e h₀ h₂
    o hQ b ρ hρ hJV he (fun x ↦ SpinCStructure.fiberOrientation_twist _ _ x) hA.isConnectionForm
      r).1 (SpinCStructure.mem_monopoleSolutions.1 hsol)
  exact h r hr oX hjo L harea hc
    ⟨_, c.connection.isConnectionForm, c.spinor, c.spinor.contMDiff, hD, hcurv⟩

end General

/-! ### The counts on a closed four-manifold -/

/-- The proof that `ℝⁿ` has dimension four, from the dimension `Fact`. -/
local notation "hF[" n "]" => Eq.trans
  (Eq.symm (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)))
  finrank_euclideanSpace_fin

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hj : ∀ x (v w : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), ⟪j x v, j x w⟫ = ⟪v, w⟫)
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalCanonicalTwistCountModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceCanonicalTwistCount (x : X) :
    Fact (finrank ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) = 4) :=
  ⟨(finrank_tangentSpace x).trans hF[n]⟩

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF[n] e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}
  {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)

/-- The canonical `Spinᶜ` structure of `(X, j)`, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF[n] e h₀ h₂

/-- The frame map of the canonical `Spinᶜ` structure is smooth. -/
local notation "h𝔰" =>
  SmoothAlmostComplexStructure.contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure _ hj hJ₀
    hF[n] e h₀ h₂

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelCanonicalTwistCount {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) := InnerProductSpace.complexToReal

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCanonicalTwistCount :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceCanonicalTwistCount :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The frame map of the twist by `L` of the canonical `Spinᶜ` structure is smooth. -/
local notation "h𝔰ᴸ[" L "]" => SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L h𝔰

include hJV hu in
/-- **`SW = Gr` for the trivial label.** Let `(X, g, j)` be a closed Riemannian four-manifold with
an orthogonal almost complex structure whose Kähler form `ω` is closed, with its canonical `Spinᶜ`
structure `s_ω` and Taubes's canonical connection `A₀`, oriented by `s_ω`. For all large `r` the
signed count of the solutions of the Seiberg–Witten equations of `s_ω` with perturbation
`F_{A₀} - (r / 4) ω` is Taubes's count of `j`-holomorphic curves in the class `0`, without point
constraints. Both are `1`. -/
theorem IsCanonicalConnection.exists_forall_ge_canonicalMonopoleCount_eq_taubesCount_zero
    (hA : IsCanonicalConnection hj hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ u A') (hu₁ : ‖u‖ = 1)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
    (hω : (j.kahlerTwoForm hj).IsClosed) {P : Type*} [IsEmpty P] (y : P → X) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀, SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰 hoX
      (isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure hj hJ₀ hF[n] e h₀ h₂ o b
        hJV he hoX)
      (hA.isConnectionForm.circleCurvature - (r / 4) • j.kahlerTwoForm hj) =
        j.taubesCount hF[n] y 0 := by
  obtain ⟨r₀, h⟩ := hA.exists_forall_ge_canonicalMonopoleCount_eq_one hj hJ₀ e h₀ h₂ o hQ b ρ hρ hJV
    hu hu₁ hW he hoX hω
  refine ⟨r₀, fun r hr ↦ (h r hr).trans ?_⟩
  exact (SmoothAlmostComplexStructure.taubesCount_zero_of_isEmpty
    (σ := ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩) (j.compatible_kahlerTwoForm hj).tames).symm

namespace IsCanonicalConnection

include hJV hu in
/-- **`SW = Gr` for the labels of nonpositive area.** Let `(X, g, j)` be a closed Riemannian
four-manifold with an orthogonal almost complex structure whose Kähler form `ω` is closed, with its
canonical `Spinᶜ` structure `s_ω` and Taubes's canonical connection `A₀`, oriented by `s_ω`. There
is `r₀` such that for all `r ≥ r₀` and every Hermitian line `E = L ×_{U(1)} ℂ` with
`∫_{PD(c₁(E))} ω ≤ 0`, the signed count of the solutions of the Seiberg–Witten equations of
`s_ω ⊗ E` with perturbation `F_{A₀} - (r / 4) ω` is Taubes's count of `j`-holomorphic curves in the
class `PD(c₁(E))`, without point constraints. Both are `1` if `c₁(E) = 0` and `0` otherwise.

The nonzero torsion classes `c₁(E)` are included, since they have area zero. The threshold `r₀` does
not depend on `E`. -/
theorem exists_forall_ge_canonicalMonopoleCount_twist_eq_taubesCount_of_areaHom_nonpos
    (hA : IsCanonicalConnection hj hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ u A') (hu₁ : ‖u‖ = 1)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
    (hω : (j.kahlerTwoForm hj).IsClosed) {P : Type*} [IsEmpty P] (y : P → X) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀,
      ∀ (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
        [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
        [ContMDiffFiberBundle ∞ Circle L 𝓘(ℝ, CoordinateSpace n) (𝓡 1)],
      areaHom ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩ PD[hF[n], oX](c₁E[L]) ≤ 0 →
      SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L]
          (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x))
          (isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure hj hJ₀ hF[n] e h₀ h₂
            o b hJV he hoX)
          (hA.isConnectionForm.circleCurvature - (r / 4) • j.kahlerTwoForm hj) =
        j.taubesCount hF[n] y PD[hF[n], oX](c₁E[L]) := by
  obtain ⟨r₁, -, h₁⟩ := hA.exists_forall_ge_isEmpty_monopoleModuli_twist_of_areaHom_nonpos hj hJ₀
    hF[n] e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW he hω
  obtain ⟨r₂, h₂'⟩ := hA.exists_forall_ge_canonicalMonopoleCount_eq_taubesCount_zero hj hJ₀ e h₀ h₂
    o hQ b ρ hρ hJV hu hu₁ hW he hoX hω y
  refine ⟨max r₁ r₂, fun r hr L _ _ _ _ _ _ harea ↦ ?_⟩
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.1 hr
  by_cases hc : c₁E[L] = 0
  · rw [SpinCStructure.canonicalMonopoleCount_twist_eq_of_lineFirstChernClass_eq_zero o hQ b ρ hρ h𝔰
      hoX _ L _ hc, h₂' r hr₂, hc]
    simp
  have := h₁ r hr₁ oX (isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure hj hJ₀
    hF[n] e h₀ h₂ o b hJV he hoX) L harea hc
  rw [SpinCStructure.canonicalMonopoleCount_eq_zero_of_isEmpty,
    SmoothAlmostComplexStructure.taubesCount_eq_zero_of_areaHom_nonpos
      (j.compatible_kahlerTwoForm hj).tames harea ?_]
  simpa using hc

end IsCanonicalConnection

end TauCeti.OrthonormalFrameBundle
