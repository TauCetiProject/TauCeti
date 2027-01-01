/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Twist.Count
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.LabelConjugation.Configuration
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count.Equiv

/-!
# Charge conjugation duality of the signed Seiberg–Witten counts of `E` and `K ⊗ E⁻¹`

Let `(X, g, j)` be a closed Riemannian four-manifold with an orthogonal almost complex structure,
with canonical `Spinᶜ` structure `s_ω` and canonical line `K`. The Seiberg–Witten equations of the
labels `E` and `K ⊗ E⁻¹` are exchanged by charge conjugation, with opposite perturbations. This file
proves the corresponding duality of the signed counts of solutions
(`TauCeti.SpinCStructure.canonicalMonopoleCount`): for every Hermitian line `E` and every two-form
`η`,

`#(s_ω ⊗ (K ⊗ E⁻¹), -η) = (-1) ^ ((b₀ - b₁ + b₂⁺) / 2) · #(s_ω ⊗ E, η)`.

For connected `X` the exponent is `(1 - b₁ + b₂⁺) / 2`. The count of the charge conjugate of
`s_ω ⊗ E` has this sign (`TauCeti.SpinCStructure.canonicalMonopoleCount_chargeConj`), and Taubes's
isomorphism `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)` is smooth, so it preserves the count
(`TauCeti.OrthonormalFrameLift.Equiv.canonicalMonopoleCount_chargeConj` combines the two).

When the Kähler form `ω` is closed, two consequences hold for the perturbation
`-(F_{A₀} - (r / 4) ω)` opposite to Taubes's, for large `r`:

* the label `K` counts `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)`, because the trivial label counts `1` for
  `F_{A₀} - (r / 4) ω`;
* the label `K ⊗ E⁻¹` has no solutions if `c₁(E) ≠ 0` and `∫_{PD(c₁(E))} ω ≤ 0`, because the label
  `E` has none for `F_{A₀} - (r / 4) ω`.

The perturbations on the two sides are opposite, and it is not proved here that the count is
independent of the perturbation. That independence, which needs `b₂⁺ > 1` or a fixed chamber, would
give the duality of the Seiberg–Witten invariants.

## Main results

* `TauCeti.OrthonormalFrameBundle.canonicalMonopoleCount_twist_tensor_canonicalBundle_inverse`: the
  duality of the signed counts. There is a version for connected `X`, and the two counts are nonzero
  together.
* `TauCeti.OrthonormalFrameBundle.canonicalMonopoleCount_twist_canonicalBundle`: the count of the
  label `K` in terms of that of `s_ω`.
* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_canonicalMonopoleCount_twist_canonicalBundle_eq_negOnePow`: the label `K` counts
  `±1`.
* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_isEmpty_monopoleModuli_twist_tensor_canonicalBundle_inverse_of_areaHom_nonpos`:
  the labels `K ⊗ E⁻¹` without solutions.

## References

* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
* C. H. Taubes, *More constraints on symplectic forms from Seiberg–Witten invariants*, Math. Res.
  Lett. 2 (1995), 9–13.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (isMetricCompatible_leviCivitaConnection)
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

/-! ### Labels without solutions -/

section General

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace HB X] [IsManifold IB ∞ X] [T2Space X]
  [CompactSpace X] [ChartedSpace EB X]
  [RiemannianBundle (fun x : X ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : X ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : X ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {j : SmoothAlmostComplexStructure IB X}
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
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  (hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v))
  (θ : W ≃ₗᵢ⋆[ℂ] W') (hθ : ∀ v w, θ (ρ (ι Q v) w) = ρ' (ι Q v) (θ w))

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalTwistChargeConjModuliModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceTwistChargeConjModuli (x : X) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceTwistChargeConjModuli :
    IsContinuousRiemannianBundle EB (fun x : X ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : X ↦ TangentSpace IB x)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceTwistChargeConjModuli :
    IsContMDiffRiemannianBundle IB 1 EB (fun x : X ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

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

/-- The canonical circle bundle `K` of `(X, j)`, abbreviated in this section. -/
local notation "𝔎" => canonicalBundle (F := EB) (E := fun x : X ↦ TangentSpace IB x)
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv j hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply j hj) hJ₀ hF e h₀ h₂

/-- The frame map of the twist by `L` of the canonical `Spinᶜ` structure is smooth. -/
local notation "h𝔰ᴸ[" L "]" => SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L
  (SmoothAlmostComplexStructure.contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure j hj hJ₀
    hF e h₀ h₂)

namespace IsCanonicalConnection

include hJV hu θ hθ in
/-- **The labels dual to those of nonpositive area have no solutions.** Let `(X, g, j)` be a closed
Riemannian four-manifold with an orthogonal almost complex structure whose Kähler form `ω` is
closed, with its canonical `Spinᶜ` structure `s_ω`, its canonical line `K` and Taubes's canonical
connection `A₀`. There is `r₀ > 0` such that for all `r ≥ r₀`, every orientation of `X` compatible
with `j` and every Hermitian line `E = L ×_{U(1)} ℂ` with `c₁(E) ≠ 0` and `∫_{PD(c₁(E))} ω ≤ 0`, the
Seiberg–Witten equations of `s_ω ⊗ (K ⊗ E⁻¹)` with perturbation `-(F_{A₀} - (r / 4) ω)` have no
solution. This use of the symmetry `E ↔ K ⊗ E⁻¹` follows Taubes, *More constraints on symplectic
forms from Seiberg–Witten invariants*. -/
theorem
    exists_forall_ge_isEmpty_monopoleModuli_twist_tensor_canonicalBundle_inverse_of_areaHom_nonpos
    (hA : IsCanonicalConnection hj hJ₀ hF e h₀ h₂ o hQ b ρ hρ u A') (hu₁ : ‖u‖ = 1)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hω : (j.kahlerTwoForm hj).IsClosed) :
    ∃ r₀ > (0 : ℝ), ∀ r ≥ r₀, ∀ (oX : Manifold.Orientation IB X (Fin (2 + 2))),
      j.IsCompatibleOrientation oX →
      ∀ (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
        [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
        [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)],
      areaHom ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩ PD[hF, oX](c₁E[L]) ≤ 0 → c₁E[L] ≠ 0 →
      IsEmpty (SpinCStructure.MonopoleModuli o hQ b ρ' hρ'
        h𝔰ᴸ[Tensor Circle 𝔎 (Inverse Circle L)]
        (isMetricCompatible_leviCivitaConnection (M := X) IB)
        (-(hA.isConnectionForm.circleCurvature - (r / 4) • j.kahlerTwoForm hj))) := by
  obtain ⟨r₀, hr₀, h⟩ := hA.exists_forall_ge_isEmpty_monopoleModuli_twist_of_areaHom_nonpos hj hJ₀
    hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW he hω
  refine ⟨r₀, hr₀, fun r hr oX hjo L _ _ _ _ _ _ harea hc ↦ ?_⟩
  have := h r hr oX hjo L harea hc
  exact (monopoleModuliChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L _ _).symm.isEmpty

end IsCanonicalConnection

end General

/-! ### The counts on a closed four-manifold -/

/-- The proof that `ℝⁿ` has dimension four, from the dimension `Fact`. -/
local notation "hF[" n "]" => Eq.trans
  (Eq.symm (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)))
  finrank_euclideanSpace_fin

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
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
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  (hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v))
  (θ : W ≃ₗᵢ⋆[ℂ] W') (hθ : ∀ v w, θ (ρ (ι Q v) w) = ρ' (ι Q v) (θ w))

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalCanonicalTwistChargeConjModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceCanonicalTwistChargeConj (x : X) :
    Fact (finrank ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) = 4) :=
  ⟨(finrank_tangentSpace x).trans hF[n]⟩

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCanonicalTwistChargeConj :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceCanonicalTwistChargeConj :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The canonical `Spinᶜ` structure of `(X, j)`, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF[n] e h₀ h₂

/-- The canonical circle bundle `K` of `(X, j)`, abbreviated in this file. -/
local notation "𝔎" => canonicalBundle
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF[n] e h₀ h₂

/-- The frame map of the canonical `Spinᶜ` structure is smooth. -/
local notation "h𝔰" =>
  SmoothAlmostComplexStructure.contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure _ hj hJ₀
    hF[n] e h₀ h₂

/-- The frame map of the twist by `L` of the canonical `Spinᶜ` structure is smooth. -/
local notation "h𝔰ᴸ[" L "]" => SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L h𝔰

/-- The sign `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` of charge conjugation. -/
local notation "ε[" o "]" =>
  Int.negOnePow ((finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) -
    finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
    finrank ℝ (Submodule.comap (Submodule.subtype (SmoothForm.selfDualForms o))
      (harmonicForms o (rfl : 2 + 2 = 2 + 2))) : ℤ) / 2)

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}

section Duality

variable {j' : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hjo : j'.IsCompatibleOrientation oX) (η : SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 2)
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  [ContMDiffFiberBundle ∞ Circle L 𝓘(ℝ, CoordinateSpace n) (𝓡 1)]

include θ hθ

/-- **Charge conjugation duality of the signed Seiberg–Witten counts.** Let `(X, g, j)` be a closed
Riemannian four-manifold with an orthogonal almost complex structure, oriented by its canonical
`Spinᶜ` structure `s_ω`, and let `K` be its canonical line. For every Hermitian line
`E = L ×_{U(1)} ℂ` and every two-form `η`, the signed count of `s_ω ⊗ (K ⊗ E⁻¹)` with perturbation
`-η` is `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times that of `s_ω ⊗ E` with perturbation `η`. Both counts
use the canonical signs of one almost complex structure `j'` compatible with the orientation, for
instance `j` itself. -/
theorem canonicalMonopoleCount_twist_tensor_canonicalBundle_inverse
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x) :
    SpinCStructure.canonicalMonopoleCount o hQ b ρ' hρ' h𝔰ᴸ[Tensor Circle 𝔎 (Inverse Circle L)]
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo (-η) =
      ε[oX] * SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L]
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo η :=
  (chargeConjTwistEquivTwistCanonicalBundle _ _ hJ₀ hF[n] e h₀ h₂
    L).canonicalMonopoleCount_chargeConj h𝔰ᴸ[L] _ _ _ hjo θ hθ
      (contMDiff_fiberwiseMap_chargeConjTwistEquivTwistCanonicalBundle _ _ hJ₀ hF[n] e h₀ h₂ L) η

/-- **Charge conjugation duality on a connected four-manifold**: the sign is
`(-1) ^ ((1 - b₁ + b₂⁺) / 2)`, the case `b₀ = 1` of
`TauCeti.OrthonormalFrameBundle.canonicalMonopoleCount_twist_tensor_canonicalBundle_inverse`. -/
theorem canonicalMonopoleCount_twist_tensor_canonicalBundle_inverse_of_connectedSpace
    [ConnectedSpace X]
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x) :
    SpinCStructure.canonicalMonopoleCount o hQ b ρ' hρ' h𝔰ᴸ[Tensor Circle 𝔎 (Inverse Circle L)]
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo (-η) =
      ((1 - finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow *
        SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L]
          (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo η := by
  have key := canonicalMonopoleCount_twist_tensor_canonicalBundle_inverse hj hJ₀ e h₀ h₂ o hQ b hρ
    hρ' θ hθ hjo η L hoX
  rwa [finrank_deRhamCohomology_zero, Nat.cast_one] at key

/-- **The labels `E` and `K ⊗ E⁻¹` have nonzero counts together**: the signed count of
`s_ω ⊗ (K ⊗ E⁻¹)` with perturbation `-η` is nonzero if and only if that of `s_ω ⊗ E` with
perturbation `η` is. -/
theorem canonicalMonopoleCount_twist_tensor_canonicalBundle_inverse_ne_zero_iff
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x) :
    SpinCStructure.canonicalMonopoleCount o hQ b ρ' hρ' h𝔰ᴸ[Tensor Circle 𝔎 (Inverse Circle L)]
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo (-η) ≠ 0 ↔
      SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L]
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo η ≠ 0 := by
  rw [canonicalMonopoleCount_twist_tensor_canonicalBundle_inverse hj hJ₀ e h₀ h₂ o hQ b hρ hρ' θ hθ
    hjo η L hoX, Ne, Units.mul_right_eq_zero]

/-- **The signed count of the canonical label**: the count of `s_ω ⊗ K` with perturbation `-η` is
`(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times that of `s_ω` with perturbation `η`. It is the duality for the
trivial label, through the isomorphism `conj s_ω ≃ s_ω ⊗ K`. -/
theorem canonicalMonopoleCount_twist_canonicalBundle
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x) :
    SpinCStructure.canonicalMonopoleCount o hQ b ρ' hρ' h𝔰ᴸ[𝔎]
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo (-η) =
      ε[oX] * SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰 hoX hjo η :=
  (chargeConjEquivTwistCanonicalBundle _ _ hJ₀ hF[n] e h₀ h₂).canonicalMonopoleCount_chargeConj h𝔰 _
    hoX _ hjo θ hθ
      (contMDiff_fiberwiseMap_chargeConjEquivTwistCanonicalBundle _ _ hJ₀ hF[n] e h₀ h₂) η

end Duality

variable {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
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

namespace IsCanonicalConnection

include hJV hu θ hθ in
/-- **The canonical label of a closed symplectic four-manifold counts `±1`.** Let `(X, g, j)` be a
closed Riemannian four-manifold with an orthogonal almost complex structure whose Kähler form `ω` is
closed, oriented by its canonical `Spinᶜ` structure `s_ω`, and let `K` be its canonical line and
`A₀` Taubes's canonical connection. There is `r₀` such that for every `r ≥ r₀` the signed count of
the gauge classes of solutions of the Seiberg–Witten equations of `s_ω ⊗ K` with perturbation
`-(F_{A₀} - (r / 4) ω)` is `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)`. For connected `X` the exponent is
`(1 - b₁ + b₂⁺) / 2`. This follows Taubes, *More constraints on symplectic forms from
Seiberg–Witten invariants*. -/
theorem exists_forall_ge_canonicalMonopoleCount_twist_canonicalBundle_eq_negOnePow
    (hA : IsCanonicalConnection hj hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ u A') (hu₁ : ‖u‖ = 1)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
    (hω : (j.kahlerTwoForm hj).IsClosed) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀, SpinCStructure.canonicalMonopoleCount o hQ b ρ' hρ' h𝔰ᴸ[𝔎]
      (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x))
      (isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure hj hJ₀ hF[n] e h₀ h₂ o b
        hJV he hoX)
      (-(hA.isConnectionForm.circleCurvature - (r / 4) • j.kahlerTwoForm hj)) = ε[oX] := by
  obtain ⟨r₀, h⟩ := hA.exists_forall_ge_canonicalMonopoleCount_eq_one hj hJ₀ e h₀ h₂ o hQ b ρ hρ
    hJV hu hu₁ hW he hoX hω
  refine ⟨r₀, fun r hr ↦ ?_⟩
  rw [canonicalMonopoleCount_twist_canonicalBundle hj hJ₀ e h₀ h₂ o hQ b hρ hρ' θ hθ _ _ hoX,
    h r hr, mul_one]

end IsCanonicalConnection

end TauCeti.OrthonormalFrameBundle
