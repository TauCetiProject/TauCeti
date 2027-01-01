/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Twist.Count
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count.ChargeConjugation
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.AlmostComplex.ChargeConjugation
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count.Equiv
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count.Twist
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Tensor
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.QuaternionicStructure

/-!
# Duality of the signed Seiberg–Witten count: the labels `E` and `K ⊗ E⁻¹`

Let `(X, g, j)` be a closed almost Hermitian four-manifold with canonical `Spinᶜ` structure `s_ω`
and canonical line `K`. Every `Spinᶜ` structure of `X` inducing the orientation of `s_ω` is
equivalent to a twist `s_ω ⊗ E` by a Hermitian line, its label
(`TauCeti.SpinCStructure.exists_contMDiff_twist_equiv_of_fiberOrientation_eq`). Charge conjugation
exchanges the labels `E` and `K ⊗ E⁻¹`: Taubes's isomorphism `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`
(`TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle`) is smooth, and the
signed count of Seiberg–Witten solutions is invariant under smooth equivalence and changes by a
universal sign under charge conjugation. This file combines these facts. Writing `SW(E, η)` for the
signed count of `s_ω ⊗ E` with perturbation `η`
(`TauCeti.SpinCStructure.canonicalMonopoleCount`), for every `η`

`SW(K ⊗ E⁻¹, -η) = (-1) ^ ((b₀ - b₁ + b₂⁺) / 2) SW(E, η)`.

The count depends on a label only through its first Chern class, so the pair `E`, `K ⊗ E⁻¹` can be
replaced by any two labels `E`, `E'` with `c₁(E) + c₁(E') = c₁(K)`.

**The opposite end of Taubes's ray.** Suppose the Kähler form `ω` is closed, and let `A₀` be
Taubes's canonical connection. With the perturbation `F_{A₀} - (r / 4) ω`, `r` large, the counts of
the labels of nonpositive area are Taubes's counts of pseudoholomorphic curves
(`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
`exists_forall_ge_canonicalMonopoleCount_twist_eq_taubesCount_of_areaHom_nonpos`). By duality, the
opposite perturbation `-(F_{A₀} - (r / 4) ω)` has the following counts on the labels `E` whose area
is at least that of `K`: the count is `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` if `c₁(E) = c₁(K)` and `0`
otherwise. Up to the sign, it is Taubes's count in the class dual to `c₁(K) - c₁(E)`.

The perturbation changes sign in the duality. That the counts for `η` and `-η` agree when
`b₂⁺ > 1` is the invariance of the count under change of perturbation, which is not proved here.

## Main results

* `TauCeti.OrthonormalFrameBundle.canonicalMonopoleCount_twist_tensor_inverse_neg`: the formula
  above for the labels `E` and `K ⊗ E⁻¹`.
* `TauCeti.OrthonormalFrameBundle.canonicalMonopoleCount_twist_neg_of_add_eq`: the formula for two
  labels with `c₁(E) + c₁(E') = c₁(K)`, with the form
  `canonicalMonopoleCount_twist_neg_of_add_eq_of_connectedSpace` for connected `X`.
* `TauCeti.OrthonormalFrameBundle.canonicalMonopoleCount_twist_neg_ne_zero_iff_of_add_eq`: the
  counts of two such labels are nonzero together.
* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_canonicalMonopoleCount_twist_neg_eq_negOnePow_mul_taubesCount_of_areaHom_le`:
  on labels whose area is at least that of `K`, the count for the opposite perturbation is, up to
  the sign, Taubes's count in the class dual to `c₁(K) - c₁(E)`.
* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_canonicalMonopoleCount_twist_neg_eq_negOnePow_of_lineFirstChernClass_eq`,
  `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.exists_forall_ge_canonicalMonopoleCount_`
  `twist_neg_eq_zero_of_areaHom_le_of_lineFirstChernClass_ne`: the values of this count.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *More constraints on symplectic forms from Seiberg–Witten invariants*, Math. Res.
  Lett. 2 (1995), 9–13.
* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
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
local instance finiteDimensionalCanonicalLabelConjugationModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceCanonicalLabelConjugation (x : X) :
    Fact (finrank ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) = 4) :=
  ⟨(finrank_tangentSpace x).trans hF[n]⟩

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}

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
local instance instInnerProductSpaceRealHalfSpinModelCanonicalLabelConjugation {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) := InnerProductSpace.complexToReal

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCanonicalLabelConjugation :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceCanonicalLabelConjugation :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The frame map of the twist by `L` of the canonical `Spinᶜ` structure is smooth. -/
local notation "h𝔰ᴸ[" L "]" => SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist L h𝔰

/-- The canonical circle bundle `K` of `(X, j)`, abbreviated in this file. -/
local notation "𝔎" => canonicalBundle
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF[n] e h₀ h₂

-- The fibres of `K` unfold to those of an extension of the unitary frame bundle, in which instance
-- search is slow. These three shortcuts keep the searches for `c₁(K)` and for the twists by
-- `K ⊗ E⁻¹` within the instance limits.
/-- The circle action on the fibres of `K`. -/
local instance instMulActionCanonicalBundleLabelConjugation (x : X) : MulAction Circleᵐᵒᵖ (𝔎 x) :=
  inferInstance

/-- Scalar multiplication on the fibres of the line of `K`. -/
local instance instSMulCanonicalLineLabelConjugation (x : X) :
    SMul ℂ (AssociatedBundle Circle 𝔎 ℂ x) :=
  (AssociatedBundle.instModule (𝕜 := ℂ) (G := Circle) (P := 𝔎) (F := ℂ) x).toSMul

/-- The principal bundle of `s_ω ⊗ (K ⊗ E⁻¹)` is smooth. -/
local instance instContMDiffFiberBundleTwistTensorInverseLabelConjugation (L : X → Type)
    [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)] [FiberBundle Circle L]
    [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
    [ContMDiffFiberBundle ∞ Circle L 𝓘(ℝ, CoordinateSpace n) (𝓡 1)] :
    ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm 4 0) hpos)
      ((𝔰 : SpinCStructure _ _ 4).twist (Tensor Circle 𝔎 (Inverse Circle L))).P
      𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, realSpinLieModel 4).prod (𝓡 1)) :=
  SpinCStructure.instContMDiffFiberBundleTwist 𝔰

/-- The sign `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` of charge conjugation. -/
local notation "ε[" n ", " X ", " oX "]" => Int.negOnePow
  ((finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) -
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
      finrank ℝ (Submodule.comap (Submodule.subtype (SmoothForm.selfDualForms oX))
        (harmonicForms oX (rfl : 2 + 2 = 2 + 2))) : ℤ) / 2)

/-! ### Duality for an arbitrary perturbation -/

section Duality

variable (hjo : j.IsCompatibleOrientation oX)
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  [ContMDiffFiberBundle ∞ Circle L 𝓘(ℝ, CoordinateSpace n) (𝓡 1)]
  (η : SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 2)

/-- **Duality of the signed Seiberg–Witten count for the labels `E` and `K ⊗ E⁻¹`.** On a closed
almost Hermitian four-manifold, the signed count of `s_ω ⊗ (K ⊗ E⁻¹)` with perturbation `-η` is
`(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times that of `s_ω ⊗ E` with perturbation `η`. -/
theorem canonicalMonopoleCount_twist_tensor_inverse_neg
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x) :
    SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[Tensor Circle 𝔎 (Inverse Circle L)]
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo (-η) =
      ε[n, X, oX] * SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L]
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo η := by
  rw [← SpinCStructure.canonicalMonopoleCount_chargeConj hρ hρ (quaternionicStructure hQ ρ hρ)
    (quaternionicStructure_map_ι hQ ρ hρ) h𝔰ᴸ[L]]
  let φ := chargeConjTwistEquivTwistCanonicalBundle
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF[n] e h₀ h₂ L
  exact (φ.canonicalMonopoleCount_eq o hQ b ρ hρ
    (contMDiff_fiberwiseMap_chargeConjTwistEquivTwistCanonicalBundle _ _ hJ₀ hF[n] e h₀ h₂ L)
    _ _ _ _ hjo (-η)).symm

variable (L' : X → Type) [TopologicalSpace (TotalSpace Circle L')] [∀ x, TopologicalSpace (L' x)]
  [FiberBundle Circle L'] [∀ x, MulAction Circleᵐᵒᵖ (L' x)] [PrincipalBundle Circle L']
  [ContMDiffFiberBundle ∞ Circle L' 𝓘(ℝ, CoordinateSpace n) (𝓡 1)]

/-- **Duality of the signed Seiberg–Witten count.** On a closed almost Hermitian four-manifold with
canonical line `K`, let `E` and `E'` be Hermitian lines with `c₁(E) + c₁(E') = c₁(K)` in `H²(X; ℤ)`.
The signed count of `s_ω ⊗ E'` with perturbation `-η` is `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times that
of `s_ω ⊗ E` with perturbation `η`. -/
theorem canonicalMonopoleCount_twist_neg_of_add_eq
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
    (h : c₁E[L] + c₁E[L'] = c₁E[𝔎]) :
    SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L']
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo (-η) =
      ε[n, X, oX] * SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L]
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo η := by
  rw [← canonicalMonopoleCount_twist_tensor_inverse_neg hj hJ₀ e h₀ h₂ o hQ b ρ hρ hjo L η hoX]
  refine SpinCStructure.canonicalMonopoleCount_twist_eq_of_lineFirstChernClass_eq o hQ b ρ hρ h𝔰 hoX
    hjo L' (-η) (Tensor Circle 𝔎 (Inverse Circle L)) ?_
  rw [lineFirstChernClass_tensor, lineFirstChernClass_inverse, ← h]
  abel

/-- **Duality of the signed Seiberg–Witten count on a connected four-manifold**: for
`c₁(E) + c₁(E') = c₁(K)` the sign is `(-1) ^ ((1 - b₁ + b₂⁺) / 2)`, the case `b₀ = 1` of
`TauCeti.OrthonormalFrameBundle.canonicalMonopoleCount_twist_neg_of_add_eq`. -/
theorem canonicalMonopoleCount_twist_neg_of_add_eq_of_connectedSpace [ConnectedSpace X]
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
    (h : c₁E[L] + c₁E[L'] = c₁E[𝔎]) :
    SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L']
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo (-η) =
      ((1 - finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow *
        SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L]
          (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo η := by
  have key := canonicalMonopoleCount_twist_neg_of_add_eq hj hJ₀ e h₀ h₂ o hQ b ρ hρ hjo L η L' hoX h
  rwa [finrank_deRhamCohomology_zero, Nat.cast_one] at key

/-- **Dual labels have nonzero counts together**: if `c₁(E) + c₁(E') = c₁(K)`, the signed count of
`s_ω ⊗ E'` with perturbation `-η` is nonzero if and only if that of `s_ω ⊗ E` with perturbation `η`
is. -/
theorem canonicalMonopoleCount_twist_neg_ne_zero_iff_of_add_eq
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
    (h : c₁E[L] + c₁E[L'] = c₁E[𝔎]) :
    SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L']
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo (-η) ≠ 0 ↔
      SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L]
        (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x)) hjo η ≠ 0 := by
  rw [canonicalMonopoleCount_twist_neg_of_add_eq hj hJ₀ e h₀ h₂ o hQ b ρ hρ hjo L η L' hoX h, Ne,
    Units.mul_right_eq_zero]

end Duality

/-! ### The opposite end of Taubes's ray -/

namespace IsCanonicalConnection

variable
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

variable
  (hA : IsCanonicalConnection hj hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ u A') (hu₁ : ‖u‖ = 1)
  (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (he : (e.map b.repr.symm).toBasis.orientation = o)
  (hω : (j.kahlerTwoForm hj).IsClosed)

include hu hu₁ hW hω

/-- **The count for the opposite perturbation is a count of curves in the dual class.** Let
`(X, g, j)` be a closed Riemannian four-manifold with an orthogonal almost complex structure whose
Kähler form `ω` is closed, with canonical line `K`, oriented by its canonical `Spinᶜ` structure
`s_ω`, and let `A₀` be Taubes's canonical connection. There is `r₀` such that for all `r ≥ r₀` and
every Hermitian line `E = L ×_{U(1)} ℂ` whose area `∫_{PD(c₁(E))} ω` is at least that of `K`, the
signed count of `s_ω ⊗ E` with perturbation `-(F_{A₀} - (r / 4) ω)` is
`(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times Taubes's count of `j`-holomorphic curves in the class
`PD(c₁(K) - c₁(E))`, without point constraints. The threshold `r₀` does not depend on `E`. -/
theorem exists_forall_ge_canonicalMonopoleCount_twist_neg_eq_negOnePow_mul_taubesCount_of_areaHom_le
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
    {P : Type*} [IsEmpty P] (y : P → X) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀,
      ∀ (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
        [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
        [ContMDiffFiberBundle ∞ Circle L 𝓘(ℝ, CoordinateSpace n) (𝓡 1)],
      areaHom ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩ PD[hF[n], oX](c₁E[𝔎]) ≤
        areaHom ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩ PD[hF[n], oX](c₁E[L]) →
      SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L]
          (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x))
          (isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure hj hJ₀ hF[n] e h₀ h₂
            o b hJV he hoX)
          (-(hA.isConnectionForm.circleCurvature - (r / 4) • j.kahlerTwoForm hj)) =
        ε[n, X, oX] * j.taubesCount hF[n] y PD[hF[n], oX](c₁E[𝔎] - c₁E[L]) := by
  obtain ⟨r₀, hr₀⟩ :=
    hA.exists_forall_ge_canonicalMonopoleCount_twist_eq_taubesCount_of_areaHom_nonpos hj hJ₀
      e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hW he hoX hω y
  refine ⟨r₀, fun r hr L _ _ _ _ _ _ harea ↦ ?_⟩
  -- The dual label `K ⊗ E⁻¹` has nonpositive area.
  have hc := lineFirstChernClass_tensor 𝔎 (Inverse Circle L)
  rw [lineFirstChernClass_inverse, ← sub_eq_add_neg] at hc
  rw [canonicalMonopoleCount_twist_neg_of_add_eq hj hJ₀ e h₀ h₂ o hQ b ρ hρ _
    (Tensor Circle 𝔎 (Inverse Circle L)) _ L hoX (by rw [hc, sub_add_cancel]), hr₀ r hr _ ?_, hc]
  rw [hc]
  simpa only [map_sub, sub_nonpos] using harea

/-- **The label `K` counts `±1` for the opposite perturbation.** In the situation of
`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
`exists_forall_ge_canonicalMonopoleCount_twist_neg_eq_negOnePow_mul_taubesCount_of_areaHom_le`,
for large `r` the signed count of `s_ω ⊗ E` with perturbation `-(F_{A₀} - (r / 4) ω)` is
`(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` for every Hermitian line `E` with `c₁(E) = c₁(K)`. -/
theorem exists_forall_ge_canonicalMonopoleCount_twist_neg_eq_negOnePow_of_lineFirstChernClass_eq
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀,
      ∀ (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
        [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
        [ContMDiffFiberBundle ∞ Circle L 𝓘(ℝ, CoordinateSpace n) (𝓡 1)],
      c₁E[L] = c₁E[𝔎] →
      SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L]
          (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x))
          (isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure hj hJ₀ hF[n] e h₀ h₂
            o b hJV he hoX)
          (-(hA.isConnectionForm.circleCurvature - (r / 4) • j.kahlerTwoForm hj)) =
        ε[n, X, oX] := by
  obtain ⟨r₀, hr₀⟩ :=
    exists_forall_ge_canonicalMonopoleCount_twist_neg_eq_negOnePow_mul_taubesCount_of_areaHom_le
    hj hJ₀ e h₀ h₂ o hQ b ρ hρ hJV hu hA hu₁ hW he hω hoX (PEmpty.elim : PEmpty.{1} → X)
  refine ⟨r₀, fun r hr L _ _ _ _ _ _ hc ↦ ?_⟩
  rw [hr₀ r hr L (by rw [hc]), hc, sub_self, map_zero, map_zero,
    SmoothAlmostComplexStructure.taubesCount_zero_of_isEmpty
      (σ := ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩) (j.compatible_kahlerTwoForm hj).tames,
    mul_one]

/-- **The other labels of at least the area of `K` count zero for the opposite perturbation.** In
the situation of `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
`exists_forall_ge_canonicalMonopoleCount_twist_neg_eq_negOnePow_mul_taubesCount_of_areaHom_le`,
for large `r` the signed count of `s_ω ⊗ E` with perturbation `-(F_{A₀} - (r / 4) ω)` vanishes for
every Hermitian line `E` with `c₁(E) ≠ c₁(K)` whose area is at least that of `K`. So a label with
nonzero count for this perturbation has `c₁(E) = c₁(K)` or smaller area than `K`. -/
theorem
  exists_forall_ge_canonicalMonopoleCount_twist_neg_eq_zero_of_areaHom_le_of_lineFirstChernClass_ne
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀,
      ∀ (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
        [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
        [ContMDiffFiberBundle ∞ Circle L 𝓘(ℝ, CoordinateSpace n) (𝓡 1)],
      areaHom ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩ PD[hF[n], oX](c₁E[𝔎]) ≤
        areaHom ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩ PD[hF[n], oX](c₁E[L]) →
      c₁E[L] ≠ c₁E[𝔎] →
      SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰ᴸ[L]
          (fun x ↦ (SpinCStructure.fiberOrientation_twist 𝔰 _ x).trans (hoX x))
          (isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure hj hJ₀ hF[n] e h₀ h₂
            o b hJV he hoX)
          (-(hA.isConnectionForm.circleCurvature - (r / 4) • j.kahlerTwoForm hj)) = 0 := by
  obtain ⟨r₀, hr₀⟩ :=
    exists_forall_ge_canonicalMonopoleCount_twist_neg_eq_negOnePow_mul_taubesCount_of_areaHom_le
    hj hJ₀ e h₀ h₂ o hQ b ρ hρ hJV hu hA hu₁ hW he hω hoX (PEmpty.elim : PEmpty.{1} → X)
  refine ⟨r₀, fun r hr L _ _ _ _ _ _ harea hc ↦ ?_⟩
  rw [hr₀ r hr L harea, SmoothAlmostComplexStructure.taubesCount_eq_zero_of_areaHom_nonpos
    (σ := ⟨j.kahlerTwoForm hj, hω.mem_closedForms⟩) (j.compatible_kahlerTwoForm hj).tames ?_ ?_,
    mul_zero]
  · simpa only [map_sub, sub_nonpos] using harea
  · simpa [sub_eq_zero] using hc.symm

end IsCanonicalConnection

end TauCeti.OrthonormalFrameBundle
