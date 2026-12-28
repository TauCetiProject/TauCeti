/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.MonopoleMap.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.ComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Equiv

/-!
# Charge conjugation of Sobolev spinors and self-dual two-forms

Let `s` be a smooth `Spinᶜ` structure on a compact Riemannian four-manifold `X`, let
`s' = s.chargeConj` be its charge conjugate, and let `j` be a conjugate-linear isometry of model
Clifford modules commuting with Clifford multiplication, such as the quaternionic structure of the
spinors. Charge conjugation of spinors `Θ`, `ψ ↦ j ψ`, and the identification `κ` of the self-dual
two-forms of `s` and `s'` are isomorphisms of smooth bundles over `X`. This file extends them to
isomorphisms

`Θ : H^r(W^ε(s)) ≃ H^r(W^ε'(s'))`, `κ : H^r(Λ⁺_s) ≃ H^r(Λ⁺_{s'})`

for every real order `r`, and extends their relations with the terms of the Seiberg–Witten equations
from smooth sections to Sobolev spaces:

* `Θ (i ψ) = -i Θ ψ`: charge conjugation is conjugate linear;
* `d⁺_{s'} = κ d⁺_s`;
* `D_Ā (Θ ψ) = Θ (D_A ψ)`, for the conjugate connection `Ā`;
* `(i / 2) c(α♯) (Θ ψ) = -Θ ((i / 2) c(α♯) ψ)`: Clifford multiplication by a real covector commutes
  with `Θ`, and the factor `i` changes sign;
* `q(Θ ψ) = -κ q(ψ)`.

## Main definitions

* `TauCeti.SpinCStructure.sobolevSpinorChargeConjEquiv`: the isomorphism `Θ` on `H^r`.
* `TauCeti.SpinCStructure.sobolevSelfDualChargeConjEquiv`: the isomorphism `κ` on `H^r`.

## Main results

* `TauCeti.SpinCStructure.sobolevSpinorChargeConjEquiv_sobolevComplexStructureL`: conjugate
  linearity.
* `TauCeti.SpinCStructure.sobolevSelfDualDerivL_chargeConj`: the relation for `d⁺`.
* `TauCeti.SpinCStructure.sobolevDiracL_sobolevSpinorChargeConjEquiv`: the Dirac intertwining law.
* `TauCeti.SpinCStructure.sobolevHalfCliffordOneFormL_sobolevSpinorChargeConjEquiv`: the relation
  for Clifford multiplication.
* `TauCeti.SpinCStructure.sobolevQuadraticTwoFormSelfDual_sobolevSpinorChargeConjEquiv`: the
  relation for the quadratic map.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped Manifold ContDiff

namespace TauCeti.SpinCStructure

open SquareChartPartition TwoFormModel

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  {hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)}
  (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))
  {EX : Type} [NormedAddCommGroup EX] [InnerProductSpace ℝ EX] [FiniteDimensional ℝ EX]
  [MeasurableSpace EX] [BorelSpace EX]
  {X : Type*} [TopologicalSpace X] [ChartedSpace EX X] [IsManifold 𝓘(ℝ, EX) ∞ X] [T2Space X]
  [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x)]
  (s : SpinCStructure EX (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, EX) IC]
  {κ₁ κ₂ κ₂' κ₃ κ₃' κ₄ κ₄' : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₂'] [Fintype κ₃]
  [Fintype κ₃'] [Fintype κ₄] [Fintype κ₄']

/-! ### Charge conjugation of Sobolev spinors -/

section Spinor

variable {ε ε' : ℂ} (hε : starRingEnd ℂ ε = ε')
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₂' : SquareChartPartition κ₂' 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ' hρ' ε' →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' ε' x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  {r t : ℝ}

variable (r) in
/-- **Charge conjugation of Sobolev spinors** `Θ : H^r(W^ε(s)) ≃ H^r(W'^ε'(s'))`, `ψ ↦ j ψ`, for the
charge conjugate `s'` of `s` and `ε' = conj ε`: the extension of
`TauCeti.SpinCStructure.halfSpinorSectionChargeConjEquiv` to every real Sobolev order `r`. -/
def sobolevSpinorChargeConjEquiv : P₂.sobolevSpace r ≃L[ℝ] P₂'.sobolevSpace r :=
  P₂.sobolevSpaceMapEquiv P₂'
    ((s.halfSpinorSectionChargeConjEquiv 𝓘(ℝ, EX) hρ hρ' j hj hε).toAddEquiv.toLinearEquiv
      (s.halfSpinorSectionChargeConjEquiv_smul_function hε)) r

/-- Charge conjugation of Sobolev spinors is the isomorphism of Sobolev spaces
(`TauCeti.SquareChartPartition.sobolevSpaceMapEquiv`) induced by charge conjugation of smooth
spinors, which is linear over the smooth functions. -/
theorem sobolevSpinorChargeConjEquiv_def :
    s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' r =
      P₂.sobolevSpaceMapEquiv P₂'
        ((s.halfSpinorSectionChargeConjEquiv 𝓘(ℝ, EX) hρ hρ' j hj hε).toAddEquiv.toLinearEquiv
          (s.halfSpinorSectionChargeConjEquiv_smul_function hε)) r :=
  (rfl)

/-- On smooth spinors, charge conjugation on Sobolev spaces is taken pointwise. -/
@[simp]
theorem sobolevSpinorChargeConjEquiv_ofContMDiffSection
    (ψ : Cₛ^∞⟮𝓘(ℝ, EX); o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯) :
    s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' r (P₂.ofContMDiffSection r ψ) =
      P₂'.ofContMDiffSection r (s.halfSpinorSectionChargeConjEquiv 𝓘(ℝ, EX) hρ hρ' j hj hε ψ) :=
  P₂.sobolevSpaceMapEquiv_ofContMDiffSection P₂' _ ψ

/-- On smooth spinors, the inverse of charge conjugation on Sobolev spaces is taken pointwise. -/
@[simp]
theorem sobolevSpinorChargeConjEquiv_symm_ofContMDiffSection
    (φ : Cₛ^∞⟮𝓘(ℝ, EX); o.HalfSpinModel hQ b ρ' hρ' ε',
      s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' ε'⟯) :
    (s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' r).symm (P₂'.ofContMDiffSection r φ) =
      P₂.ofContMDiffSection r
        ((s.halfSpinorSectionChargeConjEquiv 𝓘(ℝ, EX) hρ hρ' j hj hε).symm φ) :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 (by simp)

/-- Charge conjugation of Sobolev spinors is compatible with the inclusions `H^r ⊆ H^t`. -/
theorem inclusion_sobolevSpinorChargeConjEquiv (h : t ≤ r) (ψ : P₂.sobolevSpace r) :
    P₂'.inclusion h (s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' r ψ) =
      s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' t (P₂.inclusion h ψ) :=
  P₂.inclusion_sobolevSpaceMapEquiv P₂' _ h ψ

/-- **Charge conjugation of Sobolev spinors is conjugate linear**: `Θ (i ψ) = -i Θ ψ`. -/
@[simp]
theorem sobolevSpinorChargeConjEquiv_sobolevComplexStructureL (ψ : P₂.sobolevSpace r) :
    s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' r (P₂.sobolevComplexStructureL r ψ) =
      -P₂'.sobolevComplexStructureL r (s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' r ψ) := by
  refine congrFun ((P₂.denseRange_ofContMDiffSection r).equalizer
    ((s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' r).continuous.comp
      (P₂.sobolevComplexStructureL r).continuous)
    (-(P₂'.sobolevComplexStructureL r ∘L
      (s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' r).toContinuousLinearMap)).continuous
    (funext fun φ ↦ ?_)) ψ
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    sobolevComplexStructureL_ofContMDiffSection, sobolevSpinorChargeConjEquiv_ofContMDiffSection,
    sobolevSpinorChargeConjEquiv_ofContMDiffSection, sobolevComplexStructureL_ofContMDiffSection,
    ← map_neg]
  congr 1
  ext x : 1
  simp [map_smulₛₗ]

end Spinor

/-! ### The identification of Sobolev self-dual two-forms -/

section SelfDual

variable (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, EX) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₃' : SquareChartPartition κ₃' 𝓘(ℝ, EX) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  {r t : ℝ}

variable (r) in
/-- **The identification of Sobolev self-dual two-forms** `κ : H^r(Λ⁺_s) ≃ H^r(Λ⁺_{s'})` of a
`Spinᶜ` structure and its charge conjugate: the extension of
`TauCeti.SpinCStructure.selfDualChargeConjSection` to every real Sobolev order `r`. -/
def sobolevSelfDualChargeConjEquiv : P₃.sobolevSpace r ≃L[ℝ] P₃'.sobolevSpace r :=
  P₃.sobolevSpaceMapEquiv P₃'
    ((s.selfDualChargeConjSection o hQ b).toAddEquiv.toLinearEquiv
      s.selfDualChargeConjSection_smul_function) r

/-- The identification of Sobolev self-dual two-forms is the isomorphism of Sobolev spaces
(`TauCeti.SquareChartPartition.sobolevSpaceMapEquiv`) induced by the identification of smooth
self-dual two-forms, which is linear over the smooth functions. -/
theorem sobolevSelfDualChargeConjEquiv_def :
    s.sobolevSelfDualChargeConjEquiv P₃ P₃' r =
      P₃.sobolevSpaceMapEquiv P₃'
        ((s.selfDualChargeConjSection o hQ b).toAddEquiv.toLinearEquiv
          s.selfDualChargeConjSection_smul_function) r :=
  (rfl)

/-- On smooth self-dual two-forms, the identification on Sobolev spaces is taken pointwise. -/
@[simp]
theorem sobolevSelfDualChargeConjEquiv_ofContMDiffSection
    (η : Cₛ^∞⟮𝓘(ℝ, EX); selfDual o hQ b, s.selfDualTwoFormBundle o hQ b⟯) :
    s.sobolevSelfDualChargeConjEquiv P₃ P₃' r (P₃.ofContMDiffSection r η) =
      P₃'.ofContMDiffSection r (s.selfDualChargeConjSection o hQ b η) :=
  P₃.sobolevSpaceMapEquiv_ofContMDiffSection P₃' _ η

/-- On smooth self-dual two-forms, the inverse identification on Sobolev spaces is taken
pointwise. -/
@[simp]
theorem sobolevSelfDualChargeConjEquiv_symm_ofContMDiffSection
    (η : Cₛ^∞⟮𝓘(ℝ, EX); selfDual o hQ b, s.chargeConj.selfDualTwoFormBundle o hQ b⟯) :
    (s.sobolevSelfDualChargeConjEquiv P₃ P₃' r).symm (P₃'.ofContMDiffSection r η) =
      P₃.ofContMDiffSection r ((s.selfDualChargeConjSection o hQ b).symm η) :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 (by simp)

/-- The identification of Sobolev self-dual two-forms is compatible with the inclusions
`H^r ⊆ H^t`. -/
theorem inclusion_sobolevSelfDualChargeConjEquiv (h : t ≤ r) (η : P₃.sobolevSpace r) :
    P₃'.inclusion h (s.sobolevSelfDualChargeConjEquiv P₃ P₃' r η) =
      s.sobolevSelfDualChargeConjEquiv P₃ P₃' t (P₃.inclusion h η) :=
  P₃.inclusion_sobolevSpaceMapEquiv P₃' _ h η

end SelfDual

/-! ### The quadratic map -/

section Quadratic

variable (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₂' : SquareChartPartition κ₂' 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ' hρ' 1 →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' 1 x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, EX) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₃' : SquareChartPartition κ₃' 𝓘(ℝ, EX) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  {r : ℝ} (hr : finrank ℝ EX < 2 * r)

/-- **Charge conjugation reverses the quadratic map on Sobolev spaces**: `q(Θ ψ) = -κ q(ψ)` for
`ψ ∈ H^r(W⁺)` and `dim X < 2 r`. -/
theorem sobolevQuadraticTwoFormSelfDual_sobolevSpinorChargeConjEquiv (ψ : P₂.sobolevSpace r) :
    s.chargeConj.sobolevQuadraticTwoFormSelfDual P₂' P₃' hr
        (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r ψ) =
      -s.sobolevSelfDualChargeConjEquiv P₃ P₃' r
        (s.sobolevQuadraticTwoFormSelfDual P₂ P₃ hr ψ) := by
  refine congrFun ((P₂.denseRange_ofContMDiffSection r).equalizer
    ((contDiff_sobolevQuadraticTwoFormSelfDual (s := s.chargeConj) (P := P₂') (n := 0) P₃'
      hr).continuous.comp (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r).continuous)
    ((s.sobolevSelfDualChargeConjEquiv P₃ P₃' r).continuous.comp
      (contDiff_sobolevQuadraticTwoFormSelfDual (s := s) (P := P₂) (n := 0) P₃ hr).continuous).neg
    (funext fun φ ↦ ?_)) ψ
  simp only [Function.comp_apply, Pi.neg_apply, sobolevSpinorChargeConjEquiv_ofContMDiffSection,
    sobolevQuadraticTwoFormSelfDual_ofContMDiffSection]
  rw [sobolevSelfDualChargeConjEquiv_ofContMDiffSection, ← map_neg]
  congr 1
  ext x : 1
  simp

end Quadratic

/-! ### The differential operators and Clifford multiplication -/

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, EX) ∞ EX (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x)]
  [ContinuousFiberNorm EX (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EX)]
  (hs : ContMDiff (𝓘(ℝ, EX).prod IC) (𝓘(ℝ, EX).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

section SelfDualDeriv

variable (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, EX) ((EX [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, EX) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, EX) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, EX) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₃' : SquareChartPartition κ₃' 𝓘(ℝ, EX) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  {r t : ℝ}

/-- **The self-dual derivative of the charge conjugate** on Sobolev spaces is that of `s`:
`d⁺_{s'} = κ d⁺_s`. -/
theorem sobolevSelfDualDerivL_chargeConj (ht : t + 1 ≤ r) (α : P₁.sobolevSpace r) :
    sobolevSelfDualDerivL (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₃' ht α =
      s.sobolevSelfDualChargeConjEquiv P₃ P₃' t (sobolevSelfDualDerivL hs P₁ P₃ ht α) := by
  have h : t + ((1 : ℕ) : ℝ) ≤ r := by exact_mod_cast ht
  -- The general intertwining relation, with the identity on one-forms.
  have key := P₁.sobolevDifferentialOperatorCLM_sobolevSpaceMapEquiv P₁
    (.refl C^∞⟮𝓘(ℝ, EX), X; ℝ⟯ _) P₃ P₃'
    ((s.selfDualChargeConjSection o hQ b).toAddEquiv.toLinearEquiv
      s.selfDualChargeConjSection_smul_function)
    (s.selfDualDerivSection_mem_differentialOperators_one hs)
    (s.chargeConj.selfDualDerivSection_mem_differentialOperators_one
      (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)) h h (fun θ ↦ by
        ext x : 1
        simp [selfDualDerivSection_apply, selfDualPartForm_chargeConj]) α
  rwa [sobolevSpaceMapEquiv_refl, ContinuousLinearEquiv.refl_apply,
    ← sobolevSelfDualChargeConjEquiv_def, ← sobolevSelfDualDerivL_def hs P₁ P₃ ht h,
    ← sobolevSelfDualDerivL_def _ P₁ P₃' ht h] at key

end SelfDualDeriv

section Dirac

variable {ε ε' δ δ' : ℂ} (hε : starRingEnd ℂ ε = ε') (hδ : δ = -ε) (hδ' : δ' = -ε')
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, EX) ((EX [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, EX) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, EX) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₂' : SquareChartPartition κ₂' 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ' hρ' ε' →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' ε' x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ δ →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ δ x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₄' : SquareChartPartition κ₄' 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ' hρ' δ' →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' δ' x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  {r t : ℝ}

/-- **The Dirac intertwining law on Sobolev spaces**: `D_Ā (Θ ψ) = Θ (D_A ψ)` for `ψ ∈ H^r(W^ε)`,
where `Ā` is the conjugate of the determinant connection `A`. -/
theorem sobolevDiracL_sobolevSpinorChargeConjEquiv
    {A : SmoothForm (𝓘(ℝ, EX).prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (cov : CovariantDerivative 𝓘(ℝ, EX) EX (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    -- Elaborating `cov` last keeps the norm of the model `EX` from being chosen for the fibres.
    (hcov : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ, EX)) (F := EX)
      (V := fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x) (by exact cov))
    (hA : IsConnectionForm A) (ht : t + 1 ≤ r) (ψ : P₂.sobolevSpace r) :
    sobolevDiracL (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) ht cov hcov
        (s.isConnectionForm_conjDetConnection hA) hδ' P₂' P₄'
        (s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' r ψ) =
      s.sobolevSpinorChargeConjEquiv j hj (by rw [hδ, hδ', map_neg, hε]) P₄ P₄' t
        (sobolevDiracL hs ht cov hcov hA hδ P₂ P₄ ψ) := by
  have h : t + ((1 : ℕ) : ℝ) ≤ r := by exact_mod_cast ht
  rw [sobolevDiracL_def _ ht cov hcov _ hδ' P₂' P₄' h,
    sobolevDiracL_def hs ht cov hcov hA hδ P₂ P₄ h, sobolevSpinorChargeConjEquiv_def,
    sobolevSpinorChargeConjEquiv_def]
  exact P₂.sobolevDifferentialOperatorCLM_sobolevSpaceMapEquiv P₂' _ P₄ P₄' _ _ _ h h
    (s.halfSpinorDiracSection_chargeConj_conjDetConnection hs cov hε hδ hδ' hcov hA) ψ

/-- **Half Clifford multiplication anticommutes with charge conjugation** on Sobolev spaces with
`dim X < 2 r`: `(i / 2) c(α♯) (Θ ψ) = -Θ ((i / 2) c(α♯) ψ)`. Clifford multiplication by the real
covector `α` commutes with `Θ`, which is conjugate linear. -/
theorem sobolevHalfCliffordOneFormL_sobolevSpinorChargeConjEquiv (hr : finrank ℝ EX < 2 * r)
    (α : P₁.sobolevSpace r) (ψ : P₂.sobolevSpace r) :
    sobolevHalfCliffordOneFormL (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ hr hδ'
        P₂' P₄' α (s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' r ψ) =
      -s.sobolevSpinorChargeConjEquiv j hj (by rw [hδ, hδ', map_neg, hε]) P₄ P₄' r
        (sobolevHalfCliffordOneFormL hs P₁ hr hδ P₂ P₄ α ψ) := by
  let B := sobolevHalfCliffordOneFormL hs P₁ hr hδ P₂ P₄
  let B' := sobolevHalfCliffordOneFormL (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ hr
    hδ' P₂' P₄'
  let Θ := s.sobolevSpinorChargeConjEquiv j hj hε P₂ P₂' r
  let Θ' := s.sobolevSpinorChargeConjEquiv j hj (by rw [hδ, hδ', map_neg, hε]) P₄ P₄' r
  have hB' : Continuous fun p : P₁.sobolevSpace r × P₂.sobolevSpace r ↦ B' p.1 (Θ p.2) :=
    B'.continuous₂.comp (continuous_fst.prodMk (Θ.continuous.comp continuous_snd))
  have hB : Continuous fun p : P₁.sobolevSpace r × P₂.sobolevSpace r ↦ -Θ' (B p.1 p.2) :=
    (Θ'.continuous.comp B.continuous₂).neg
  refine congrFun (((P₁.denseRange_ofContMDiffSection r).prodMap
    (P₂.denseRange_ofContMDiffSection r)).equalizer hB' hB (funext fun p ↦ ?_)) (α, ψ)
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, B, B', Θ, Θ',
    sobolevSpinorChargeConjEquiv_ofContMDiffSection,
    sobolevHalfCliffordOneFormL_ofContMDiffSection]
  rw [← map_neg]
  congr 1
  ext x : 1
  have h (v : TangentSpace 𝓘(ℝ, EX) x) :=
    cliffordMul_halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε s hδ hδ' v (p.2 x)
  simp [map_smulₛₗ, neg_div, Complex.conj_ofNat, h]

end Dirac

end TauCeti.SpinCStructure
