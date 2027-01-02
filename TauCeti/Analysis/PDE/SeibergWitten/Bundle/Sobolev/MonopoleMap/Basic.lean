/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.QuadraticTwoForm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.ComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic

/-!
# The Seiberg–Witten map on Sobolev spaces

Let `X` be a compact Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, half-spinor
bundles `W⁺` and `W⁻`, and bundle `Λ⁺` of self-dual two-forms. Fix a smooth metric connection on
`TX` and a smooth connection form `A'` on the determinant circle bundle. The other connections are
`A' + i θ` for real one-forms `θ`, and the Seiberg–Witten map (`TauCeti.SpinCStructure.monopoleMap`)
at `A' + i θ`, a positive spinor `ψ` and a perturbation `η` is

`(F⁺_{A'} + d⁺θ - q(ψ) - η, D_{A'} ψ + (i / 2) c(θ♯) ψ)`.

For real orders `r > 2` and `t ≤ r - 1`, this file extends this formula to a map

`(H^r(Λ¹) × H^r(W⁺)) × H^t(Λ⁺) → H^t(Λ⁺) × H^t(W⁻)`

(`TauCeti.SpinCStructure.sobolevMonopoleMap`). The perturbation is a parameter with the regularity
of the target, one order below that of the connection and the spinor. The operators `d⁺` and
`D_{A'}` have order one, and the products `q(ψ)` and `c(θ♯) ψ` are defined in `H^r` since
`dim X < 2 r`.

The map is smooth. It is affine in `θ` and in `η` and quadratic in `(θ, ψ)`, so its Taylor expansion
at a point stops at order two. Its derivative at `((θ, ψ), η)` is

`((a, φ), h) ↦ (d⁺a - q'(ψ, φ) - h, D_{A'} φ + (i / 2) c(θ♯) φ + (i / 2) c(a♯) ψ)`,

where `q'` is the polarization of `q`.

The Sobolev spaces are those of square chart partitions `P₁`, `P₂`, `P₃`, `P₄` of the dual-density
bundles of `Λ¹`, `W⁺`, `Λ⁺`, `W⁻`. The Dirac operator and half Clifford multiplication are defined
for both chiralities, from `W^ε` to `W^{ε'}` with `ε' = -ε`; in the Seiberg–Witten map the negative
chirality is a parameter `ε` with `ε = -1`.

## Main definitions

* `TauCeti.SpinCStructure.sobolevSelfDualDerivL`: the operator `d⁺ : H^r(Λ¹) → H^t(Λ⁺)`.
* `TauCeti.SpinCStructure.sobolevHalfCliffordOneFormL`: the product
  `H^r(Λ¹) × H^r(W^ε) → H^r(W^{ε'})`, `(α, ψ) ↦ (i / 2) c(α♯) ψ`.
* `TauCeti.SpinCStructure.sobolevDiracL`: the Dirac operator `D_{A'} : H^r(W^ε) → H^t(W^{ε'})`.
* `TauCeti.SpinCStructure.sobolevMonopoleMap`: the Seiberg–Witten map on Sobolev spaces.
* `TauCeti.SpinCStructure.sobolevMonopoleMapDeriv`: the linearized map.

## Main results

* `TauCeti.SpinCStructure.sobolevDiracL_sobolevComplexStructureL`: the Dirac operator is complex
  linear.
* `TauCeti.SpinCStructure.sobolevMonopoleMap_add`: the exact Taylor expansion.
* `TauCeti.SpinCStructure.contDiff_sobolevMonopoleMap`: the map is smooth.
* `TauCeti.SpinCStructure.hasStrictFDerivAt_sobolevMonopoleMap`,
  `TauCeti.SpinCStructure.fderiv_sobolevMonopoleMap`: the derivative is the linearized map.
* `TauCeti.SpinCStructure.continuous_sobolevMonopoleMapDeriv`: the linearized map depends
  continuously on the connection and the spinor.

The comparison with the map on smooth sections is in
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.SmoothData`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped Manifold ContDiff

namespace TauCeti.SpinCStructure

open BundleDistribution SquareChartPartition TwoFormModel Orientation.HalfSpinModel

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
  {EX : Type*} [NormedAddCommGroup EX] [InnerProductSpace ℝ EX] [FiniteDimensional ℝ EX]
  [MeasurableSpace EX] [BorelSpace EX]
  {X : Type*} [TopologicalSpace X] [ChartedSpace EX X] [IsManifold 𝓘(ℝ, EX) ∞ X] [T2Space X]
  [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EX) ∞ EX (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x)]
  [ContinuousFiberNorm EX (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EX)]
  {s : SpinCStructure EX (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, EX) IC]
  (hs : ContMDiff (𝓘(ℝ, EX).prod IC) (𝓘(ℝ, EX).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

variable {κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₄]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, EX) ((EX [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, EX) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, EX) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, EX) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  {r t : ℝ} (hr : finrank ℝ EX < 2 * r) (ht : t + 1 ≤ r)

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "Λ⁺" => selfDual o hQ b

variable {A' : SmoothForm (𝓘(ℝ, EX).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  (cov : CovariantDerivative 𝓘(ℝ, EX) EX (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  -- Elaborating `cov` last keeps the norm of the model `EX` from being chosen for the fibres.
  (hcov : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ, EX)) (F := EX)
    (V := fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x) (by exact cov))
  (hA' : IsConnectionForm A')

/-! ### The linear and bilinear terms -/

/-- **The self-dual derivative on Sobolev spaces** `d⁺ : H^r(Λ¹) → H^t(Λ⁺)`, for `t + 1 ≤ r`: the
continuous extension of `TauCeti.SpinCStructure.selfDualDerivSection`
(`TauCeti.SpinCStructure.sobolevSelfDualDerivL_ofContMDiffSection`). -/
def sobolevSelfDualDerivL : P₁.sobolevSpace r →L[ℝ] P₃.sobolevSpace t :=
  P₁.sobolevDifferentialOperatorCLM P₃
    (s.selfDualDerivSection_mem_differentialOperators_one hs) (by exact_mod_cast ht)

/-- The operator `d⁺` on Sobolev spaces is the extension of `d⁺` on smooth sections as a
differential operator of order one
(`TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM`), for any proof `h` of
`t + 1 ≤ r` (taken as a binder, so that the statement carries no proof term). -/
theorem sobolevSelfDualDerivL_def (h : t + ((1 : ℕ) : ℝ) ≤ r) :
    sobolevSelfDualDerivL hs P₁ P₃ ht =
      P₁.sobolevDifferentialOperatorCLM P₃
        (s.selfDualDerivSection_mem_differentialOperators_one hs) h :=
  (rfl)

/-- **On smooth sections** the operator `d⁺` on Sobolev spaces is `d⁺`. -/
@[simp]
theorem sobolevSelfDualDerivL_ofContMDiffSection
    (α : Cₛ^∞⟮𝓘(ℝ, EX); EX [⋀^Fin 1]→L[ℝ] ℝ,
      fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x⟯) :
    sobolevSelfDualDerivL hs P₁ P₃ ht (P₁.ofContMDiffSection r α) =
      P₃.ofContMDiffSection t (s.selfDualDerivSection o hQ b hs α) :=
  P₁.sobolevDifferentialOperatorCLM_ofContMDiffSection P₃ _ _ α

/-! ### The chiral terms -/

section Chiral

variable {ε ε' : ℂ} (hε : ε' = -ε)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ ε' →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε' x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)

/-- **Half Clifford multiplication on Sobolev spaces**: for `dim X < 2 r`, the continuous bilinear
map `H^r(Λ¹) × H^r(W^ε) → H^r(W^{ε'})`, `(α, ψ) ↦ (i / 2) c(α♯) ψ`, for `ε' = -ε`. It extends
`TauCeti.SpinCStructure.halfCliffordOneFormSection`
(`TauCeti.SpinCStructure.sobolevHalfCliffordOneFormL_ofContMDiffSection`). -/
def sobolevHalfCliffordOneFormL :
    P₁.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₄.sobolevSpace r :=
  P₁.sobolevBilinOfFinrankLtTwoMulL P₂ P₄ (s.halfCliffordOneFormSection o hQ b ρ hρ hs hε) hr

/-- **On smooth sections** half Clifford multiplication on Sobolev spaces is the pointwise product
`x ↦ (i / 2) c(α x♯) ψ x`. -/
@[simp]
theorem sobolevHalfCliffordOneFormL_ofContMDiffSection
    (α : Cₛ^∞⟮𝓘(ℝ, EX); EX [⋀^Fin 1]→L[ℝ] ℝ,
      fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x⟯)
    (ψ : Cₛ^∞⟮𝓘(ℝ, EX); o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯) :
    sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄ (P₁.ofContMDiffSection r α)
        (P₂.ofContMDiffSection r ψ) =
      P₄.ofContMDiffSection r
        ⟨fun x ↦ s.halfCliffordOneFormSection o hQ b ρ hρ hs hε x (α x) (ψ x),
          ((s.halfCliffordOneFormSection o hQ b ρ hρ hs hε).contMDiff.clm_bundle_apply
            α.contMDiff).clm_bundle_apply ψ.contMDiff⟩ :=
  (P₁.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection P₂ P₄ _ hr α ψ).trans <|
    congrArg _ <| ContMDiffSection.ext fun x ↦ by simp only [ContMDiffSection.clmApply_apply]; rfl

/-- Lowering the order commutes with half Clifford multiplication. -/
theorem inclusion_sobolevHalfCliffordOneFormL {r' : ℝ} (hr' : finrank ℝ EX < 2 * r') (h : r' ≤ r)
    (α : P₁.sobolevSpace r) (ψ : P₂.sobolevSpace r) :
    P₄.inclusion h (sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄ α ψ) =
      sobolevHalfCliffordOneFormL hs P₁ hr' hε P₂ P₄ (P₁.inclusion h α) (P₂.inclusion h ψ) :=
  P₁.inclusion_sobolevBilinOfFinrankLtTwoMulL P₂ P₄ _ hr' hr h α ψ

/-- **The Dirac operator on Sobolev spaces** `D_{A'} : H^r(W^ε) → H^t(W^{ε'})`, for `t + 1 ≤ r` and
`ε' = -ε`: the continuous extension of `TauCeti.SpinCStructure.halfSpinorDiracSection`
(`TauCeti.SpinCStructure.sobolevDiracL_ofContMDiffSection`). -/
def sobolevDiracL : P₂.sobolevSpace r →L[ℝ] P₄.sobolevSpace t :=
  P₂.sobolevDifferentialOperatorCLM P₄
    (s.halfSpinorDiracSection_mem_differentialOperators_one hs cov hε hcov hA')
    (by exact_mod_cast ht)

/-- The Dirac operator on Sobolev spaces is the extension of the Dirac operator on smooth sections
as a differential operator of order one
(`TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM`), for any proof `h` of
`t + 1 ≤ r` (taken as a binder, so that the statement carries no proof term). -/
theorem sobolevDiracL_def (h : t + ((1 : ℕ) : ℝ) ≤ r) :
    sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ =
      P₂.sobolevDifferentialOperatorCLM P₄
        (s.halfSpinorDiracSection_mem_differentialOperators_one hs cov hε hcov hA') h :=
  (rfl)

/-- **On smooth sections** the Dirac operator on Sobolev spaces is the Dirac operator. -/
@[simp]
theorem sobolevDiracL_ofContMDiffSection
    (ψ : Cₛ^∞⟮𝓘(ℝ, EX); o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯) :
    sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ (P₂.ofContMDiffSection r ψ) =
      P₄.ofContMDiffSection t (s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ψ) :=
  P₂.sobolevDifferentialOperatorCLM_ofContMDiffSection P₄ _ _ ψ

/-- **The Dirac operator on Sobolev spaces is complex linear**: it commutes with multiplication by
`i`. -/
@[simp]
theorem sobolevDiracL_sobolevComplexStructureL (ψ : P₂.sobolevSpace r) :
    sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ (P₂.sobolevComplexStructureL r ψ) =
      P₄.sobolevComplexStructureL t (sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ ψ) := by
  induction ψ using (P₂.denseRange_ofContMDiffSection r).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih ψ =>
    simp only [sobolevComplexStructureL_ofContMDiffSection, sobolevDiracL_ofContMDiffSection]
    congr 1
    ext x : 1
    have h : ⇑(ContMDiffSection.clmApply ⟨_, contMDiff_smulIEquiv_bundle⟩ ψ) =
        fun y ↦ Complex.I • ψ y := funext fun y ↦ by simp
    simpa [h] using s.halfSpinorDiracOperator_complex_smul hs A' cov hε hcov Complex.I
      (ψ.contMDiff.mdifferentiable (by simp) x)

/-- The Dirac operator on Sobolev spaces intertwines the complex structures of the two spaces of
Sobolev spinors. -/
theorem isComplexLinearMap_sobolevDiracL :
    IsComplexLinearMap (P₂.sobolevAlmostComplexStructure r) (P₄.sobolevAlmostComplexStructure t)
      (sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ : P₂.sobolevSpace r →ₗ[ℝ] P₄.sobolevSpace t) :=
  (isComplexLinearMap_iff_apply _ _ _).2 fun ψ ↦ by simp

end Chiral

/-! ### The Seiberg–Witten map -/

variable {ε : ℂ} (hε : ε = -1)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)

/-- **The Seiberg–Witten map on Sobolev spaces**, with the perturbation as a parameter. On a compact
Riemannian four-manifold `X`, for `r > 2` and `t + 1 ≤ r`, it is the map
`((H^r(Λ¹) × H^r(W⁺)) × H^t(Λ⁺)) → H^t(Λ⁺) × H^t(W⁻)`,
`((θ, ψ), η) ↦ (F⁺_{A'} + d⁺θ - q(ψ) - η, D_{A'} ψ + (i / 2) c(θ♯) ψ)`.

Here `A'` is a smooth connection form on the determinant circle bundle, and `θ` is the coordinate of
the connection `A = A' + i θ`. On smooth data the value is `(F_A⁺ - q(ψ) - η, D_A ψ)`
(`TauCeti.SpinCStructure.sobolevMonopoleMap_ofContMDiffSection`). -/
def sobolevMonopoleMap (x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) :
    P₃.sobolevSpace t × P₄.sobolevSpace t :=
  (P₃.ofContMDiffSection t (s.selfDualCurvatureSection o hQ b hs hA') +
      sobolevSelfDualDerivL hs P₁ P₃ ht x.1.1 -
      P₃.inclusion (by linarith) (s.sobolevQuadraticTwoFormSelfDual P₂ P₃ hr x.1.2) - x.2,
    sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ x.1.2 +
      P₄.inclusion (by linarith) (sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄ x.1.1 x.1.2))

/-- The defining formula of the Seiberg–Witten map on Sobolev spaces. -/
theorem sobolevMonopoleMap_apply (x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) :
    sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ x =
      (P₃.ofContMDiffSection t (s.selfDualCurvatureSection o hQ b hs hA') +
          sobolevSelfDualDerivL hs P₁ P₃ ht x.1.1 -
          P₃.inclusion (by linarith) (s.sobolevQuadraticTwoFormSelfDual P₂ P₃ hr x.1.2) - x.2,
        sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ x.1.2 +
          P₄.inclusion (by linarith) (sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄ x.1.1 x.1.2)) :=
  (rfl)

/-- **The linearized Seiberg–Witten map on Sobolev spaces** at a pair `(θ, ψ)`, including the
derivative in the perturbation: the continuous linear map
`((a, φ), h) ↦ (d⁺a - q'(ψ, φ) - h, D_{A'} φ + (i / 2) c(θ♯) φ + (i / 2) c(a♯) ψ)`, where `q'` is
the polarization of `q`. It does not depend on the perturbation. -/
def sobolevMonopoleMapDeriv (θ : P₁.sobolevSpace r) (ψ : P₂.sobolevSpace r) :
    (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t →L[ℝ]
      P₃.sobolevSpace t × P₄.sobolevSpace t :=
  let p₁ : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t →L[ℝ] P₁.sobolevSpace r :=
    .fst ℝ _ _ ∘L .fst ℝ _ _
  let p₂ : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t →L[ℝ] P₂.sobolevSpace r :=
    .snd ℝ _ _ ∘L .fst ℝ _ _
  (sobolevSelfDualDerivL hs P₁ P₃ ht ∘L p₁ -
      P₃.inclusion (by linarith) ∘L s.sobolevQuadraticTwoFormSelfDualPolarL P₂ P₃ hr ψ ∘L p₂ -
      ContinuousLinearMap.snd ℝ _ _).prod
    (sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ ∘L p₂ +
      P₄.inclusion (by linarith) ∘L (sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄ θ ∘L p₂ +
        (sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄).flip ψ ∘L p₁))

/-- **The formula for the linearized Seiberg–Witten map.** -/
@[simp]
theorem sobolevMonopoleMapDeriv_apply (θ : P₁.sobolevSpace r) (ψ : P₂.sobolevSpace r)
    (h : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) :
    sobolevMonopoleMapDeriv hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ θ ψ h =
      (sobolevSelfDualDerivL hs P₁ P₃ ht h.1.1 -
          P₃.inclusion (by linarith)
            (s.sobolevQuadraticTwoFormSelfDualPolarL P₂ P₃ hr ψ h.1.2) - h.2,
        sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ h.1.2 +
          P₄.inclusion (by linarith) (sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄ θ h.1.2 +
            sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄ h.1.1 ψ)) :=
  (rfl)

/-- **The derivative in the perturbation** is `h ↦ (-h, 0)`. -/
theorem sobolevMonopoleMapDeriv_zero_prod (θ : P₁.sobolevSpace r) (ψ : P₂.sobolevSpace r)
    (h : P₃.sobolevSpace t) :
    sobolevMonopoleMapDeriv hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ θ ψ (0, h) = (-h, 0) := by
  rw [sobolevMonopoleMapDeriv_apply]
  simp only [Prod.fst_zero, Prod.snd_zero]
  rw [ContinuousLinearMap.map_zero₂]
  simp only [map_zero, sub_zero, zero_sub, add_zero]

/-- **The Seiberg–Witten map is quadratic**: its Taylor expansion at `x` stops at order two, with
remainder `(-q(φ), (i / 2) c(a♯) φ)` for the increment `h = ((a, φ), h')`. -/
theorem sobolevMonopoleMap_add (x h : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) :
    sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ (x + h) =
      sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ x +
        sobolevMonopoleMapDeriv hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ x.1.1 x.1.2 h +
        (-P₃.inclusion (by linarith) (s.sobolevQuadraticTwoFormSelfDual P₂ P₃ hr h.1.2),
          P₄.inclusion (by linarith)
            (sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄ h.1.1 h.1.2)) := by
  rw [sobolevMonopoleMapDeriv_apply, sobolevMonopoleMap_apply, sobolevMonopoleMap_apply]
  simp only [Prod.fst_add, Prod.snd_add, sobolevQuadraticTwoFormSelfDual_add, map_add,
    _root_.add_apply, Prod.mk_add_mk]
  exact Prod.ext (by dsimp only; abel) (by dsimp only; abel)

/-- **The Seiberg–Witten map on Sobolev spaces is smooth**, jointly in the connection, the spinor
and the perturbation. -/
theorem contDiff_sobolevMonopoleMap {n : ℕ∞ω} :
    ContDiff ℝ n (sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄) := by
  have h₁ : ContDiff ℝ n fun x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t ↦
      x.1.1 := contDiff_fst.comp contDiff_fst
  have h₂ : ContDiff ℝ n fun x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t ↦
      x.1.2 := contDiff_snd.comp contDiff_fst
  exact ((((contDiff_const.add ((sobolevSelfDualDerivL hs P₁ P₃ ht).contDiff.comp h₁))).sub
    ((P₃.inclusion _).contDiff.comp
      ((contDiff_sobolevQuadraticTwoFormSelfDual P₃ hr).comp h₂))).sub contDiff_snd).prodMk
    (((sobolevDiracL hs ht cov hcov hA' hε P₂ P₄).contDiff.comp h₂).add
      ((P₄.inclusion _).contDiff.comp
        ((sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄).isBoundedBilinearMap.contDiff.comp₂
          h₁ h₂)))

/-- **The derivative of the Seiberg–Witten map on Sobolev spaces** at `((θ, ψ), η)` is the
linearized map `TauCeti.SpinCStructure.sobolevMonopoleMapDeriv` at `(θ, ψ)`. -/
theorem hasStrictFDerivAt_sobolevMonopoleMap
    (x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) :
    HasStrictFDerivAt (sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄)
      (sobolevMonopoleMapDeriv hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ x.1.1 x.1.2) x := by
  have h₁ : HasStrictFDerivAt (fun x : (P₁.sobolevSpace r × P₂.sobolevSpace r) ×
      P₃.sobolevSpace t ↦ x.1.1) (.fst ℝ _ _ ∘L .fst ℝ _ _) x := hasStrictFDerivAt_fst.fst
  have h₂ : HasStrictFDerivAt (fun x : (P₁.sobolevSpace r × P₂.sobolevSpace r) ×
      P₃.sobolevSpace t ↦ x.1.2) (.snd ℝ _ _ ∘L .fst ℝ _ _) x := hasStrictFDerivAt_fst.snd
  have hF := (((sobolevSelfDualDerivL hs P₁ P₃ ht).hasStrictFDerivAt.comp x h₁).const_add
    (P₃.ofContMDiffSection t (s.selfDualCurvatureSection o hQ b hs hA'))).sub
    ((P₃.inclusion (show t ≤ r by linarith)).hasStrictFDerivAt.comp x
      ((hasStrictFDerivAt_sobolevQuadraticTwoFormSelfDual P₃ hr x.1.2).comp x h₂))
  have hD := ((sobolevDiracL hs ht cov hcov hA' hε P₂ P₄).hasStrictFDerivAt.comp x h₂).add
    ((P₄.inclusion (show t ≤ r by linarith)).hasStrictFDerivAt.comp x
      ((sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄).hasStrictFDerivAt_of_bilinear h₁ h₂))
  exact ((hF.sub hasStrictFDerivAt_snd).prodMk hD).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦
      (sobolevMonopoleMapDeriv_apply hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ _ _ h).symm)

/-- The Fréchet derivative of the Seiberg–Witten map on Sobolev spaces is the linearized map. -/
@[simp]
theorem fderiv_sobolevMonopoleMap
    (x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) :
    fderiv ℝ (sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄) x =
      sobolevMonopoleMapDeriv hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ x.1.1 x.1.2 :=
  (hasStrictFDerivAt_sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ x).hasFDerivAt.fderiv

/-- **The linearized Seiberg–Witten map depends continuously on the pair `(θ, ψ)`**, for the
operator norm. -/
theorem continuous_sobolevMonopoleMapDeriv :
    Continuous fun y : P₁.sobolevSpace r × P₂.sobolevSpace r ↦
      sobolevMonopoleMapDeriv hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ y.1 y.2 :=
  (((contDiff_sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄
    (n := 1)).continuous_fderiv one_ne_zero).comp (.prodMk_left (0 : P₃.sobolevSpace t))).congr
      fun y ↦ fderiv_sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄ (y, 0)

end TauCeti.SpinCStructure
