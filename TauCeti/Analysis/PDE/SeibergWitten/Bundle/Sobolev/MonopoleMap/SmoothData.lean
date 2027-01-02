/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.MonopoleMap.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.Configuration.Topology
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Basic

/-!
# The Seiberg–Witten map on Sobolev spaces at smooth data

The Seiberg–Witten map on Sobolev spaces (`TauCeti.SpinCStructure.sobolevMonopoleMap`) is defined by
a formula in the coordinate `θ` of the connection `A = A' + i θ`. This file relates it to the
Seiberg–Witten map of smooth sections (`TauCeti.SpinCStructure.monopoleMap`).

At smooth data `(θ, ψ, η)` its value is the class of `(F_A⁺ - q(ψ) - η, D_A ψ)`, so it vanishes
there exactly when `(A, ψ)` solves the smooth Seiberg–Witten equations with perturbation `η`. The
base connection `A'` is only a choice of origin: passing to the base connection `A' + i θ`
translates the coordinate of the connection by `θ`. For the Dirac operator on `H^r` this is the
identity `D_{A' + iθ} = D_{A'} + (i / 2) c(θ♯)`, which extends from smooth spinors by density.

## Main results

* `TauCeti.SpinCStructure.sobolevMonopoleMap_ofContMDiffSection`: the value at smooth data.
* `TauCeti.SpinCStructure.sobolevMonopoleMap_ofContMDiffSection_eq_zero_iff`: the smooth zeros.
* `TauCeti.SpinCStructure.MonopoleConfiguration.sobolevMonopoleMap_sobolevCoordinates_eq_zero_iff`:
  the solutions are the zeros of the Seiberg–Witten map in `H^r` coordinates.
* `TauCeti.SpinCStructure.sobolevMonopoleMap_add_mpullback_proj_mapCoeff`: the change of the base
  connection.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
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
  (θ : SmoothForm 𝓘(ℝ, EX) X ℝ 1)
  (hA'' : IsConnectionForm
    (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ 𝓘(ℝ, EX) (𝓡 1))
      (SmoothForm.mapCoeff realToCircleLieAlgebra θ)))

section Chiral

variable {ε ε' : ℂ} (hε : ε' = -ε)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ ε' →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε' x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)

/-- **Change of the base connection in the Dirac operator on Sobolev spaces**:
`D_{A' + iθ} = D_{A'} + (i / 2) c(θ♯)`, for a smooth real one-form `θ`. -/
theorem sobolevDiracL_add_mpullback_proj_mapCoeff (ψ : P₂.sobolevSpace r) :
    sobolevDiracL hs ht cov hcov hA'' hε P₂ P₄ ψ =
      sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ ψ +
        P₄.inclusion (by linarith) (sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄
          (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ)) ψ) := by
  refine congrFun ((P₂.denseRange_ofContMDiffSection r).equalizer
    (sobolevDiracL hs ht cov hcov hA'' hε P₂ P₄).continuous
    (sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ + P₄.inclusion (show t ≤ r by linarith) ∘L
      sobolevHalfCliffordOneFormL hs P₁ hr hε P₂ P₄
        (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ))).continuous
    (funext fun φ ↦ ?_)) ψ
  rw [Function.comp_apply, Function.comp_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    sobolevDiracL_ofContMDiffSection, sobolevDiracL_ofContMDiffSection,
    sobolevHalfCliffordOneFormL_ofContMDiffSection, inclusion_ofContMDiffSection, ← map_add,
    halfSpinorDiracSection_add_mpullback_proj_mapCoeff s hs cov hε hcov hA' θ hA'']

end Chiral

variable {ε : ℂ} (hε : ε = -1)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)

/-- **The Seiberg–Witten map on Sobolev spaces extends the map of smooth sections**: at a smooth
one-form `θ`, a smooth spinor `ψ` and a smooth perturbation `η` its value is the class of
`(F_A⁺ - q(ψ) - η, D_A ψ)`, for the connection `A = A' + i θ`. -/
theorem sobolevMonopoleMap_ofContMDiffSection
    (ψ : Cₛ^∞⟮𝓘(ℝ, EX); S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (η : Cₛ^∞⟮𝓘(ℝ, EX); Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) :
    sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄
        ((P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ),
          P₂.ofContMDiffSection r ψ), P₃.ofContMDiffSection t η) =
      (P₃.ofContMDiffSection t (s.monopoleMap o hQ b ρ hρ hs cov hε hcov hA'' ψ η).1,
        P₄.ofContMDiffSection t (s.monopoleMap o hQ b ρ hρ hs cov hε hcov hA'' ψ η).2) := by
  rw [sobolevMonopoleMap_apply, monopoleMap_def,
    halfSpinorDiracSection_add_mpullback_proj_mapCoeff s hs cov hε hcov hA' θ hA'',
    selfDualCurvatureSection_add_mpullback_proj_mapCoeff s hs hA' θ hA'',
    sobolevSelfDualDerivL_ofContMDiffSection, sobolevDiracL_ofContMDiffSection,
    sobolevHalfCliffordOneFormL_ofContMDiffSection,
    sobolevQuadraticTwoFormSelfDual_ofContMDiffSection, inclusion_ofContMDiffSection,
    inclusion_ofContMDiffSection, map_sub, map_sub, map_add, map_add]

/-- **Smooth zeros of the map on Sobolev spaces are smooth monopoles**: at smooth data the map on
Sobolev spaces vanishes exactly when `F_A⁺ = q(ψ) + η` and `D_A ψ = 0`, for `A = A' + i θ`. -/
theorem sobolevMonopoleMap_ofContMDiffSection_eq_zero_iff
    (ψ : Cₛ^∞⟮𝓘(ℝ, EX); S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (η : Cₛ^∞⟮𝓘(ℝ, EX); Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) :
    sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄
        ((P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ),
          P₂.ofContMDiffSection r ψ), P₃.ofContMDiffSection t η) = 0 ↔
      s.monopoleMap o hQ b ρ hρ hs cov hε hcov hA'' ψ η = 0 := by
  rw [sobolevMonopoleMap_ofContMDiffSection hs P₁ P₃ hr ht cov hcov hA' θ hA'' hε P₂ P₄,
    Prod.mk_eq_zero, Prod.ext_iff]
  exact and_congr (map_eq_zero_iff _ (P₃.ofContMDiffSection_injective t))
    (map_eq_zero_iff _ (P₄.ofContMDiffSection_injective t))

/-- **Solutions are the zeros of the Seiberg–Witten map in Sobolev coordinates**: a smooth
configuration solves the equations with perturbation `η` exactly when the Seiberg–Witten map on
Sobolev spaces vanishes at its `H^r` coordinates and at the class of `η⁺`. -/
theorem MonopoleConfiguration.sobolevMonopoleMap_sobolevCoordinates_eq_zero_iff
    (A₀ : s.DetConnection 𝓘(ℝ, EX)) (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, EX))
    {η : SmoothForm 𝓘(ℝ, EX) X ℝ 2} :
    sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov A₀.isConnectionForm hε P₂ P₄
      (sobolevCoordinates P₁ P₂ r A₀ c, P₃.ofContMDiffSection t
        (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η))) = 0 ↔
      c.IsSolution hs hcov η := by
  subst hε
  have hA := coe_eq_add_mpullback_relativeOneForm (A₀ := A₀) (A := c.connection)
  have h : sobolevCoordinates P₁ P₂ r A₀ c = (P₁.ofContMDiffSection r
      (SmoothBundleForm.toContMDiffSection (relativeOneForm A₀ c.connection)),
      P₂.ofContMDiffSection r c.spinor) :=
    Prod.ext (sobolevCoordinates_fst ..) (sobolevCoordinates_snd ..)
  rw [h, sobolevMonopoleMap_ofContMDiffSection_eq_zero_iff hs P₁ P₃ hr ht cov hcov
    A₀.isConnectionForm (relativeOneForm A₀ c.connection) (hA ▸ c.connection.isConnectionForm) rfl
    P₂ P₄ c.spinor _, isSolution_def]
  congr! 2
  exact hA.symm

/-- **Change of the base connection in the Seiberg–Witten map**: the map on Sobolev spaces with base
connection `A' + i θ` is the map with base connection `A'`, precomposed with the translation
`α ↦ θ + α` of the coordinate of the connection. -/
theorem sobolevMonopoleMap_add_mpullback_proj_mapCoeff
    (x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) :
    sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA'' hε P₂ P₄ x =
      sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA' hε P₂ P₄
        ((P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ) + x.1.1, x.1.2),
          x.2) := by
  rw [sobolevMonopoleMap_apply, sobolevMonopoleMap_apply,
    sobolevDiracL_add_mpullback_proj_mapCoeff hs P₁ hr ht cov hcov hA' θ hA'' hε P₂ P₄,
    selfDualCurvatureSection_add_mpullback_proj_mapCoeff s hs hA' θ hA'']
  simp only [map_add, _root_.add_apply, sobolevSelfDualDerivL_ofContMDiffSection, add_assoc]

end TauCeti.SpinCStructure
