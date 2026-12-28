/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.ChargeConjugation

/-!
# Charge conjugation of the Seiberg–Witten map on Sobolev spaces

Let `s` be a smooth `Spinᶜ` structure on a compact Riemannian four-manifold `X` with charge
conjugate `s'`, and let `A` be a smooth determinant connection of `s` with conjugate `Ā`. In the
coordinate `θ` of the connection `A + i θ`, whose conjugate is `Ā - i θ`, charge conjugation of
connections, spinors and perturbations is the isomorphism of Sobolev spaces

`C ((θ, ψ), η) = ((-θ, Θ ψ), -κ η)`,

where `Θ` is charge conjugation of spinors and `κ` is the identification of the self-dual two-forms
of `s` and `s'`. This file proves that the Seiberg–Witten maps `M` of `(s, A)` and `M'` of `(s', Ā)`
satisfy

`M' (C x) = C₀ (M x)`, where `C₀ (ω, φ) = (-κ ω, Θ φ)`.

So `C` carries the solutions of the Seiberg–Witten equations of `s` with perturbation `η` to those
of `s'` with perturbation `-κ η`, for solutions of Sobolev regularity. Differentiating the relation
gives the same one for the linearized maps. In particular, for a fixed perturbation, the linearized
equations at a configuration and at its charge conjugate are surjective together, and `C`
identifies their solutions: charge conjugation preserves regular solutions.

## Main definitions

* `TauCeti.SpinCStructure.sobolevMonopoleChargeConjEquiv`: the isomorphism `C` of connections,
  spinors and perturbations.
* `TauCeti.SpinCStructure.sobolevMonopoleValueChargeConjEquiv`: the isomorphism `C₀` of values.

## Main results

* `TauCeti.SpinCStructure.sobolevMonopoleMap_chargeConj`: the relation `M' ∘ C = C₀ ∘ M`.
* `TauCeti.SpinCStructure.sobolevMonopoleMap_chargeConj_eq_zero_iff`: charge conjugation of
  solutions.
* `TauCeti.SpinCStructure.sobolevMonopoleMapDeriv_chargeConj`: the relation for the linearized maps.
* `TauCeti.SpinCStructure.surjective_sobolevMonopoleMapDeriv_chargeConj_iff` and
  `TauCeti.SpinCStructure.sobolevMonopoleMapDeriv_chargeConj_eq_zero_iff`: regularity and the
  solutions of the linearized equations, for a fixed perturbation.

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

variable {ε ε' : ℂ} (hε : ε = -1) (hε' : ε' = -1)
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, EX) ((EX [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, EX) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, EX) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₂' : SquareChartPartition κ₂' 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ' hρ' 1 →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' 1 x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, EX) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₃' : SquareChartPartition κ₃' 𝓘(ℝ, EX) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  (P₄' : SquareChartPartition κ₄' 𝓘(ℝ, EX) (o.HalfSpinModel hQ b ρ' hρ' ε' →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' ε' x →L[ℝ] DensityBundle 𝓘(ℝ, EX) X x)
  {r t : ℝ}

/-! ### Charge conjugation of configurations and of values -/

variable (r t) in
/-- **Charge conjugation of Sobolev configurations and perturbations**:
`((θ, ψ), η) ↦ ((-θ, Θ ψ), -κ η)`, where `θ` is the coordinate of the determinant connection
`A + i θ` of `s`, and `-θ` that of the conjugate connection `Ā - i θ` of the charge conjugate. -/
def sobolevMonopoleChargeConjEquiv :
    ((P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) ≃L[ℝ]
      (P₁.sobolevSpace r × P₂'.sobolevSpace r) × P₃'.sobolevSpace t :=
  ((ContinuousLinearEquiv.neg ℝ).prodCongr
      (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r)).prodCongr
    ((s.sobolevSelfDualChargeConjEquiv P₃ P₃' t).trans (ContinuousLinearEquiv.neg ℝ))

/-- The defining formula of charge conjugation of Sobolev configurations and perturbations. -/
@[simp]
theorem sobolevMonopoleChargeConjEquiv_apply
    (x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) :
    s.sobolevMonopoleChargeConjEquiv j hj P₁ P₂ P₂' P₃ P₃' r t x =
      ((-x.1.1, s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r x.1.2),
        -s.sobolevSelfDualChargeConjEquiv P₃ P₃' t x.2) :=
  (rfl)

/-- The inverse of charge conjugation of Sobolev configurations and perturbations:
`((θ, ψ), η) ↦ ((-θ, Θ⁻¹ ψ), -κ⁻¹ η)`. -/
@[simp]
theorem sobolevMonopoleChargeConjEquiv_symm_apply
    (y : (P₁.sobolevSpace r × P₂'.sobolevSpace r) × P₃'.sobolevSpace t) :
    (s.sobolevMonopoleChargeConjEquiv j hj P₁ P₂ P₂' P₃ P₃' r t).symm y =
      ((-y.1.1, (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r).symm y.1.2),
        -(s.sobolevSelfDualChargeConjEquiv P₃ P₃' t).symm y.2) :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 (by simp)

variable (t) in
/-- **Charge conjugation of the values of the Seiberg–Witten map**: `(ω, φ) ↦ (-κ ω, Θ φ)` for a
self-dual two-form `ω` and a negative spinor `φ`. -/
def sobolevMonopoleValueChargeConjEquiv :
    (P₃.sobolevSpace t × P₄.sobolevSpace t) ≃L[ℝ] P₃'.sobolevSpace t × P₄'.sobolevSpace t :=
  ((s.sobolevSelfDualChargeConjEquiv P₃ P₃' t).trans (ContinuousLinearEquiv.neg ℝ)).prodCongr
    (s.sobolevSpinorChargeConjEquiv j hj (by simp [hε, hε']) P₄ P₄' t)

/-- The defining formula of charge conjugation of the values of the Seiberg–Witten map. -/
@[simp]
theorem sobolevMonopoleValueChargeConjEquiv_apply (y : P₃.sobolevSpace t × P₄.sobolevSpace t) :
    s.sobolevMonopoleValueChargeConjEquiv j hj hε hε' P₃ P₃' P₄ P₄' t y =
      (-s.sobolevSelfDualChargeConjEquiv P₃ P₃' t y.1,
        s.sobolevSpinorChargeConjEquiv j hj (by simp [hε, hε']) P₄ P₄' t y.2) :=
  (rfl)

/-- The inverse of charge conjugation of the values of the Seiberg–Witten map:
`(ω, φ) ↦ (-κ⁻¹ ω, Θ⁻¹ φ)`. -/
@[simp]
theorem sobolevMonopoleValueChargeConjEquiv_symm_apply
    (z : P₃'.sobolevSpace t × P₄'.sobolevSpace t) :
    (s.sobolevMonopoleValueChargeConjEquiv j hj hε hε' P₃ P₃' P₄ P₄' t).symm z =
      (-(s.sobolevSelfDualChargeConjEquiv P₃ P₃' t).symm z.1,
        (s.sobolevSpinorChargeConjEquiv j hj (by simp [hε, hε']) P₄ P₄' t).symm z.2) :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 (by simp)

/-! ### The Seiberg–Witten map -/

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, EX) ∞ EX (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x)]
  [ContinuousFiberNorm EX (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EX)]
  (hs : ContMDiff (𝓘(ℝ, EX).prod IC) (𝓘(ℝ, EX).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A : SmoothForm (𝓘(ℝ, EX).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  (cov : CovariantDerivative 𝓘(ℝ, EX) EX (fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  -- Elaborating `cov` last keeps the norm of the model `EX` from being chosen for the fibres.
  (hcov : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ, EX)) (F := EX)
    (V := fun x : X ↦ TangentSpace 𝓘(ℝ, EX) x) (by exact cov))
  (hA : IsConnectionForm A)
  (hr : finrank ℝ EX < 2 * r) (ht : t + 1 ≤ r)

/-- **Charge conjugation of the Seiberg–Witten map on Sobolev spaces.** The Seiberg–Witten map of
the charge conjugate, with base connection `Ā`, at `((-θ, Θ ψ), -κ η)` is the image of that of `s`,
with base connection `A`, at `((θ, ψ), η)` under `(ω, φ) ↦ (-κ ω, Θ φ)`. -/
theorem sobolevMonopoleMap_chargeConj
    (x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) :
    sobolevMonopoleMap (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₃' hr ht cov hcov
        (s.isConnectionForm_conjDetConnection hA) hε' P₂' P₄'
        (s.sobolevMonopoleChargeConjEquiv j hj P₁ P₂ P₂' P₃ P₃' r t x) =
      s.sobolevMonopoleValueChargeConjEquiv j hj hε hε' P₃ P₃' P₄ P₄' t
        (sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA hε P₂ P₄ x) := by
  rw [sobolevMonopoleMap_apply, sobolevMonopoleMap_apply, sobolevMonopoleChargeConjEquiv_apply,
    sobolevMonopoleValueChargeConjEquiv_apply]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [s.selfDualCurvatureSection_chargeConj_conjDetConnection hs hA, map_neg, map_neg,
      ← sobolevSelfDualChargeConjEquiv_ofContMDiffSection s P₃ P₃',
      s.sobolevSelfDualDerivL_chargeConj hs P₁ P₃ P₃' ht,
      s.sobolevQuadraticTwoFormSelfDual_sobolevSpinorChargeConjEquiv j hj P₂ P₂' P₃ P₃' hr,
      map_neg, s.inclusion_sobolevSelfDualChargeConjEquiv P₃ P₃', map_sub, map_sub, map_add]
    abel
  · dsimp only
    rw [s.sobolevDiracL_sobolevSpinorChargeConjEquiv j hj hs (map_one _) hε hε' P₂ P₂' P₄ P₄' cov
        hcov hA ht, ContinuousLinearMap.map_neg₂,
      s.sobolevHalfCliffordOneFormL_sobolevSpinorChargeConjEquiv j hj hs (map_one _) hε hε' P₁ P₂
        P₂' P₄ P₄' hr, neg_neg, s.inclusion_sobolevSpinorChargeConjEquiv j hj _ P₄ P₄', map_add]

/-- **Charge conjugation of the Seiberg–Witten equations on Sobolev spaces**: `(-θ, Θ ψ)` solves the
equations of the charge conjugate with perturbation `-κ η` exactly when `(θ, ψ)` solves those of `s`
with perturbation `η`. -/
theorem sobolevMonopoleMap_chargeConj_eq_zero_iff
    (x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) :
    sobolevMonopoleMap (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₃' hr ht cov hcov
        (s.isConnectionForm_conjDetConnection hA) hε' P₂' P₄'
        (s.sobolevMonopoleChargeConjEquiv j hj P₁ P₂ P₂' P₃ P₃' r t x) = 0 ↔
      sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA hε P₂ P₄ x = 0 := by
  rw [s.sobolevMonopoleMap_chargeConj j hj hε hε' P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs cov hcov
    hA hr ht,
    ContinuousLinearEquiv.map_eq_zero_iff]

/-! ### The linearized equations -/

/-- **Charge conjugation of the linearized Seiberg–Witten map**: the linearized map of the charge
conjugate at `(-θ, Θ ψ)` corresponds to that of `s` at `(θ, ψ)`. -/
theorem sobolevMonopoleMapDeriv_chargeConj (θ : P₁.sobolevSpace r) (ψ : P₂.sobolevSpace r)
    (h : (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace t) :
    sobolevMonopoleMapDeriv (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₃' hr ht cov
        hcov (s.isConnectionForm_conjDetConnection hA) hε' P₂' P₄' (-θ)
        (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r ψ)
        (s.sobolevMonopoleChargeConjEquiv j hj P₁ P₂ P₂' P₃ P₃' r t h) =
      s.sobolevMonopoleValueChargeConjEquiv j hj hε hε' P₃ P₃' P₄ P₄' t
        (sobolevMonopoleMapDeriv hs P₁ P₃ hr ht cov hcov hA hε P₂ P₄ θ ψ h) := by
  let C := s.sobolevMonopoleChargeConjEquiv j hj P₁ P₂ P₂' P₃ P₃' r t
  let C₀ := s.sobolevMonopoleValueChargeConjEquiv j hj hε hε' P₃ P₃' P₄ P₄' t
  -- Both sides are derivatives of the two sides of `M' ∘ C = C₀ ∘ M` at `((θ, ψ), 0)`.
  have h₁ := (hasStrictFDerivAt_sobolevMonopoleMap
    (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₃' hr ht cov hcov
    (s.isConnectionForm_conjDetConnection hA) hε' P₂' P₄' (C ((θ, ψ), 0))).hasFDerivAt.comp _
      C.hasFDerivAt
  have h₂ := C₀.hasFDerivAt.comp _ (hasStrictFDerivAt_sobolevMonopoleMap hs P₁ P₃ hr ht cov hcov hA
    hε P₂ P₄ ((θ, ψ), 0)).hasFDerivAt
  -- The base point `C ((θ, ψ), 0)` has first component `(-θ, Θ ψ)`.
  rw [s.sobolevMonopoleChargeConjEquiv_apply j hj P₁ P₂ P₂' P₃ P₃' ((θ, ψ), 0)] at h₁
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq (.of_forall
    (s.sobolevMonopoleMap_chargeConj j hj hε hε' P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs cov hcov
    hA hr ht)))) h

/-- **Charge conjugation of solutions of the linearized equations**, for a fixed perturbation:
`(-a, Θ φ)` solves the linearized equations of the charge conjugate at `(-θ, Θ ψ)` exactly when
`(a, φ)` solves those of `s` at `(θ, ψ)`. -/
theorem sobolevMonopoleMapDeriv_chargeConj_eq_zero_iff (θ : P₁.sobolevSpace r)
    (ψ : P₂.sobolevSpace r) (a : P₁.sobolevSpace r) (φ : P₂.sobolevSpace r) :
    sobolevMonopoleMapDeriv (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₃' hr ht cov
        hcov (s.isConnectionForm_conjDetConnection hA) hε' P₂' P₄' (-θ)
        (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r ψ)
        ((-a, s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r φ), 0) = 0 ↔
      sobolevMonopoleMapDeriv hs P₁ P₃ hr ht cov hcov hA hε P₂ P₄ θ ψ ((a, φ), 0) = 0 := by
  have h := s.sobolevMonopoleMapDeriv_chargeConj j hj hε hε' P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs cov hcov
    hA hr ht θ ψ ((a, φ), 0)
  rw [sobolevMonopoleChargeConjEquiv_apply] at h
  simp only [map_zero, neg_zero] at h
  rw [h, ContinuousLinearEquiv.map_eq_zero_iff]

/-- **Charge conjugation preserves regularity**: for a fixed perturbation, the linearized
Seiberg–Witten equations of the charge conjugate at `(-θ, Θ ψ)` are surjective exactly when those
of `s` at `(θ, ψ)` are. -/
theorem surjective_sobolevMonopoleMapDeriv_chargeConj_iff (θ : P₁.sobolevSpace r)
    (ψ : P₂.sobolevSpace r) :
    (Function.Surjective fun a : P₁.sobolevSpace r × P₂'.sobolevSpace r ↦
      sobolevMonopoleMapDeriv (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₃' hr ht cov
        hcov (s.isConnectionForm_conjDetConnection hA) hε' P₂' P₄' (-θ)
        (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r ψ) (a, 0)) ↔
      Function.Surjective fun a : P₁.sobolevSpace r × P₂.sobolevSpace r ↦
        sobolevMonopoleMapDeriv hs P₁ P₃ hr ht cov hcov hA hε P₂ P₄ θ ψ (a, 0) := by
  let e := (ContinuousLinearEquiv.neg ℝ (M := P₁.sobolevSpace r)).prodCongr
    (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r)
  let C₀ := s.sobolevMonopoleValueChargeConjEquiv j hj hε hε' P₃ P₃' P₄ P₄' t
  rw [← Function.Surjective.of_comp_iff _ e.surjective,
    ← Function.Surjective.of_comp_iff' C₀.bijective]
  refine iff_of_eq (congrArg _ (funext fun a ↦ ?_))
  have he : e a = (-a.1, s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r a.2) := by
    simp [e, ContinuousLinearEquiv.prodCongr_apply]
  rw [Function.comp_apply, Function.comp_apply, he]
  have h := s.sobolevMonopoleMapDeriv_chargeConj j hj hε hε' P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs cov hcov
    hA hr ht θ ψ (a, 0)
  rw [sobolevMonopoleChargeConjEquiv_apply] at h
  simp only [map_zero, neg_zero] at h
  exact h

end TauCeti.SpinCStructure
