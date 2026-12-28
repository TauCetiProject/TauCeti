/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCanonicalSpinor
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Invertible

/-!
# Taubes's canonical solution is nondegenerate for large `r`

Let `X` be a closed Riemannian four-manifold with an orthogonal almost complex structure `J`, and
let `u₀` be the canonical spinor of its canonical `Spinᶜ` structure
(`TauCeti.OrthonormalFrameBundle.canonicalSpinor`). When the Kähler form is closed, Taubes's
canonical connection `A₀` satisfies `D_(A₀)⁺ u₀ = 0`, and `(A₀, √r u₀)` solves the Seiberg–Witten
equations with perturbation `F_(A₀)⁺ - q(√r u₀)` for every `r ≥ 0`
(`TauCeti.OrthonormalFrameBundle.`
`halfSpinorDiracOperator_canonicalSpinor_eq_zero_of_phaseForm_eq_zero`).

This file proves that for large `r` this solution is a nondegenerate zero of the Seiberg–Witten
equations with their gauge fixing: the gauge-fixed linearization
(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection`)

`ℒ(θ, φ) = (2 div θ♯ + Re⟪i √r u₀, φ⟫, d⁺θ - q'(√r u₀, φ), D_A⁺ φ + (i / 2) c(θ♯) (√r u₀))`

is bijective on smooth sections, and is an isomorphism `H^(t + 1) → H^t` of Sobolev spaces for every
real `t`. It follows that the gauge-fixed linearization of the canonical `Spinᶜ` structure has
index zero at every smooth positive spinor, not only at `√r u₀`: the expected dimension of the
moduli space of the canonical `Spinᶜ` structure is zero.

These are the statements for nowhere-vanishing spinors of
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Invertible`, applied to `u₀`,
which has constant nonzero norm. They use neither the closedness of the Kähler form nor the choice
of `A₀`, so they are stated for every connection `A` on the determinant circle bundle.

## Main results

* `TauCeti.OrthonormalFrameBundle.`
  `exists_forall_bijective_gaugeFixedLinearizationSection_sqrt_smul_canonicalSpinor`: the
  linearization at `(A, √r u₀)` is bijective on smooth sections for large `r`.
* `TauCeti.OrthonormalFrameBundle.`
  `exists_forall_bijective_sobolev_gaugeFixedLinearizationSection_sqrt_smul_canonicalSpinor`: it is
  bijective from `H^(t + 1)` to `H^t` for large `r` and every `t`.
* `TauCeti.OrthonormalFrameBundle.`
  `index_sobolev_gaugeFixedLinearizationSection_canonicalSpinCStructure_eq_zero`: on the canonical
  `Spinᶜ` structure the gauge-fixed linearization has index zero.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
-/

public section

noncomputable section

open Bundle Manifold Module MeasureTheory CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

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
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, CoordinateSpace n) x ≃ₗᵢ[ℝ]
    TangentSpace 𝓘(ℝ, CoordinateSpace n) x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ : Continuous fun v : TangentBundle 𝓘(ℝ, CoordinateSpace n) X ↦
    (⟨v.proj, J v.proj v.snd⟩ : TangentBundle 𝓘(ℝ, CoordinateSpace n) X))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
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
local instance finiteDimensionalCanonicalInvertibleModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceInvertible (x : X) :
    Fact (finrank ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) = 4) :=
  ⟨(finrank_tangentSpace x).trans hF[n]⟩

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceInvertible :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  [ContMDiffFiberBundle ∞ SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF[n] e h₀ h₂).P
    𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal)
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF[n] e h₀ h₂).frameFiber))
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle
      (spinCDetCircleBundle 4 hpos (canonicalSpinCStructure hJ hJ₂ hJ₀ hF[n] e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}

/-- The canonical `Spinᶜ` structure of `J`. -/
local notation "s_J" => canonicalSpinCStructure hJ hJ₂ hJ₀ hF[n] e h₀ h₂

/-- The canonical spinor `u₀`, as a smooth section of `W⁺`. -/
local notation "u₀" => canonicalSpinorSection hJ hJ₂ hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ hJV hu
  𝓘(ℝ, CoordinateSpace n) ∞

/-- **The linearization at Taubes's canonical solution is bijective for large `r`.** On the
canonical `Spinᶜ` structure of a closed almost Hermitian four-manifold let `u₀` be the canonical
spinor of a nonzero model spinor `u` on the canonical line, and let `A` be a connection on the
determinant circle bundle, for instance Taubes's `A₀`. For every sufficiently large `r`, the
gauge-fixed linearization at `(A, √r u₀)` is bijective from the smooth variations `(θ, φ)` to the
smooth sections of `ℝ ⊕ Λ⁺ ⊕ W⁻`. -/
theorem exists_forall_bijective_gaugeFixedLinearizationSection_sqrt_smul_canonicalSpinor
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀ : u ≠ 0) (hA' : IsConnectionForm A') :
    ∃ R, ∀ r ≥ R,
      Function.Bijective ((s_J).gaugeFixedLinearizationSection hs hA' (√r • u₀)) :=
  (s_J).exists_forall_bijective_gaugeFixedLinearizationSection_sqrt_smul hs hW hA' u₀
    (canonicalSpinorSection_apply_ne_zero hJ hJ₂ hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ hJV hu hu₀)

/-! ### Sobolev spaces -/

section Sobolev

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (P : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF[n] e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × SpinCStructure.TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ (canonicalSpinCStructure hJ hJ₂ hJ₀ hF[n] e h₀ h₂).gaugeFixedTargetBundle o hQ b ρ hρ x
      →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

/-- **Taubes's canonical solution is nondegenerate for large `r`.** On the canonical `Spinᶜ`
structure of a closed almost Hermitian four-manifold let `u₀` be the canonical spinor of a nonzero
model spinor `u` on the canonical line, and let `A` be a connection on the determinant circle
bundle, for instance Taubes's `A₀`. There is a threshold `R` such that for every `r ≥ R` and every
real `t` the gauge-fixed linearization at `(A, √r u₀)` is bijective from
`H^(t + 1)(Λ¹ T*X ⊕ W⁺)` to `H^t(ℝ ⊕ Λ⁺ ⊕ W⁻)`. -/
theorem exists_forall_bijective_sobolev_gaugeFixedLinearizationSection_sqrt_smul_canonicalSpinor
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀ : u ≠ 0) (hA' : IsConnectionForm A') :
    ∃ R, ∀ r ≥ R, ∀ {t k : ℝ} (hk : t + (1 : ℕ) = k), Function.Bijective
      (P.sobolevDifferentialOperatorCLM P'
        ((s_J).gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' (√r • u₀))
          hk.le) :=
  (s_J).exists_forall_bijective_sobolev_gaugeFixedLinearizationSection_sqrt_smul
    hs P P' hW hA' u₀
    (canonicalSpinorSection_apply_ne_zero hJ hJ₂ hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ hJV hu hu₀)

include hJV hu in
/-- **The expected dimension for the canonical `Spinᶜ` structure is zero.** On the canonical
`Spinᶜ` structure of a closed almost Hermitian four-manifold, the gauge-fixed linearization
`H^(t + 1)(Λ¹ T*X ⊕ W⁺) → H^t(ℝ ⊕ Λ⁺ ⊕ W⁻)` at any connection on the determinant circle bundle and
any smooth positive spinor `ψ` has index zero. -/
theorem index_sobolev_gaugeFixedLinearizationSection_canonicalSpinCStructure_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀ : u ≠ 0) (hA' : IsConnectionForm A')
    (ψ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); o.HalfSpinModel hQ b ρ hρ 1,
      (s_J).halfSpinorBundle o hQ b ρ hρ 1⟯) {t k : ℝ} (hk : t + (1 : ℕ) = k) :
    (P.sobolevDifferentialOperatorCLM P'
      ((s_J).gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) hk.le).index =
        0 :=
  (s_J).index_sobolev_gaugeFixedLinearizationSection_eq_zero hs P P' hW hA'
    (u := u₀) (canonicalSpinorSection_apply_ne_zero hJ hJ₂ hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ hJV hu hu₀)
    ψ hk

end Sobolev

end TauCeti.OrthonormalFrameBundle
