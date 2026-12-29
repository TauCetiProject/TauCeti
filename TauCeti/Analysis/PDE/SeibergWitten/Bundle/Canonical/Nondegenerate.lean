/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCanonicalSpinor
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Cokernel

/-!
# The linearization at Taubes's canonical solution: kernel and orthogonal complement of the image

Let `B` be a closed Riemannian four-manifold with an orthogonal almost complex structure `J`, and
let `u₀` be the canonical spinor of its canonical `Spinᶜ` structure
(`TauCeti.OrthonormalFrameBundle.canonicalSpinor`). When the Kähler form is closed, Taubes's
canonical connection `A₀` satisfies `D_(A₀)⁺ u₀ = 0`
(`TauCeti.OrthonormalFrameBundle.`
`halfSpinorDiracOperator_canonicalSpinor_eq_zero_of_phaseForm_eq_zero`), so `(A₀, √r u₀)` solves the
Seiberg–Witten equations with perturbation `F_(A₀)⁺ - q(√r u₀)`, for every `r ≥ 0`.

This file proves that for large `r` the gauge-fixed linearization at `(A₀, √r u₀)`
(`TauCeti.SpinCStructure.gaugeFixedLinearization`) has trivial kernel on smooth variations
(`TauCeti.OrthonormalFrameBundle.`
`exists_forall_eq_zero_of_gaugeFixedLinearization_sqrt_smul_canonicalSpinor_eq_zero`), and that no
nonzero smooth triple of a function, a self-dual two-form and a negative spinor is `L²`-orthogonal
to the image of the smooth variations (`TauCeti.OrthonormalFrameBundle.`
`exists_forall_eq_zero_of_forall_integral_inner_gaugeFixedLinearization_canonicalSpinor_eq_zero`).
The canonical spinor has constant norm, so these are the corresponding statements for
nowhere-vanishing spinors in `TauCeti.SpinCStructure`. The arguments use neither the closedness of
the Kähler form nor the choice of `A₀`, and the statements hold for every connection on the
determinant circle bundle. Together with the ellipticity of the gauge-fixed operator they give its
bijectivity on smooth sections and on Sobolev spaces, which is proved in
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Invertible`.

## Smoothness assumptions

Both theorems assume that the principal bundle of the canonical `Spinᶜ` structure and its frame map
`hs` are smooth. Taubes's 1994 paper does not make these assumptions, and the library does not yet
prove them. The module docstring of `TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Dirac`
explains why.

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

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B] [IB.Boundaryless] [CompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {J : ∀ x : B, TangentSpace IB x ≃ₗᵢ[ℝ] TangentSpace IB x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ : Continuous fun v : TangentBundle IB B ↦ (⟨v.proj, J v.proj v.snd⟩ : TangentBundle IB B))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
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
local instance finiteDimensionalCanonicalNondegenerateModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceNondegenerate (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceNondegenerate :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  [ContMDiffFiberBundle ∞ SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal)
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle
      (spinCDetCircleBundle 4 hpos (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}

/-- The canonical `Spinᶜ` structure of `J`. -/
local notation "s_J" => canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂

/-- The canonical spinor `u₀`. -/
local notation "u₀" => canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u

include hJV hu in
/-- **The linearization at Taubes's canonical solution is injective for large `r`.** On the
canonical `Spinᶜ` structure of a closed almost Hermitian four-manifold let `u₀` be the canonical
spinor of a nonzero model spinor `u` on the canonical line, and let `A` be a connection on the
determinant circle bundle, for instance Taubes's `A₀`. For every sufficiently large `r`, the only
smooth variation `(θ, φ)` with

`2 div θ♯ + Re⟪i √r u₀, φ⟫ = 0`, `d⁺θ = q'(√r u₀, φ)` and `D_A⁺ φ + (i / 2) c(θ♯) (√r u₀) = 0`,

the kernel of the gauge-fixed linearization at `(A, √r u₀)`
(`TauCeti.SpinCStructure.gaugeFixedLinearization`), is zero.

The principal bundle of the canonical `Spinᶜ` structure and its frame map `hs` are assumed smooth,
which the library does not yet prove; see the module docstring. -/
theorem exists_forall_eq_zero_of_gaugeFixedLinearization_sqrt_smul_canonicalSpinor_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀ : u ≠ 0) (hA' : IsConnectionForm A') :
    ∃ R, ∀ r ≥ R, ∀ (θ : SmoothForm IB B ℝ 1) (φ : ∀ y, (s_J).halfSpinorBundle o hQ b ρ hρ 1 y),
      ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (φ y)) →
      (∀ x, (s_J).gaugeFixedLinearization hs A' (√r • u₀) (θ, φ) x = 0) → θ = 0 ∧ φ = 0 :=
  (s_J).exists_forall_eq_zero_of_gaugeFixedLinearization_sqrt_smul_eq_zero hs hW hA'
    (contMDiff_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu)
    (canonicalSpinor_ne_zero hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hu₀)

include hJV hu in
/-- **No nonzero smooth triple is `L²`-orthogonal to the image of the linearization at Taubes's
canonical solution for large `r`.** On the canonical `Spinᶜ` structure of a closed almost
Hermitian four-manifold let `u₀` be the canonical spinor of a nonzero model spinor `u` on the
canonical line, and let `A` be a connection on the determinant circle bundle, for instance Taubes's
`A₀`. For every sufficiently large `r`, a smooth
function `f`, a smooth self-dual two-form `β` and a smooth negative spinor `χ` that are together
`L²`-orthogonal to the gauge-fixed linearization at `(A, √r u₀)`
(`TauCeti.SpinCStructure.gaugeFixedLinearization`) of every smooth variation `(θ, φ)` all vanish.

The principal bundle of the canonical `Spinᶜ` structure and its frame map `hs` are assumed smooth,
which the library does not yet prove; see the module docstring. -/
theorem
    exists_forall_eq_zero_of_forall_integral_inner_gaugeFixedLinearization_canonicalSpinor_eq_zero
    [MeasurableSpace B] [BorelSpace B] (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀ : u ≠ 0)
    (hA' : IsConnectionForm A') :
    ∃ R, ∀ r ≥ R, ∀ (f : B → ℝ) (β : SmoothForm IB B ℝ 2)
      (χ : ∀ y, (s_J).halfSpinorBundle o hQ b ρ hρ (-1) y), ContMDiff IB 𝓘(ℝ) ∞ f →
      (∀ x, (alternatingFormEquiv (TangentSpace IB x) 2).symm (β.val x) ∈
        (s_J).selfDualForms o b x) →
      ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ (-1))) ∞
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ (-1)) y (χ y)) →
      (∀ (θ : SmoothForm IB B ℝ 1) (φ : ∀ y, (s_J).halfSpinorBundle o hQ b ρ hρ 1 y),
        ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
          (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (φ y)) →
        ∫ x, (f x * ((s_J).gaugeFixedLinearization hs A' (√r • u₀) (θ, φ) x).1 +
          ⟪(alternatingFormEquiv (TangentSpace IB x) 2).symm (β.val x),
            ((s_J).gaugeFixedLinearization hs A' (√r • u₀) (θ, φ) x).2.1⟫_ℝ +
          (⟪χ x, ((s_J).gaugeFixedLinearization hs A' (√r • u₀) (θ, φ) x).2.2⟫_ℂ).re)
          ∂riemannianVolume IB B = 0) →
      f = 0 ∧ β = 0 ∧ χ = 0 :=
  (s_J).exists_forall_eq_zero_of_forall_integral_inner_gaugeFixedLinearization_sqrt_smul_eq_zero hs
    hW hA' (contMDiff_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu)
    (canonicalSpinor_ne_zero hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hu₀)

end TauCeti.OrthonormalFrameBundle
