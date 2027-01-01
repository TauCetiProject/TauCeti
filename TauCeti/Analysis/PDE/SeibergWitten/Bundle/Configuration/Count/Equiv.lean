/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Equiv
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Equiv

/-!
# The signed Seiberg–Witten count of equivalent `Spinᶜ` structures

Let `φ : s ≃ t` be a smooth equivalence of `Spinᶜ` structures on a closed Riemannian four-manifold
with a compatible almost complex structure. The induced bijection `[A, ψ] ↦ [φ_* A, Φ ψ]` of
Seiberg–Witten solutions modulo gauge preserves the canonical signs, because the gauge-fixed
linearizations are conjugate by isomorphisms which are complex linear for the complex structures
that orient the determinant lines. So the signed counts of `s` and `t` agree, for every
perturbation: the count depends only on the smooth equivalence class of the `Spinᶜ` structure.

Combined with charge conjugation, this gives the count of any `Spinᶜ` structure `t` smoothly
equivalent to the charge conjugate of `s`:

`count(t, -η) = (-1) ^ ((b₀ - b₁ + b₂⁺) / 2) · count(s, η)`.

## Main results

* `TauCeti.OrthonormalFrameLift.Equiv.canonicalSign_monopoleConfigurationEquiv`: the canonical signs
  of `(A, ψ)` and `(φ_* A, Φ ψ)` agree.
* `TauCeti.OrthonormalFrameLift.Equiv.canonicalMonopoleCount_eq`: the signed counts agree.
* `TauCeti.OrthonormalFrameLift.Equiv.canonicalMonopoleCount_chargeConj`: the signed count of a
  structure smoothly equivalent to the charge conjugate of `s`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.OrthonormalFrameLift.Equiv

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
  {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s t : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  [ContMDiffFiberBundle ∞ SpinC t.P 𝓘(ℝ, CoordinateSpace n) IC]
  (φ : s.Equiv t)
  (hφ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IC) ∞
    (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ φ.toEquiv x))
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (ht : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) t.frameFiber))

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceConfigurationCountEquiv :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceConfigurationCountEquiv :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_configurationCountEquivModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceConfigurationCountEquiv (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
  (hto : ∀ x, OrthonormalFrameLift.fiberOrientation t
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
  (hjo : j.IsCompatibleOrientation oX)

/-- **A smooth equivalence of `Spinᶜ` structures preserves canonical signs**:
`ε(φ_* A, Φ ψ) = ε(A, ψ)`. -/
@[simp]
theorem canonicalSign_monopoleConfigurationEquiv (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
    (φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ c).canonicalSign ht hto hjo =
      c.canonicalSign hs hso hjo :=
  SpinCStructure.MonopoleConfiguration.canonicalSign_eq_of_conj hs hso hjo ht hto
    (φ.variationEquiv o hQ b ρ hρ hφ) (φ.gaugeFixedTargetEquiv o hQ b ρ hρ hφ)
    (φ.variationEquiv_variationComplexStructure hφ)
    (φ.gaugeFixedTargetEquiv_gaugeFixedTargetComplexStructure hφ hs ht hso hto hjo)
    fun σ ↦ by
      simp only [connection_monopoleConfigurationEquiv, spinor_monopoleConfigurationEquiv]
      exact φ.gaugeFixedLinearizationSection_variationEquiv hφ hs ht c.connection c.spinor σ

/-- The bijection of solution quotients induced by a smooth equivalence of `Spinᶜ` structures
preserves canonical signs. -/
@[simp]
theorem canonicalSign_monopoleModuliEquiv (η : SmoothForm I₀ X ℝ 2)
    (m : SpinCStructure.MonopoleModuli o hQ b ρ hρ hs
      (isMetricCompatible_leviCivitaConnection (M := X) I₀) η) :
    SpinCStructure.MonopoleModuli.canonicalSign ht hto hjo
        (φ.monopoleModuliEquiv o hQ b ρ hρ hφ hs ht
          (isMetricCompatible_leviCivitaConnection (M := X) I₀) η m) =
      SpinCStructure.MonopoleModuli.canonicalSign hs hso hjo m := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep m
  rw [monopoleModuliEquiv_mk, SpinCStructure.MonopoleModuli.canonicalSign_mk,
    SpinCStructure.MonopoleModuli.canonicalSign_mk, coe_monopoleSolutionsEquiv,
    φ.canonicalSign_monopoleConfigurationEquiv hφ hs ht hso hto hjo]

include φ hφ in
variable (o hQ b ρ hρ) in
/-- **The signed Seiberg–Witten count is invariant under smooth equivalence of `Spinᶜ`
structures.** For every perturbation `η`, smoothly equivalent `Spinᶜ` structures have the same
signed count. -/
theorem canonicalMonopoleCount_eq (η : SmoothForm I₀ X ℝ 2) :
    SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ hs hso hjo η =
      SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ ht hto hjo η := by
  rw [SpinCStructure.canonicalMonopoleCount_def, SpinCStructure.canonicalMonopoleCount_def]
  refine finsum_eq_of_bijective _ (φ.monopoleModuliEquiv o hQ b ρ hρ hφ hs ht
    (isMetricCompatible_leviCivitaConnection (M := X) I₀) η).bijective fun m ↦ ?_
  rw [φ.canonicalSign_monopoleModuliEquiv hφ hs ht hso hto hjo]

section ChargeConj

variable {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  {hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)}
  (θ : W ≃ₗᵢ⋆[ℂ] W') (hθ : ∀ v w, θ (ρ (ι Q v) w) = ρ' (ι Q v) (θ w))
  (ψ : s.chargeConj.Equiv t)
  (hψ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IC) ∞
    (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ ψ.toEquiv x))

include θ hθ ψ hψ in
/-- **The signed count of a structure equivalent to a charge conjugate.** If `ψ` is a smooth
equivalence from the charge conjugate of `s` to `t`, then for every perturbation `η` the signed
count of `t` with perturbation `-η` is `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times that of `s` with
perturbation `η`. It combines `TauCeti.SpinCStructure.canonicalMonopoleCount_chargeConj` with
`TauCeti.OrthonormalFrameLift.Equiv.canonicalMonopoleCount_eq`. -/
theorem canonicalMonopoleCount_chargeConj (η : SmoothForm I₀ X ℝ 2) :
    SpinCStructure.canonicalMonopoleCount o hQ b ρ' hρ' ht hto hjo (-η) =
      ((finrank ℝ (deRhamCohomology I₀ X 0) - finrank ℝ (deRhamCohomology I₀ X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow *
        SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ hs hso hjo η := by
  rw [← SpinCStructure.canonicalMonopoleCount_chargeConj hρ hρ' θ hθ hs hso hjo η]
  exact (ψ.canonicalMonopoleCount_eq o hQ b ρ' hρ' hψ _ ht _ hto hjo (-η)).symm

end ChargeConj

end TauCeti.OrthonormalFrameLift.Equiv
