/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.CanonicalOrientation.ChargeConjugation

/-!
# Charge conjugation of the signed count of Seiberg–Witten solutions

Let `X` be a closed almost Hermitian four-manifold with almost complex structure `J`, let `s` be a
smooth `Spinᶜ` structure on `X` inducing the orientation of `J`, and let `s'` be its charge
conjugate. Charge conjugation `(A, ψ) ↦ (Ā, Θ ψ)` is a bijection from the gauge classes of solutions
of the Seiberg–Witten equations of `s` with perturbation `η` to those of `s'` with perturbation `-η`
(`TauCeti.SpinCStructure.monopoleModuliChargeConjEquiv`). This file proves that it multiplies the
canonical sign of every class by the same number, so that the signed counts satisfy

`count(s', -η) = (-1) ^ ((b₀ - b₁ + b₂⁺) / 2) · count(s, η)`

(`TauCeti.SpinCStructure.canonicalMonopoleCount_chargeConj`). For connected `X` the exponent is
`(1 - b₁ + b₂⁺) / 2`. In particular one count vanishes exactly when the other does
(`TauCeti.SpinCStructure.canonicalMonopoleCount_chargeConj_ne_zero_iff`).

The identity holds for every perturbation `η`, with the conventions of
`TauCeti.SpinCStructure.canonicalMonopoleCount`: degenerate classes count `0`, and so does a
quotient with infinitely many classes of nonzero sign. Both counts use the same metric and the same
`J`. That the counts do not depend on the perturbation is not proved here, so `-η` cannot be
replaced by `η`.

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.canonicalSign_chargeConj`: the canonical sign of the
  conjugate of a configuration.
* `TauCeti.SpinCStructure.MonopoleModuli.canonicalSign_chargeConj`: the same for gauge classes of
  solutions.
* `TauCeti.SpinCStructure.canonicalMonopoleCount_chargeConj`: the signed count of the charge
  conjugate structure.
* `TauCeti.SpinCStructure.canonicalMonopoleCount_chargeConj_of_connectedSpace`: the same for
  connected `X`.
* `TauCeti.SpinCStructure.canonicalMonopoleCount_chargeConj_ne_zero_iff`: the counts are nonzero
  together.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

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
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  (hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v))
  (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))
  {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCountChargeConj :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceCountChargeConj :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_countChargeConjModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceCountChargeConj (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
  (hJo : J.IsCompatibleOrientation oX)

/-- **The canonical sign of the conjugate of a configuration**: the canonical sign of `(Ā, Θ ψ)` for
the charge conjugate structure is `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times that of `(A, ψ)` for `s`. -/
theorem MonopoleConfiguration.canonicalSign_chargeConj
    (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
    ((s.monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' j hj I₀ c).canonicalSign
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo : ℤ) =
      ((finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) -
          finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow *
        (c.canonicalSign hs hso hJo : ℤ) := by
  obtain ⟨_, ⟨P⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    (V := fun x : X ↦ ((TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P'⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x : X ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨R⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ' hρ' 1 →L[ℝ] ℝ)
    (V := fun x : X ↦ ((TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' 1 x) →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨R'⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ' hρ' (-1) →L[ℝ] ℝ)
    (V := fun x : X ↦ s.chargeConj.gaugeFixedTargetBundle o hQ b ρ' hρ' x →L[ℝ]
      DensityBundle I₀ X x)
  have h := zero_add ((1 : ℕ) : ℝ)
  -- The sign at a configuration of `s'`, read at its connection form and its spinor.
  have hsign (c' : s.chargeConj.MonopoleConfiguration o hQ b ρ' hρ' I₀) {A'} (ψ')
      (hA' : IsConnectionForm A') (hA : c'.connection.val = A') (hψ : c'.spinor = ψ') :
      (s.chargeConj.gaugeFixedLinearizationCanonicalOrientation
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo hA' R R' ψ' h).detLineSign =
      c'.canonicalSign (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo := by
    subst hA hψ
    exact c'.detLineSign_gaugeFixedLinearizationCanonicalOrientation _ _ hJo R R' h
  rw [← hsign _ _ (s.isConnectionForm_conjDetConnection c.connection.isConnectionForm)
      (by rw [connection_monopoleConfigurationChargeConjEquiv, coe_detConnectionChargeConjEquiv])
      (s.spinor_monopoleConfigurationChargeConjEquiv hρ hρ' j hj c),
    ← c.detLineSign_gaugeFixedLinearizationCanonicalOrientation hs hso hJo P P' h]
  exact s.detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj j hj hs hso hJo
    P P' R R' c.connection.isConnectionForm c.spinor h

section Count

variable (η : SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 2)

/-- **The canonical sign of the conjugate of a gauge class of solutions** is
`(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times the sign of the class. -/
theorem MonopoleModuli.canonicalSign_chargeConj
    (m : MonopoleModuli o hQ b ρ hρ hs
      (isMetricCompatible_leviCivitaConnection (M := X) 𝓘(ℝ, CoordinateSpace n)) η) :
    (MonopoleModuli.canonicalSign (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo
        (monopoleModuliChargeConjEquiv hρ hρ' j hj hs _ η m) : ℤ) =
      ((finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) -
          finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow *
        (MonopoleModuli.canonicalSign hs hso hJo m : ℤ) := by
  induction m using Quotient.inductionOn with
  | h c =>
    rw [monopoleModuliChargeConjEquiv_mk, MonopoleModuli.canonicalSign_mk,
      MonopoleModuli.canonicalSign_mk, coe_monopoleSolutionsChargeConjEquiv]
    exact MonopoleConfiguration.canonicalSign_chargeConj hρ hρ' j hj hs hso hJo c.val

include j hj in
/-- **Charge conjugation of the signed count of Seiberg–Witten solutions.** Let `X` be a closed
almost Hermitian four-manifold with almost complex structure `J`, and let `s` be a smooth `Spinᶜ`
structure inducing the orientation of `J`. The signed count of the charge conjugate structure with
perturbation `-η` is `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times that of `s` with perturbation `η`. Both
counts use the canonical signs given by `J`. -/
theorem canonicalMonopoleCount_chargeConj :
    canonicalMonopoleCount o hQ b ρ' hρ' (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo (-η) =
      ((finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) -
          finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow *
        canonicalMonopoleCount o hQ b ρ hρ hs hso hJo η := by
  rw [canonicalMonopoleCount_def, canonicalMonopoleCount_def, mul_finsum,
    ← finsum_comp_equiv (monopoleModuliChargeConjEquiv hρ hρ' j hj hs
      (isMetricCompatible_leviCivitaConnection (M := X) 𝓘(ℝ, CoordinateSpace n)) η)]
  exact finsum_congr (MonopoleModuli.canonicalSign_chargeConj hρ hρ' j hj hs hso hJo η)

include j hj in
/-- **Charge conjugation of the signed count on a connected four-manifold**: the sign is
`(-1) ^ ((1 - b₁ + b₂⁺) / 2)`, the case `b₀ = 1` of
`TauCeti.SpinCStructure.canonicalMonopoleCount_chargeConj`. -/
theorem canonicalMonopoleCount_chargeConj_of_connectedSpace [ConnectedSpace X] :
    canonicalMonopoleCount o hQ b ρ' hρ' (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo (-η) =
      ((1 - finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow *
        canonicalMonopoleCount o hQ b ρ hρ hs hso hJo η := by
  have key := canonicalMonopoleCount_chargeConj (hQ := hQ) hρ hρ' j hj hs hso hJo η
  rwa [finrank_deRhamCohomology_zero, Nat.cast_one] at key

include j hj in
/-- **Charge conjugate structures have nonzero counts together**: the signed count of the charge
conjugate structure with perturbation `-η` is nonzero if and only if that of `s` with perturbation
`η` is. -/
theorem canonicalMonopoleCount_chargeConj_ne_zero_iff :
    canonicalMonopoleCount o hQ b ρ' hρ' (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo (-η) ≠ 0 ↔
      canonicalMonopoleCount o hQ b ρ hρ hs hso hJo η ≠ 0 := by
  rw [canonicalMonopoleCount_chargeConj hρ hρ' j hj hs hso hJo η, Ne, Units.mul_right_eq_zero]

end Count

end TauCeti.SpinCStructure
