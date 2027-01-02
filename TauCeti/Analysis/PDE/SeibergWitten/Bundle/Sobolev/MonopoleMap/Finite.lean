/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Isolated
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Properness

/-!
# Finiteness of nondegenerate Seiberg–Witten moduli spaces

Let `X` be a closed connected oriented Riemannian four-manifold with a smooth `Spinᶜ` structure
whose positive half-spinors have complex dimension two, and let `η` be a smooth two-form. This file
proves that the Seiberg–Witten equations `F_A⁺ = q(ψ) + η⁺`, `D_A ψ = 0` for the Levi-Civita
connection have only finitely many smooth solutions modulo gauge if the gauge-fixed linearization
`ℒ` is injective at every solution.

This is the case of expected dimension zero of the statement that the moduli space for a regular
parameter is a closed manifold of the expected dimension. In expected dimension zero `ℒ` has index
zero, so it is injective exactly when it is surjective. At an irreducible solution, one whose spinor
is not identically zero, this means that the equations are cut out transversally modulo gauge. At a
reducible solution `ℒ` is never surjective, so the hypothesis excludes reducible solutions.

**Proof.** In the `H^r` topology, `r > 2`, the solutions modulo gauge form a compact set
(`TauCeti.SpinCStructure.isCompact_solutionOrbits`), and a discrete one
(`TauCeti.SpinCStructure.isDiscrete_solutionOrbits`).

For a `Spinᶜ` structure inducing the orientation of an almost complex structure, finiteness applies
when no solution has canonical sign zero. Then the signed count
`TauCeti.SpinCStructure.canonicalMonopoleCount` is a finite sum of signs `1` and `-1`, one for each
gauge class of solutions.

## Main results

* `TauCeti.SpinCStructure.finite_monopoleModuli`: if `ℒ` is injective at every solution, there are
  finitely many solutions modulo gauge.
* `TauCeti.SpinCStructure.finite_monopoleModuli_of_canonicalSign_ne_zero`: the same if every
  solution has nonzero canonical sign.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapters 5 and 6.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b₊ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003, p. 7.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped Manifold ContDiff

namespace TauCeti.SpinCStructure

open TwoFormModel Orientation.HalfSpinModel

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
  {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [PathConnectedSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "Λ⁺" => selfDual o hQ b

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 2}

/-- The proof that the Levi-Civita connection is compatible with the metric. -/
local notation "hLC" => isMetricCompatible_leviCivitaConnection (M := X) I₀

include hom in
/-- **Finiteness of nondegenerate Seiberg–Witten moduli spaces.** If the gauge-fixed linearization
`ℒ` is injective on smooth sections at every solution of the Seiberg–Witten equations with
perturbation `η`, then there are only finitely many solutions modulo gauge. -/
theorem finite_monopoleModuli (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hinj : ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC η →
      Function.Injective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)) :
    Finite (MonopoleModuli o hQ b ρ hρ hs hLC η) := by
  obtain ⟨_, ⟨P₁⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (V := fun x : X ↦ (TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₂⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle I₀ X x)
  have := ((isCompact_solutionOrbits hom P₁ P₂ h₂ 3 η).finite
    (isDiscrete_solutionOrbits P₁ P₂ (by norm_num) hinj)).to_subtype
  exact .of_equiv _ (monopoleModuliEquivSolutionOrbits P₁ P₂ 3 hLC η).symm

/-- **Finiteness from the canonical signs.** If no solution of the Seiberg–Witten equations with
perturbation `η` has canonical sign zero, then there are only finitely many solutions modulo gauge.
So `TauCeti.SpinCStructure.canonicalMonopoleCount` is then a finite sum of signs `1` and `-1`. -/
theorem finite_monopoleModuli_of_canonicalSign_ne_zero
    {j : SmoothAlmostComplexStructure I₀ X} (hjo : j.IsCompatibleOrientation om)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (h : ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC η →
      c.canonicalSign hs hom hjo ≠ 0) :
    Finite (MonopoleModuli o hQ b ρ hρ hs hLC η) :=
  finite_monopoleModuli hom h₂ fun c hc ↦
    (not_not.1 (mt (MonopoleConfiguration.canonicalSign_eq_zero_iff hs hom hjo c).2 (h c hc))).1

end TauCeti.SpinCStructure
