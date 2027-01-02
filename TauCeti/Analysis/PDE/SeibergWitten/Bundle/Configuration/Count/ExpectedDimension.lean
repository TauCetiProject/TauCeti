/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.ExpectedDimension

/-!
# The signed Seiberg–Witten count in nonzero expected dimension

Let `X` be a closed almost Hermitian four-manifold with a smooth `Spinᶜ` structure inducing the
orientation of the almost complex structure. If the expected dimension `d` of the Seiberg–Witten
moduli space (`TauCeti.SpinCStructure.expectedDimension`) is not zero, then the gauge-fixed
linearization `ℒ`, whose index is `d` everywhere, is nowhere bijective. So every configuration has
canonical sign zero, and the signed count `TauCeti.SpinCStructure.canonicalMonopoleCount` is zero
for every perturbation, regular or not. For `d > 0` this is a feature of that definition, in which
degenerate solutions have sign zero, and says nothing about the moduli space.

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.canonicalSign_eq_zero_of_expectedDimension_ne_zero`:
  in nonzero expected dimension every canonical sign is zero.
* `TauCeti.SpinCStructure.canonicalMonopoleCount_eq_zero_of_expectedDimension_ne_zero`: the signed
  count is zero unless `d = 0`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped Manifold ContDiff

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
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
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

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  (hjo : j.IsCompatibleOrientation om)
  {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 2}

/-- In nonzero expected dimension every configuration is degenerate, so its canonical sign is
zero. -/
theorem MonopoleConfiguration.canonicalSign_eq_zero_of_expectedDimension_ne_zero
    (hd : s.expectedDimension o hQ b ρ hρ hs ≠ 0) (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
    c.canonicalSign hs hom hjo = 0 :=
  (canonicalSign_eq_zero_iff hs hom hjo c).2 fun h ↦
    hd (expectedDimension_eq_zero_of_bijective hs _ h)

/-- **The signed count vanishes unless the expected dimension is zero.** This holds for every
perturbation. In negative expected dimension and for a regular perturbation there is moreover
nothing to count (`TauCeti.SpinCStructure.`
`isEmpty_monopoleModuli_of_expectedDimension_neg_of_mem_regularPerturbations`). -/
theorem canonicalMonopoleCount_eq_zero_of_expectedDimension_ne_zero
    (hd : s.expectedDimension o hQ b ρ hρ hs ≠ 0) :
    canonicalMonopoleCount o hQ b ρ hρ hs hom hjo η = 0 := by
  rw [canonicalMonopoleCount_def]
  refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
  obtain ⟨c, rfl⟩ := Quotient.exists_rep m
  rw [MonopoleModuli.canonicalSign_mk,
    c.val.canonicalSign_eq_zero_of_expectedDimension_ne_zero hom hjo hd, SignType.coe_zero]

end TauCeti.SpinCStructure
