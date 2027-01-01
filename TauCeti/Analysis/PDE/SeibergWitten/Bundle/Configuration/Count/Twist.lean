/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Twist.FirstChernClass
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count.Equiv

/-!
# The signed Seiberg–Witten count of a twist depends only on the first Chern class

Let `s` be a smooth `Spinᶜ` structure on a closed Riemannian four-manifold with a compatible almost
complex structure, and let `L` be a smooth principal `U(1)`-bundle. Twists of `s` by circle bundles
with the same first Chern class are smoothly equivalent
(`TauCeti.SpinCStructure.exists_contMDiff_twist_equiv_twist_iff_lineFirstChernClass_eq`), and
smoothly equivalent `Spinᶜ` structures have the same signed count
(`TauCeti.OrthonormalFrameLift.Equiv.canonicalMonopoleCount_eq`). So for every perturbation the
signed count of `s ⊗ L` is a function of `c₁(L) ∈ H²(X; ℤ)`, the torsion part included. At
`c₁(L) = 0` its value is the count of `s`.

## Main results

* `TauCeti.SpinCStructure.canonicalMonopoleCount_twist_eq_of_lineFirstChernClass_eq`: twists by
  circle bundles with the same first Chern class have the same signed count.
* `TauCeti.SpinCStructure.canonicalMonopoleCount_twist_eq_of_lineFirstChernClass_eq_zero`: the twist
  by a circle bundle with vanishing first Chern class has the signed count of `s`.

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
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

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
  {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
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
local instance instIsContinuousRiemannianBundleTangentSpaceConfigurationCountTwist :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceConfigurationCountTwist :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_configurationCountTwistModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceConfigurationCountTwist (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
  (hjo : j.IsCompatibleOrientation oX)
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  [ContMDiffFiberBundle ∞ Circle L 𝓘(ℝ, CoordinateSpace n) (𝓡 1)]
  (η : SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 2)

/-- The first Chern class `c₁(L)` of the line `L ×_{U(1)} ℂ`. -/
local notation "c₁[" L "]" =>
  lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)

variable (o hQ b ρ hρ)

/-- **The signed count of a twist depends only on the first Chern class of the twisting line.** If
the smooth principal `U(1)`-bundles `L` and `L'` satisfy `c₁(L) = c₁(L')` in `H²(X; ℤ)`, the signed
Seiberg–Witten counts of `s ⊗ L` and `s ⊗ L'` agree for every perturbation `η`. -/
theorem canonicalMonopoleCount_twist_eq_of_lineFirstChernClass_eq
    (L' : X → Type) [TopologicalSpace (TotalSpace Circle L')] [∀ x, TopologicalSpace (L' x)]
    [FiberBundle Circle L'] [∀ x, MulAction Circleᵐᵒᵖ (L' x)] [PrincipalBundle Circle L']
    [ContMDiffFiberBundle ∞ Circle L' 𝓘(ℝ, CoordinateSpace n) (𝓡 1)] (h : c₁[L] = c₁[L']) :
    canonicalMonopoleCount o hQ b ρ hρ (contMDiff_fiberwiseMap_frameFiber_twist L hs)
        (fun x ↦ (s.fiberOrientation_twist _ x).trans (hso x)) hjo η =
      canonicalMonopoleCount o hQ b ρ hρ (contMDiff_fiberwiseMap_frameFiber_twist L' hs)
        (fun x ↦ (s.fiberOrientation_twist _ x).trans (hso x)) hjo η := by
  obtain ⟨φ, hφ⟩ := (s.exists_contMDiff_twist_equiv_twist_iff_lineFirstChernClass_eq I₀ L L').2 h
  exact φ.canonicalMonopoleCount_eq o hQ b ρ hρ hφ _ _ _ _ hjo η

/-- **Twisting by a line with vanishing first Chern class does not change the signed count.** If
`c₁(L) = 0` in `H²(X; ℤ)`, the signed Seiberg–Witten counts of `s ⊗ L` and `s` agree for every
perturbation `η`. -/
theorem canonicalMonopoleCount_twist_eq_of_lineFirstChernClass_eq_zero (h : c₁[L] = 0) :
    canonicalMonopoleCount o hQ b ρ hρ (contMDiff_fiberwiseMap_frameFiber_twist L hs)
        (fun x ↦ (s.fiberOrientation_twist _ x).trans (hso x)) hjo η =
      canonicalMonopoleCount o hQ b ρ hρ hs hso hjo η := by
  obtain ⟨φ, hφ⟩ := (s.exists_contMDiff_twist_equiv_self_iff_lineFirstChernClass_eq_zero I₀ L).2 h
  exact φ.canonicalMonopoleCount_eq o hQ b ρ hρ hφ _ hs _ hso hjo η

end TauCeti.SpinCStructure
