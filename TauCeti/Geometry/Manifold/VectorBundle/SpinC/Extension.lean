/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Orthogonal
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.Extension

/-!
# Smoothness of the `Spinᶜ` structure induced by a lift

A lift of the orthonormal frame bundle along a homomorphism `ρ : G → GL(ℝⁿ)` induces a `Spinᶜ(n)`
structure along any continuous homomorphism `σ : G → Spinᶜ(n)` over `ρ`
(`TauCeti.OrthonormalFrameLift.extendSpinC`). Its frame map is `C^k`, `k ≤ ∞`, when that of the lift
and `σ` are. The charge conjugate of a `Spinᶜ` structure and the canonical `Spinᶜ` structure of an
almost complex structure are both of this form.

## Main results

* `TauCeti.OrthonormalFrameLift.contMDiff_fiberwiseMap_frameFiber_extendSpinC`: the frame map of the
  `Spinᶜ` structure induced by a lift with `C^k` frame map is `C^k`, `k ≤ ∞`.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti

namespace OrthonormalFrameLift

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : X → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContinuousFiberNorm F E] {n : ℕ} [NeZero n]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ F)]
  {G : Type*} [Group G] [TopologicalSpace G]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)
local notation "SpinC" => spinCGroup (realCliffordForm n 0) hQ
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)
local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- **The frame map of the `Spinᶜ` structure induced by a lift is `C^k`**, `k ≤ ∞`, when that of
the lift `s` and the homomorphism `σ` to `Spinᶜ(n)` are: the case of `Spinᶜ(n)` of
`TauCeti.OrthonormalFrameLift.contMDiff_fiberwiseMap_frameFiber_extend`. -/
theorem contMDiff_fiberwiseMap_frameFiber_extendSpinC {k : ℕ∞ω} [ENat.LEInfty k]
    (s : OrthonormalFrameLift F E n G ρ)
    (σ : G →* SpinC) (hσ : Continuous σ)
    (hσρ : ((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
      (spinCGroup.toSpecialOrthogonal (realCliffordForm n 0) hQ)).comp σ = ρ)
    (hσ' : ContMDiff IG IC k σ)
    (hs : ContMDiff (IB.prod IG) (IB.prod IO) k
      (fiberwiseMap (F := G) (F' := EuclideanOrthogonal) s.frameFiber)) :
    ContMDiff (IB.prod IC) (IB.prod IO) k
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal)
        (s.extendSpinC σ hσ hσρ).frameFiber) :=
  contMDiff_fiberwiseMap_frameFiber_extend s hσ hσρ
    norm_toLp_toSpecialOrthogonal_apply continuous_toSpecialOrthogonal_apply hσ'
    ((contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange
      n hQ).of_le ENat.LEInfty.out)
    (fun g _ ↦ coe_realCliffordSpecialOrthogonalToOrthogonal_realToSpecialOrthogonalRange_apply
      n hQ g _) hs

end OrthonormalFrameLift

end TauCeti
