/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Orthogonal
import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.UnitaryLift
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.ComplexStructure
public import TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Extension

/-!
# Smoothness of the canonical `Spinᶜ` structure

Let `E → X` be a smooth vector bundle of rank four with a smooth metric and a smooth fibrewise
orthogonal complex structure `J`, such as the tangent bundle of an almost Hermitian four-manifold.
Its unitary frame bundle is smooth, for the smooth structure of `U(2)` as a closed subgroup of
`O(4)`, and so is its inclusion into the orthonormal frame bundle
(`TauCeti.OrthonormalFrameBundle.contMDiffFiberBundle_unitaryFrameLift`,
`TauCeti.OrthonormalFrameBundle.contMDiff_fiberwiseMap_frameFiber_unitaryFrameLift`). The canonical
`Spinᶜ` structure of `J` is its extension along a continuous, hence smooth, homomorphism
`U(2) → Spinᶜ(4)`. So its principal bundle and its frame map are smooth. These are the two
properties under which spinor bundles and `Spinᶜ` connections are considered on a smooth manifold.

## Main results

* `TauCeti.OrthonormalFrameBundle.contMDiffFiberBundle_canonicalSpinCStructure`: the principal
  bundle of the canonical `Spinᶜ` structure of a `C^n` complex structure `J` is `C^n`, `n ≤ ∞`.
* `TauCeti.OrthonormalFrameBundle.contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure`: its
  frame map is `C^n` too.
* `TauCeti.OrthonormalFrameBundle.contMDiff_fiberwiseMap_canonicalSpinCStructureInl`: the canonical
  map `p ↦ [p, 1]` from the unitary frame bundle is smooth.
* `TauCeti.SmoothAlmostComplexStructure.contMDiffFiberBundle_canonicalSpinCStructure`,
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure`:
  both, for an orthogonal smooth almost complex structure on a Riemannian four-manifold.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §5 (reductions and extensions of the structure group).
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

/-- The Euclidean space `ℝ⁴`. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "IO" => Unitary.model (ℝ⁴ →L[ℝ] ℝ⁴)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-! ### The canonical `Spinᶜ` structure of a smooth complex structure -/

namespace OrthonormalFrameBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  {J : ∀ x, E x ≃ₗᵢ[ℝ] E x} {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v) (hF : finrank ℝ F = 4)
  (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (e 0) = e 1) (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (e 2) = e 3)

/-- **The canonical `Spinᶜ` structure of a `C^n` complex structure is `C^n`**, `n ≤ ∞`: its
principal bundle is a `C^n` bundle when the vector bundle, its metric and `J` are `C^n`. -/
theorem contMDiffFiberBundle_canonicalSpinCStructure {n : ℕ∞ω} [ENat.LEInfty n]
    [ContMDiffVectorBundle n F E IB] [IsContMDiffRiemannianBundle IB n F E]
    (hJs : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
      fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)) :
    ContMDiffFiberBundle n SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P IB IC := by
  let d := centralizerEmbeddedLieSubgroupData J₀
  let := d.chartedSpace
  have := d.lieGroup
  have := contMDiffFiberBundle_unitaryFrameLift hJ hJ₂ hJ₀ hF hJs d
  exact Extend.contMDiffFiberBundle _
    ((contMDiff_unitarySpinCLift hJ₀ e h₀ h₂ d).of_le ENat.LEInfty.out)

/-- **The frame map of the canonical `Spinᶜ` structure is `C^n`**, `n ≤ ∞`, when the vector bundle,
its metric and the complex structure `J` are `C^n`. -/
theorem contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure [FiniteDimensional ℝ F]
    [Fact (finrank ℝ ℝ⁴ = finrank ℝ F)] {n : ℕ∞ω} [ENat.LEInfty n]
    [ContMDiffVectorBundle n F E IB] [IsContMDiffRiemannianBundle IB n F E]
    (hJs : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
      fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)) :
    ContMDiff (IB.prod IC) (IB.prod IO) n
      (fiberwiseMap (F := SpinC) (F' := unitary (ℝ⁴ →L[ℝ] ℝ⁴))
        (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).frameFiber) := by
  let d := centralizerEmbeddedLieSubgroupData J₀
  let := d.chartedSpace
  exact (unitaryFrameLift hJ hJ₂ hJ₀ hF).contMDiff_fiberwiseMap_frameFiber_extendSpinC
    (unitarySpinCLift hJ₀ e h₀ h₂) (continuous_unitarySpinCLift hJ₀ e h₀ h₂)
    (toSpecialOrthogonal_comp_unitarySpinCLift hJ₀ e h₀ h₂)
    ((contMDiff_unitarySpinCLift hJ₀ e h₀ h₂ d).of_le ENat.LEInfty.out)
    (contMDiff_fiberwiseMap_frameFiber_unitaryFrameLift hJ hJ₂ hJ₀ hF hJs d)

/-- The canonical map `p ↦ [p, 1]` from the unitary frame bundle to the principal bundle of the
canonical `Spinᶜ` structure is smooth, for any data of `U(ℝ⁴, J₀)` as an embedded Lie subgroup. -/
theorem contMDiff_fiberwiseMap_canonicalSpinCStructureInl {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (d : Lie.EmbeddedLieSubgroupData IO (Subgroup.centralizer {J₀}) E') :
    letI := d.chartedSpace
    ContMDiff (IB.prod 𝓘(ℝ, E')) (IB.prod IC) ∞
      (fiberwiseMap (F := Subgroup.centralizer {J₀}) (F' := SpinC)
        fun x (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) ↦
          canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p) := by
  let := d.chartedSpace
  exact Extend.contMDiff_fiberwiseMap_inl (continuous_unitarySpinCLift hJ₀ e h₀ h₂)
    (contMDiff_unitarySpinCLift hJ₀ e h₀ h₂ d)

end OrthonormalFrameBundle

/-! ### Almost Hermitian four-manifolds -/

namespace SmoothAlmostComplexStructure

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  (j : SmoothAlmostComplexStructure IB B)
  (hj : ∀ (x : B) (u v : TangentSpace IB x), ⟪j x u, j x v⟫ = ⟪u, v⟫)
  {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v) (hF : finrank ℝ EB = 4)
  (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (e 0) = e 1) (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (e 2) = e 3)

/-- **The canonical `Spinᶜ` structure of an almost Hermitian four-manifold is smooth**: its
principal bundle is a smooth bundle. -/
instance contMDiffFiberBundle_canonicalSpinCStructure :
    ContMDiffFiberBundle ∞ SpinC
      (OrthonormalFrameBundle.canonicalSpinCStructure (F := EB)
        (j.contMDiff_totalSpaceMk_tangentLinearIsometryEquiv hj).continuous
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P IB IC :=
  OrthonormalFrameBundle.contMDiffFiberBundle_canonicalSpinCStructure _ _ hJ₀ hF e h₀ h₂
    (j.contMDiff_totalSpaceMk_tangentLinearIsometryEquiv hj)

/-- **The frame map of the canonical `Spinᶜ` structure of an almost Hermitian four-manifold is
smooth.** -/
theorem contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure
    [FiniteDimensional ℝ EB] [Fact (finrank ℝ ℝ⁴ = finrank ℝ EB)] :
    ContMDiff (IB.prod IC) (IB.prod IO) ∞
      (fiberwiseMap (F := SpinC) (F' := unitary (ℝ⁴ →L[ℝ] ℝ⁴))
        (OrthonormalFrameBundle.canonicalSpinCStructure (F := EB)
          (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
          (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).frameFiber) :=
  OrthonormalFrameBundle.contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure _ _ hJ₀ hF
    e h₀ h₂ (j.contMDiff_totalSpaceMk_tangentLinearIsometryEquiv hj)

end SmoothAlmostComplexStructure

end TauCeti
