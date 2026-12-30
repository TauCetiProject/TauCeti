/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension
import TauCeti.Geometry.Manifold.FiberBundle.Principal.SmoothOfComp

/-!
# Smoothness of the frame map of an extended lift

Let `s` be a lift of the orthonormal frame bundle of `E` along `ρ : G →* GL(ℝⁿ)`, with principal
bundle `P`, and let `s.extend σ …` be its extension along a homomorphism `σ : G →* H`
(`TauCeti.OrthonormalFrameLift.extend`), a lift along `ρ' : H →* GL(ℝⁿ)` with principal bundle
`P ×_σ H`. When `σ` is `C^k`, `k ≤ ∞`, and `ρ'` acts through a `C^k` map `u : H → O(n)`, the frame
map of the extension is `C^k` as soon as that of `s` is
(`TauCeti.OrthonormalFrameLift.contMDiff_fiberwiseMap_frameFiber_extend`). The frame map of the
extension is equivariant along `u` and its composite with the `C^k` map `p ↦ [p, 1]` is the frame
map of `s` (`TauCeti.OrthonormalFrameLift.frameFiber_extend_inl`), which determines it.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §5 (reductions and extensions of the structure group).
-/

public section

open Bundle Manifold MulOpposite TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

universe w

namespace TauCeti.OrthonormalFrameLift

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContinuousFiberNorm F E] {m : ℕ}
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Module.finrank ℝ F)]
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  {H : Type w} [Group H] [TopologicalSpace H] {ρ' : H →* (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)}
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH} [ChartedSpace HH H]
  {k : ℕ∞ω} [ENat.LEInfty k] [ContinuousMul H] [LieGroup IH k H]

/-- **The frame map of an extension is `C^k`**, `k ≤ ∞`. Let `s.extend σ …` be the extension of a
lift `s` along a `C^k` homomorphism `σ`, where `ρ'` acts through a `C^k` map `u` to the orthogonal
group. If the frame map of `s` is `C^k`, so is that of the extension. -/
theorem contMDiff_fiberwiseMap_frameFiber_extend (s : OrthonormalFrameLift F E m G ρ)
    {σ : G →* H} (hσ : Continuous σ) (hσρ : ρ'.comp σ = ρ)
    (hρ'n : ∀ h v, ‖WithLp.toLp 2 (ρ' h v)‖ = ‖WithLp.toLp 2 v‖)
    (hρ'c : ∀ v, Continuous fun h ↦ ρ' h v) (hσ' : ContMDiff IG IH k σ)
    {u : H → unitary (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))}
    (hu' : ContMDiff IH
      (Unitary.model (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) k u)
    (hu : ∀ h v, (u h : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
      (WithLp.toLp 2 v) = WithLp.toLp 2 (ρ' h v))
    (hs : ContMDiff (IB.prod IG)
      (IB.prod (Unitary.model (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))) k
      (fiberwiseMap (F := G)
        (F' := unitary (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) s.frameFiber)) :
    ContMDiff (IB.prod IH)
      (IB.prod (Unitary.model (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))) k
      (fiberwiseMap (F := H)
        (F' := unitary (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
        (s.extend σ hσ hσρ hρ'n hρ'c).frameFiber) := by
  refine contMDiff_fiberwiseMap_of_comp hu' ((s.extend σ hσ hσρ hρ'n hρ'c).frameFiber_op_smul hu)
    ((Extend.contMDiff_inl hσ hσ').congr (congrFun (ManifoldTotalSpace.fiberwiseMap_eq _))) ?_
  rwa [show (fun b ↦ (s.extend σ hσ hσρ hρ'n hρ'c).frameFiber b ∘ Extend.inl σ hσ) =
    s.frameFiber from funext fun b ↦ funext fun p ↦ s.frameFiber_extend_inl σ hσ hσρ hρ'n hρ'c p]

end TauCeti.OrthonormalFrameLift
