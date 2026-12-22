/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.EulerNumber
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Subbundle
public import TauCeti.Topology.VectorBundle.Complex.Orientation
public import TauCeti.Topology.VectorBundle.Complex.EulerClass

/-!
# The complex line bundle `(T_u, J)`

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold with a smooth almost complex structure `J`. Since `J` preserves the generalized
tangent bundle `T_u ⊆ u*TN` (`TauCeti.generalizedTangentSpace`), its restrictions form a
continuous complex structure on the subbundle `T_u` (`TauCeti.generalizedTangentComplexStructure`),
which acts by `J` (`TauCeti.coe_generalizedTangentComplexStructure_apply`). Its complex orientation
is the orientation of `T_u` in which the Euler number `e(T_u)[S] = χ(S) + Z(du)` is computed
(`TauCeti.orientation_generalizedTangentComplexStructure`), so this Euler number is also the first
Chern number of the complex line bundle `(T_u, J)`: `c₁(T_u, J)[S] = χ(S) + Z(du)`
(`TauCeti.evalFundamentalClass_firstChernClass_generalizedTangentComplexStructure`).

## Main definitions

* `TauCeti.generalizedTangentComplexStructure`: the complex structure of `T_u` given by `J`.

## Main results

* `TauCeti.contMDiff_generalizedTangentComplexStructure`,
  `TauCeti.contMDiffVectorBundle_generalizedTangentComplexStructure`: the complex structure of `T_u`
  is smooth, and so is the complex line bundle `(T_u, J)`, viewed as a real vector bundle.
* `TauCeti.orientation_generalizedTangentComplexStructure`: the complex orientation of `(T_u, J)`
  is the orientation `TauCeti.generalizedTangentOrientation`.
* `TauCeti.evalFundamentalClass_firstChernClass_generalizedTangentComplexStructure`: the first
  Chern number of `(T_u, J)` on a compact surface is `c₁(T_u, J)[S] = χ(S) + Z(du)`.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), Section 3.3.
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

section ComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

/-- **The complex structure of the generalized tangent bundle.** The almost complex structure `J`
preserves the generalized tangent bundle `T_u`, so its restrictions form a continuous complex
structure on `T_u`, with the topology of a subbundle of `u*TN` and the atlas of its smooth local
frames. Its fibres `(TauCeti.generalizedTangentComplexStructure hJu hne).Fiber x` form the complex
line bundle `(T_u, J)`. -/
def generalizedTangentComplexStructure :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    Bundle.ContinuousComplexStructure (Fin 2 → ℝ) (fun x ↦ generalizedTangentSubbundle I u x) :=
  (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).subbundleComplexStructure
    (J.pullbackComplexStructure u) (J.contMDiff_totalSpace_pullbackComplexStructure u)
    fun _ _ hv ↦ by
      rw [pullbackComplexStructure_apply]
      exact toEndomorphism_apply_mem_generalizedTangentSpace u.contMDiff hJu hne hv

/-- The complex structure of `T_u` acts by `J` on the underlying tangent vectors. -/
@[simp]
theorem coe_generalizedTangentComplexStructure_apply (x : S)
    (v : generalizedTangentSubbundle I u x) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    (generalizedTangentComplexStructure hJu hne x v : ((u : S → N) *ᵖ (TangentSpace I)) x) =
      J.toEndomorphism (u x) (v : ((u : S → N) *ᵖ (TangentSpace I)) x) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  exact (HasLocalContMDiffSubbundleFrames.subbundleComplexStructure_coe_apply _ _ _ _ x v).trans
    (pullbackComplexStructure_apply_apply J u x v)

/-- The complex structure of the generalized tangent bundle is a smooth section of its endomorphism
bundle. -/
theorem contMDiff_generalizedTangentComplexStructure :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) ∞
      (fun x ↦ TotalSpace.mk' ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
        (E := fun x ↦ generalizedTangentSubbundle I u x →L[ℝ] generalizedTangentSubbundle I u x)
        x (generalizedTangentComplexStructure hJu hne x)) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  have hT := hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne
  let := hT.fiberBundle
  let := hT.vectorBundle
  refine (contMDiff_hom_bundle_iff _).2 ?_
  have h := (J.contMDiff_totalSpace_pullbackComplexStructure u).comp
    hT.contMDiff_totalSpace_inclusion
  refine (hT.contMDiff_totalSpace_mk le_rfl h fun p ↦ ?_).congr fun p ↦ ?_
  · exact (pullbackComplexStructure_apply_apply J u p.proj p.snd).symm ▸
      toEndomorphism_apply_mem_generalizedTangentSpace u.contMDiff hJu hne p.snd.property
  · exact congrArg (TotalSpace.mk p.proj) (Subtype.ext
      ((coe_generalizedTangentComplexStructure_apply hJu hne p.proj p.snd).trans
        (pullbackComplexStructure_apply_apply J u p.proj p.snd).symm))

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ G)]

/-- The complex line bundle `(T_u, J)`, viewed as a real vector bundle, is smooth. -/
theorem contMDiffVectorBundle_generalizedTangentComplexStructure :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedTangentComplexStructure hJu hne).Fiber
    ContMDiffVectorBundle ∞ G (generalizedTangentComplexStructure hJu hne).Fiber 𝓘(ℝ, ℂ) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  have hT := hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne
  let := hT.fiberBundle
  let := hT.vectorBundle
  have : ContMDiffVectorBundle ∞ (Fin 2 → ℝ) (fun x ↦ generalizedTangentSubbundle I u x)
      𝓘(ℝ, ℂ) := hT.contMDiffVectorBundle
  exact (generalizedTangentComplexStructure hJu hne).contMDiffVectorBundle_fiber G
    (contMDiff_generalizedTangentComplexStructure hJu hne)

end ComplexStructure

section Orientation

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H N : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

/-- The complex orientation of the complex line bundle `(T_u, J)` is the complex orientation of
the generalized tangent bundle. -/
theorem orientation_generalizedTangentComplexStructure :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    (generalizedTangentComplexStructure hJu hne).orientation (by simp) =
      generalizedTangentOrientation hJu hne := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  refine VectorBundleOrientation.ext fun x ↦ ?_
  rw [Bundle.ContinuousComplexStructure.orientation_apply, generalizedTangentOrientation_apply,
    generalizedTangentFiberOrientation_def]
  -- Both are the complex orientations of the restriction of `J (u x)` to `T_u(x)`.
  congr 1
  ext v
  rw [Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply]
  exact (coe_generalizedTangentComplexStructure_apply hJu hne x v).trans
    (coe_generalizedTangentAlmostComplexStructure_apply hJu hne x v).symm

variable [T2Space S] [CompactSpace S]
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ G)]

/-- **The first Chern number of the generalized tangent bundle.** For a nonconstant smooth
pseudoholomorphic curve `u : S → N` on a compact connected Riemann surface, the first Chern class
of the complex line bundle `(T_u, J)`, evaluated on the fundamental class of `S`, is the Euler
characteristic of `S` plus the total order `Z(du)` of the critical points of `u`:
`c₁(T_u, J)[S] = χ(S) + Z(du)`, for any complex model fibre. -/
theorem evalFundamentalClass_firstChernClass_generalizedTangentComplexStructure :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass G (generalizedTangentComplexStructure hJu hne).Fiber)).down =
      eulerChar S + totalCriticalPointOrder I u := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  rw [(generalizedTangentComplexStructure hJu hne).firstChernClass_fiber_eq_eulerClass G (by simp),
    orientation_generalizedTangentComplexStructure hJu hne,
    evalFundamentalClass_eulerClass_generalizedTangentOrientation hJu hne]

end Orientation

end TauCeti
