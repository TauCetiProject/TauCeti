/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Bundle maps into a trivial bundle with product fibre

A finite family of `C^n` bundle maps `β i` from a vector bundle `V` to trivial bundles with fibres
`G i` assembles to a `C^n` bundle map `v ↦ (β i v)ᵢ` to the trivial bundle with fibre `Π i, G i`
(`TauCeti.contMDiffWithinAt_pi_clm_bundle`). For `G i = 𝕜` the `β i` are covector fields. The
statement is for families along a map into the base, and `V` may have infinite rank.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, NormedSpace 𝕜 (G i)] {n : ℕ∞ω} {b : M → B} {s : Set M} {x : M}

/-- Let `b` be a map into the base of a vector bundle `V` which is `C^n` within `s` at `x`. If
finitely many families `β i` of continuous linear maps `V (b y) → G i` are `C^n` within `s` at `x`,
as maps into the bundles of maps from `V` to the trivial bundles with fibres `G i`, then so is the
family `v ↦ (β i y v)ᵢ` of maps to the trivial bundle with fibre `Π i, G i`. The regularity of `b`
is a separate hypothesis because it does not follow from that of the `β i` when `ι` is empty. -/
theorem contMDiffWithinAt_pi_clm_bundle {β : ∀ i y, V (b y) →L[𝕜] G i}
    (hb : ContMDiffWithinAt IM IB n b s x)
    (hβ : ∀ i, ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F →L[𝕜] G i)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G i) (E := fun z ↦ V z →L[𝕜] Trivial B (G i) z) (b y)
        (β i y)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F →L[𝕜] Π i, G i)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] Π i, G i)
        (E := fun z ↦ V z →L[𝕜] Trivial B (Π i, G i) z) (b y)
        (ContinuousLinearMap.pi fun i ↦ β i y)) s x := by
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨hb, ?_⟩
  -- The trivializations of the trivial bundles are the identity, so in coordinates the assembled
  -- map is the image of the family `β i` under `(Π i, F →L G i) ≃L (F →L Π i, G i)`.
  have h := (ContinuousLinearMap.piEquivL 𝕜 F G).toContinuousLinearMap.contMDiffAt
    |>.comp_contMDiffWithinAt x (contMDiffWithinAt_pi_module_iff.mpr fun i ↦
      ((contMDiffWithinAt_hom_bundle _).mp (hβ i)).2)
  refine h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_) ?_ <;>
  · ext u i
    simp [ContinuousLinearMap.inCoordinates]

end TauCeti
