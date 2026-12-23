/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.LinearAlgebra.Projection.SplittingEquiv

/-!
# Regularity of the comparison of two complements in a vector bundle

Let `E` be a vector bundle over a manifold `B`, `b : M → B` a map, and `T`, `W`, `W'` families of
subspaces of the fibres `E (b y)`, with `W y` and `W' y` both complementary to `T y`. The
projection along `T y` restricts to an isomorphism `W y ≃ W' y`, `Submodule.equivOfIsCompl`. If the
projections onto `W'` along `T` agree near a point with a `C^n` family of endomorphisms of the
fibres, then these isomorphisms take `C^n` sections of `W` along `b` to `C^n` sections of `W'`.
The families themselves need not be subbundles.

## Main results

* `TauCeti.contMDiffWithinAt_equivOfIsCompl_of_projection`,
  `TauCeti.contMDiffAt_equivOfIsCompl_of_projection`: the statement within a set at a point, and
  at a point.
-/

public section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {b : M → B} {T W W' : Π y, Submodule 𝕜 (E (b y))}
  (hW : ∀ y, IsCompl (T y) (W y)) (hW' : ∀ y, IsCompl (T y) (W' y))
  {ξ : Π y, W y} {π' : Π y, E (b y) →L[𝕜] E (b y)} {x : M}

/-- Let `W` and `W'` be two complements of a family `T` of subspaces of the fibres of a vector
bundle along `b`. If the projections onto `W'` along `T` agree within `s` near `x` with a family
`π'` that is `C^n` within `s` at `x`, then `Submodule.equivOfIsCompl` sends sections of `W` that
are `C^n` within `s` at `x` to sections of `W'` that are `C^n` within `s` at `x`. -/
theorem contMDiffWithinAt_equivOfIsCompl_of_projection {s : Set M} (hx : x ∈ s)
    (hπ' : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ E z →L[𝕜] E z) (b y) (π' y)) s x)
    (hπW' : ∀ᶠ y in 𝓝[s] x, ∀ w : E (b y), π' y w = (W' y).projection (T y) (hW' y).symm w)
    (hξ : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y ↦ TotalSpace.mk' F (b y) (ξ y : E (b y))) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y ↦ TotalSpace.mk' F (b y)
        (Submodule.equivOfIsCompl (W y) (W' y) (T y) (hW y).symm (hW' y).symm (ξ y) :
          E (b y))) s x :=
  (hπ'.clm_bundle_apply hξ).congr_of_eventuallyEq_of_mem (hπW'.mono fun y hy ↦
    congrArg (TotalSpace.mk' F (b y)) (by
      rw [hy, Submodule.projection_apply, Submodule.equivOfIsCompl_apply])) hx

/-- Let `W` and `W'` be two complements of a family `T` of subspaces of the fibres of a vector
bundle along `b`. If the projections onto `W'` along `T` agree near `x` with a family `π'` that is
`C^n` at `x`, then `Submodule.equivOfIsCompl` sends sections of `W` that are `C^n` at `x` to
sections of `W'` that are `C^n` at `x`. -/
theorem contMDiffAt_equivOfIsCompl_of_projection
    (hπ' : ContMDiffAt IM (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ E z →L[𝕜] E z) (b y) (π' y)) x)
    (hπW' : ∀ᶠ y in 𝓝 x, ∀ w : E (b y), π' y w = (W' y).projection (T y) (hW' y).symm w)
    (hξ : ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y ↦ TotalSpace.mk' F (b y) (ξ y : E (b y))) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y ↦ TotalSpace.mk' F (b y)
        (Submodule.equivOfIsCompl (W y) (W' y) (T y) (hW y).symm (hW' y).symm (ξ y) :
          E (b y))) x :=
  contMDiffWithinAt_equivOfIsCompl_of_projection hW hW' (Set.mem_univ x) hπ'
    (by rwa [nhdsWithin_univ]) hξ

end TauCeti
