/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Boundary.Invariance.Embedding
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Smooth embeddings of codimension zero

Let `ι : M → B` be a `C^n` embedding, `1 ≤ n`, of a manifold `M`, which may have a boundary, in a
manifold `B` of the same finite dimension. It is a diffeomorphism from the interior of `M` onto an
open subset of `B` (`Manifold.IsSmoothEmbedding.interiorDiffeomorph`), and functions on `M` extend
to `B`:

* If `B` is Hausdorff, a `C^m` function on `M`, `m ≤ n`, which has compact support and vanishes near
  `∂M` extends by zero to a `C^m` function on `B`
  (`Manifold.IsSmoothEmbedding.contMDiff_extend_zero`).
* A nonzero regular value of a function on `M` which is not a value at a point of `∂M` is a regular
  value of the extension by zero (`Manifold.IsSmoothEmbedding.isRegularValue_extend_zero`).

* If `M` is compact and `B` is Hausdorff, a continuous family of maps on `M` extends by any
  continuous family of maps on `B` with the same values on `∂M`
  (`Manifold.IsSmoothEmbedding.continuous_extend_prodMap_id`). This holds for every closed
  topological embedding (`Topology.IsClosedEmbedding.continuous_extend_prodMap_id`).
-/

public noncomputable section

open Function Set Topology
open scoped Manifold ContDiff

variable {𝕂 : Type*} [RCLike 𝕂] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] [FiniteDimensional 𝕂 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 E' H'} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H' B] {ι : M → B}

namespace Manifold

open TauCeti

variable [IsManifold J n B]

namespace IsSmoothEmbedding

section Interior

variable [FiniteDimensional 𝕂 E]

/-- A smooth embedding of codimension zero is a diffeomorphism from the interior of `M` onto its
image, an open subset of `B`. -/
def interiorDiffeomorph (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') :
    I.interior M ≃ₘ^n⟮𝓘(𝕂, E), J⟯
      (hι.isImmersion.isLocalDiffeomorph_comp_subtypeVal_interior hn hdim).image :=
  (hι.isImmersion.isLocalDiffeomorph_comp_subtypeVal_interior hn hdim).diffeomorphOfInjective
    (hι.isEmbedding.injective.comp Subtype.val_injective)

/-- The diffeomorphism onto the image of the interior is the embedding on points. -/
@[simp] theorem coe_interiorDiffeomorph_apply (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') (x : I.interior M) :
    (hι.interiorDiffeomorph hn hdim x : B) = ι x :=
  IsLocalDiffeomorph.coe_diffeomorphOfInjective_apply _ _ x

/-- The embedding undoes the inverse of the diffeomorphism onto the image of the interior.

Not `@[simp]`: its left-hand side has the variable head `ι`. -/
theorem apply_interiorDiffeomorph_symm (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E')
    (y : (hι.isImmersion.isLocalDiffeomorph_comp_subtypeVal_interior hn hdim).image) :
    ι ((hι.interiorDiffeomorph hn hdim).symm y) = y :=
  IsLocalDiffeomorph.apply_diffeomorphOfInjective_symm _ _ y

/-- The inverse of the diffeomorphism onto the image of the interior sends `ι x` to `x`. -/
@[simp] theorem interiorDiffeomorph_symm_apply (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') (x : I.interior M)
    (hx : ι x ∈ (hι.isImmersion.isLocalDiffeomorph_comp_subtypeVal_interior hn hdim).image) :
    (hι.interiorDiffeomorph hn hdim).symm ⟨ι x, hx⟩ = x :=
  Subtype.val_injective (hι.isEmbedding.injective (hι.apply_interiorDiffeomorph_symm hn hdim _))

end Interior

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F] {G : Type*} [TopologicalSpace G]
  {K : ModelWithCorners 𝕂 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [Zero N]

/-- **Extension by zero.** Let `ι : M → B` be a `C^n` embedding of codimension zero in a Hausdorff
manifold, `1 ≤ n`. A `C^m` map on `M`, `m ≤ n`, which has compact support and vanishes near `∂M`
extends by zero to a `C^m` map on `B`. Its values can lie in any manifold with a point `0`. -/
theorem contMDiff_extend_zero [T2Space B] (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') {m : ℕ∞ω} (hm : m ≤ n) {α : M → N}
    (hαs : ContMDiff I K m α) (hαc : HasCompactSupport α)
    (hα : ∀ x ∈ I.boundary M, α =ᶠ[𝓝 x] 0) : ContMDiff J K m (extend ι α 0) := by
  have := hι.isImmersion.isManifold
  refine contMDiff_of_tsupport fun z hz ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hαc.tsupport_extend_zero_subset hι.isEmbedding.continuous hz
  have hyi : I.IsInteriorPoint y := by
    by_contra h
    rw [← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at h
    exact notMem_tsupport_iff_eventuallyEq.2 (hα y h) hy
  rw [← ((hι.isImmersion.isImmersionAt y).isLocalDiffeomorphAt_of_isInteriorPoint hn hdim
    hyi).contMDiffAt_comp_iff hm, extend_comp hι.isEmbedding.injective]
  exact hαs y

/-- Let `ι : M → B` be a smooth embedding of codimension zero. A nonzero regular value of a map `α`
on `M` which is not a value of `α` at a point of `∂M` is a regular value of the extension of `α` by
zero. -/
theorem isRegularValue_extend_zero (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') {α : M → N} {v : N} (hv : v ≠ 0)
    (hvb : v ∉ α '' I.boundary M) (hαv : IsRegularValue I K α v) :
    IsRegularValue J K (extend ι α 0) v := by
  have := hι.isImmersion.isManifold
  refine isRegularValue_iff.2 fun z hz ↦ ?_
  by_cases hz' : z ∈ range ι
  · obtain ⟨y, rfl⟩ := hz'
    rw [hι.isEmbedding.injective.extend_apply] at hz
    have hyi : I.IsInteriorPoint y := by
      by_contra h
      exact hvb ⟨y, (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint y).2 h, hz⟩
    rw [← ((hι.isImmersion.isImmersionAt y).isLocalDiffeomorphAt_of_isInteriorPoint hn hdim
      hyi).isRegularPoint_comp_iff (by positivity), extend_comp hι.isEmbedding.injective]
    exact hαv.isRegularPoint hz
  · exact (hv (hz.symm.trans (extend_apply' _ _ _ hz'))).elim

omit [IsManifold J n B] in
/-- **Extension of a family of maps**, for a smooth embedding `ι : M → B` of codimension zero of a
compact manifold in a Hausdorff one. Let `f` be a continuous family of maps on `M` and `g` one on
`B`, with parameters in `P` and values in any space, such that `f u x = g u (ι x)` for `x ∈ ∂M`.
Then `f` on `M` and `g` outside `M` form a continuous family of maps on `B`. -/
theorem continuous_extend_prodMap_id [CompactSpace M] [T2Space B] (hι : IsSmoothEmbedding I J n ι)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') {P Y : Type*} [TopologicalSpace P]
    [TopologicalSpace Y] {f : P × M → Y} {g : P × B → Y} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ u, ∀ x ∈ I.boundary M, f (u, x) = g (u, ι x)) :
    Continuous (extend (Prod.map id ι) f g) :=
  have h := hι.isEmbedding.continuous.isClosedEmbedding hι.isEmbedding.injective
  h.continuous_extend_prodMap_id J hdim hf hg hfg

end IsSmoothEmbedding

end Manifold
