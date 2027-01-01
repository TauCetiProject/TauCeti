/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Smooth embeddings of codimension zero

Let `ι : M → B` be a `C^n` immersion, `1 ≤ n`, of a manifold `M`, which may have a boundary, in a
manifold `B` of the same finite dimension. It is a local diffeomorphism at the interior points of
`M` (`Manifold.IsImmersionAt.isLocalDiffeomorphAt_of_isInteriorPoint`). If `ι` is a smooth
embedding, it is a diffeomorphism from the interior of `M` onto an open subset of `B`
(`Manifold.IsSmoothEmbedding.interiorDiffeomorph`), and functions on `M` extend to `B`:

* If `B` is Hausdorff, a `C^m` function on `M`, `m ≤ n`, which has compact support and vanishes near
  `∂M` extends by zero to a `C^m` function on `B`
  (`Manifold.IsSmoothEmbedding.contMDiff_extend_zero`).
* A nonzero regular value of a function on `M` which is not a value at a point of `∂M` is a regular
  value of the extension by zero (`Manifold.IsSmoothEmbedding.isRegularValue_extend_zero`).

For maps `M → M` no smoothness is needed. If `ι` is a closed topological embedding between manifolds
of the same finite dimension, a continuous family of maps `M → M` which are the identity on `∂M`
extends by the identity to a continuous family of maps `B → B`
(`Topology.IsClosedEmbedding.continuous_extend_snd`). This applies to a smooth embedding of a
compact manifold in a Hausdorff one (`Manifold.IsSmoothEmbedding.continuous_extend_snd`).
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

/-- **Extension of a homotopy.** Let `ι : M → B` be a closed embedding between manifolds of the same
finite dimension. A continuous family of maps `M → M` which are the identity on `∂M` extends by the
identity to a continuous family of maps `B → B`. -/
theorem Topology.IsClosedEmbedding.continuous_extend_snd (hι : IsClosedEmbedding ι)
    (J : ModelWithCorners 𝕂 E' H') (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') {P : Type*}
    [TopologicalSpace P] (R : C(P × M, M)) (hR : ∀ u, ∀ x ∈ I.boundary M, R (u, x) = x) :
    Continuous (extend (Prod.map id ι) (ι ∘ R) Prod.snd : P × B → B) := by
  set G : P × B → B := extend (Prod.map id ι) (ι ∘ R) Prod.snd
  have hinj : Injective (Prod.map id ι : P × M → P × B) := injective_id.prodMap hι.injective
  have hG (u y) : G (u, ι y) = ι (R (u, y)) := hinj.extend_apply _ _ (u, y)
  have hG' (u z) (hz : z ∉ range ι) : G (u, z) = z :=
    extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ hz ⟨p.2, congrArg Prod.snd hp⟩
  rw [← continuousOn_univ, ← Set.union_compl_self (univ ×ˢ range ι : Set (P × B))]
  have h₁ : ContinuousOn G (univ ×ˢ range ι) := by
    have : IsEmbedding (Prod.map id ι : P × M → P × B) := .prodMap .id hι.isEmbedding
    have hrange : (univ ×ˢ range ι : Set (P × B)) = range (Prod.map id ι) := by
      rw [range_prodMap, range_id]
    rw [hrange, continuousOn_iff_continuous_domRestrict, ← this.toHomeomorph.comp_continuous_iff']
    refine (hι.continuous.comp R.continuous).congr fun p ↦ ?_
    simp only [comp_apply, domRestrict_apply, IsEmbedding.toHomeomorph_apply_coe]
    exact (hG p.1 p.2).symm
  have h₂ : ContinuousOn G (closure (univ ×ˢ range ι : Set (P × B))ᶜ) := by
    refine continuous_snd.continuousOn.congr fun ⟨u, z⟩ hz ↦ ?_
    by_cases hz' : z ∈ range ι
    · obtain ⟨y, rfl⟩ := hz'
      rw [hG, hR u y]
      rw [← ModelWithCorners.compl_interior]
      refine fun hy ↦ ?_
      -- By invariance of domain the range of `ι` is a neighbourhood of `ι y`.
      have hn : range ι ∈ 𝓝 (ι y) := by
        simpa only [image_univ] using hι.continuous.continuousOn.image_mem_nhds_of_injOn J hdim
          Filter.univ_mem hι.injective.injOn hy
      obtain ⟨p, hp⟩ := mem_closure_iff_nhds.1 hz _ (prod_mem_nhds Filter.univ_mem hn)
      exact hp.2 hp.1
    · exact hG' u z hz'
  exact (h₁.union_of_isClosed h₂ (isClosed_univ.prod hι.isClosed_range) isClosed_closure).mono
    (union_subset_union_right _ subset_closure)

namespace Manifold

open TauCeti

variable [IsManifold J n B]

/-- An immersion of codimension zero is a local diffeomorphism at interior points. -/
theorem IsImmersionAt.isLocalDiffeomorphAt_of_isInteriorPoint [IsManifold I n M] {x : M}
    (hι : IsImmersionAt I J n ι x) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') (hx : I.IsInteriorPoint x) :
    IsLocalDiffeomorphAt I J n ι x := by
  have hinj := hι.mfderiv_injective (zero_lt_one.trans_le hn).ne'
  have : FiniteDimensional 𝕂 E := FiniteDimensional.of_injective (mfderiv I J ι x).toLinearMap hinj
  have := FiniteDimensional.completeSpace 𝕂 E
  exact isLocalDiffeomorphAt_of_injective_mfderiv hι.contMDiffOn hι.domChart.open_source
    hι.mem_domChart_source hx hn hinj hdim

/-- An immersion of codimension zero is a local diffeomorphism on the interior of `M`. -/
theorem IsImmersion.isLocalDiffeomorph_comp_subtypeVal_interior [FiniteDimensional 𝕂 E]
    (hι : IsImmersion I J n ι) (hn : 1 ≤ n) (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') :
    IsLocalDiffeomorph 𝓘(𝕂, E) J n (ι ∘ (Subtype.val : I.interior M → M)) := fun x ↦
  have := hι.isManifold
  (I.isLocalDiffeomorph_subtypeVal_interior x).comp
    (hg := (hι.isImmersionAt x).isLocalDiffeomorphAt_of_isInteriorPoint hn hdim x.property)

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
  intro z
  by_cases hz : z ∈ ι '' tsupport α
  · obtain ⟨y, hy, rfl⟩ := hz
    have hyi : I.IsInteriorPoint y := by
      by_contra h
      rw [← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at h
      exact notMem_tsupport_iff_eventuallyEq.2 (hα y h) hy
    rw [← ((hι.isImmersion.isImmersionAt y).isLocalDiffeomorphAt_of_isInteriorPoint hn hdim
      hyi).contMDiffAt_comp_iff hm, extend_comp hι.isEmbedding.injective]
    exact hαs y
  · exact (contMDiffAt_const (c := (0 : N))).congr_of_eventuallyEq <|
      notMem_tsupport_iff_eventuallyEq.1 fun h ↦
        hz (hαc.tsupport_extend_zero_subset hι.isEmbedding.continuous h)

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
/-- **Extension of a homotopy**, for a smooth embedding `ι : M → B` of codimension zero of a compact
manifold in a Hausdorff one. A continuous family of maps `M → M` which are the identity on `∂M`
extends by the identity to a continuous family of maps `B → B`. -/
theorem continuous_extend_snd [CompactSpace M] [T2Space B] (hι : IsSmoothEmbedding I J n ι)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') {P : Type*} [TopologicalSpace P]
    (R : C(P × M, M)) (hR : ∀ u, ∀ x ∈ I.boundary M, R (u, x) = x) :
    Continuous (extend (Prod.map id ι) (ι ∘ R) Prod.snd : P × B → B) :=
  (hι.isEmbedding.continuous.isClosedEmbedding hι.isEmbedding.injective).continuous_extend_snd J
    hdim R hR

end IsSmoothEmbedding

end Manifold
