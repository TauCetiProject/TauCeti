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
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Smooth embeddings of codimension zero

Let `ι : M → B` be a smooth embedding of a manifold `M`, which may have a boundary, in a manifold
`B` of the same dimension. It is a local diffeomorphism at the interior points of `M`
(`Manifold.IsSmoothEmbedding.isLocalDiffeomorphAt_of_isInteriorPoint`), and a diffeomorphism from
the interior of `M` onto an open subset of `B`
(`Manifold.IsSmoothEmbedding.interiorDiffeomorph`). If `M` is compact, then

* a function on `M` which vanishes near `∂M` extends by zero to a smooth function on `B`
  (`Manifold.IsSmoothEmbedding.contMDiff_extend_zero`), and nonzero regular values of the function
  are regular values of the extension (`Manifold.IsSmoothEmbedding.isRegularValue_extend_zero`);
* a homotopy of maps `M → M` which is the identity on `∂M` at all times extends by the identity to
  a homotopy of maps `B → B` (`Manifold.IsSmoothEmbedding.continuous_extend_snd`).
-/

public noncomputable section

open Function Set Topology
open scoped Manifold ContDiff

namespace Manifold.IsSmoothEmbedding

open TauCeti

variable {𝕂 : Type*} [RCLike 𝕂] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  [FiniteDimensional 𝕂 E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕂 E']
  [FiniteDimensional 𝕂 E'] {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 E' H'} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J n B] {ι : M → B}

/-- A smooth embedding of codimension zero is a local diffeomorphism at interior points. -/
theorem isLocalDiffeomorphAt_of_isInteriorPoint (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') {x : M} (hx : I.IsInteriorPoint x) :
    IsLocalDiffeomorphAt I J n ι x :=
  have := FiniteDimensional.completeSpace 𝕂 E
  isLocalDiffeomorphAt_of_injective_mfderiv hι.isImmersion.contMDiff.contMDiffOn isOpen_univ
    (mem_univ x) hx hn (hι.isImmersion.mfderiv_injective (by positivity) x) hdim

/-- A smooth embedding of codimension zero is a local diffeomorphism on the interior of `M`. -/
theorem isLocalDiffeomorph_comp_subtypeVal_interior (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') :
    IsLocalDiffeomorph 𝓘(𝕂, E) J n (ι ∘ (Subtype.val : I.interior M → M)) := fun x ↦
  (I.isLocalDiffeomorph_subtypeVal_interior x).comp
    (hg := hι.isLocalDiffeomorphAt_of_isInteriorPoint hn hdim x.property)

/-- A smooth embedding of codimension zero is a diffeomorphism from the interior of `M` onto its
image, an open subset of `B`. -/
def interiorDiffeomorph (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') :
    I.interior M ≃ₘ^n⟮𝓘(𝕂, E), J⟯
      (hι.isLocalDiffeomorph_comp_subtypeVal_interior hn hdim).image :=
  (hι.isLocalDiffeomorph_comp_subtypeVal_interior hn hdim).diffeomorphOfInjective
    (hι.isEmbedding.injective.comp Subtype.val_injective)

@[simp] theorem coe_interiorDiffeomorph_apply (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') (x : I.interior M) :
    (hι.interiorDiffeomorph hn hdim x : B) = ι x :=
  IsLocalDiffeomorph.coe_diffeomorphOfInjective_apply _ _ x

variable [CompactSpace M] [T2Space B] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕂 V]

omit [FiniteDimensional 𝕂 E] [FiniteDimensional 𝕂 E'] [IsManifold I n M] [IsManifold J n B]
  [NormedSpace 𝕂 V] in
/-- The extension by zero of a function on `M` which vanishes near `∂M` vanishes near all points
which are not in the image of the interior of `M`. -/
theorem eventually_extend_eq_zero (hι : IsSmoothEmbedding I J n ι) {α : M → V}
    (hα : ∀ x ∈ I.boundary M, α =ᶠ[𝓝 x] 0) {z : B} (hz : z ∉ ι '' I.interior M) :
    extend ι α 0 =ᶠ[𝓝 z] 0 := by
  have hK : IsClosed (ι '' tsupport α) :=
    ((isClosed_tsupport α).isCompact.image hι.isEmbedding.continuous).isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds (x := z) (by
    rintro ⟨y, hy, rfl⟩
    refine hz ⟨y, by_contra fun h ↦ ?_, rfl⟩
    rw [← mem_compl_iff, ModelWithCorners.compl_interior] at h
    exact notMem_tsupport_iff_eventuallyEq.2 (hα y h) hy)] with w hw
  by_cases h : w ∈ range ι
  · obtain ⟨y, rfl⟩ := h
    rw [hι.isEmbedding.injective.extend_apply]
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hw ⟨y, h, rfl⟩
  · exact extend_apply' _ _ _ h

/-- **Extension by zero.** A smooth function on `M` which vanishes near `∂M` extends by zero to a
smooth function on `B`. -/
theorem contMDiff_extend_zero (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') {α : M → V}
    (hαs : ContMDiff I 𝓘(𝕂, V) n α) (hα : ∀ x ∈ I.boundary M, α =ᶠ[𝓝 x] 0) :
    ContMDiff J 𝓘(𝕂, V) n (extend ι α 0) := by
  intro z
  by_cases hz : z ∈ ι '' I.interior M
  · obtain ⟨y, hy, rfl⟩ := hz
    rw [← (hι.isLocalDiffeomorphAt_of_isInteriorPoint hn hdim hy).contMDiffAt_comp_iff le_rfl,
      extend_comp hι.isEmbedding.injective]
    exact hαs y
  · exact (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      (hι.eventually_extend_eq_zero hα hz)

/-- A nonzero regular value of `α` is a regular value of its extension by zero. -/
theorem isRegularValue_extend_zero (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') {α : M → V}
    (hα : ∀ x ∈ I.boundary M, α =ᶠ[𝓝 x] 0) {v : V} (hv : v ≠ 0)
    (hαv : IsRegularValue I 𝓘(𝕂, V) α v) : IsRegularValue J 𝓘(𝕂, V) (extend ι α 0) v := by
  refine isRegularValue_iff.2 fun z hz ↦ ?_
  by_cases hz' : z ∈ ι '' I.interior M
  · obtain ⟨y, hy, rfl⟩ := hz'
    rw [hι.isEmbedding.injective.extend_apply] at hz
    rw [← (hι.isLocalDiffeomorphAt_of_isInteriorPoint hn hdim hy).isRegularPoint_comp_iff
      (by positivity), extend_comp hι.isEmbedding.injective]
    exact hαv.isRegularPoint hz
  · exact (hv (hz.symm.trans (hι.eventually_extend_eq_zero hα hz').self_of_nhds)).elim

omit [NormedAddCommGroup V] [NormedSpace 𝕂 V] in
/-- **Extension of a homotopy.** A family of maps `M → M` which is the identity on `∂M` at all times
extends by the identity to a continuous family of maps `B → B`. -/
theorem continuous_extend_snd (hι : IsSmoothEmbedding I J n ι) (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 E') {P : Type*} [TopologicalSpace P]
    (R : C(P × M, M)) (hR : ∀ u, ∀ x ∈ I.boundary M, R (u, x) = x) :
    Continuous (extend (Prod.map id ι) (ι ∘ R) Prod.snd : P × B → B) := by
  set G : P × B → B := extend (Prod.map id ι) (ι ∘ R) Prod.snd
  have hinj : Injective (Prod.map id ι : P × M → P × B) :=
    injective_id.prodMap hι.isEmbedding.injective
  have hG (u y) : G (u, ι y) = ι (R (u, y)) := hinj.extend_apply _ _ (u, y)
  have hG' (u z) (hz : z ∉ range ι) : G (u, z) = z :=
    extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ hz ⟨p.2, congrArg Prod.snd hp⟩
  have he : IsClosedEmbedding ι :=
    hι.isEmbedding.continuous.isClosedEmbedding hι.isEmbedding.injective
  rw [← continuousOn_univ, ← Set.union_compl_self (univ ×ˢ range ι : Set (P × B))]
  have h₁ : ContinuousOn G (univ ×ˢ range ι) := by
    have : IsEmbedding (Prod.map id ι : P × M → P × B) := .prodMap .id hι.isEmbedding
    rw [show (univ ×ˢ range ι : Set (P × B)) = range (Prod.map id ι) by
      rw [range_prodMap, range_id]]
    rw [continuousOn_iff_continuous_domRestrict, ← this.toHomeomorph.comp_continuous_iff']
    exact (he.continuous.comp R.continuous).congr fun p ↦ (hG p.1 p.2).symm
  have h₂ : ContinuousOn G (closure (univ ×ˢ range ι : Set (P × B))ᶜ) := by
    refine continuous_snd.continuousOn.congr fun ⟨u, z⟩ hz ↦ ?_
    by_cases hz' : z ∈ range ι
    · obtain ⟨y, rfl⟩ := hz'
      rw [hG, hR u y]
      rw [← ModelWithCorners.compl_interior]
      refine fun hy ↦ ?_
      have hn : range ι ∈ 𝓝 (ι y) := by
        filter_upwards [(hι.isLocalDiffeomorphAt_of_isInteriorPoint hn hdim
          hy).localInverse_eventuallyEq_right] with w hw
        exact ⟨_, hw⟩
      obtain ⟨p, hp⟩ := mem_closure_iff_nhds.1 hz _ (prod_mem_nhds Filter.univ_mem hn)
      exact hp.2 hp.1
    · exact hG' u z hz'
  exact (h₁.union_of_isClosed h₂ (isClosed_univ.prod he.isClosed_range) isClosed_closure).mono
    (union_subset_union_right _ subset_closure)

end Manifold.IsSmoothEmbedding
