/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Algebra.Module.ProdUnitsHomeomorph
public import TauCeti.Topology.Compactification.OnePoint.Collapse
public import TauCeti.Topology.Compactification.OnePoint.Sphere
public import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Topology.Homeomorph.Sigma
import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# The Pontryagin–Thom collapse of a framed tube

Let `f : S → M` be the inclusion of a compact submanifold `S` of codimension `k` whose normal
bundle is framed, that is, trivialized as `S × ℝᵏ`. A tubular neighbourhood of `S` identifies the
framed normal bundle with an open neighbourhood of `S`, through an open embedding
`τ : S × ℝᵏ → M` with `τ (x, 0) = f x`; this is a **framed tube** around `f`
(`TauCeti.IsFramedTube`). The **Pontryagin–Thom collapse** of `τ` is the map
`c : M → OnePoint ℝᵏ ≅ Sᵏ` sending `τ (x, v)` to `v` and every point outside the tube to `∞`
(`TauCeti.pontryaginThomCollapse`). It is continuous when `S` is compact and `M` is Hausdorff
(`TauCeti.continuous_pontryaginThomCollapse`), and the submanifold is the preimage of the origin
(`TauCeti.IsFramedTube.pontryaginThomCollapse_eq_zero_iff`). Near a point where a map `σ` reads in
the tube as `τ ∘ g`, the collapse along `σ` is the normal coordinate `Prod.snd ∘ g`, so it is a
local homeomorphism there as soon as the normal coordinate is
(`TauCeti.isLocalHomeomorphOn_pontryaginThomCollapse_comp`). Only the topology of
the tube is used; the ambient space `M` is an arbitrary Hausdorff space, for instance a closed
manifold, and the fibre `V` an arbitrary topological space with a zero.

The collapse is unchanged up to homotopy under isotopy of the tube and homotopy of the framing:

* a continuous family of tubes `τ t`, `t ∈ [0, 1]`, whose total map
  `(t, x, v) ↦ (t, τ t (x, v))` is an open embedding, gives a homotopy between the collapses of
  `τ 0` and `τ 1` (`TauCeti.pontryaginThomCollapseMap_homotopic`);
* in particular, changing the framing by a continuous family `A : S → GL(V)` of linear
  automorphisms of a normed space `V` (`TauCeti.prodUnitsHomeomorph`) keeps `τ` a framed tube
  (`TauCeti.IsFramedTube.comp_prodUnitsHomeomorph`), and homotopic changes of framing give
  homotopic collapses (`TauCeti.pontryaginThomCollapseMap_comp_prodUnitsHomeomorph_homotopic`).

These homotopies are relative to the points that no tube of the family meets, which stay at `∞`
throughout (`TauCeti.pontryaginThomCollapseMap_homotopicRel`,
`TauCeti.pontryaginThomCollapseMap_comp_prodUnitsHomeomorph_homotopicRel`). So for a base point
of `M` outside the tubes they are based homotopies, with `∞` as the base point of `OnePoint V`.

Over a parameter space `P`, a framed tube `T : (S × P) × V → X × P` of `X × P` preserving the
parameter, `(T ((x, p), v)).2 = p`, is a family of framed tubes of `X`: its slice at each `p` is a
framed tube of `X` (`TauCeti.IsFramedTube.tubeSlice`), and its pullback along a continuous map
`r : P' → P` is a framed tube of `X × P'` preserving the parameter
(`TauCeti.IsFramedTube.tubeBaseChange`).

For a constant change of framing by `A`, the collapse of the reframed tube is the collapse of `τ`
followed by the extension of `A⁻¹` to `OnePoint V`
(`TauCeti.pontryaginThomCollapse_comp_prodUnitsHomeomorph_const`).

For `V = ℝᵏ`, composing with a homeomorphism `OnePoint ℝᵏ ≃ₜ Sᵏ` sending `∞` to a basepoint `s₀`
gives the collapse onto the sphere, `TauCeti.pontryaginThomSphereMap`, which sends the complement
of the tube to `s₀`; for an empty core it is constant
(`TauCeti.pontryaginThomSphereMap_eq_const_of_isEmpty`). A constant change of framing by `A`
composes it with the homeomorphism of `Sᵏ` induced by `A⁻¹`
(`TauCeti.pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const`).

## Main declarations

* `TauCeti.IsFramedTube f τ`: `τ : S × V → M` is an open embedding extending `f` along the zero
  section.
* `TauCeti.pontryaginThomCollapse τ`: the Pontryagin–Thom collapse `M → OnePoint V`.
* `TauCeti.tubeCoord τ`: the normal coordinate `τ (x, v) ↦ v` of a tube, extended by `0`, its
  `V`-valued counterpart; on a framed tube it vanishes exactly on the core
  (`TauCeti.IsFramedTube.tubeCoord_eq_zero_iff`).
* `TauCeti.tubeCoordOn`, `TauCeti.tubeCoordAlong`: the normal coordinate as a continuous map on
  the image of an open-embedding tube, and read along a map `φ` on the open preimage of the tube;
  they vanish exactly on the core (`TauCeti.IsFramedTube.tubeCoordOn_eq_zero_iff`), so along `φ`
  exactly at the incidences of `φ` with the core
  (`TauCeti.IsFramedTube.tubeCoordAlong_eq_zero_iff`).
* `TauCeti.IsFramedTube.isEmbedding`: the core of a framed tube is an embedding.
* `TauCeti.IsFramedTube.comp_prodMap_const`: the fibre of a framed tube over an isolated point of
  its core is a framed tube around that point, and near that point the two collapses agree
  (`TauCeti.IsFramedTube.pontryaginThomCollapse_eventuallyEq_comp_prodMap_const`).
* `TauCeti.IsFramedTube.framing`: the framing `v ↦ τ (s, v)` at a point `s` of the core, an open
  embedding when `s` is isolated (`TauCeti.IsFramedTube.isOpenEmbedding_framing`). Along it the
  collapse onto the sphere is the chart `ℝᵏ → Sᵏ` of the complement of the basepoint
  (`TauCeti.IsFramedTube.pontryaginThomSphereMap_comp_framing`).
* `Topology.IsOpenEmbedding.isFramedTube_prodMap`: an open embedding `e : V → F` gives the product
  tube `(x, v) ↦ (x, e v)` around the slice `S × {e 0}` of `S × F`.
* `TauCeti.isLocalHomeomorphOn_pontryaginThomCollapse_comp`: the collapse along a map
  is a local homeomorphism where the normal coordinate of the map is.
* `TauCeti.pontryaginThomCollapse_comp_of_apply_eq`: a map carrying a tube `τ'` to a tube `τ`
  fibre by fibre, and pulling the image of `τ` back into that of `τ'`, pulls the collapse of `τ`
  back to the collapse of `τ'`.
* `TauCeti.pontryaginThomCollapseMap`: the collapse as a continuous map.
* `TauCeti.pontryaginThomCollapseMap_homotopicRel`: isotopic tubes have collapses homotopic
  relative to the points outside every tube of the isotopy.
* `TauCeti.pontryaginThomCollapseMap_homotopic`: isotopic tubes have homotopic collapses.
* `TauCeti.pontryaginThomSphereMap`: the collapse onto the sphere `Sᵏ`.
* `TauCeti.pontryaginThomSphereMap_homeomorph_comp`: following the tube by a homeomorphism `e`
  of the ambient space precomposes the collapse with `e⁻¹`.
* `TauCeti.tubeSlice`, `TauCeti.IsFramedTube.tubeSlice`: the slice at a parameter `p` of a
  framed tube of `X × P` preserving the parameter, a framed tube of `X`.
* `TauCeti.tubeBaseChange`, `TauCeti.IsFramedTube.tubeBaseChange`: the pullback of such a tube
  along a map `P' → P` of parameters, a framed tube of `X × P'`.
* `TauCeti.tubeSlice_tubeBaseChange`: the slice at `p'` of the pullback along `r` is the slice at
  `r p'`.
* `TauCeti.tubeBaseChange_tubeBaseChange`, `TauCeti.tubeBaseChange_id`: pullback along a
  composite is the composite of the pullbacks, and pullback along the identity does nothing.

## References

* L. S. Pontryagin, *Smooth manifolds and their applications in homotopy theory*, Amer. Math.
  Soc. Transl. (2) 11 (1959), 1–114.
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia,
  1965, §7.
-/

public section

open Function Set Topology OnePoint

namespace TauCeti

variable {S M V : Type*}

section Collapse

/-- A **framed tube** around `f : S → M` with fibre `V` is an open embedding `τ : S × V → M` that
restricts to `f` on the zero section. For a submanifold `S` of `M` with a framing of its normal
bundle, a tubular neighbourhood composed with the framing is a framed tube with fibre `ℝᵏ`. -/
structure IsFramedTube [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace V] [Zero V]
    (f : S → M) (τ : S × V → M) : Prop where
  /-- The tube is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding τ
  /-- The tube restricts to `f` on the zero section. -/
  apply_zero : ∀ x, τ (x, 0) = f x

/-- The **Pontryagin–Thom collapse** of a tube `τ : S × V → M`: the point `τ (x, v)` goes to `v`,
and every point outside the tube goes to `∞`. It is continuous when `τ` is an open embedding, `S`
is compact and `M` is Hausdorff (`TauCeti.continuous_pontryaginThomCollapse`). -/
noncomputable def pontryaginThomCollapse (τ : S × V → M) : M → OnePoint V :=
  onePointCollapse τ Prod.snd

variable {τ : S × V → M}

/-- The Pontryagin–Thom collapse is the collapse `TauCeti.onePointCollapse τ Prod.snd`. -/
theorem pontryaginThomCollapse_eq_onePointCollapse :
    pontryaginThomCollapse τ = onePointCollapse τ Prod.snd :=
  (rfl)

@[simp]
theorem pontryaginThomCollapse_apply (hτ : Injective τ) (x : S) (v : V) :
    pontryaginThomCollapse τ (τ (x, v)) = v :=
  onePointCollapse_apply hτ _ (x, v)

@[simp]
theorem pontryaginThomCollapse_of_notMem_range {m : M} (hm : m ∉ range τ) :
    pontryaginThomCollapse τ m = ∞ :=
  onePointCollapse_of_notMem_range hm

/-- The collapse sends exactly the points outside the tube to `∞`. -/
theorem pontryaginThomCollapse_eq_infty_iff (hτ : Injective τ) {m : M} :
    pontryaginThomCollapse τ m = ∞ ↔ m ∉ range τ :=
  onePointCollapse_eq_infty_iff hτ

/-- The fibre of the collapse over a point `v` of `V` is the parallel copy `τ (S × {v})`. -/
theorem pontryaginThomCollapse_eq_coe_iff (hτ : Injective τ) {m : M} {v : V} :
    pontryaginThomCollapse τ m = v ↔ ∃ x, τ (x, v) = m := by
  rw [pontryaginThomCollapse, onePointCollapse_eq_coe_iff hτ]
  exact ⟨fun ⟨⟨x, _⟩, hw, hm⟩ ↦ ⟨x, hw ▸ hm⟩, fun ⟨x, hm⟩ ↦ ⟨(x, v), rfl, hm⟩⟩

/-- **Naturality of the Pontryagin–Thom collapse.** Let `g : M' → M` carry the tube `τ'` to the
tube `τ` fibre by fibre, `g (τ' (x, v)) = τ (φ x, v)`, and pull the image of `τ` back into the
image of `τ'`. Then collapsing along `τ` after `g` is collapsing along `τ'`. -/
theorem pontryaginThomCollapse_comp_of_apply_eq {S' M' : Type*} {τ' : S' × V → M'}
    (hτ : Injective τ) (hτ' : Injective τ') {g : M' → M} {φ : S' → S}
    (hg : ∀ x v, g (τ' (x, v)) = τ (φ x, v)) (hpre : g ⁻¹' range τ ⊆ range τ') :
    pontryaginThomCollapse τ ∘ g = pontryaginThomCollapse τ' :=
  onePointCollapse_comp_of_comp_eq (φ := Prod.map φ id) hτ hτ' (funext fun q ↦ hg q.1 q.2) hpre

/-- Near a point where a map reads in the tube as `τ ∘ g`, its Pontryagin–Thom collapse is the
normal coordinate `Prod.snd ∘ g` followed by the inclusion `V → OnePoint V`. -/
theorem pontryaginThomCollapse_comp_eventuallyEq (hτ : Injective τ) {X : Type*} {l : Filter X}
    {σ : X → M} {g : X → S × V} (hg : τ ∘ g =ᶠ[l] σ) :
    pontryaginThomCollapse τ ∘ σ =ᶠ[l] ((↑) : V → OnePoint V) ∘ Prod.snd ∘ g := by
  filter_upwards [hg] with m hm
  change pontryaginThomCollapse τ (σ m) = (g m).2
  rw [← hm]
  exact pontryaginThomCollapse_apply hτ (g m).1 (g m).2

/-- **The collapse along a map is a local homeomorphism where its normal coordinate is.** If a map
`σ` reads in the tube as `τ ∘ g` near each point of `s`, and its normal coordinate `Prod.snd ∘ g`
is a local homeomorphism on `s`, then so is the composite of `σ` with the Pontryagin–Thom
collapse. -/
theorem isLocalHomeomorphOn_pontryaginThomCollapse_comp [TopologicalSpace V] {X : Type*}
    [TopologicalSpace X] (hτ : Injective τ) {σ : X → M} {g : X → S × V} {s : Set X}
    (hg : ∀ x ∈ s, τ ∘ g =ᶠ[𝓝 x] σ) (hν : IsLocalHomeomorphOn (Prod.snd ∘ g) s) :
    IsLocalHomeomorphOn (pontryaginThomCollapse τ ∘ σ) s := by
  have hcoe : IsLocalHomeomorphOn ((↑) : V → OnePoint V) ((Prod.snd ∘ g) '' s) :=
    OnePoint.isOpenEmbedding_coe.isLocalHomeomorph.isLocalHomeomorphOn.mono (subset_univ _)
  exact (hcoe.comp hν (mapsTo_image _ _)).congr_of_eventuallyEq fun x hx ↦
    (pontryaginThomCollapse_comp_eventuallyEq hτ (hg x hx)).symm

/-- The **normal coordinate** of a tube `τ : S × V → M`, read on `M`: the point `τ (x, v)` goes to
`v` (`TauCeti.tubeCoord_apply`) and every point outside the tube goes to `0`. It is the `V`-valued
counterpart of `TauCeti.pontryaginThomCollapse`, and is continuous on the tube when `τ` is an open
embedding (`TauCeti.continuousOn_tubeCoord`). -/
noncomputable def tubeCoord [Zero V] (τ : S × V → M) : M → V :=
  Function.extend τ Prod.snd 0

@[simp]
theorem tubeCoord_apply [Zero V] (hτ : Injective τ) (x : S) (v : V) :
    tubeCoord τ (τ (x, v)) = v :=
  hτ.extend_apply Prod.snd 0 (x, v)

theorem tubeCoord_of_notMem_range [Zero V] {m : M} (hm : m ∉ range τ) : tubeCoord τ m = 0 :=
  Function.extend_apply' _ _ _ hm

theorem continuousOn_tubeCoord [Zero V] [TopologicalSpace S] [TopologicalSpace V]
    [TopologicalSpace M] (hτ : IsOpenEmbedding τ) : ContinuousOn (tubeCoord τ) (range τ) := by
  rintro _ ⟨p, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [← hτ.continuousAt_iff, tubeCoord, Function.extend_comp hτ.injective]
  exact continuous_snd.continuousAt

/-- The normal coordinate `TauCeti.tubeCoord` of a tube `τ`, as a continuous map on the image of
the tube. -/
noncomputable def tubeCoordOn [Zero V] [TopologicalSpace S] [TopologicalSpace V]
    [TopologicalSpace M] (hτ : IsOpenEmbedding τ) : C(range τ, V) :=
  ⟨fun b ↦ tubeCoord τ b, (continuousOn_tubeCoord hτ).domRestrict⟩

@[simp]
theorem tubeCoordOn_apply [Zero V] [TopologicalSpace S] [TopologicalSpace V]
    [TopologicalSpace M] (hτ : IsOpenEmbedding τ) (b : range τ) :
    tubeCoordOn hτ b = tubeCoord τ b :=
  (rfl)

/-- The normal coordinate `x ↦ tubeCoord τ (φ x)` of a tube `τ`, read along a map `φ : P → M` on
the open preimage `φ ⁻¹' range τ` of the image of the tube, where it is continuous: the
composite of `TauCeti.tubeCoordOn` with the restriction of `φ`. -/
noncomputable def tubeCoordAlong [Zero V] [TopologicalSpace S] [TopologicalSpace V]
    [TopologicalSpace M] {P : Type*} [TopologicalSpace P] (hτ : IsOpenEmbedding τ)
    (φ : C(P, M)) : C(TopologicalSpace.Opens.comap φ ⟨range τ, hτ.isOpen_range⟩, V) :=
  (tubeCoordOn hτ).comp (φ.restrictPreimage (range τ))

@[simp]
theorem tubeCoordAlong_apply [Zero V] [TopologicalSpace S] [TopologicalSpace V]
    [TopologicalSpace M] {P : Type*} [TopologicalSpace P] (hτ : IsOpenEmbedding τ) (φ : C(P, M))
    (x : TopologicalSpace.Opens.comap φ ⟨range τ, hτ.isOpen_range⟩) :
    tubeCoordAlong hτ φ x = tubeCoord τ (φ x) :=
  (rfl)

namespace IsFramedTube

variable [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace V] [Zero V] {f : S → M}

/-- The collapse sends the core of a framed tube to the origin. -/
@[simp]
theorem pontryaginThomCollapse_apply_self (h : IsFramedTube f τ) (x : S) :
    pontryaginThomCollapse τ (f x) = (0 : V) := by
  rw [← h.apply_zero, pontryaginThomCollapse_apply h.isOpenEmbedding.injective]

/-- **The core is the preimage of the origin.** A point of `M` is collapsed to the origin exactly
when it lies on the core of the framed tube. -/
theorem pontryaginThomCollapse_eq_zero_iff (h : IsFramedTube f τ) {m : M} :
    pontryaginThomCollapse τ m = (0 : V) ↔ m ∈ range f := by
  simp [pontryaginThomCollapse_eq_coe_iff h.isOpenEmbedding.injective, h.apply_zero, mem_range]

/-- On a framed tube, the normal coordinate vanishes exactly on the core. -/
theorem tubeCoord_eq_zero_iff (h : IsFramedTube f τ) {m : M} (hm : m ∈ range τ) :
    tubeCoord τ m = 0 ↔ m ∈ range f := by
  obtain ⟨⟨x, v⟩, rfl⟩ := hm
  rw [tubeCoord_apply h.isOpenEmbedding.injective]
  refine ⟨fun hv ↦ ⟨x, by rw [← h.apply_zero, hv]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  rw [← h.apply_zero] at hy
  exact (congrArg Prod.snd (h.isOpenEmbedding.injective hy)).symm

/-- On a framed tube, the normal coordinate `TauCeti.tubeCoordOn` on the image of the tube
vanishes exactly on the core. -/
theorem tubeCoordOn_eq_zero_iff (h : IsFramedTube f τ) (b : range τ) :
    tubeCoordOn h.isOpenEmbedding b = 0 ↔ (b : M) ∈ range f := by
  rw [tubeCoordOn_apply]
  exact h.tubeCoord_eq_zero_iff b.property

/-- The normal coordinate of a framed tube, read along a map `φ`, vanishes exactly at the
incidences of `φ` with the core. -/
theorem tubeCoordAlong_eq_zero_iff (h : IsFramedTube f τ) {P : Type*} [TopologicalSpace P]
    (φ : C(P, M)) (x : TopologicalSpace.Opens.comap φ ⟨range τ, h.isOpenEmbedding.isOpen_range⟩) :
    tubeCoordAlong h.isOpenEmbedding φ x = 0 ↔ φ x ∈ range f := by
  rw [tubeCoordAlong_apply, ← tubeCoordOn_apply h.isOpenEmbedding ⟨φ x, x.property⟩,
    h.tubeCoordOn_eq_zero_iff]

/-- The core of a framed tube lies in the tube. -/
theorem range_subset_range (h : IsFramedTube f τ) : range f ⊆ range τ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(x, 0), h.apply_zero x⟩

/-- The core of a framed tube lies in the image `τ(S × K)` of the tube over any `K ∋ 0`. -/
theorem range_subset_image_preimage_snd (h : IsFramedTube f τ) {K : Set V} (h0 : (0 : V) ∈ K) :
    range f ⊆ τ '' (Prod.snd ⁻¹' K) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(x, 0), h0, h.apply_zero x⟩

/-- A point `τ (x, v)` of a framed tube lies on the core exactly when `v = 0`. -/
theorem apply_mem_range_iff (h : IsFramedTube f τ) {x : S} {v : V} :
    τ (x, v) ∈ range f ↔ v = 0 := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hv ↦ ⟨x, by rw [hv, h.apply_zero]⟩⟩
  rw [← h.apply_zero] at hy
  exact (congrArg Prod.snd (h.isOpenEmbedding.injective hy)).symm

/-- The core of a framed tube is closed as soon as the image `τ(S × K)` of the tube over some
`K ∋ 0` is closed: the core `τ(S × {0})` is closed in the tube, so it is the trace on `τ(S × K)` of
a closed set. -/
theorem isClosed_range_of_isClosed_image_preimage_snd [T1Space V] (h : IsFramedTube f τ)
    {K : Set V} (h0 : (0 : V) ∈ K) (hN : IsClosed (τ '' (Prod.snd ⁻¹' K))) :
    IsClosed (range f) := by
  obtain ⟨T, hT, hTτ⟩ := h.isOpenEmbedding.isInducing.isClosed_iff.1
    (isClosed_singleton.preimage continuous_snd : IsClosed (Prod.snd ⁻¹' ({0} : Set V)))
  suffices range f = τ '' (Prod.snd ⁻¹' K) ∩ T from this ▸ hN.inter hT
  refine Subset.antisymm (fun _ hy ↦ ⟨h.range_subset_image_preimage_snd h0 hy, ?_⟩) ?_
  · obtain ⟨x, rfl⟩ := hy
    have hx : (x, (0 : V)) ∈ τ ⁻¹' T := hTτ ▸ rfl
    rwa [mem_preimage, h.apply_zero] at hx
  · rintro _ ⟨⟨p, -, rfl⟩, hp⟩
    exact h.apply_mem_range_iff.2 (hTτ ▸ hp : p ∈ Prod.snd ⁻¹' {0})

/-- The core `f = τ ∘ (·, 0)` of a framed tube is an embedding. -/
theorem isEmbedding (h : IsFramedTube f τ) : IsEmbedding f := by
  have hf : f = τ ∘ fun x ↦ (x, (0 : V)) := funext fun x ↦ (h.apply_zero x).symm
  exact hf ▸ h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- The core of a framed tube is continuous: it is the tube along the zero section. -/
theorem continuous (h : IsFramedTube f τ) : Continuous f :=
  h.isEmbedding.continuous

/-- The core of a framed tube around a compact space, in a Hausdorff space, is closed. -/
theorem isClosed_range [CompactSpace S] [T2Space M] (h : IsFramedTube f τ) : IsClosed (range f) :=
  (isCompact_range h.continuous).isClosed

/-- **Near the zero section, a framed tube lands in any open neighbourhood of its core.** -/
theorem eventually_mem (h : IsFramedTube f τ) {W : Set M} (hW : IsOpen W) (hfW : range f ⊆ W) :
    ∀ᶠ q in 𝓝ˢ {q : S × V | q.2 = 0}, τ q ∈ W :=
  (hW.preimage h.isOpenEmbedding.continuous).mem_nhdsSet.2 fun q (hq : q.2 = 0) ↦ by
    rw [← Prod.mk.eta (p := q), hq]
    simpa only [mem_preimage, h.apply_zero] using hfW (mem_range_self q.1)

/-- **The tube around an isolated point of the core.** If `s` is an isolated point of the core
`S` of a framed tube `τ : S × V → M`, then `v ↦ τ (s, v)` is a framed tube around the single point
`f s`. -/
theorem comp_prodMap_const (h : IsFramedTube f τ) {s : S} (hs : IsOpen ({s} : Set S)) :
    IsFramedTube (fun _ : Unit ↦ f s) (τ ∘ Prod.map (fun _ : Unit ↦ s) id) := by
  refine ⟨h.isOpenEmbedding.comp (IsOpenEmbedding.prodMap ?_ IsOpenEmbedding.id),
    fun _ ↦ h.apply_zero s⟩
  -- A map out of `Unit` is an open embedding exactly when its image is open.
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_const
    (injective_of_subsingleton _) fun U _ ↦ ?_
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  · rwa [Subsingleton.eq_univ_of_nonempty ⟨u, hu⟩, image_univ, range_const]

/-- The **framing** of a framed tube `τ : S × V → M` at a point `s` of its core: the map
`v ↦ τ (s, v)` of the fibre `V` into `M`, sending the origin to `f s`
(`TauCeti.IsFramedTube.framing_zero`). -/
def framing (h : IsFramedTube f τ) (s : S) : C(V, M) :=
  ⟨fun v ↦ τ (s, v), h.isOpenEmbedding.continuous.comp (.prodMk_right s)⟩

@[simp]
theorem framing_apply (h : IsFramedTube f τ) (s : S) (v : V) : h.framing s v = τ (s, v) :=
  (rfl)

/-- The framing at `s` sends the origin to the point `f s` of the core. It takes priority over
`TauCeti.IsFramedTube.framing_apply`, so that `simp` normalizes the base point to `f s`. -/
@[simp high]
theorem framing_zero (h : IsFramedTube f τ) (s : S) : h.framing s 0 = f s :=
  h.apply_zero s

/-- The framing at an isolated point `s` of the core is an open embedding of the fibre. -/
theorem isOpenEmbedding_framing (h : IsFramedTube f τ) {s : S} (hs : IsOpen ({s} : Set S)) :
    IsOpenEmbedding (h.framing s) := by
  -- The framing is the tube around the single point `f s`, read on `V ≃ₜ Unit × V`.
  have hτs : ⇑(h.framing s) =
      (τ ∘ Prod.map (fun _ : Unit ↦ s) id) ∘ (Homeomorph.punitProd V).symm :=
    funext fun _ ↦ rfl
  rw [hτs]
  exact (h.comp_prodMap_const hs).isOpenEmbedding.comp (Homeomorph.punitProd V).symm.isOpenEmbedding

/-- The framing of the tube around an isolated point `f s` of the core is the framing of `τ` at
`s`. -/
@[simp]
theorem framing_comp_prodMap_const (h : IsFramedTube f τ) {s : S} (hs : IsOpen ({s} : Set S)) :
    (h.comp_prodMap_const hs).framing () = h.framing s :=
  ContinuousMap.ext fun _ ↦ rfl

/-- Near a point `f s` of the core, the collapse of the tube `τ` agrees with the collapse of the
tube `v ↦ τ (s, v)` around the single point `f s`: on the open set `τ ({s} × V)` both read the
normal coordinate. -/
theorem pontryaginThomCollapse_eventuallyEq_comp_prodMap_const (h : IsFramedTube f τ) {s : S}
    (hs : IsOpen ({s} : Set S)) :
    pontryaginThomCollapse τ =ᶠ[𝓝 (f s)]
      pontryaginThomCollapse (τ ∘ Prod.map (fun _ : Unit ↦ s) id) := by
  have hs' := h.comp_prodMap_const hs
  filter_upwards [hs'.isOpenEmbedding.isOpenMap.isOpen_range.mem_nhds
    ⟨((), 0), hs'.apply_zero ()⟩] with m hm
  obtain ⟨⟨u, v⟩, rfl⟩ := hm
  rw [pontryaginThomCollapse_apply hs'.isOpenEmbedding.injective, comp_apply, Prod.map_apply,
    pontryaginThomCollapse_apply h.isOpenEmbedding.injective, id]

omit [TopologicalSpace M] in
/-- **The product tube.** An open embedding `e : V → F` gives the framed tube
`(x, v) ↦ (x, e v)` of `S × F` around the slice `S × {e 0}`, with the framing read off `e`. -/
theorem _root_.Topology.IsOpenEmbedding.isFramedTube_prodMap {F : Type*} [TopologicalSpace F]
    {e : V → F} (he : IsOpenEmbedding e) :
    IsFramedTube (fun x : S ↦ (x, e 0)) (Prod.map id e) :=
  ⟨IsOpenEmbedding.id.prodMap he, fun _ ↦ rfl⟩

/-- A map of the ambient spaces carrying the tube `τ'` to the tube `τ` fibrewise carries the core
of `τ'` into the core of `τ`. -/
lemma mapsTo_range_of_apply_eq {B' S' : Type*} [TopologicalSpace B'] [TopologicalSpace S']
    {f' : S' → B'} {τ' : S' × V → B'} (hτ : IsFramedTube f τ) (hτ' : IsFramedTube f' τ')
    {s : B' → M} {φ : S' → S} (hs : ∀ x v, s (τ' (x, v)) = τ (φ x, v)) :
    MapsTo s (range f') (range f) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨φ x, by rw [← hτ.apply_zero, ← hs, hτ'.apply_zero]⟩

end IsFramedTube

/-- Framed tubes with pairwise disjoint images have pairwise disjoint cores. -/
theorem pairwise_disjoint_range_of_isFramedTube {ι : Type*} {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [TopologicalSpace M] [TopologicalSpace V] [Zero V]
    {f : ∀ i, S i → M} {τ : ∀ i, S i × V → M} (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) :
    Pairwise (Disjoint on fun i ↦ range (f i)) := fun _ _ hij ↦
  (hd hij).mono (h _).range_subset_range (h _).range_subset_range

/-- **Disjoint framed tubes form one framed tube.** Framed tubes `τ i` around `f i` with pairwise
disjoint images give the framed tube `((i, x), v) ↦ τ i (x, v)` around the disjoint union of the
cores. -/
theorem IsFramedTube.sigma {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
    [TopologicalSpace M] [TopologicalSpace V] [Zero V] {f : ∀ i, S i → M}
    {τ : ∀ i, S i × V → M} (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) :
    IsFramedTube (fun x : Σ i, S i ↦ f x.1 x.2) fun p : (Σ i, S i) × V ↦ τ p.1.1 (p.1.2, p.2) :=
  ⟨isOpenEmbedding_sigma_prod (fun i ↦ (h i).isOpenEmbedding) hd, fun x ↦ (h x.1).apply_zero x.2⟩

/-- The union of the cores of finitely many framed tubes around compact spaces, in a Hausdorff
space, is closed. -/
theorem isClosed_iUnion_range_of_isFramedTube {ι : Type*} [Finite ι] {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)] [TopologicalSpace M] [T2Space M]
    [TopologicalSpace V] [Zero V] {f : ∀ i, S i → M} {τ : ∀ i, S i × V → M}
    (h : ∀ i, IsFramedTube (f i) (τ i)) : IsClosed (⋃ i, range (f i)) :=
  isClosed_iUnion_of_finite fun i ↦ (h i).isClosed_range

/-- Among framed tubes with pairwise disjoint images, a tube meets the union of the cores only in
its own core. -/
theorem range_inter_compl_subset_compl_iUnion_of_isFramedTube {ι : Type*} {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [TopologicalSpace M] [TopologicalSpace V] [Zero V]
    {f : ∀ i, S i → M} {τ : ∀ i, S i × V → M} (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (i : ι) :
    range (τ i) ∩ (range (f i))ᶜ ⊆ (⋃ j, range (f j))ᶜ := by
  rintro b ⟨hbτ, hbf⟩
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  intro j hbj
  by_cases hji : j = i
  · exact hbf (hji ▸ hbj)
  · exact (hd hji).ne_of_mem ((h j).range_subset_range hbj) hbτ rfl

variable [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace V]

/-- The Pontryagin–Thom collapse of an open embedding `τ : S × V → M` with compact `S` into a
Hausdorff space is continuous. -/
theorem continuous_pontryaginThomCollapse [CompactSpace S] [T2Space M]
    (hτ : IsOpenEmbedding τ) : Continuous (pontryaginThomCollapse τ) :=
  continuous_onePointCollapse hτ isProperMap_snd_of_compactSpace

/-- The Pontryagin–Thom collapse `M → OnePoint V` of an open embedding `τ : S × V → M` with compact
`S` into a Hausdorff space, as a continuous map. -/
noncomputable def pontryaginThomCollapseMap [CompactSpace S] [T2Space M]
    (hτ : IsOpenEmbedding τ) : C(M, OnePoint V) :=
  ⟨pontryaginThomCollapse τ, continuous_pontryaginThomCollapse hτ⟩

@[simp]
theorem coe_pontryaginThomCollapseMap [CompactSpace S] [T2Space M] (hτ : IsOpenEmbedding τ) :
    ⇑(pontryaginThomCollapseMap hτ) = pontryaginThomCollapse τ :=
  (rfl)

/-- **Isotopic tubes have homotopic collapses, relative to the points no tube meets.** Let
`τ : [0, 1] × (S × V) → M` be a family of tubes whose total map `(t, p) ↦ (t, τ (t, p))` is an open
embedding, with compact `S` and Hausdorff `M`. Then the Pontryagin–Thom collapses of its ends
`τ₀ = τ (0, ·)` and `τ₁ = τ (1, ·)` are homotopic relative to the complement of the image of `τ`:
a point that no tube of the family meets stays at `∞` throughout. In particular, a base point of
`M` outside every tube of the family gives a based homotopy. -/
theorem pontryaginThomCollapseMap_homotopicRel [CompactSpace S] [T2Space M] {τ₀ τ₁ : S × V → M}
    (h₀ : IsOpenEmbedding τ₀) (h₁ : IsOpenEmbedding τ₁) {τ : unitInterval × (S × V) → M}
    (hτ : IsOpenEmbedding fun q : unitInterval × (S × V) ↦ (q.1, τ q))
    (hτ₀ : ∀ p, τ (0, p) = τ₀ p) (hτ₁ : ∀ p, τ (1, p) = τ₁ p) :
    (pontryaginThomCollapseMap h₀).HomotopicRel (pontryaginThomCollapseMap h₁) (range τ)ᶜ := by
  refine ⟨{ toFun := fun p ↦ pontryaginThomCollapse (fun q ↦ τ (p.1, q)) p.2
            continuous_toFun := by
              unfold pontryaginThomCollapse
              exact continuous_onePointCollapse_slice (g := fun q ↦ q.2.2) hτ
                (isProperMap_snd_of_compactSpace.comp
                  (isProperMap_snd_of_compactSpace (X := unitInterval)))
            map_zero_left := fun m ↦ ?_
            map_one_left := fun m ↦ ?_
            prop' := fun t m hm ↦ ?_ }⟩
  · simp only [coe_pontryaginThomCollapseMap]
    congr 1
    exact funext hτ₀
  · simp only [coe_pontryaginThomCollapseMap]
    congr 1
    exact funext hτ₁
  · -- Outside the image of `τ`, both the collapse of `τ t` and that of `τ₀ = τ 0` are `∞`.
    have hm' (q : unitInterval × (S × V)) : τ q ≠ m := fun hq ↦ hm ⟨q, hq⟩
    simp only [ContinuousMap.coe_mk, coe_pontryaginThomCollapseMap]
    rw [pontryaginThomCollapse_of_notMem_range fun ⟨p, hp⟩ ↦ hm' _ hp,
      pontryaginThomCollapse_of_notMem_range fun ⟨p, hp⟩ ↦ hm' (0, p) ((hτ₀ p).trans hp)]

/-- **Isotopic tubes have homotopic collapses.** Let `τ : [0, 1] × (S × V) → M` be a family of
tubes whose total map `(t, p) ↦ (t, τ (t, p))` is an open embedding, with compact `S` and
Hausdorff `M`. Then the Pontryagin–Thom collapses of its ends `τ₀ = τ (0, ·)` and
`τ₁ = τ (1, ·)` are homotopic. -/
theorem pontryaginThomCollapseMap_homotopic [CompactSpace S] [T2Space M] {τ₀ τ₁ : S × V → M}
    (h₀ : IsOpenEmbedding τ₀) (h₁ : IsOpenEmbedding τ₁) {τ : unitInterval × (S × V) → M}
    (hτ : IsOpenEmbedding fun q : unitInterval × (S × V) ↦ (q.1, τ q))
    (hτ₀ : ∀ p, τ (0, p) = τ₀ p) (hτ₁ : ∀ p, τ (1, p) = τ₁ p) :
    (pontryaginThomCollapseMap h₀).Homotopic (pontryaginThomCollapseMap h₁) :=
  (pontryaginThomCollapseMap_homotopicRel h₀ h₁ hτ hτ₀ hτ₁).homotopic

end Collapse

section Framing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [TopologicalSpace S] [TopologicalSpace M] {f : S → M} {τ : S × V → M}

/-- Changing the framing of a framed tube by a continuous family of linear automorphisms gives a
framed tube around the same core. -/
theorem IsFramedTube.comp_prodUnitsHomeomorph (h : IsFramedTube f τ) {A : S → (V →L[𝕜] V)ˣ}
    (hA : Continuous A) : IsFramedTube f (τ ∘ prodUnitsHomeomorph A hA) where
  isOpenEmbedding := h.isOpenEmbedding.comp (prodUnitsHomeomorph A hA).isOpenEmbedding
  apply_zero x := by simp [h.apply_zero]

omit [TopologicalSpace M] in
/-- The collapse of the reframed tube `(x, v) ↦ τ (x, A x v)` sends `τ (x, v)` to `(A x)⁻¹ v`. -/
theorem pontryaginThomCollapse_comp_prodUnitsHomeomorph_apply (hτ : Injective τ)
    {A : S → (V →L[𝕜] V)ˣ} (hA : Continuous A) (x : S) (v : V) :
    pontryaginThomCollapse (τ ∘ prodUnitsHomeomorph A hA) (τ (x, v)) =
      ((↑(A x)⁻¹ : V →L[𝕜] V) v : V) := by
  have h := pontryaginThomCollapse_apply (hτ.comp (prodUnitsHomeomorph A hA).injective) x
    ((↑(A x)⁻¹ : V →L[𝕜] V) v)
  simpa [← mul_apply_eq_comp] using h

omit [TopologicalSpace M] in
/-- **Changing the framing by a linear automorphism `A` composes the collapse with `A⁻¹`.** The
Pontryagin–Thom collapse of the tube `(x, v) ↦ τ (x, A v)` is the collapse of `τ` followed by the
extension of `A⁻¹` to the one-point compactification of `V`. -/
theorem pontryaginThomCollapse_comp_prodUnitsHomeomorph_const (hτ : Injective τ)
    (A : (V →L[𝕜] V)ˣ) :
    pontryaginThomCollapse (τ ∘ prodUnitsHomeomorph (fun _ : S ↦ A) continuous_const) =
      OnePoint.map (↑A⁻¹ : V →L[𝕜] V) ∘ pontryaginThomCollapse τ := by
  -- Pointwise `A⁻¹ (A v) = v`: the normal coordinate is `A⁻¹` of that of the reframed tube.
  have hsnd : (Prod.snd : S × V → V) =
      (⇑(↑A⁻¹ : V →L[𝕜] V) ∘ Prod.snd) ∘ prodUnitsHomeomorph (fun _ : S ↦ A) continuous_const := by
    ext ⟨x, v⟩
    simp [← mul_apply_eq_comp]
  rw [pontryaginThomCollapse_eq_onePointCollapse, hsnd,
    onePointCollapse_comp hτ (prodUnitsHomeomorph _ continuous_const).bijective,
    pontryaginThomCollapse_eq_onePointCollapse]
  exact (funext (map_onePointCollapse hτ _)).symm

/-- **Homotopic framings give homotopic collapses, relative to the complement of the tube.** For
a continuous family `A : [0, 1] × S → GL(V)` of linear automorphisms, the Pontryagin–Thom
collapses of the tubes `(x, v) ↦ τ (x, A (0, x) v)` and `(x, v) ↦ τ (x, A (1, x) v)` are
homotopic relative to the complement of the image of `τ`. -/
theorem pontryaginThomCollapseMap_comp_prodUnitsHomeomorph_homotopicRel [CompactSpace S]
    [T2Space M] (hτ : IsOpenEmbedding τ) {A : unitInterval × S → (V →L[𝕜] V)ˣ}
    (hA : Continuous A) :
    (pontryaginThomCollapseMap (hτ.comp (prodUnitsHomeomorph (fun x ↦ A (0, x))
        (hA.comp (Continuous.prodMk_right 0))).isOpenEmbedding)).HomotopicRel
      (pontryaginThomCollapseMap (hτ.comp (prodUnitsHomeomorph (fun x ↦ A (1, x))
        (hA.comp (Continuous.prodMk_right 1))).isOpenEmbedding)) (range τ)ᶜ := by
  -- The total map of the family of reframed tubes is `id × τ` after a homeomorphism of
  -- `[0, 1] × (S × V)` that applies `A` fibrewise.
  let Φ : unitInterval × (S × V) ≃ₜ unitInterval × (S × V) :=
    ((Homeomorph.prodAssoc unitInterval S V).symm.trans (prodUnitsHomeomorph A hA)).trans
      (Homeomorph.prodAssoc unitInterval S V)
  refine (pontryaginThomCollapseMap_homotopicRel _ _
    (τ := fun q ↦ τ (q.2.1, (A (q.1, q.2.1) : V →L[𝕜] V) q.2.2)) ?_ (fun _ ↦ by simp)
    fun _ ↦ by simp).mono (compl_subset_compl.2 (range_subset_iff.2 fun _ ↦ mem_range_self _))
  convert (IsOpenEmbedding.id.prodMap hτ).comp Φ.isOpenEmbedding using 1
  -- `Homeomorph.prodAssoc` has no `apply` simp lemmas; after the reframing is rewritten, the
  -- reassociations are the identity on underlying triples.
  ext ⟨t, x, v⟩ <;> simp [Φ, Homeomorph.trans_apply] <;> rfl

/-- **Homotopic framings give homotopic collapses.** For a continuous family
`A : [0, 1] × S → GL(V)` of linear automorphisms, the Pontryagin–Thom collapses of the tubes
`(x, v) ↦ τ (x, A (0, x) v)` and `(x, v) ↦ τ (x, A (1, x) v)` are homotopic. -/
theorem pontryaginThomCollapseMap_comp_prodUnitsHomeomorph_homotopic [CompactSpace S] [T2Space M]
    (hτ : IsOpenEmbedding τ) {A : unitInterval × S → (V →L[𝕜] V)ˣ} (hA : Continuous A) :
    (pontryaginThomCollapseMap (hτ.comp (prodUnitsHomeomorph (fun x ↦ A (0, x))
        (hA.comp (Continuous.prodMk_right 0))).isOpenEmbedding)).Homotopic
      (pontryaginThomCollapseMap (hτ.comp (prodUnitsHomeomorph (fun x ↦ A (1, x))
        (hA.comp (Continuous.prodMk_right 1))).isOpenEmbedding)) :=
  (pontryaginThomCollapseMap_comp_prodUnitsHomeomorph_homotopicRel hτ hA).homotopic

/-- For `V = ℝᵏ`, the Pontryagin–Thom collapse onto the sphere `Sᵏ ⊆ ℝᵏ⁺¹`: the collapse followed
by a homeomorphism `OnePoint ℝᵏ ≃ₜ Sᵏ` sending `∞` to the basepoint `s₀`. -/
noncomputable def pontryaginThomSphereMap {k : ℕ} [CompactSpace S] [T2Space M]
    {τ : S × (Fin k → ℝ) → M} (hτ : IsOpenEmbedding τ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    C(M, Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  (onePointHomeomorphSphere k s₀).toContinuousMap.comp
    (pontryaginThomCollapseMap hτ)

/-- The collapse onto the sphere is the Pontryagin–Thom collapse followed by the homeomorphism
`OnePoint ℝᵏ ≃ₜ Sᵏ`. -/
theorem coe_pontryaginThomSphereMap {k : ℕ} [CompactSpace S] [T2Space M]
    {τ : S × (Fin k → ℝ) → M} (hτ : IsOpenEmbedding τ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ⇑(pontryaginThomSphereMap hτ s₀) = onePointHomeomorphSphere k s₀ ∘ pontryaginThomCollapse τ :=
  (rfl)

/-- The collapse onto the sphere is the Pontryagin–Thom collapse followed by the homeomorphism
`OnePoint ℝᵏ ≃ₜ Sᵏ`, as continuous maps. -/
theorem pontryaginThomSphereMap_eq_comp {k : ℕ} [CompactSpace S] [T2Space M]
    {τ : S × (Fin k → ℝ) → M} (hτ : IsOpenEmbedding τ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    pontryaginThomSphereMap hτ s₀ =
      (onePointHomeomorphSphere k s₀).toContinuousMap.comp
        (pontryaginThomCollapseMap hτ) :=
  (rfl)

@[simp]
theorem pontryaginThomSphereMap_apply {k : ℕ} [CompactSpace S] [T2Space M]
    {τ : S × (Fin k → ℝ) → M} (hτ : IsOpenEmbedding τ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (x : S) (v : Fin k → ℝ) :
    pontryaginThomSphereMap hτ s₀ (τ (x, v)) = onePointHomeomorphSphere k s₀ v := by
  simp [pontryaginThomSphereMap, hτ.injective]

/-- The collapse onto the sphere sends every point outside the tube to the basepoint. -/
@[simp]
theorem pontryaginThomSphereMap_of_notMem_range {k : ℕ} [CompactSpace S] [T2Space M]
    {τ : S × (Fin k → ℝ) → M} (hτ : IsOpenEmbedding τ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {m : M} (hm : m ∉ range τ) :
    pontryaginThomSphereMap hτ s₀ m = s₀ := by
  simp [pontryaginThomSphereMap, pontryaginThomCollapse_of_notMem_range hm]

/-- The collapse onto the sphere of a tube with empty core is the constant map to the basepoint. -/
theorem pontryaginThomSphereMap_eq_const_of_isEmpty {k : ℕ} [CompactSpace S] [T2Space M]
    [IsEmpty S] {τ : S × (Fin k → ℝ) → M} (hτ : IsOpenEmbedding τ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    pontryaginThomSphereMap hτ s₀ = ContinuousMap.const M s₀ :=
  ContinuousMap.ext fun _ ↦
    pontryaginThomSphereMap_of_notMem_range hτ s₀ fun ⟨p, _⟩ ↦ isEmptyElim p.1

/-- **Along a framing, the collapse onto the sphere is the chart of the sphere.** The collapse
onto `Sᵏ` of a framed tube, composed with its framing `v ↦ τ (s, v)` at any point `s` of the core,
is the chart `ℝᵏ → Sᵏ` of the complement of the basepoint. -/
@[simp]
theorem IsFramedTube.pontryaginThomSphereMap_comp_framing {k : ℕ} [CompactSpace S] [T2Space M]
    {τ : S × (Fin k → ℝ) → M} (h : IsFramedTube f τ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (s : S) :
    (pontryaginThomSphereMap h.isOpenEmbedding s₀).comp (h.framing s) = onePointSphereChart k s₀ :=
  ContinuousMap.ext fun _ ↦ by simp

/-- Isotopic tubes have homotopic collapses onto the sphere, relative to the points no tube of the
isotopy meets: these stay at the basepoint `s₀` throughout. -/
theorem pontryaginThomSphereMap_homotopicRel {k : ℕ} [CompactSpace S] [T2Space M]
    {τ₀ τ₁ : S × (Fin k → ℝ) → M} (h₀ : IsOpenEmbedding τ₀) (h₁ : IsOpenEmbedding τ₁)
    {τ : unitInterval × (S × (Fin k → ℝ)) → M}
    (hτ : IsOpenEmbedding fun q : unitInterval × (S × (Fin k → ℝ)) ↦ (q.1, τ q))
    (hτ₀ : ∀ p, τ (0, p) = τ₀ p) (hτ₁ : ∀ p, τ (1, p) = τ₁ p)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (pontryaginThomSphereMap h₀ s₀).HomotopicRel (pontryaginThomSphereMap h₁ s₀) (range τ)ᶜ := by
  rw [pontryaginThomSphereMap_eq_comp, pontryaginThomSphereMap_eq_comp]
  exact (pontryaginThomCollapseMap_homotopicRel h₀ h₁ hτ hτ₀ hτ₁).comp_continuousMap _

/-- **The collapse onto the sphere of a reframed tube.** The collapse onto `Sᵏ` of the tube
`(x, v) ↦ τ (x, A v)` is the collapse of `τ` followed by the homeomorphism of `Sᵏ` induced by
`A⁻¹`. -/
theorem pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const {k : ℕ} [CompactSpace S]
    [T2Space M] {τ : S × (Fin k → ℝ) → M} (hτ : IsOpenEmbedding τ)
    (A : ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ))ˣ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    pontryaginThomSphereMap
        (hτ.comp (prodUnitsHomeomorph (fun _ : S ↦ A) continuous_const).isOpenEmbedding) s₀ =
      ((ContinuousLinearEquiv.unitsEquiv ℝ (Fin k → ℝ) A⁻¹).onePointSphereHomeomorph
        s₀).toContinuousMap.comp (pontryaginThomSphereMap hτ s₀) := by
  -- The automorphism `unitsEquiv A⁻¹` is the unit `A⁻¹` itself, as a function.
  have hA : ⇑(ContinuousLinearEquiv.unitsEquiv ℝ (Fin k → ℝ) A⁻¹) =
      ⇑(↑A⁻¹ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) :=
    funext (ContinuousLinearEquiv.unitsEquiv_apply ℝ (Fin k → ℝ) A⁻¹)
  ext1 m
  simp only [ContinuousMap.comp_apply, coe_pontryaginThomSphereMap, Homeomorph.coe_toContinuousMap,
    Function.comp_apply,
    pontryaginThomCollapse_comp_prodUnitsHomeomorph_const hτ.injective,
    ContinuousLinearEquiv.onePointSphereHomeomorph_onePointHomeomorphSphere, hA]

end Framing

/-- **Transport of the collapse onto the sphere along a homeomorphism.** The collapse onto `Sᵏ` of
the tube `e ∘ τ`, for a homeomorphism `e : M ≃ₜ M'`, is the collapse of `τ` precomposed with
`e⁻¹`. -/
theorem pontryaginThomSphereMap_homeomorph_comp {M' : Type*} [TopologicalSpace S]
    [TopologicalSpace M] [TopologicalSpace M'] [CompactSpace S] [T2Space M] [T2Space M'] {k : ℕ}
    {τ : S × (Fin k → ℝ) → M} (hτ : IsOpenEmbedding τ) (e : M ≃ₜ M')
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    pontryaginThomSphereMap (e.isOpenEmbedding.comp hτ) s₀ =
      (pontryaginThomSphereMap hτ s₀).comp e.symm.toContinuousMap := by
  have h := onePointCollapse_equiv_comp (g := Prod.snd) hτ.injective e.toEquiv
  rw [Homeomorph.coe_toEquiv, ← pontryaginThomCollapse_eq_onePointCollapse,
    ← pontryaginThomCollapse_eq_onePointCollapse] at h
  ext1 m
  simp only [ContinuousMap.comp_apply, coe_pontryaginThomSphereMap, Homeomorph.coe_toContinuousMap,
    comp_apply, h, Homeomorph.coe_symm_toEquiv]


/-! ### Slices of a family of tubes -/

section Slice

variable {X P : Type*}

/-- The **slice** at the parameter `p` of a tube `T : (S × P) × V → X × P` of a product:
the map `(x, v) ↦ (T ((x, p), v)).1`. For a tube preserving the parameter it is a tube of `X`
(`TauCeti.IsFramedTube.tubeSlice`). -/
def tubeSlice (T : (S × P) × V → X × P) (p : P) : S × V → X :=
  fun q ↦ (T ((q.1, p), q.2)).1

@[simp]
theorem tubeSlice_apply (T : (S × P) × V → X × P) (p : P) (x : S) (v : V) :
    tubeSlice T p (x, v) = (T ((x, p), v)).1 :=
  (rfl)

variable {T : (S × P) × V → X × P}

/-- For a tube preserving the parameter, the point `(x, p)` lies in its image exactly when `x`
lies in the image of its slice at `p`. -/
theorem range_tubeSlice (hT : ∀ q, (T q).2 = q.1.2) (p : P) :
    range (tubeSlice T p) = (fun x ↦ (x, p)) ⁻¹' range T := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨((q.1, p), q.2), Prod.ext rfl (hT _)⟩
  · rintro ⟨⟨⟨y, p'⟩, v⟩, hq⟩
    obtain rfl : p' = p := (hT _).symm.trans (congrArg Prod.snd hq)
    exact ⟨(y, v), congrArg Prod.fst hq⟩

/-- The slices at `p` of tubes preserving the parameter with pairwise disjoint images have
pairwise disjoint images. -/
theorem pairwise_disjoint_range_tubeSlice {ι : Type*} {S : ι → Type*}
    {T : ∀ i, (S i × P) × V → X × P} (hT : ∀ i q, (T i q).2 = q.1.2)
    (hd : Pairwise (Disjoint on fun i ↦ range (T i))) (p : P) :
    Pairwise (Disjoint on fun i ↦ range (tubeSlice (T i) p)) := fun i j hij ↦ by
  simp only [onFun, range_tubeSlice (hT _)]
  exact (hd hij).preimage _

variable [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace S] [TopologicalSpace V]

/-- **The slice of a framed tube over `P` is a framed tube.** If a framed tube `T` of `X × P`
around `F` preserves the parameter, then its slice at `p` is a framed tube of `X` around
`x ↦ (F (x, p)).1`. -/
theorem IsFramedTube.tubeSlice [Zero V] {F : S × P → X × P} (h : IsFramedTube F T)
    (hT : ∀ q, (T q).2 = q.1.2) (p : P) :
    IsFramedTube (fun x ↦ (F (x, p)).1) (tubeSlice T p) where
  isOpenEmbedding := by
    -- The tube read on the slice `X × {p}` is an embedding with values in that slice.
    have he : IsEmbedding (T ∘ Prod.map (fun x : S ↦ (x, p)) id) :=
      h.isOpenEmbedding.isEmbedding.comp ((isEmbedding_prodMkLeft p).prodMap .id)
    have hcomp : (fun x ↦ (x, p)) ∘ TauCeti.tubeSlice T p = T ∘ Prod.map (fun x ↦ (x, p)) id :=
      funext fun q ↦ Prod.ext rfl (hT ((q.1, p), q.2)).symm
    refine ⟨IsEmbedding.of_comp (continuous_fst.comp he.continuous)
      (continuous_id.prodMk continuous_const) (hcomp ▸ he), ?_⟩
    rw [range_tubeSlice hT]
    exact h.isOpenEmbedding.isOpen_range.preimage (continuous_id.prodMk continuous_const)
  apply_zero x := by rw [tubeSlice_apply, h.apply_zero]

end Slice

/-! ### Pullback of a family of tubes along a map of parameters -/

section BaseChange

variable {X P P' : Type*}

/-- The **pullback** of a tube `T : (S × P) × V → X × P` of a product along a map `r : P' → P` of
parameters: the tube `((x, p'), v) ↦ ((T ((x, r p'), v)).1, p')` of `X × P'`. For a tube preserving
the parameter it is a tube of `X × P'` (`TauCeti.IsFramedTube.tubeBaseChange`). -/
def tubeBaseChange (T : (S × P) × V → X × P) (r : P' → P) : (S × P') × V → X × P' :=
  fun q ↦ ((T ((q.1.1, r q.1.2), q.2)).1, q.1.2)

@[simp]
theorem tubeBaseChange_apply (T : (S × P) × V → X × P) (r : P' → P) (x : S) (p' : P') (v : V) :
    tubeBaseChange T r ((x, p'), v) = ((T ((x, r p'), v)).1, p') :=
  (rfl)

variable {T : (S × P) × V → X × P} {r : P' → P}

/-- The pullback of a tube along a map of parameters preserves the parameter. -/
@[simp]
theorem snd_tubeBaseChange (q : (S × P') × V) : (tubeBaseChange T r q).2 = q.1.2 :=
  (rfl)

/-- The slice at `p'` of the pullback of a tube along `r` is its slice at `r p'`. -/
@[simp]
theorem tubeSlice_tubeBaseChange (p' : P') :
    tubeSlice (tubeBaseChange T r) p' = tubeSlice T (r p') :=
  (rfl)

/-- Pulling a tube back along `r` and then along `s` is pulling it back along `r ∘ s`. -/
@[simp]
theorem tubeBaseChange_tubeBaseChange {P'' : Type*} (s : P'' → P') :
    tubeBaseChange (tubeBaseChange T r) s = tubeBaseChange T (r ∘ s) :=
  (rfl)

/-- Pulling a tube preserving the parameter back along the identity gives the tube itself. -/
theorem tubeBaseChange_id (hT : ∀ q, (T q).2 = q.1.2) : tubeBaseChange T id = T :=
  funext fun q ↦ Prod.ext rfl (hT q).symm

/-- The map `X × P' → X × P` induced by `r` carries the pullback of a tube preserving the parameter
to the tube. -/
theorem prodMap_tubeBaseChange (hT : ∀ q, (T q).2 = q.1.2) (q : (S × P') × V) :
    Prod.map id r (tubeBaseChange T r q) = T ((q.1.1, r q.1.2), q.2) :=
  Prod.ext rfl (hT ((q.1.1, r q.1.2), q.2)).symm

/-- The image of the pullback of a tube preserving the parameter is the preimage of the image of
the tube under `X × P' → X × P`. -/
theorem range_tubeBaseChange (hT : ∀ q, (T q).2 = q.1.2) :
    range (tubeBaseChange T r) = Prod.map id r ⁻¹' range T := by
  ext ⟨x, p'⟩
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨((q.1.1, r q.1.2), q.2), by rw [← hq, prodMap_tubeBaseChange hT]⟩
  · rintro ⟨⟨⟨y, p⟩, v⟩, hq⟩
    obtain rfl : p = r p' := (hT _).symm.trans (congrArg Prod.snd hq)
    have hx := congrArg Prod.fst hq
    exact ⟨((y, p'), v), Prod.ext hx rfl⟩

/-- The pullbacks of tubes preserving the parameter with pairwise disjoint images have pairwise
disjoint images. -/
theorem pairwise_disjoint_range_tubeBaseChange {ι : Type*} {S : ι → Type*}
    {T : ∀ i, (S i × P) × V → X × P} (hT : ∀ i q, (T i q).2 = q.1.2)
    (hd : Pairwise (Disjoint on fun i ↦ range (T i))) (r : P' → P) :
    Pairwise (Disjoint on fun i ↦ range (tubeBaseChange (T i) r)) := fun i j hij ↦ by
  simp only [onFun, range_tubeBaseChange (hT _)]
  exact (hd hij).preimage _

variable [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace S]
  [TopologicalSpace V]

/-- **The pullback of a framed tube over `P` is a framed tube over `P'`.** If a framed tube `T` of
`X × P` around `F` preserves the parameter, then for a continuous `r : P' → P` its pullback is a
framed tube of `X × P'` around `(x, p') ↦ ((F (x, r p')).1, p')`. -/
theorem IsFramedTube.tubeBaseChange [Zero V] {F : S × P → X × P} (h : IsFramedTube F T)
    (hT : ∀ q, (T q).2 = q.1.2) (hr : Continuous r) :
    IsFramedTube (fun y ↦ ((F (y.1, r y.2)).1, y.2)) (TauCeti.tubeBaseChange T r) where
  isOpenEmbedding := by
    -- Remembering the parameter of `P'` next to the point `(x, r p')` of `X × P` is an embedding,
    -- through which the pullback reads as `T` itself.
    let G : X × P' → (X × P) × P' := fun y ↦ ((y.1, r y.2), y.2)
    let Ψ : (S × P') × V → ((S × P) × V) × P' := fun q ↦ (((q.1.1, r q.1.2), q.2), q.1.2)
    have hΨ : IsEmbedding Ψ := IsEmbedding.of_leftInverse
      (f := fun z : ((S × P) × V) × P' ↦ ((z.1.1.1, z.2), z.1.2)) (fun _ ↦ rfl) (by fun_prop)
      (by fun_prop)
    have he : IsEmbedding (Prod.map T id ∘ Ψ) :=
      (h.isOpenEmbedding.isEmbedding.prodMap .id).comp hΨ
    have hcomp : G ∘ TauCeti.tubeBaseChange T r = Prod.map T id ∘ Ψ :=
      funext fun q ↦ Prod.ext (prodMap_tubeBaseChange hT q) rfl
    have hTc : Continuous T := h.isOpenEmbedding.continuous
    have hc : Continuous (TauCeti.tubeBaseChange T r) := by
      unfold TauCeti.tubeBaseChange
      fun_prop
    refine ⟨IsEmbedding.of_comp hc (by fun_prop) (hcomp ▸ he), ?_⟩
    rw [range_tubeBaseChange hT]
    exact h.isOpenEmbedding.isOpen_range.preimage (continuous_id.prodMap hr)
  apply_zero y := by rw [tubeBaseChange_apply, h.apply_zero]

end BaseChange

end TauCeti
