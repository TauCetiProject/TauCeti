/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Neighborhood
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenPartialHomeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Basic
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall

/-!
# Locally represented families of local homology classes

Let `p : Y → M` be a map of spaces and let `α y ∈ Hₖ(M, M ∖ {p y})` be a family of local homology
classes of `M` at the points `p y`. The family is *locally represented* at `y₀`
(`TauCeti.IsLocallyRepresentedAt`) if there are a neighbourhood `U` of `p y₀` and one class of
`Hₖ(M, M ∖ U)` whose restriction to `p y` is `α y` for all `y` near `y₀`. For a continuous map `p`
the families which are locally represented at every point are the sections of the inverse image
along `p` of the sheaf of local homology groups of `M`; on an `n`-manifold and for `k = n`, this
sheaf is the orientation sheaf. The map `p` is allowed to be neither injective nor an inclusion, so
that families can be compared along local homeomorphisms.

In a Hausdorff space `Hₖ(M, M ∖ {x})` is the colimit of the groups `Hₖ(M, M ∖ U)` over the
neighbourhoods `U` of `x`, so these groups are the stalks: every class at `p y₀` is the value of a
locally represented family (`TauCeti.exists_isLocallyRepresentedAt`), and two locally represented
families which agree at `y₀` agree near `y₀` (`TauCeti.IsLocallyRepresentedAt.eventually_eq`). No
manifold structure and no local compactness is needed.

## Main definitions and results

* `TauCeti.IsLocallyRepresentedAt`: the family `α` along `p` is locally represented at `y₀`.
* `TauCeti.IsLocallyRepresentedAt.eventually`: it is then locally represented near `y₀`.
* `TauCeti.IsLocallyRepresentedAt.comp`, `TauCeti.IsLocallyRepresentedAt.comp_iff`: locally
  represented families pull back along continuous maps, and descend along open ones.
* `TauCeti.IsLocallyRepresentedAt.exists_eventually_eq_comp`: near `y₀` it is the pullback along
  `p` of a locally represented family defined on all of `M`.
* `TauCeti.IsLocallyRepresentedAt.add`, `TauCeti.IsLocallyRepresentedAt.smul`: the locally
  represented families form a module.
* `TauCeti.IsLocallyRepresentedAt.localHomologyIso`: the isomorphisms of local homology of an open
  partial homeomorphism preserve locally represented families.
* `TauCeti.IsLocallyRepresentedAt.of_map`: if maps `F y` of local homology groups preserve locally
  represented families and are injective, they also reflect them.
* `TauCeti.IsLocallyRepresentedAt.eventually_isLocalOrientation`: near a point of a manifold, a
  locally represented family of integral classes which is a local orientation at one point is one at
  all nearby points.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (the local
  consistency condition for orientations, and the covering space of local homology classes).
-/

public section

noncomputable section

open CategoryTheory Filter Set Topology

universe w w'

namespace TauCeti

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ) {M : Type w} [TopologicalSpace M]
  {Y : Type*} [TopologicalSpace Y]

/-- **Locally represented families of local homology classes.** Let `α y ∈ Hₖ(M, M ∖ {p y})` be a
family of local homology classes along a map `p : Y → M`. It is locally represented at `y₀` if some
class of `Hₖ(M, M ∖ U)`, for a neighbourhood `U` of `p y₀`, restricts to `α y` for all `y` near
`y₀`. -/
def IsLocallyRepresentedAt (p : Y → M) (k : ℕ)
    (α : ∀ y, (localHomology N {p y} k : ModuleCat.{w} Λ)) (y₀ : Y) : Prop :=
  ∃ U ∈ 𝓝 (p y₀), ∃ β : (localHomology N U k : ModuleCat.{w} Λ),
    ∀ᶠ y in 𝓝 y₀, ∃ hy : p y ∈ U,
      localHomologyRestriction N (singleton_subset_iff.2 hy) k β = α y

variable {N} {k : ℕ} {p : Y → M} {α α' : ∀ y, (localHomology N {p y} k : ModuleCat.{w} Λ)} {y₀ : Y}

/-- Unfolding `TauCeti.IsLocallyRepresentedAt`. -/
theorem isLocallyRepresentedAt_def :
    IsLocallyRepresentedAt N p k α y₀ ↔
      ∃ U ∈ 𝓝 (p y₀), ∃ β : (localHomology N U k : ModuleCat.{w} Λ),
        ∀ᶠ y in 𝓝 y₀, ∃ hy : p y ∈ U,
          localHomologyRestriction N (singleton_subset_iff.2 hy) k β = α y :=
  Iff.rfl

namespace IsLocallyRepresentedAt

/-- A family that agrees near `y₀` with a locally represented one is locally represented. -/
theorem congr (h : IsLocallyRepresentedAt N p k α y₀) (hα : ∀ᶠ y in 𝓝 y₀, α y = α' y) :
    IsLocallyRepresentedAt N p k α' y₀ := by
  obtain ⟨U, hU, β, hβ⟩ := h
  exact ⟨U, hU, β, (hβ.and hα).mono fun y hy ↦ hy.1.imp fun _ h ↦ h.trans hy.2⟩

/-- A family which is locally represented at `y₀` is represented on arbitrarily small open
neighbourhoods of `p y₀`. -/
theorem exists_isOpen_subset (h : IsLocallyRepresentedAt N p k α y₀) (hp : ContinuousAt p y₀)
    {V : Set M} (hV : V ∈ 𝓝 (p y₀)) :
    ∃ U ⊆ V, IsOpen U ∧ p y₀ ∈ U ∧ ∃ β : (localHomology N U k : ModuleCat.{w} Λ),
      ∀ᶠ y in 𝓝 y₀, ∃ hy : p y ∈ U,
        localHomologyRestriction N (singleton_subset_iff.2 hy) k β = α y := by
  obtain ⟨U, hU, β, hβ⟩ := h
  have hUV := interior_mem_nhds.2 (inter_mem hU hV)
  refine ⟨interior (U ∩ V), interior_subset.trans inter_subset_right, isOpen_interior,
    mem_of_mem_nhds hUV, localHomologyRestriction N (interior_subset.trans inter_subset_left) k β,
    ?_⟩
  filter_upwards [hβ, hp.eventually_mem hUV] with y ⟨_, hy⟩ hyU
  exact ⟨hyU, by rw [localHomologyRestriction_comp_apply, hy]⟩

/-- A family which is locally represented at `y₀` is locally represented at all points near
`y₀`. -/
theorem eventually (h : IsLocallyRepresentedAt N p k α y₀) (hp : ContinuousAt p y₀) :
    ∀ᶠ y in 𝓝 y₀, IsLocallyRepresentedAt N p k α y := by
  obtain ⟨U, -, hU, -, β, hβ⟩ := h.exists_isOpen_subset hp univ_mem
  filter_upwards [hβ.eventually_nhds] with y hy
  exact ⟨U, hU.mem_nhds hy.self_of_nhds.1, β, hy⟩

/-- **Pullback.** A family which is locally represented at `q z₀` pulls back along a map `q`
continuous at `z₀` to a family which is locally represented at `z₀`. -/
theorem comp {Z : Type*} [TopologicalSpace Z] {q : Z → Y} {z₀ : Z}
    (h : IsLocallyRepresentedAt N p k α (q z₀)) (hq : ContinuousAt q z₀) :
    IsLocallyRepresentedAt N (fun z ↦ p (q z)) k (fun z ↦ α (q z)) z₀ := by
  obtain ⟨U, hU, β, hβ⟩ := h
  exact ⟨U, hU, β, hq.eventually hβ⟩

/-- **Descent along maps which are open at a point.** If `q` is continuous at `z₀` and carries
neighbourhoods of `z₀` to neighbourhoods of `q z₀`, then a family is locally represented at `q z₀`
exactly when its pullback along `q` is locally represented at `z₀`. -/
theorem comp_iff {Z : Type*} [TopologicalSpace Z] {q : Z → Y} {z₀ : Z} (hq : ContinuousAt q z₀)
    (hq' : 𝓝 (q z₀) ≤ map q (𝓝 z₀)) :
    IsLocallyRepresentedAt N (fun z ↦ p (q z)) k (fun z ↦ α (q z)) z₀ ↔
      IsLocallyRepresentedAt N p k α (q z₀) :=
  ⟨fun ⟨U, hU, β, hβ⟩ ↦ ⟨U, hU, β, hq' (eventually_map.2 hβ)⟩, fun h ↦ h.comp hq⟩

/-- **Uniqueness.** In a Hausdorff space, two locally represented families which agree at `y₀` agree
near `y₀`. -/
theorem eventually_eq [T2Space M] (h : IsLocallyRepresentedAt N p k α y₀)
    (h' : IsLocallyRepresentedAt N p k α' y₀) (hp : ContinuousAt p y₀) (h₀ : α y₀ = α' y₀) :
    ∀ᶠ y in 𝓝 y₀, α y = α' y := by
  obtain ⟨U, hU, β, hβ⟩ := h
  obtain ⟨V, hV, γ, hγ⟩ := h'
  rw [← nhdsSet_singleton] at hU hV
  obtain ⟨W, hW, hWU, hWV, hβγ⟩ :=
    exists_mem_nhdsSet_localHomologyRestriction_eq_localHomologyRestriction hU hV β γ
      (hβ.self_of_nhds.2.trans (h₀.trans hγ.self_of_nhds.2.symm))
  rw [nhdsSet_singleton] at hW
  filter_upwards [hβ, hγ, hp.eventually_mem hW] with y ⟨_, hy⟩ ⟨_, hy'⟩ hyW
  rw [← hy, ← hy', ← localHomologyRestriction_comp_apply N (singleton_subset_iff.2 hyW) hWU, hβγ,
    localHomologyRestriction_comp_apply]

/-- The zero family is locally represented. -/
@[simp]
protected theorem zero : IsLocallyRepresentedAt N p k (fun _ ↦ 0) y₀ :=
  ⟨univ, univ_mem, 0, .of_forall fun _ ↦ ⟨mem_univ _, map_zero _⟩⟩

/-- The sum of two locally represented families is locally represented. -/
protected theorem add (h : IsLocallyRepresentedAt N p k α y₀)
    (h' : IsLocallyRepresentedAt N p k α' y₀) :
    IsLocallyRepresentedAt N p k (fun y ↦ α y + α' y) y₀ := by
  obtain ⟨U, hU, β, hβ⟩ := h
  obtain ⟨V, hV, γ, hγ⟩ := h'
  refine ⟨U ∩ V, inter_mem hU hV, localHomologyRestriction N inter_subset_left k β +
    localHomologyRestriction N inter_subset_right k γ, ?_⟩
  filter_upwards [hβ, hγ] with y ⟨hyU, hy⟩ ⟨hyV, hy'⟩
  exact ⟨⟨hyU, hyV⟩, by simp [hy, hy']⟩

/-- A multiple of a locally represented family is locally represented. -/
protected theorem smul (h : IsLocallyRepresentedAt N p k α y₀) (c : Λ) :
    IsLocallyRepresentedAt N p k (fun y ↦ c • α y) y₀ := by
  obtain ⟨U, hU, β, hβ⟩ := h
  exact ⟨U, hU, c • β, hβ.mono fun y ⟨hy, h⟩ ↦ ⟨hy, by rw [map_smul, h]⟩⟩

/-- **Extension to a neighbourhood.** A locally represented family along `p` is, near `y₀`, the
pullback along `p` of a family defined at all points of `M` and locally represented at `p y₀`. -/
theorem exists_eventually_eq_comp (h : IsLocallyRepresentedAt N p k α y₀) :
    ∃ a : ∀ x : M, (localHomology N {x} k : ModuleCat.{w} Λ),
      IsLocallyRepresentedAt N (fun x ↦ x) k a (p y₀) ∧ ∀ᶠ y in 𝓝 y₀, a (p y) = α y := by
  classical
  obtain ⟨U, hU, β, hβ⟩ := h
  refine ⟨fun x ↦ if hx : x ∈ U then localHomologyRestriction N (singleton_subset_iff.2 hx) k β
    else 0, ⟨U, hU, β, ?_⟩, hβ.mono fun y ⟨hyU, hy⟩ ↦ (dite_eq_left hyU).trans hy⟩
  filter_upwards [hU] with x hx
  exact ⟨hx, by rw [dite_eq_left hx]⟩

end IsLocallyRepresentedAt

/-- **Existence.** In a Hausdorff space, every local homology class at `p y₀` is the value at `y₀`
of a locally represented family. -/
theorem exists_isLocallyRepresentedAt [T2Space M] (hp : ContinuousAt p y₀)
    (a : (localHomology N {p y₀} k : ModuleCat.{w} Λ)) :
    ∃ α : ∀ y, (localHomology N {p y} k : ModuleCat.{w} Λ),
      IsLocallyRepresentedAt N p k α y₀ ∧ α y₀ = a := by
  obtain ⟨U, hU, β, hβ⟩ := exists_mem_nhdsSet_localHomologyRestriction_eq N k a
  rw [nhdsSet_singleton] at hU
  -- The class `a`, as a family along the inclusion of the point `p y₀`.
  have ha : IsLocallyRepresentedAt N (fun _ : Unit ↦ p y₀) k (fun _ ↦ a) () :=
    ⟨U, hU, β, .of_forall fun _ ↦ ⟨mem_of_mem_nhds hU, hβ⟩⟩
  obtain ⟨c, hc, hca⟩ := ha.exists_eventually_eq_comp
  exact ⟨fun y ↦ c (p y), hc.comp hp, hca.self_of_nhds⟩

namespace IsLocallyRepresentedAt

/-- **Injective maps which preserve locally represented families reflect them.** Let `F y` be maps
from the local homology of `M` at `p y` to that of `M'` at `p' y`, injective for `y` near `y₀`. If
`F` carries families locally represented at `y₀` to such families, then a family `α` is locally
represented at `y₀` as soon as `F α` is. -/
theorem of_map [T2Space M] {Λ' : Type w'} [Ring Λ'] {N' : ModuleCat.{w'} Λ'} {M' : Type w'}
    [TopologicalSpace M'] [T2Space M'] {p' : Y → M'} {k' : ℕ}
    (F : ∀ y, (localHomology N {p y} k : ModuleCat.{w} Λ) →
      (localHomology N' {p' y} k' : ModuleCat.{w'} Λ'))
    (hF : ∀ α, IsLocallyRepresentedAt N p k α y₀ →
      IsLocallyRepresentedAt N' p' k' (fun y ↦ F y (α y)) y₀)
    (hinj : ∀ᶠ y in 𝓝 y₀, Function.Injective (F y)) (hp : ContinuousAt p y₀)
    (hp' : ContinuousAt p' y₀) (h : IsLocallyRepresentedAt N' p' k' (fun y ↦ F y (α y)) y₀) :
    IsLocallyRepresentedAt N p k α y₀ := by
  obtain ⟨α₁, h₁, h₀⟩ := exists_isLocallyRepresentedAt hp (α y₀)
  refine h₁.congr ?_
  filter_upwards [(hF α₁ h₁).eventually_eq h hp' (congrArg (F y₀) h₀), hinj] with y hy hyF
  exact hyF hy

/-- Let `β` be a class along a subset `V` of the source of an open partial homeomorphism `Φ`. At a
point `x` of `V`, the isomorphism of `Φ` carries the restriction of the image of `β` in `M` to the
restriction of its image under `Φ`. -/
private theorem localHomologyIso_hom_localHomologyRestriction {M' : Type w} [TopologicalSpace M']
    [T1Space M] [T1Space M'] (Φ : OpenPartialHomeomorph M M') {V : Set Φ.source}
    (hV : ContinuousMap.subtypeVal Φ.source ⁻¹' (ContinuousMap.subtypeVal Φ.source '' V) ⊆ V)
    (hV' : Φ.sourceRestrict ⁻¹' (Φ.sourceRestrict '' V) ⊆ V)
    (β : (localHomology N V k : ModuleCat.{w} Λ)) {x : M} {x' : M'} (hx : x ∈ Φ.source)
    (hx' : Φ x = x') (hxV : x ∈ ContinuousMap.subtypeVal Φ.source '' V)
    (hxV' : x' ∈ Φ.sourceRestrict '' V) :
    (Φ.localHomologyIso N hx hx' k).hom
        (localHomologyRestriction N (singleton_subset_iff.2 hxV) k
          (localHomologyMap N (ContinuousMap.subtypeVal Φ.source) hV k β)) =
      localHomologyRestriction N (singleton_subset_iff.2 hxV') k
        (localHomologyMap N Φ.sourceRestrict hV' k β) := by
  simp only [← ConcreteCategory.comp_apply, localHomologyMap_comp_localHomologyRestriction]
  rw [Φ.localHomologyMap_comp_localHomologyIso_hom N hx hx' (j := Φ.sourceRestrict)
    (fun w ↦ w.property) (fun w ↦ (Φ.sourceRestrict_apply w).symm)]

/-- **Open partial homeomorphisms preserve locally represented families.** Let `Φ : M ⇀ M'` be an
open partial homeomorphism from a Hausdorff space to a T1 space, defined at `p y₀`, and let `α` be
a family along `p` which is locally represented at `y₀`. Then so is every family `α'` along `p'`
which for `y` near `y₀` is the image of `α` under the isomorphisms of local homology of `Φ`. -/
theorem localHomologyIso {M' : Type w} [TopologicalSpace M'] [T2Space M] [T1Space M']
    (h : IsLocallyRepresentedAt N p k α y₀) (hp : ContinuousAt p y₀)
    (Φ : OpenPartialHomeomorph M M') {p' : Y → M'}
    {α' : ∀ y, (localHomology N {p' y} k : ModuleCat.{w} Λ)}
    (hα' : ∀ᶠ y in 𝓝 y₀, ∃ (hy : p y ∈ Φ.source) (hy' : Φ (p y) = p' y),
      (Φ.localHomologyIso N hy hy' k).hom (α y) = α' y) :
    IsLocallyRepresentedAt N p' k α' y₀ := by
  obtain ⟨hy₀, hy₀', -⟩ := hα'.self_of_nhds
  obtain ⟨U, hU, βU, hβU⟩ := h
  let j : C(Φ.source, M) := ContinuousMap.subtypeVal Φ.source
  have hj : IsOpenEmbedding j := Φ.open_source.isOpenEmbedding_subtypeVal
  have hφ := Φ.isOpenEmbedding_sourceRestrict
  let s₀ : Φ.source := ⟨p y₀, hy₀⟩
  -- By excision, the class at `p y₀` comes from the source of `Φ`, and so from a class `β` there
  -- along an open neighbourhood `V` of `p y₀`.
  have hjs : j ⁻¹' {p y₀} ⊆ {s₀} := fun _ hw ↦ Subtype.ext hw
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding N j hj (a := s₀) rfl hjs k
  obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 this).2 (α y₀)
  obtain ⟨V', hV', β', rfl⟩ := exists_mem_nhdsSet_localHomologyRestriction_eq N k a
  rw [nhdsSet_singleton] at hV'
  obtain ⟨V, hVV', hV, hs₀⟩ := mem_nhds_iff.1 hV'
  set β := localHomologyRestriction N hVV' k β' with hβ
  -- Its images in `M` and in `M'` are classes along open neighbourhoods of `p y₀` and `p' y₀`.
  have hjV : j ⁻¹' (j '' V) ⊆ V := (hj.injective.preimage_image V).subset
  have hφV : Φ.sourceRestrict ⁻¹' (Φ.sourceRestrict '' V) ⊆ V :=
    (hφ.injective.preimage_image V).subset
  have hjV₀ : j '' V ∈ 𝓝 (p y₀) := (hj.isOpenMap V hV).mem_nhds ⟨s₀, hs₀, rfl⟩
  -- The image in `M` agrees with the class representing `α` at `p y₀`, hence near `p y₀`.
  rw [← nhdsSet_singleton] at hU hjV₀
  obtain ⟨W, hW, hWU, hWV, hWeq⟩ :=
    exists_mem_nhdsSet_localHomologyRestriction_eq_localHomologyRestriction hU hjV₀ βU
      (localHomologyMap N j hjV k β) (by
        rw [hβU.self_of_nhds.2, ← ha, hβ]
        simp only [← ConcreteCategory.comp_apply, localHomologyMap_comp_localHomologyRestriction,
          localHomologyRestriction_comp_localHomologyMap]
        exact congr($(localHomologyRestriction_comp_localHomologyMap N j _ hjs k) β'))
  rw [nhdsSet_singleton] at hW
  refine ⟨Φ.sourceRestrict '' V, (hφ.isOpenMap V hV).mem_nhds
    ⟨s₀, hs₀, (Φ.sourceRestrict_apply s₀).trans hy₀'⟩, localHomologyMap N _ hφV k β, ?_⟩
  filter_upwards [hα', hβU, hp.eventually_mem hW] with y ⟨hy, hy', hyα⟩ ⟨hyU, hyβ⟩ hyW
  obtain ⟨v, hv, hvy⟩ := hWV hyW
  have hyV : p' y ∈ Φ.sourceRestrict '' V :=
    ⟨v, hv, (Φ.sourceRestrict_apply v).trans ((congrArg Φ hvy).trans hy')⟩
  refine ⟨hyV, ?_⟩
  rw [← localHomologyIso_hom_localHomologyRestriction Φ hjV hφV β hy hy' (hWV hyW) hyV, ← hyα,
    ← hyβ, ← localHomologyRestriction_comp_apply N (singleton_subset_iff.2 hyW) hWU, hWeq,
    localHomologyRestriction_comp_apply]

/-- **Local orientations spread to nearby points.** Let `M` be a Hausdorff space with a chart
at `p y₀` in a finite-dimensional real normed space. If a locally represented family of integral
classes is a local orientation at `y₀`, then it is one at all points near `y₀`. -/
theorem eventually_isLocalOrientation {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T2Space M] {p : Y → M}
    {α : ∀ y, localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {p y} k}
    (h : IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) p k α y₀) (hp : ContinuousAt p y₀)
    (φ : OpenPartialHomeomorph M E) (hφ : p y₀ ∈ φ.source)
    (h₀ : IsLocalOrientation (p y₀) k (α y₀)) :
    ∀ᶠ y in 𝓝 y₀, IsLocalOrientation (p y) k (α y) := by
  -- Along the image `B` of a closed ball the local homology is constant.
  classical
  obtain ⟨r, -, hrφ, -, hB⟩ := φ.exists_symm_image_closedBall_subset hφ univ_mem
  set B := φ.symm '' Metric.closedBall (φ (p y₀)) r
  have hiso (x : M) (hx : x ∈ B) : IsIso (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (singleton_subset_iff.2 hx) k) := by
    obtain ⟨w, hw, rfl⟩ := hx
    have hw' : φ (φ.symm w) ∈ Metric.closedBall (φ (p y₀)) r := by rwa [φ.right_inv (hrφ hw)]
    exact isIso_localHomologyRestriction_symm_image _ φ ((convex_closedBall _ _).starConvex hw')
      (isCompact_closedBall _ _) hrφ (φ.map_target (hrφ hw)) hw' k
  have h₀B : p y₀ ∈ B := mem_of_mem_nhds hB
  have := hiso _ h₀B
  -- The class along `B` with the value `α y₀` represents `α` near `y₀`.
  obtain ⟨β, hβ⟩ := (ConcreteCategory.bijective_of_isIso (localHomologyRestriction
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 h₀B) k)).2 (α y₀)
  let α' (y : Y) : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {p y} k :=
    if hy : p y ∈ B then localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (singleton_subset_iff.2 hy) k β else 0
  have hα'B (y : Y) (hy : p y ∈ B) : localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (singleton_subset_iff.2 hy) k β = α' y := by simp [α', hy]
  have hα' : IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) p k α' y₀ :=
    ⟨B, hB, β, (hp.eventually_mem hB).mono fun y hy ↦ ⟨hy, hα'B y hy⟩⟩
  filter_upwards [h.eventually_eq hα' hp (hβ.symm.trans (hα'B y₀ h₀B)),
    hp.eventually_mem hB] with y hy hyB
  have := hiso _ hyB
  -- So `α y` is the image of `α y₀` under an isomorphism.
  have hmap := h₀.map ((asIso (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
    (singleton_subset_iff.2 h₀B) k)).symm ≪≫ asIso (localHomologyRestriction _
      (singleton_subset_iff.2 hyB) k))
  rw [hy, ← hα'B y hyB]
  simpa [← hβ] using hmap

end IsLocallyRepresentedAt

end TauCeti
