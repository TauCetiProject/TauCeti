/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Topology.ContinuousOn.NhdsWithin

/-!
# Domains in a half-space of spacetime

Classical solutions of a Cauchy problem with data at the time `t₀` live on subsets `D` of the
closed future half-space `[t₀, ∞) × E` of the spacetime `ℝ × E`. A *half-space domain* is a subset
which is relatively open in this half-space. It may contain points of the initial slice
`{t₀} × E`, near which it is not open in `ℝ × E`, and it is a set of unique differentiability, so
derivatives within it are meaningful up to the initial slice.

## Main declarations

* `TauCeti.IsHalfSpaceDomain`: the relatively open subsets of `[t₀, ∞) × E`.
* `TauCeti.isHalfSpaceDomain_iff_mem_nhdsWithin`: the description by neighbourhoods within the
  half-space.
* `TauCeti.IsHalfSpaceDomain.uniqueDiffOn`: half-space domains are uniquely differentiable.
* `TauCeti.IsHalfSpaceDomain.locallyLipschitzOn`: `C¹` maps on half-space domains are locally
  Lipschitz.
* `TauCeti.IsHalfSpaceDomain.sUnion` and `TauCeti.IsHalfSpaceDomain.inter`: unions and finite
  intersections of half-space domains are half-space domains.
* `TauCeti.IsHalfSpaceDomain.exists_isOpen_superset`: open neighbourhoods in spacetime of subsets of
  a half-space domain.
* `TauCeti.IsHalfSpaceDomain.isOpen_slice`: the time slices of a half-space domain are open in `E`.
-/

public section

open Set Topology

namespace TauCeti

/-- A half-space domain for the initial time `t₀`: a subset of the closed future half-space
`[t₀, ∞) × E` which is relatively open in it. -/
def IsHalfSpaceDomain {E : Type*} [TopologicalSpace E] (t₀ : ℝ) (D : Set (ℝ × E)) : Prop :=
  ∃ W : Set (ℝ × E), IsOpen W ∧ D = W ∩ Ici t₀ ×ˢ univ

section Topology

variable {E : Type*} [TopologicalSpace E] {t₀ t : ℝ} {D D' : Set (ℝ × E)} {p : ℝ × E}

/-- A half-space domain is the trace on the half-space of an open set. -/
theorem isHalfSpaceDomain_def :
    IsHalfSpaceDomain t₀ D ↔ ∃ W : Set (ℝ × E), IsOpen W ∧ D = W ∩ Ici t₀ ×ˢ univ := Iff.rfl

/-- The trace of an open set on the half-space `[t₀, ∞) × E` is a half-space domain. -/
theorem _root_.IsOpen.isHalfSpaceDomain_inter (hD : IsOpen D) (t₀ : ℝ) :
    IsHalfSpaceDomain t₀ (D ∩ Ici t₀ ×ˢ univ) := ⟨D, hD, rfl⟩

/-- The part of the half-space `[t₀, ∞) × E` where a strict inequality `f < g` between continuous
functions holds is a half-space domain. -/
theorem isHalfSpaceDomain_setOf_lt {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] {f g : ℝ × E → α} (hf : Continuous f) (hg : Continuous g) (t₀ : ℝ) :
    IsHalfSpaceDomain t₀ {q | t₀ ≤ q.1 ∧ f q < g q} := by
  convert (isOpen_lt hf hg).isHalfSpaceDomain_inter t₀ using 1
  ext
  simp [and_comm]

/-- A half-space domain is contained in the half-space. -/
theorem IsHalfSpaceDomain.subset (hD : IsHalfSpaceDomain t₀ D) : D ⊆ Ici t₀ ×ˢ univ :=
  (exists_isOpen_eq_inter_iff.1 hD).1

/-- The points of a half-space domain have times at least `t₀`. -/
theorem IsHalfSpaceDomain.le_fst (hD : IsHalfSpaceDomain t₀ D) (hp : p ∈ D) : t₀ ≤ p.1 :=
  (hD.subset hp).1

/-- A half-space domain is a neighbourhood, within the half-space, of each of its points. -/
theorem IsHalfSpaceDomain.mem_nhdsWithin (hD : IsHalfSpaceDomain t₀ D) (hp : p ∈ D) :
    D ∈ 𝓝[Ici t₀ ×ˢ univ] p :=
  (exists_isOpen_eq_inter_iff.1 hD).2 p hp

/-- A set is a half-space domain when it is contained in the half-space and is a neighbourhood,
within the half-space, of each of its points. -/
theorem isHalfSpaceDomain_iff_mem_nhdsWithin : IsHalfSpaceDomain t₀ D ↔
    D ⊆ Ici t₀ ×ˢ univ ∧ ∀ p ∈ D, D ∈ 𝓝[Ici t₀ ×ˢ univ] p :=
  exists_isOpen_eq_inter_iff

/-- A half-space domain is a neighbourhood in `ℝ × E` of its points after the time `t₀`. -/
theorem IsHalfSpaceDomain.mem_nhds (hD : IsHalfSpaceDomain t₀ D) (hp : p ∈ D) (h : t₀ < p.1) :
    D ∈ 𝓝 p := by
  rw [← nhdsWithin_eq_nhds.2 (prod_mem_nhds (Ici_mem_nhds h) Filter.univ_mem)]
  exact hD.mem_nhdsWithin hp

/-- A half-space domain is locally closed: it is the intersection of an open set with the closed
half-space. -/
theorem IsHalfSpaceDomain.isLocallyClosed (hD : IsHalfSpaceDomain t₀ D) : IsLocallyClosed D := by
  obtain ⟨W, hW, rfl⟩ := hD
  exact ⟨W, _, hW, isClosed_Ici.prod isClosed_univ, rfl⟩

/-- A subset `K` of a half-space domain `D` whose points on the initial slice lie above an open set
`S` has an open neighbourhood `W` in `ℝ × E` whose points at times at least `t₀` lie in `D`, and
above `S` if they are on the initial slice. -/
theorem IsHalfSpaceDomain.exists_isOpen_superset (hD : IsHalfSpaceDomain t₀ D) {K : Set (ℝ × E)}
    {S : Set E} (hS : IsOpen S) (hK : K ⊆ D) (hKS : ∀ q ∈ K, q.1 = t₀ → q.2 ∈ S) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ q ∈ W, t₀ ≤ q.1 → q ∈ D ∧ (q.1 = t₀ → q.2 ∈ S) := by
  obtain ⟨V, hV, rfl⟩ := hD
  refine ⟨V ∩ ({q | q.1 ≠ t₀} ∪ Prod.snd ⁻¹' S), hV.inter
    ((isOpen_ne_fun continuous_fst continuous_const).union (hS.preimage continuous_snd)),
    fun q hq ↦ ⟨(hK hq).1, or_iff_not_imp_left.2 fun h ↦ hKS q hq (not_not.1 h)⟩,
    fun q hq ht ↦ ⟨⟨hq.1, ht, mem_univ _⟩, fun h ↦ hq.2.resolve_left (· h)⟩⟩

/-- The empty set is a half-space domain. -/
@[simp]
theorem isHalfSpaceDomain_empty (t₀ : ℝ) : IsHalfSpaceDomain t₀ (∅ : Set (ℝ × E)) :=
  ⟨∅, isOpen_empty, by simp⟩

/-- The half-space `[t₀, ∞) × E` is a half-space domain. -/
@[simp]
theorem isHalfSpaceDomain_Ici_prod_univ (t₀ : ℝ) :
    IsHalfSpaceDomain t₀ (Ici t₀ ×ˢ (univ : Set E)) :=
  ⟨univ, isOpen_univ, by simp⟩

/-- A slab `[t₀, t₁) × E` is a half-space domain. -/
@[simp]
theorem isHalfSpaceDomain_Ico_prod_univ (t₀ t₁ : ℝ) :
    IsHalfSpaceDomain t₀ (Ico t₀ t₁ ×ˢ (univ : Set E)) :=
  ⟨Iio t₁ ×ˢ univ, isOpen_Iio.prod isOpen_univ, by ext; simp [and_comm]⟩

/-- A union of half-space domains is a half-space domain. -/
theorem IsHalfSpaceDomain.iUnion {ι : Sort*} {D : ι → Set (ℝ × E)}
    (hD : ∀ i, IsHalfSpaceDomain t₀ (D i)) : IsHalfSpaceDomain t₀ (⋃ i, D i) :=
  exists_isOpen_iUnion_eq_inter hD

/-- The union of a set of half-space domains is a half-space domain. -/
theorem IsHalfSpaceDomain.sUnion {𝒟 : Set (Set (ℝ × E))} (h : ∀ D ∈ 𝒟, IsHalfSpaceDomain t₀ D) :
    IsHalfSpaceDomain t₀ (⋃₀ 𝒟) := by
  rw [sUnion_eq_iUnion]
  exact .iUnion fun D ↦ h D D.property

/-- The union of two half-space domains is a half-space domain. -/
theorem IsHalfSpaceDomain.union (hD : IsHalfSpaceDomain t₀ D) (hD' : IsHalfSpaceDomain t₀ D') :
    IsHalfSpaceDomain t₀ (D ∪ D') := by
  rw [union_eq_iUnion]
  exact .iUnion fun b ↦ by cases b <;> assumption

/-- The intersection of a half-space domain with an open set is a half-space domain. -/
theorem IsHalfSpaceDomain.inter_isOpen (hD : IsHalfSpaceDomain t₀ D) (hD' : IsOpen D') :
    IsHalfSpaceDomain t₀ (D ∩ D') :=
  exists_isOpen_inter_eq_inter_of_isOpen hD hD'

/-- The intersection of two half-space domains is a half-space domain. -/
theorem IsHalfSpaceDomain.inter (hD : IsHalfSpaceDomain t₀ D) (hD' : IsHalfSpaceDomain t₀ D') :
    IsHalfSpaceDomain t₀ (D ∩ D') :=
  exists_isOpen_inter_eq_inter hD hD'

/-- A nonempty finite intersection of half-space domains is a half-space domain. -/
theorem IsHalfSpaceDomain.iInter {ι : Type*} [Finite ι] [Nonempty ι] {D : ι → Set (ℝ × E)}
    (hD : ∀ i, IsHalfSpaceDomain t₀ (D i)) : IsHalfSpaceDomain t₀ (⋂ i, D i) := by
  choose W hW hDW using hD
  exact ⟨⋂ i, W i, isOpen_iInter_of_finite hW, by rw [iInter_inter]; exact iInter_congr hDW⟩

/-- The time slices of a half-space domain at times `t < t₀` are empty. -/
theorem IsHalfSpaceDomain.slice_eq_empty (hD : IsHalfSpaceDomain t₀ D) (ht : t < t₀) :
    {x | (t, x) ∈ D} = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦ ht.not_ge (hD.le_fst hx)

/-- The time slices of a half-space domain are open in `E`. -/
theorem IsHalfSpaceDomain.isOpen_slice (hD : IsHalfSpaceDomain t₀ D) (t : ℝ) :
    IsOpen {x | (t, x) ∈ D} := by
  obtain ht | ht := lt_or_ge t t₀
  · simp [hD.slice_eq_empty ht]
  obtain ⟨W, hW, rfl⟩ := hD
  convert hW.preimage (.prodMk_right t) using 1
  ext x
  simp [ht]

/-- The preimage of a half-space domain under a translation `q ↦ q + b` of spacetime is a
half-space domain, for the translated initial time. -/
theorem IsHalfSpaceDomain.preimage_add_right [Add E] [ContinuousAdd E]
    (hD : IsHalfSpaceDomain t₀ D) (b : ℝ × E) :
    IsHalfSpaceDomain (t₀ - b.1) ((· + b) ⁻¹' D) := by
  obtain ⟨W, hW, rfl⟩ := hD
  refine ⟨(· + b) ⁻¹' W, hW.preimage (by fun_prop), ?_⟩
  ext
  simp

end Topology

/-- A half-space domain is a set of unique differentiability, also at its points on the initial
slice. -/
theorem IsHalfSpaceDomain.uniqueDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ : ℝ} {D : Set (ℝ × E)} (hD : IsHalfSpaceDomain t₀ D) : UniqueDiffOn ℝ D := by
  obtain ⟨W, hW, rfl⟩ := hD
  rw [inter_comm]
  exact ((uniqueDiffOn_Ici t₀).prod uniqueDiffOn_univ).inter hW

/-- A continuously differentiable map on a half-space domain is locally Lipschitz on it, also near
the points of the initial slice. -/
theorem IsHalfSpaceDomain.locallyLipschitzOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ : ℝ} {D : Set (ℝ × E)} {f : ℝ × E → F}
    (hD : IsHalfSpaceDomain t₀ D) (hf : ContDiffOn ℝ 1 f D) : LocallyLipschitzOn D f := by
  obtain ⟨W, hW, rfl⟩ := hD
  exact ((convex_Ici t₀).prod convex_univ).locallyLipschitzOn_inter_of_contDiffOn hW hf

end TauCeti
