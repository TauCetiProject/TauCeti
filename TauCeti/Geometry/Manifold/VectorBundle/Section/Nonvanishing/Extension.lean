/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Basic

import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Geometry.Manifold.SmoothApprox.NowhereZero
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Nowhere vanishing sections of bundles of large rank

Let `V` be a real vector bundle over a compact Hausdorff manifold `M` whose rank is greater than
the dimension of `M`. Then `V` has a continuous nowhere vanishing section, and more generally a
continuous section without zeros on a closed set `A` agrees on `A` with a continuous nowhere
vanishing section.

Only the topology is used: the charts of `M` need not be smoothly compatible, `M` may have boundary
or corners, and `V` is a topological vector bundle. For a `C^n` bundle on a `C^n` manifold modelled
on its tangent space, generic `C^n` sections have no zeros, by transversality
(`TauCeti.exists_contMDiffSection_forall_ne_zero_of_finrank_lt`); bundles associated with a
topological principal bundle, such as the spinor bundle of a `Spinᶜ` structure, carry no smooth
structure to which that applies.

The proof removes the zeros over one chart at a time. In a chart of `M` and a trivialization of `V`
the section is a map from a compact subset of a vector space of dimension `dim M` to the model
fibre. It is approximated by a nowhere vanishing map, since the target has larger dimension
(`ContinuousOn.exists_continuous_forall_ne_zero_dist_lt`). A cutoff function inserts the
approximation, which is close enough to the section not to create zeros where there were none.

Two continuous sections without zeros need not be homotopic through such sections. But for every
open cover of `M` they are joined by a finite chain of continuous sections without zeros, each
agreeing with the next outside a member of the cover
(`TauCeti.reflTransGen_exists_forall_notMem_eq_of_finrank_lt`): over the closed sets of a finite
closed refinement one after the other, the first section is interpolated with the second, and the
zeros which this creates are removed.

## Main results

* `TauCeti.exists_continuous_section_forall_ne_zero_eqOn`: extension of a nowhere vanishing section
  from a closed set.
* `TauCeti.exists_continuous_section_forall_ne_zero_of_finrank_lt`: existence of a nowhere
  vanishing section.
* `TauCeti.reflTransGen_exists_forall_notMem_eq_of_finrank_lt`: two sections without zeros are
  joined by a chain of sections without zeros which changes only inside one member of an open cover
  at a time.

## References

* M. W. Hirsch, *Differential Topology*, Chapter 3.
-/

public section

open Bundle Function Module Set Topology
open scoped Manifold

namespace TauCeti

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E' H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V]

omit [CompactSpace M] [T2Space M] in
include I in
/-- **Local approximation without zeros.** Over the domain `W` of a chart of `M` and a
trivialization `e` of `V`, a continuous section `s` is approximated in `e`, uniformly on a compact
subset of `W`, by nowhere vanishing sections over `W`. -/
private theorem exists_section_forall_ne_zero_norm_sub_lt [FiniteDimensional ℝ E']
    (hdim : finrank ℝ E' < finrank ℝ F)
    {s : ∀ x, V x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) (x₀ : M) {L W : Set M}
    (hW : W ⊆ (chartAt H x₀).source ∩ (trivializationAt F V x₀).baseSet) (hL : IsCompact L)
    (hLW : L ⊆ W) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ∀ x, V x, ContinuousOn (fun x ↦ TotalSpace.mk' F x (u x)) W ∧ (∀ x ∈ W, u x ≠ 0) ∧
      ∀ x ∈ L, ‖(trivializationAt F V x₀ ⟨x, u x⟩).2 -
        (trivializationAt F V x₀ ⟨x, s x⟩).2‖ < δ := by
  let e := trivializationAt F V x₀
  let φ := extChartAt I x₀
  have hWφ : W ⊆ φ.source := fun x hx ↦ by simpa [φ] using (hW hx).1
  have hWe : W ⊆ e.baseSet := fun x hx ↦ (hW hx).2
  have hφ : ContinuousOn φ W := (continuousOn_extChartAt x₀).mono hWφ
  have hinv : MapsTo φ.symm (φ '' L) L := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [φ.left_inv (hWφ (hLW hx))]
  -- Read `s` in the chart and the trivialization, and approximate it there.
  obtain ⟨h, hh, hh₀, hhs⟩ := ContinuousOn.exists_continuous_forall_ne_zero_dist_lt hdim
    (hL.image_of_continuousOn (hφ.mono hLW)).isClosed
    (g := fun y ↦ (e ⟨φ.symm y, s (φ.symm y)⟩).2)
    (((e.continuousOn_section_iff subset_rfl).1 hs.continuousOn).comp
      ((continuousOn_extChartAt_symm x₀).mono
        (image_subset_iff.2 fun x hx ↦ φ.map_source (hWφ (hLW hx))))
      fun y hy ↦ hWe (hLW (hinv hy))) hδ
  have hu (x : M) (hx : x ∈ W) : (e ⟨x, e.symm x (h (φ x))⟩).2 = h (φ x) := by
    rw [e.apply_mk_symm (hWe hx)]
  refine ⟨fun x ↦ e.symm x (h (φ x)), (e.continuousOn_section_iff hWe).2
    ((hh.comp_continuousOn hφ).congr hu),
    fun x hx ↦ (e.symm_apply_ne_zero_iff ℝ (hWe hx)).2 (hh₀ (φ x)), fun x hx ↦ ?_⟩
  have := hhs (φ x) ⟨x, hx, rfl⟩
  rwa [dist_eq_norm, φ.left_inv (hWφ (hLW hx)), ← hu x (hLW hx)] at this

include I in
/-- **Removing zeros over a chart.** Let `s` be a continuous section with no zeros on a closed set
`A`, and `K` a closed subset of an open set `W` over which a chart of `M` and a trivialization of
`V` are defined. If the rank of `V` is greater than the dimension of `M`, some continuous section
agrees with `s` outside `W` and has no zeros on `A ∪ K`. -/
private theorem exists_section_ne_zero_on_union [FiniteDimensional ℝ E']
    (hdim : finrank ℝ E' < finrank ℝ F)
    {s : ∀ x, V x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) {A K W : Set M}
    (hA : IsClosed A) (hsA : ∀ x ∈ A, s x ≠ 0) (hK : IsClosed K) (hW : IsOpen W) (hKW : K ⊆ W)
    (x₀ : M) (hWx₀ : W ⊆ (chartAt H x₀).source ∩ (trivializationAt F V x₀).baseSet) :
    ∃ t : ∀ x, V x, Continuous (fun x ↦ TotalSpace.mk' F x (t x)) ∧ (∀ x ∉ W, t x = s x) ∧
      ∀ x ∈ A ∪ K, t x ≠ 0 := by
  let e := trivializationAt F V x₀
  -- A cutoff function supported in `W` and equal to `1` on `K`.
  obtain ⟨χ, hχW, hχK, hχ⟩ :=
    exists_tsupport_one_of_isOpen_isClosed hW isClosed_closure.isCompact hK hKW
  have hLc : IsCompact (tsupport χ) := (isClosed_tsupport χ).isCompact
  have hLe : tsupport χ ⊆ e.baseSet := fun x hx ↦ (hWx₀ (hχW hx)).2
  -- The section is bounded below in the trivialization over the compact set `A ∩ tsupport χ`.
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ x ∈ A ∩ tsupport χ, δ ≤ ‖(e ⟨x, s x⟩).2‖ := by
    refine (hLc.inter_left hA).exists_forall_le' (((e.continuousOn_section_iff subset_rfl).1
      hs.continuousOn).norm.mono (inter_subset_right.trans hLe)) fun x hx ↦
      norm_pos_iff.2 ((e.snd_apply_ne_zero_iff ℝ (v := ⟨x, s x⟩) (hLe hx.2)).2 (hsA x hx.1))
  obtain ⟨u, hu, hu₀, hus⟩ :=
    exists_section_forall_ne_zero_norm_sub_lt I hdim hs x₀ hWx₀ hLc hχW hδ
  have hoff (x : M) (hx : x ∉ tsupport χ) : (1 - χ x) • s x + χ x • u x = s x := by
    simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨fun x ↦ (1 - χ x) • s x + χ x • u x,
    ((continuous_const.sub χ.continuous).smul_totalSpace hs).add_section ℝ
      (hu.smul_section_of_tsupport (𝕜 := ℝ) χ.continuous hW hχW),
    fun x hx ↦ hoff x fun h ↦ hx (hχW h), fun x hx ht ↦ ?_⟩
  by_cases hxK : x ∈ K
  · simp only [hχK hxK, Pi.one_apply, sub_self, zero_smul, one_smul, zero_add] at ht
    exact hu₀ x (hKW hxK) ht
  have hxA := hx.resolve_right hxK
  by_cases hxL : x ∈ tsupport χ
  · -- In the trivialization, the new section is `s + χ • (u - s)`, and `u` is within `δ` of `s`.
    have hlin := e.linear ℝ (hLe hxL)
    have h₀ := congrArg (fun v ↦ (e ⟨x, v⟩).2) ht
    simp only [hlin.map_add, hlin.map_smul, hlin.map_zero] at h₀
    refine add_smul_sub_ne_zero_of_norm_sub_lt (hχ x)
      ((hus x hxL).trans_le (hδs x ⟨hxA, hxL⟩)) (.trans ?_ h₀)
    module
  · exact hsA x hxA ((hoff x hxL).symm.trans ht)

include I in
/-- **Extension of nowhere vanishing sections.** Let `V` be a real vector bundle over a compact
Hausdorff manifold `M`, possibly with boundary or corners, of rank greater than the dimension of
`M`. A continuous section with no zeros on a closed set `A` agrees on `A` with a continuous nowhere
vanishing section. -/
theorem exists_continuous_section_forall_ne_zero_eqOn (hdim : finrank ℝ E' < finrank ℝ F)
    {s : ∀ x, V x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) {A : Set M}
    (hA : IsClosed A) (hsA : ∀ x ∈ A, s x ≠ 0) :
    ∃ t : ∀ x, V x, Continuous (fun x ↦ TotalSpace.mk' F x (t x)) ∧ (∀ x ∈ A, t x = s x) ∧
      ∀ x, t x ≠ 0 := by
  classical
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨s, hs, fun _ _ ↦ rfl, fun x ↦ isEmptyElim x⟩
  have : FiniteDimensional ℝ E' := .of_locallyCompact_manifold M I
  -- The section has no zeros on the closure of a neighbourhood `U` of `A`; the rest is covered by
  -- finitely many closed sets `K x`, each inside a chart domain `W x` disjoint from `A`.
  obtain ⟨U, hU, hAU, hUs⟩ :=
    normal_exists_closure_subset hA (hs.isOpen_setOf_ne_zero ℝ) hsA
  let W : M → Set M := fun x ↦
    (chartAt H x).source ∩ (trivializationAt F V x).baseSet ∩ Aᶜ
  have hW (x : M) : IsOpen (W x) :=
    ((chartAt H x).open_source.inter (trivializationAt F V x).open_baseSet).inter hA.isOpen_compl
  have hex (x : M) (hx : x ∈ Uᶜ) : ∃ K ∈ 𝓝 x, IsClosed K ∧ K ⊆ W x :=
    exists_mem_nhds_isClosed_subset ((hW x).mem_nhds
      ⟨⟨mem_chart_source H x, mem_baseSet_trivializationAt F V x⟩, fun h ↦ hx (hAU h)⟩)
  choose! K hK hKc hKW using hex
  obtain ⟨T, hTU, hT⟩ := hU.isClosed_compl.isCompact.elim_nhds_subcover K hK
  suffices H : ∃ t : ∀ x, V x, Continuous (fun x ↦ TotalSpace.mk' F x (t x)) ∧
      (∀ x ∈ A, t x = s x) ∧ ∀ x ∈ closure U ∪ ⋃ y ∈ T, K y, t x ≠ 0 by
    obtain ⟨t, ht, hts, ht₀⟩ := H
    exact ⟨t, ht, hts, fun x ↦ ht₀ x <| (em (x ∈ U)).imp (fun h ↦ subset_closure h) (@hT x)⟩
  clear hT
  induction T using Finset.induction_on with
  | empty => exact ⟨s, hs, fun _ _ ↦ rfl, fun x hx ↦ hUs (by simpa using hx)⟩
  | insert y T _ ih =>
    obtain ⟨t, ht, hts, ht₀⟩ := ih fun x hx ↦ hTU x (Finset.mem_insert_of_mem hx)
    have hy := hTU y (Finset.mem_insert_self y T)
    obtain ⟨t', ht', htt', ht₀'⟩ := exists_section_ne_zero_on_union I hdim ht
      (isClosed_closure.union (T.finite_toSet.isClosed_biUnion fun x hx ↦
        hKc x (hTU x (Finset.mem_insert_of_mem hx)))) ht₀ (hKc y hy) (hW y) (hKW y hy) y
      inter_subset_left
    refine ⟨t', ht', fun x hx ↦ (htt' x fun h ↦ h.2 hx).trans (hts x hx), fun x hx ↦ ht₀' x ?_⟩
    rw [Finset.set_biUnion_insert, union_left_comm] at hx
    exact hx.symm

include I in
/-- **A bundle of rank greater than the dimension of its base has a nowhere vanishing section.**
Here `V` is a topological real vector bundle over a compact Hausdorff manifold `M`, possibly with
boundary or corners. -/
theorem exists_continuous_section_forall_ne_zero_of_finrank_lt
    (hdim : finrank ℝ E' < finrank ℝ F) :
    ∃ t : ∀ x, V x, Continuous (fun x ↦ TotalSpace.mk' F x (t x)) ∧ ∀ x, t x ≠ 0 := by
  obtain ⟨t, ht, -, ht₀⟩ := exists_continuous_section_forall_ne_zero_eqOn I (V := V) hdim
    (Trivialization.continuous_zeroSection ℝ) isClosed_empty (by simp)
  exact ⟨t, ht, ht₀⟩

include I in
/-- One step of the comparison of two sections without zeros: if `ρ` agrees with `τ` on a closed set
`A`, and `K` is a closed subset of an open set `U`, then `ρ` can be changed inside `U` to agree with
`τ` on `A ∪ K`. -/
private theorem exists_section_ne_zero_eq_on_union (hdim : finrank ℝ E' < finrank ℝ F)
    {A K U : Set M} (hA : IsClosed A) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    {ρ τ : ∀ x, V x} (hρ : Continuous fun x ↦ TotalSpace.mk' F x (ρ x)) (hρ₀ : ∀ x, ρ x ≠ 0)
    (hτ : Continuous fun x ↦ TotalSpace.mk' F x (τ x)) (hτ₀ : ∀ x, τ x ≠ 0)
    (hA' : ∀ x ∈ A, ρ x = τ x) :
    ∃ ρ' : ∀ x, V x, Continuous (fun x ↦ TotalSpace.mk' F x (ρ' x)) ∧ (∀ x, ρ' x ≠ 0) ∧
      (∀ x ∈ A ∪ K, ρ' x = τ x) ∧ ∀ x ∉ U, ρ' x = ρ x := by
  obtain ⟨χ, hχU, hχK, -⟩ := exists_tsupport_one_of_isOpen_isClosed hU
    isClosed_closure.isCompact hK hKU
  -- The interpolation `ρ + χ • (τ - ρ)` is `τ` on `A ∪ K` and `ρ` off `U`.
  let σ : ∀ x, V x := fun x ↦ ρ x + χ x • (τ x - ρ x)
  have hσ : Continuous fun x ↦ TotalSpace.mk' F x (σ x) :=
    hρ.add_section ℝ ((VectorBundle.continuous_smul ℝ F V).comp
      (χ.continuous.prodMk (hτ.sub_totalSpace (b := id) ℝ hρ)))
  have hσU (x : M) (hx : x ∈ Uᶜ) : σ x = ρ x := by
    simp [σ, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχU h)]
  have hστ (x : M) (hx : x ∈ A ∪ K) : σ x = τ x := by
    rcases hx with hx | hx
    · simp [σ, hA' x hx]
    · simp [σ, hχK hx]
  obtain ⟨ρ', hρ', h, hρ'₀⟩ := exists_continuous_section_forall_ne_zero_eqOn I hdim hσ
    ((hA.union hK).union hU.isClosed_compl) (by
      rintro x (hx | hx)
      · exact hστ x hx ▸ hτ₀ x
      · exact hσU x hx ▸ hρ₀ x)
  exact ⟨ρ', hρ', hρ'₀, fun x hx ↦ (h x (.inl hx)).trans (hστ x hx),
    fun x hx ↦ (h x (.inr hx)).trans (hσU x hx)⟩

include I in
/-- **Sections without zeros are connected by local changes.** Let `V` be a real vector bundle over
a compact Hausdorff manifold `M`, possibly with boundary or corners, of rank greater than the
dimension of `M`, and let `U i` be an open cover of `M`. Any two continuous sections without zeros
are joined by a finite chain of continuous sections without zeros, each of which agrees with the
next outside some `U i`. The two sections need not be homotopic without zeros. -/
theorem reflTransGen_exists_forall_notMem_eq_of_finrank_lt (hdim : finrank ℝ E' < finrank ℝ F)
    {ι : Type*} {U : ι → Set M} (hU : ∀ i, IsOpen (U i)) (hUB : ⋃ i, U i = univ)
    (σ τ : {σ : ∀ x, V x // Continuous (fun x ↦ TotalSpace.mk' F x (σ x)) ∧ ∀ x, σ x ≠ 0}) :
    Relation.ReflTransGen (fun ρ ρ' : {σ : ∀ x, V x //
      Continuous (fun x ↦ TotalSpace.mk' F x (σ x)) ∧ ∀ x, σ x ≠ 0} ↦
        ∃ i, ∀ x ∉ U i, ρ.val x = ρ'.val x) σ τ := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hUB.ge
  obtain ⟨K, hK, hKc, hKU⟩ := exists_iUnion_eq_closed_subset (u := fun i : t ↦ U i)
    (fun i ↦ hU i) (fun _ ↦ toFinite _) (by simpa [iUnion_subtype] using univ_subset_iff.1 ht)
  have key (u : Finset t) : ∃ ρ : {σ : ∀ x, V x //
      Continuous (fun x ↦ TotalSpace.mk' F x (σ x)) ∧ ∀ x, σ x ≠ 0},
      Relation.ReflTransGen (fun ρ ρ' ↦ ∃ i, ∀ x ∉ U i, ρ.val x = ρ'.val x) σ ρ ∧
        ∀ x ∈ ⋃ i ∈ u, K i, ρ.val x = τ.val x := by
    induction u using Finset.induction_on with
    | empty => exact ⟨σ, .refl, by simp⟩
    | insert i u _ ih =>
      obtain ⟨ρ, hρ, hρu⟩ := ih
      obtain ⟨ρ', hρ', hρ'₀, h, h'⟩ := exists_section_ne_zero_eq_on_union I hdim
        (u.finite_toSet.isClosed_biUnion fun j _ ↦ hKc j) (hKc i) (hU i) (hKU i)
        ρ.property.1 ρ.property.2 τ.property.1 τ.property.2 hρu
      exact ⟨⟨ρ', hρ', hρ'₀⟩, hρ.tail ⟨i, fun x hx ↦ (h' x hx).symm⟩, by
        rwa [Finset.set_biUnion_insert, union_comm]⟩
  obtain ⟨ρ, hρ, h⟩ := key Finset.univ
  obtain rfl : ρ = τ := Subtype.ext <| funext fun x ↦ h x (by simp [hK])
  exact hρ

end TauCeti
