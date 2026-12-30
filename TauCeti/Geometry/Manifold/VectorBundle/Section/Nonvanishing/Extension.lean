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
(`PartialEquiv.exists_continuousOn_forall_ne_zero_dist_lt`). A cutoff function inserts the
approximation, which is close enough to the section not to create zeros where there were none.

The argument only uses that maps on compact subsets of charts can be approximated by maps whose
zeros are of the kind wanted. It is carried out for any filter `f` on `M` whose members are open:
approximations in charts by maps which are eventually nonzero along `f` give sections which are
eventually nonzero along `f` (`TauCeti.exists_continuous_section_eventually_ne_zero_eqOn`).
Nowhere vanishing sections are the case `f = ⊤`; the cofinite filter gives sections with finitely
many zeros.

Two continuous sections without zeros need not be homotopic through such sections. But for every
open cover of `M` they are joined by a finite chain of continuous sections without zeros, each
agreeing with the next outside a member of the cover
(`TauCeti.reflTransGen_exists_forall_notMem_eq_of_finrank_lt`): over the closed sets of a finite
closed refinement one after the other, the first section is interpolated with the second, and the
zeros which this creates are removed.

## Main results

* `TauCeti.exists_continuous_section_eventually_ne_zero_eqOn`: a section without zeros on a closed
  set can be changed outside this set to a section which is eventually nonzero along a filter whose
  members are open, given the corresponding approximation in charts.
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

open Bundle Filter Module Set Topology
open scoped Manifold

namespace TauCeti

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E' H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V]

omit [ChartedSpace H M] [T2Space M] in
/-- **Correcting a section inside a trivialization.** Let `χ` be a cutoff function with compact
support in an open subset `U` of the base set of a trivialization `e`, and let `σ` be a continuous
section without zeros on `C ∩ tsupport χ`, for a closed set `C`. Every map `h : M → F`, continuous
on `U` and close enough on `tsupport χ` to `σ` read in `e`, gives a continuous section which agrees
with `σ` where `χ = 0`, has no zeros on `C ∩ tsupport χ`, and has the zeros of `h` where `χ = 1`. -/
private theorem exists_section_correction (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {U : Set M} (hU : IsOpen U) (hUe : U ⊆ e.baseSet) {χ : C(M, ℝ)}
    (hχU : tsupport χ ⊆ U) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {C : Set M} (hC : IsClosed C)
    {σ : ∀ x, V x} (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F V))
    (hσC : ∀ x ∈ C ∩ tsupport χ, σ x ≠ 0) :
    ∃ δ > 0, ∀ h : M → F, ContinuousOn h U →
      (∀ x ∈ tsupport χ, dist (h x) (e ⟨x, σ x⟩).2 < δ) →
      ∃ σ' : ∀ x, V x, Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F V)) ∧
        (∀ x, χ x = 0 → σ' x = σ x) ∧ (∀ x ∈ C ∩ tsupport χ, σ' x ≠ 0) ∧
          ∀ x, χ x = 1 → h x ≠ 0 → σ' x ≠ 0 := by
  -- The section read in the trivialization, and a lower bound of its norm where it is nonzero.
  let g : M → F := fun x ↦ (e ⟨x, σ x⟩).2
  have hg : ContinuousOn g U := (e.continuousOn_section_iff (s := σ) hUe).1 hσ.continuousOn
  have hge (x : M) (hx : x ∈ U) : e.continuousLinearMapAt ℝ x (σ x) = g x :=
    e.continuousLinearMapAt_apply_of_mem ℝ (hUe hx) _
  have hg₀ : ∀ x ∈ C ∩ tsupport χ, 0 < ‖g x‖ := fun x hx ↦ norm_pos_iff.2 fun h ↦ hσC x hx <| by
    have hxU := hχU hx.2
    rw [← e.symmL_continuousLinearMapAt (R := ℝ) (hUe hxU) (σ x), hge x hxU, h, map_zero]
  obtain ⟨δ, hδ, hδg⟩ := (hC.inter (isClosed_tsupport χ)).isCompact.exists_forall_le'
    (f := fun x ↦ ‖g x‖) (hg.mono (inter_subset_right.trans hχU)).norm hg₀
  refine ⟨δ, hδ, fun h hh hhg ↦ ?_⟩
  -- Add the difference to `h`, cut off by `χ`.
  let τ : ∀ x, V x := fun x ↦ e.symmL ℝ x (h x - g x)
  have hτ : ContinuousOn (fun x ↦ (⟨x, τ x⟩ : TotalSpace F V)) U :=
    (e.continuousOn_section_iff (s := τ) hUe).2
      ((hh.sub hg).congr fun x hx ↦
        (e.continuousLinearMapAt_apply_of_mem ℝ (hUe hx) _).symm.trans
          (e.continuousLinearMapAt_symmL (hUe hx) _))
  -- In the trivialization the new section is `g + χ • (h - g)`.
  have hread (x : M) (hx : x ∈ tsupport χ) (h₀ : g x + χ x • (h x - g x) ≠ 0) :
      σ x + χ x • τ x ≠ 0 := fun h₁ ↦ h₀ <| by
    rw [← map_zero (e.continuousLinearMapAt ℝ x), ← h₁, map_add, map_smul, hge x (hχU hx),
      e.continuousLinearMapAt_symmL (hUe (hχU hx))]
  refine ⟨fun x ↦ σ x + χ x • τ x, hσ.add_section ℝ
    (ContinuousOn.smul_section_of_tsupport χ.continuous hU hχU hτ), fun x hx ↦ by simp [hx],
    fun x hx ↦ hread x hx.2 (add_smul_sub_ne_zero_of_norm_sub_lt (hχI x) ?_), fun x hx hhx ↦
      hread x (subset_tsupport _ (by simp [hx])) (by simpa [hx] using hhx)⟩
  simpa only [dist_eq_norm] using (hhg x hx.2).trans_le (hδg x hx)

section Filter

variable {f : Filter M}

/-- The local step for `exists_continuous_section_eventually_ne_zero_eqOn`. Every point has a
closed neighbourhood `N` such that a section with few zeros near a closed set `K` can be changed
outside `K` to a section with few zeros near `K ∪ N`. -/
private theorem exists_nhds_forall_exists_section_eventually_ne_zero
    (hf : ∀ s ∈ f, IsOpen s)
    (happrox : ∀ (x₀ : M) {T : Set M} {g : M → F} {δ : ℝ}, IsCompact T →
      T ⊆ (chartAt H x₀).source → ContinuousOn g T → 0 < δ → ∃ h : M → F,
        ContinuousOn h (chartAt H x₀).source ∧ (∀ᶠ x in f, x ∈ T → h x ≠ 0) ∧
          ∀ x ∈ T, dist (h x) (g x) < δ) (x₀ : M) :
    ∃ N ∈ 𝓝 x₀, IsClosed N ∧ ∀ (K G : Set M) (_ : IsClosed K) (_ : IsOpen G) (_ : K ⊆ G)
      (σ : ∀ x, V x) (_ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F V))
      (_ : ∀ᶠ x in f, x ∈ G → σ x ≠ 0),
      ∃ (G' : Set M) (σ' : ∀ x, V x), IsOpen G' ∧ K ∪ N ⊆ G' ∧
        Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F V)) ∧ (∀ x ∈ K, σ' x = σ x) ∧
          ∀ᶠ x in f, x ∈ G' → σ' x ≠ 0 := by
  let e := trivializationAt F V x₀
  let φ := chartAt H x₀
  let U := φ.source ∩ e.baseSet
  have hU : IsOpen U := φ.open_source.inter e.open_baseSet
  have hx₀ : U ∈ 𝓝 x₀ := hU.mem_nhds ⟨mem_chart_source H x₀, mem_baseSet_trivializationAt F V x₀⟩
  obtain ⟨N₁, hN₁, hN₁c, hN₁U⟩ := exists_mem_nhds_isClosed_subset hx₀
  obtain ⟨N, hN, hNc, hNN₁⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hN₁)
  refine ⟨N, hN, hNc, fun K G hK hG hKG σ hσ hσG ↦ ?_⟩
  -- Keep `σ` near `K` and near its zeros in `G`, and correct it on the rest of `N₁`.
  have hZ : IsClosed {x | x ∈ G ∧ σ x = 0} := by
    simpa [compl_ofPred, not_imp] using (hf _ hσG).isClosed_compl
  obtain ⟨G₁, hG₁, hKG₁, hG₁G⟩ := normal_exists_closure_subset (hK.union hZ) hG
    (union_subset hKG fun x hx ↦ hx.1)
  obtain ⟨χ, hχU, hχN, hχI⟩ := exists_tsupport_one_of_isOpen_isClosed
    (hU.sdiff (hK.union hZ)) isClosed_closure.isCompact (hN₁c.sdiff hG₁)
    fun x hx ↦ ⟨hN₁U hx.1, fun h ↦ hx.2 (hKG₁ h)⟩
  have hχU' : tsupport χ ⊆ U := hχU.trans sdiff_subset
  obtain ⟨δ, hδ, hcor⟩ := exists_section_correction e hU inter_subset_right hχU' hχI
    isClosed_closure hσ (C := closure G₁) fun x hx h₀ ↦ (hχU hx.2).2 (.inr ⟨hG₁G hx.1, h₀⟩)
  have hσU : ContinuousOn (fun x ↦ (e ⟨x, σ x⟩).2) U :=
    (e.continuousOn_section_iff (s := σ) inter_subset_right).1 hσ.continuousOn
  obtain ⟨h, hh, hh₀, hhσ⟩ := happrox x₀ (isClosed_tsupport χ).isCompact
    (hχU'.trans inter_subset_left) (hσU.mono hχU') hδ
  obtain ⟨σ', hσ', hσσ', hσ'C, hσ'h⟩ := hcor h (hh.mono inter_subset_left) hhσ
  refine ⟨G₁ ∪ interior N₁, σ', hG₁.union isOpen_interior, union_subset_union
    (subset_union_left.trans hKG₁) hNN₁, hσ', fun x hx ↦ hσσ' x <|
      image_eq_zero_of_notMem_tsupport fun hxχ ↦ (hχU hxχ).2 (.inl hx), ?_⟩
  filter_upwards [hσG, hh₀] with x hxG hxh hx
  by_cases hxG₁ : x ∈ G₁
  · by_cases hxχ : x ∈ tsupport χ
    · exact hσ'C x ⟨subset_closure hxG₁, hxχ⟩
    · rw [hσσ' x (image_eq_zero_of_notMem_tsupport hxχ)]
      exact hxG (hG₁G (subset_closure hxG₁))
  · have hχx : χ x = 1 := hχN ⟨interior_subset (hx.resolve_left hxG₁), hxG₁⟩
    exact hσ'h x hχx (hxh (subset_tsupport _ (by simp [hχx])))

/-- **Removing zeros along a filter.** Let `V` be a real vector bundle over a compact Hausdorff
space `M` with charts, and `f` a filter on `M` whose members are open. Suppose that every continuous
map to `F` on a compact subset `T` of the source of a chart is uniformly close, to any precision, to
a map continuous on the source of the chart which is eventually nonzero along `f` on `T`. Then a
continuous section of `V` with no zeros on a closed set `D` can be changed outside `D` to a
continuous section which is eventually nonzero along `f`.

For `f = ⊤` this gives nowhere vanishing sections, and for `f = cofinite` sections with finitely
many zeros. -/
theorem exists_continuous_section_eventually_ne_zero_eqOn
    (hf : ∀ s ∈ f, IsOpen s)
    (happrox : ∀ (x₀ : M) {T : Set M} {g : M → F} {δ : ℝ}, IsCompact T →
      T ⊆ (chartAt H x₀).source → ContinuousOn g T → 0 < δ → ∃ h : M → F,
        ContinuousOn h (chartAt H x₀).source ∧ (∀ᶠ x in f, x ∈ T → h x ≠ 0) ∧
          ∀ x ∈ T, dist (h x) (g x) < δ)
    {D : Set M} (hD : IsClosed D) {σ : ∀ x, V x}
    (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F V)) (hσD : ∀ x ∈ D, σ x ≠ 0) :
    ∃ σ' : ∀ x, V x, Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F V)) ∧
      (∀ x ∈ D, σ' x = σ x) ∧ ∀ᶠ x in f, σ' x ≠ 0 := by
  choose N hN hNc hstep using
    exists_nhds_forall_exists_section_eventually_ne_zero (V := V) hf happrox
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover N hN
  -- Correct the section successively over the closed sets of the finite cover.
  have key (t : Finset M) : ∃ (G : Set M) (σ' : ∀ x, V x), IsOpen G ∧ D ∪ ⋃ y ∈ t, N y ⊆ G ∧
      Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F V)) ∧ (∀ x ∈ D, σ' x = σ x) ∧
        ∀ᶠ x in f, x ∈ G → σ' x ≠ 0 := by
    classical
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨_, σ, hσ.isOpen_setOf_ne_zero ℝ, by simpa [subset_def] using hσD, hσ,
        fun _ _ ↦ rfl, .of_forall fun _ ↦ id⟩
    | insert a t _ ih =>
      obtain ⟨G, σ₁, hG, htG, hσ₁, hσ₁D, hσ₁G⟩ := ih
      obtain ⟨G', σ₂, hG', htG', hσ₂, hσ₂σ₁, hσ₂G⟩ := hstep a _ G
        (hD.union (t.finite_toSet.isClosed_biUnion fun y _ ↦ hNc y)) hG htG σ₁ hσ₁ hσ₁G
      refine ⟨G', σ₂, hG', ?_, hσ₂, fun x hx ↦ (hσ₂σ₁ x (.inl hx)).trans (hσ₁D x hx), hσ₂G⟩
      rwa [Finset.set_biUnion_insert, union_comm (N a), ← union_assoc]
  obtain ⟨G, σ', -, htG, hσ', hσ'D, hσ'G⟩ := key t
  exact ⟨σ', hσ', hσ'D, hσ'G.mono fun x hx ↦ hx (htG (.inr (ht ▸ mem_univ x)))⟩

end Filter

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
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨s, hs, fun _ _ ↦ rfl, fun x ↦ isEmptyElim x⟩
  have : FiniteDimensional ℝ E' := .of_locallyCompact_manifold M I
  simpa using exists_continuous_section_eventually_ne_zero_eqOn (f := ⊤) (by simp)
    (fun x₀ T g δ hT hTx₀ hg hδ ↦ by
      obtain ⟨h, hh, hh₀, hhg⟩ := (extChartAt I x₀).exists_continuousOn_forall_ne_zero_dist_lt
        (continuousOn_extChartAt x₀) (continuousOn_extChartAt_symm x₀) hdim hT
        (by rwa [extChartAt_source]) hg hδ
      exact ⟨h, by rwa [extChartAt_source] at hh, .of_forall fun x _ ↦ hh₀ x, hhg⟩) hA hs hsA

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
