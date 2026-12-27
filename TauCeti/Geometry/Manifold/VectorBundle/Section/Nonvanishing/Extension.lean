/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Complex.Tietze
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
fibre. It is approximated by a differentiable map, whose range has dense complement because the
target has larger dimension, so a small translation of it has no zeros. A cutoff function inserts
the approximation, which is close enough to the section not to create zeros where there were none.

## Main results

* `TauCeti.exists_continuous_forall_ne_zero_norm_sub_lt`: a continuous map from a compact subset of
  a vector space to one of larger dimension is uniformly approximated by nowhere vanishing maps.
* `TauCeti.exists_continuous_section_forall_ne_zero_eqOn`: extension of a nowhere vanishing section
  from a closed set.
* `TauCeti.exists_continuous_section_forall_ne_zero_of_finrank_lt`: existence of a nowhere
  vanishing section.

## References

* M. W. Hirsch, *Differential Topology*, Chapter 3.
-/

public section

open Bundle Function Module Set Topology
open scoped Manifold

namespace TauCeti

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Approximation by nowhere vanishing maps.** A continuous map from a compact
subset `K` of a finite-dimensional space `E'` to a space of larger dimension is uniformly
approximated on `K` by continuous maps on `E'` without zeros. -/
theorem exists_continuous_forall_ne_zero_norm_sub_lt (hdim : finrank ℝ E' < finrank ℝ F)
    {K : Set E'} (hK : IsCompact K) {g : E' → F} (hg : ContinuousOn g K) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E' → F, Continuous h ∧ (∀ x, h x ≠ 0) ∧ ∀ x ∈ K, ‖h x - g x‖ < ε := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (pos_of_gt hdim)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩ : C(K, F))
  -- Approximate the extension `G` by a differentiable map `f`, then translate `f` off zero.
  obtain ⟨f, hf, hfG, -⟩ := G.continuous.exists_contDiff_approx 1 continuous_const
    (fun _ ↦ half_pos hε)
  obtain ⟨c, hc, hcε⟩ := ((hf.differentiable one_ne_zero).dense_compl_range_of_finrank_lt_finrank
    hdim).exists_dist_lt 0 (half_pos hε)
  refine ⟨fun x ↦ f x - c, hf.continuous.sub continuous_const,
    fun x hx ↦ hc ⟨x, sub_eq_zero.1 hx⟩, fun x hx ↦ ?_⟩
  have hGx : G x = g x := congr($hG ⟨x, hx⟩)
  calc ‖f x - c - g x‖ = ‖(f x - G x) - c‖ := by rw [hGx]; congr 1; abel
    _ ≤ ‖f x - G x‖ + ‖c‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hfG x) (by simpa using hcε)
    _ = ε := add_halves ε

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
private theorem exists_section_forall_ne_zero_norm_sub_lt (hdim : finrank ℝ E' < finrank ℝ F)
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
  obtain ⟨h, hh, hh₀, hhs⟩ := exists_continuous_forall_ne_zero_norm_sub_lt hdim
    (hL.image_of_continuousOn (hφ.mono hLW))
    (g := fun y ↦ (e ⟨φ.symm y, s (φ.symm y)⟩).2)
    (((e.continuousOn_section_iff subset_rfl).1 hs.continuousOn).comp
      ((continuousOn_extChartAt_symm x₀).mono
        (image_subset_iff.2 fun x hx ↦ φ.map_source (hWφ (hLW hx))))
      fun y hy ↦ hWe (hLW (hinv hy))) hδ
  have hu (x : M) (hx : x ∈ W) : (e ⟨x, e.symm x (h (φ x))⟩).2 = h (φ x) := by
    rw [e.apply_mk_symm (hWe hx)]
  refine ⟨fun x ↦ e.symm x (h (φ x)), (e.continuousOn_section_iff hWe).2
    ((hh.comp_continuousOn hφ).congr hu), fun x hx h₀ ↦ hh₀ (φ x) ?_, fun x hx ↦ ?_⟩
  · rw [← hu x hx, show e.symm x (h (φ x)) = 0 from h₀]
    exact (e.linear ℝ (hWe hx)).map_zero
  · have := hhs (φ x) ⟨x, hx, rfl⟩
    rwa [φ.left_inv (hWφ (hLW hx)), ← hu x (hLW hx)] at this

include I in
/-- **Removing zeros over a chart.** Let `s` be a continuous section with no zeros on a closed set
`A`, and `K` a closed subset of an open set `W` over which a chart of `M` and a trivialization of
`V` are defined. If the rank of `V` is greater than the dimension of `M`, some continuous section
agrees with `s` outside `W` and has no zeros on `A ∪ K`. -/
private theorem exists_section_ne_zero_on_union (hdim : finrank ℝ E' < finrank ℝ F)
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
      hs.continuousOn).norm.mono (inter_subset_right.trans hLe)) fun x hx ↦ norm_pos_iff.2 ?_
    rw [← e.continuousLinearEquivAt_apply' (R := ℝ) ⟨x, s x⟩ (e.mem_source.2 (hLe hx.2))]
    exact (map_ne_zero_iff _ (e.continuousLinearEquivAt ℝ _ _).injective).2 (hsA x hx.1)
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
  · -- In the trivialization, the new section is within `δ` of `s`.
    have hlin := e.linear ℝ (hLe hxL)
    have h₀ := congrArg (fun v ↦ (e ⟨x, v⟩).2) ht
    simp only [hlin.map_add, hlin.map_smul, hlin.map_zero] at h₀
    have h₁ : (e ⟨x, s x⟩).2 = -(χ x • ((e ⟨x, u x⟩).2 - (e ⟨x, s x⟩).2)) := by
      rw [eq_neg_iff_add_eq_zero, ← h₀, sub_smul, one_smul, smul_sub]
      abel
    refine (hδs x ⟨hxA, hxL⟩).not_gt ?_
    rw [h₁, norm_neg, norm_smul, Real.norm_of_nonneg (hχ x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ x).2).trans_lt (hus x hxL)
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
  -- The section has no zeros on the closure of a neighbourhood `U` of `A`; the rest is covered by
  -- finitely many closed sets `K x`, each inside a chart domain `W x` disjoint from `A`.
  obtain ⟨U, hU, hAU, hUs⟩ :=
    normal_exists_closure_subset hA hs.isOpen_setOf_ne_zero hsA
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

end TauCeti
