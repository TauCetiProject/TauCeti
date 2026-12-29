/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LocalToGlobal.Operations
public import TauCeti.RepresentationTheory.ReflectingHyperplane.FundamentalDomain

/-!
# The generic part of a locally convex map into a closed chamber

Let `α i`, for `i` in a finite type, be linear forms on a real normed space `E`, and let `x₀ ∈ E`.
Let `f : X → E` take values in the closed chamber of `x₀` (`TauCeti.closedChamber`), and let `s` be
the set of indices `i` for which `α i ∘ f` is not identically zero. Then `f` maps into the face of
the chamber cut out by the forms `α i`, `i ∉ s`. The **generic part** of `f` is the set of points
mapped into the open chamber of `x₀` for the forms `α i`, `i ∈ s` (`TauCeti.openChamber`). If
`α i x₀ ≠ 0` for every `i ∈ s`, these are the points whose image lies on no hyperplane `ker α i`
other than those containing the whole image; otherwise the generic part is empty.

This file shows that the generic part is dense and preconnected as soon as `f` is locally convex on
a dense preconnected set. Suppose that `α i ∘ f` is continuous for every `i`, and that every point
of a dense preconnected set `P` lies in a convexity chart of `f` (`TauCeti.IsConvexChart`). Then
the generic part is preconnected (`TauCeti.isPreconnected_preimage_openChamber_of_isConvexChart`),
and it is dense if `α i x₀ ≠ 0` for `i ∈ s` (`TauCeti.dense_preimage_openChamber_of_isConvexChart`).

* **In one chart.** The image `f '' U` of a convexity chart is a convex subset of the closed
  chamber, so its points in the open chamber of `x₀` for the forms `α i` vanishing neither at `x₀`
  nor on all of `f '' U` are dense in it (`Convex.subset_closure_inter_openChamber`). Their
  preimages in `U` form a dense (`TauCeti.IsConvexChart.subset_closure_inter_preimage`) and
  preconnected (`TauCeti.IsConvexChart.isPreconnected_inter_preimage_of_convex`) subset of `U`.
* **The forms vanishing near a point of `P`.** Suppose that `α i ∘ f` vanishes on a chart around a
  point of `P`, so that the interior `O` of its zero set meets `P`. The trace of `O` on `P` is open
  in `P`. It is also closed in `P`: a chart `V` around a point of `P` in the closure of `O` meets
  `O`, and unless `α i ∘ f` vanishes on all of `V`, the points of `V` off `ker α i` are dense in
  `V`, so some of them lie in `O`, which is absurd. As `P` is preconnected, `O` contains `P`, and as
  `P` is dense, `α i ∘ f` vanishes everywhere. So for `i ∈ s`, the form `α i ∘ f` does not vanish
  identically on any chart around a point of `P`. If moreover `α i x₀ ≠ 0` for `i ∈ s`, the
  generic part meets such a chart in a dense preconnected subset of it.
* **Gluing.** Hence, if `α i x₀ ≠ 0` for `i ∈ s`, the generic part is dense. It is then
  preconnected by the dense-subset criterion
  (`IsPreconnected.of_subset_closure_of_isPreconnected_inter`) inside the preconnected set obtained
  by adding to it the points of `P`. Otherwise the generic part is empty.

The application is Kirwan's convexity theorem on the closed Weyl chamber, where the generic part
of the chamber map is the preimage of the open star of the principal face
(Lerman–Meinrenken–Tolman–Woodward, Theorem 3.7). The points of the principal orbit type form a
dense connected set, and the chamber map of a connected Hamiltonian space is locally convex around
them
(`TauCeti.IsRootPlaneDecomposition.exists_isConvexChart_coe_chamberMap_of_mem_principalPoints`, the
local content of their Lemma 3.8). This argument replaces their count of the codimension of the
walls other than the principal one (their Lemma 3.9).

## Main results

* `TauCeti.dense_preimage_openChamber_of_isConvexChart`: the generic part is dense.
* `TauCeti.isPreconnected_preimage_openChamber_of_isConvexChart`: the generic part is
  preconnected.

## References

* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Non-abelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015).
-/

public section

open Set Topology

namespace TauCeti

variable {X E ι : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
  {α : ι → Module.Dual ℝ E} {x₀ : E} {f : X → E}

/-- In a convexity chart `U` of a map into the closed chamber of `x₀`, the points mapped off the
hyperplanes `ker α i`, for indices `i` with `α i x₀ ≠ 0` and `α i ∘ f` not vanishing on `U`, are
dense in `U`. -/
private theorem IsConvexChart.subset_closure_inter_preimage_openChamber {U : Set X}
    (hU : IsConvexChart f U) (hfC : ∀ y ∈ U, f y ∈ closedChamber α x₀) {s : Set ι}
    (hs : ∀ i ∈ s, (∃ y ∈ U, α i (f y) ≠ 0) ∧ α i x₀ ≠ 0) :
    U ⊆ closure (U ∩ f ⁻¹' openChamber (fun i : s ↦ α i) x₀) :=
  hU.subset_closure_inter_preimage (hU.convex_image.subset_closure_inter_openChamber
    (image_subset_iff.2 fun y hy ↦ mem_closedChamber.2 fun i ↦ mem_closedChamber.1 (hfC y hy) i)
    fun i hi ↦
      ⟨let ⟨y, hyU, hy⟩ := (hs i hi).1; ⟨f y, mem_image_of_mem f hyU, hy⟩, (hs i hi).2⟩)

variable (hf : ∀ i, Continuous fun y ↦ α i (f y)) (hfC : ∀ y, f y ∈ closedChamber α x₀)
  (hx₀ : ∀ i, (∃ y, α i (f y) ≠ 0) → α i x₀ ≠ 0) {P : Set X} (hP : IsPreconnected P)
  (hPd : Dense P) (hloc : ∀ x ∈ P, ∃ U, x ∈ U ∧ IsConvexChart f U)

include hf hfC hx₀ hP hPd hloc in
/-- If `α i ∘ f` does not vanish identically, it does not vanish identically on any convexity chart
around a point of `P`. -/
private theorem exists_mem_apply_ne_zero {U : Set X} (hU : IsConvexChart f U) {x : X}
    (hxP : x ∈ P) (hxU : x ∈ U) {i : ι} (hi : ∃ y, α i (f y) ≠ 0) : ∃ y ∈ U, α i (f y) ≠ 0 := by
  by_contra! h0
  -- The interior `O` of the zero set of `α i ∘ f` contains `x`; its trace on `P` is closed in `P`.
  set O := interior {y | α i (f y) = 0}
  have hPO : P ⊆ O := by
    refine hP.subset_of_closure_inter_subset isOpen_interior
      ⟨x, hxP, mem_interior.2 ⟨U, h0, hU.isOpen, hxU⟩⟩ ?_
    rintro z ⟨hzO, hzP⟩
    obtain ⟨V, hzV, hV⟩ := hloc z hzP
    refine mem_interior.2 ⟨V, fun y hyV ↦ ?_, hV.isOpen, hzV⟩
    by_contra hy
    -- Otherwise the points of `V` off `ker α i` are dense in `V`, and some of them lie in `O`.
    obtain ⟨w, hwV, hwO⟩ := mem_closure_iff.1 hzO V hV.isOpen hzV
    have hd := IsConvexChart.subset_closure_inter_preimage_openChamber hV (fun y _ ↦ hfC y)
      (s := {j | ∃ y ∈ V, α j (f y) ≠ 0}) fun j ⟨y, hyV, hj⟩ ↦ ⟨⟨y, hyV, hj⟩, hx₀ j ⟨y, hj⟩⟩
    obtain ⟨v, ⟨-, hvO⟩, -, hv⟩ :=
      mem_closure_iff.1 (hd hwV) (V ∩ O) (hV.isOpen.inter isOpen_interior) ⟨hwV, hwO⟩
    exact apply_ne_zero_of_mem_openChamber hv ⟨i, y, hyV, hy⟩ (interior_subset hvO)
  -- So `α i ∘ f` vanishes on the dense set `P`, hence everywhere.
  obtain ⟨y, hy⟩ := hi
  exact hy (closure_minimal (hPO.trans interior_subset) (isClosed_eq (hf i) continuous_const)
    (hPd y))

include hf hfC hx₀ hP hPd hloc in
/-- Every point of `P` lies in the closure of the generic part. -/
private theorem subset_closure_preimage_openChamber :
    P ⊆ closure (f ⁻¹' openChamber (fun i : {i | ∃ y, α i (f y) ≠ 0} ↦ α i) x₀) :=
  fun x hxP ↦ by
    obtain ⟨U, hxU, hU⟩ := hloc x hxP
    exact closure_mono inter_subset_right
      (IsConvexChart.subset_closure_inter_preimage_openChamber hU (fun y _ ↦ hfC y)
        (fun i hi ↦ ⟨exists_mem_apply_ne_zero hf hfC hx₀ hP hPd hloc hU hxP hxU hi, hx₀ i hi⟩)
        hxU)

include hf hfC hx₀ hP hPd hloc in
/-- **The generic part of a locally convex map is dense.** Let `f` take values in the closed
chamber of `x₀`, with `α i ∘ f` continuous for every `i`, and let `α i x₀ ≠ 0` whenever `α i ∘ f`
is not identically zero. If every point of a dense preconnected set `P` lies in a convexity chart
of `f`, then the points mapped off every hyperplane `ker α i` that does not contain the whole
image of `f` are dense. -/
theorem dense_preimage_openChamber_of_isConvexChart :
    Dense (f ⁻¹' openChamber (fun i : {i | ∃ y, α i (f y) ≠ 0} ↦ α i) x₀) :=
  dense_closure.1 (hPd.mono (subset_closure_preimage_openChamber hf hfC hx₀ hP hPd hloc))

include hf hfC hP hPd hloc in
/-- **The generic part of a locally convex map is preconnected.** Let `f` take values in the closed
chamber of `x₀`, with `α i ∘ f` continuous for every `i`. If every point of a dense preconnected
set `P` lies in a convexity chart of `f`, then the points mapped into the open chamber of `x₀` for
the forms `α i` not vanishing on the whole image of `f` form a preconnected set. If `α i x₀ ≠ 0`
for each of these forms, these are the points mapped off the hyperplanes `ker α i` of these forms;
otherwise the set is empty. -/
theorem isPreconnected_preimage_openChamber_of_isConvexChart :
    IsPreconnected (f ⁻¹' openChamber (fun i : {i | ∃ y, α i (f y) ≠ 0} ↦ α i) x₀) := by
  by_cases h₀ : ∀ i, (∃ y, α i (f y) ≠ 0) → α i x₀ ≠ 0
  swap
  · -- If some form not vanishing on the image vanishes at `x₀`, the open chamber is empty.
    push Not at h₀
    obtain ⟨i, hi, hi₀⟩ := h₀
    convert isPreconnected_empty
    exact eq_empty_of_forall_notMem fun y hy ↦
      apply_ne_zero_of_mem_openChamber_base (mem_preimage.1 hy) ⟨i, hi⟩ hi₀
  refine (hP.subset_closure subset_union_right fun x _ ↦ hPd x)
    |>.of_subset_closure_of_isPreconnected_inter subset_union_left
      (union_subset subset_closure (subset_closure_preimage_openChamber hf hfC h₀ hP hPd hloc)) ?_
  rintro x ⟨hx | hxP, hxA⟩
  · exact absurd hx hxA
  obtain ⟨U, hxU, hU⟩ := hloc x hxP
  exact ⟨U, hU.isOpen.mem_nhds hxU, hU.isPreconnected_inter_preimage_of_convex convex_openChamber⟩

end TauCeti
