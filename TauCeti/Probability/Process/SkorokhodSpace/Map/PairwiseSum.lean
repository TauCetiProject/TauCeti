/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Convergence.Local
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRightLim
import TauCeti.Topology.Separation.Hausdorff

/-!
# Càdlàg paths tested on their coordinates and on pairwise sums of coordinates

Let the topology of `E` be induced by a family of maps `f i : E → G`, `i : ι`, that is, by the map
`e ↦ (f i e)ᵢ` into the product. The main examples are `E = ι → ℝ`, with a distance inducing the
product topology, and its coordinates. If the paths `f i ∘ x` converge for the J1 topology, the
paths `x` need not converge: two coordinates may jump at slightly different times, while their
limits jump at the same time. This cannot happen if the paths `(f i + f j) ∘ x`, `i ≠ j`, converge
too, since the sum of two such coordinates would make two jumps close to each other. So the J1
topology on the paths in `E` can be tested on the coordinates and on their pairwise sums:

* `Topology.IsInducing.tendsto_cadlag_iff_cadlagMap_add`: paths converge to a given path `y` if and
  only if their images under the `f i` and the `f i + f j` converge to the images of `y`.

If moreover the image of `E` in the product is closed, these maps also detect the existence of
limits, compactness and tightness:

* `Topology.IsInducing.exists_tendsto_cadlag_of_cadlagMap_add`: if the images of a family of paths
  converge along a nontrivial filter, then so does the family.
* `Topology.IsInducing.isCompact_closure_cadlag_iff_cadlagMap_add`: a set of paths is relatively
  compact if and only if its images are.
* `Topology.IsInducing.isTightMeasureSet_cadlag_iff_cadlagMap_add`: for countable `ι`, a set of laws
  of paths is tight if and only if its images are. Applied to the paths `g ∘ x`, this is
  `Topology.IsInducing.isTightMeasureSet_map_cadlagMap_iff_cadlagMap_add`.

In particular, a criterion that gives tightness of the laws of the real paths `h ∘ x` for all `h` in
a set of continuous functions stable under addition gives tightness of the laws of the vector-valued
paths `(h₁, …, h_k) ∘ x`, and also of the paths `(h₁, h₂, …) ∘ x` in `ℕ → ℝ`.

The values are taken in an extended metric space `G` with a continuous cancellative addition, such
as a normed group or `ℝ≥0`. Cancellation is needed to see the two jumps in the sum.

## References

* F. Coquet, J. Mémin and L. Słomiński, *On weak convergence of filtrations*, Séminaire de
  Probabilités XXXV, Lecture Notes in Mathematics 1755, Springer, 2001, pp. 306–328, Lemma 1, for
  convergence in `D(ℝ^k)` tested on the coordinates and on the partial sums of the coordinates,
  instead of the pairwise sums.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter VI, Proposition 2.2, for joint convergence through common jump times.
-/

public section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped NNReal

namespace Topology.IsInducing

variable {α E G ι : Type*} [PseudoEMetricSpace E] [EMetricSpace G] [Add G] [ContinuousAdd G]
  {f : ι → E → G} {l : Filter α} {x : α → Cadlag E}

/-- If the images of paths under continuous maps `g`, `h` and `g + h` converge along a nontrivial
filter, then the third limit is the sum of the first two. -/
private theorem _root_.Filter.Tendsto.coe_cadlag_eq_add [l.NeBot] {g h : E → G} {u v w : Cadlag G}
    (hu : Tendsto (fun a ↦ Cadlag.map g (x a)) l (𝓝 u))
    (hv : Tendsto (fun a ↦ Cadlag.map h (x a)) l (𝓝 v))
    (hw : Tendsto (fun a ↦ Cadlag.map (g + h) (x a)) l (𝓝 w)) (hg : Continuous g)
    (hh : Continuous h) : ⇑w = u + v :=
  funext <| hu.cadlag_apply_eq_of_eventually hv hw continuous_add fun t ↦
    .of_forall fun a ↦ congrFun ((x a).coe_map_add hg hh) t

/-- The jump times of the coordinates `f i ∘ x a` near a time `t` can be chosen independently of
`i`. -/
private theorem exists_forall_tendstoJump [IsCancelAdd G] [l.NeBot] (hf : ∀ i, Continuous (f i))
    {w : ι → Cadlag G} {z : ι → ι → Cadlag G}
    (hw : ∀ i, Tendsto (fun a ↦ Cadlag.map (f i) (x a)) l (𝓝 (w i)))
    (hz : Pairwise fun i j ↦
      Tendsto (fun a ↦ Cadlag.map (f i + f j) (x a)) l (𝓝 (z i j))) (t : ℝ≥0) :
    ∃ s : α → ℝ≥0, Tendsto s l (𝓝 t) ∧
      ∀ i, TendstoJump (fun a u ↦ f i (x a u)) l s t (leftLim (w i) t) (w i t) := by
  have hlim (i : ι) := Cadlag.tendsto_iff_forall_exists_tendstoJump.1 (hw i) t
  simp only [Cadlag.coe_map _ (hf _), comp_def] at hlim
  choose s hs using hlim
  by_cases h : ∃ i, leftLim (w i) t ≠ w i t
  swap
  · push Not at h
    refine ⟨fun _ ↦ t, tendsto_const_nhds, fun j ↦ ?_⟩
    have hj := hs j
    rw [h j, tendstoJump_self_iff] at hj ⊢
    exact ⟨tendsto_const_nhds, hj.2⟩
  -- Use the jump times of a coordinate whose limit does jump at `t`.
  obtain ⟨i, hi⟩ := h
  refine ⟨s i, (hs i).tendsto_time, fun j ↦ ?_⟩
  have hj := hs j
  by_cases hjt : leftLim (w j) t = w j t
  · rw [hjt, tendstoJump_self_iff] at hj ⊢
    exact ⟨(hs i).tendsto_time, hj.2⟩
  rcases eq_or_ne i j with rfl | hij
  · exact hs i
  have hc : Continuous (f i + f j) := (hf i).add (hf j)
  have hsum := (hw i).coe_cadlag_eq_add (hw j) (hz hij) (hf i) (hf j)
  obtain ⟨r, hr⟩ := Cadlag.tendsto_iff_forall_exists_tendstoJump.1 (hz hij) t
  have hleft : leftLim (⇑(w i) + ⇑(w j)) t = leftLim (w i) t + leftLim (w j) t :=
    leftLim_add ((w i).isCadlag.tendsto_nhdsLT t) ((w j).isCadlag.tendsto_nhdsLT t)
  simp only [Cadlag.coe_map _ hc, comp_def, hsum, hleft, Pi.add_apply] at hr
  exact hj.congr_time ((hs i).eventuallyEq_of_add hj hr hi hjt).symm

/-- **J1 convergence through coordinates and their pairwise sums.** If the maps `f i` induce the
topology of `E`, paths in `E` converge to a path `y` in the J1 topology if and only if their images
under every `f i`, and under every `f i + f j` with `i ≠ j`, converge to the corresponding images of
`y`. That the images converge to some paths does not suffice in general: see
`Topology.IsInducing.exists_tendsto_cadlag_of_cadlagMap_add`, where the image of `E` in the product
is closed. -/
theorem tendsto_cadlag_iff_cadlagMap_add [IsCancelAdd G] (hf : IsInducing fun e i ↦ f i e)
    {y : Cadlag E} :
    Tendsto x l (𝓝 y) ↔
      (∀ i, Tendsto (fun a ↦ Cadlag.map (f i) (x a)) l (𝓝 (Cadlag.map (f i) y))) ∧
      Pairwise fun i j ↦ Tendsto (fun a ↦ Cadlag.map (f i + f j) (x a)) l
        (𝓝 (Cadlag.map (f i + f j) y)) := by
  have hfc : ∀ i, Continuous (f i) := continuous_pi_iff.1 hf.continuous
  refine ⟨fun h ↦ ⟨fun i ↦ ((hfc i).cadlagMap.tendsto y).comp h,
    fun i j _ ↦ (((hfc i).add (hfc j)).cadlagMap.tendsto y).comp h⟩, fun ⟨hw, hz⟩ ↦ ?_⟩
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  refine Cadlag.tendsto_iff_forall_exists_tendstoJump.2 fun t ↦ ?_
  obtain ⟨s, hs, hsj⟩ := exists_forall_tendstoJump hfc hw hz t
  refine ⟨s, hf.tendstoJump_iff.1 (tendstoJump_pi_iff.2 ⟨hs, fun i ↦ ?_⟩)⟩
  have hleft := (hfc i).continuousAt.leftLim_comp (y.isCadlag.tendsto_nhdsLT t)
  simpa only [Cadlag.coe_map _ (hfc i), hleft, comp_apply] using hsj i

/-- **Existence of a J1 limit through coordinates and their pairwise sums.** Suppose that the maps
`f i` induce the topology of `E` and that the image of `E` in the product is closed. If the images
of paths `x` under every `f i`, and under every `f i + f j` with `i ≠ j`, converge along a
nontrivial filter, then the paths `x` converge. The limits are not assumed to be compatible. -/
theorem exists_tendsto_cadlag_of_cadlagMap_add [IsCancelAdd G] [l.NeBot]
    (hf : IsInducing fun e i ↦ f i e) (hc : IsClosed (range fun e i ↦ f i e))
    {w : ι → Cadlag G} {z : ι → ι → Cadlag G}
    (hw : ∀ i, Tendsto (fun a ↦ Cadlag.map (f i) (x a)) l (𝓝 (w i)))
    (hz : Pairwise fun i j ↦
      Tendsto (fun a ↦ Cadlag.map (f i + f j) (x a)) l (𝓝 (z i j))) :
    ∃ y, Tendsto x l (𝓝 y) := by
  have hfc : ∀ i, Continuous (f i) := continuous_pi_iff.1 hf.continuous
  -- At the common jump times near `t`, the coordinates of the paths tend to the `w i t`.
  have hmem (t : ℝ≥0) : (fun i ↦ w i t) ∈ range fun e i ↦ f i e := by
    obtain ⟨s, hs, hsj⟩ := exists_forall_tendstoJump hfc hw hz t
    exact hc.mem_of_tendsto
      (tendsto_pi_nhds.2 fun i ↦ (hsj i).tendsto_apply_of_le hs (.of_forall fun _ ↦ le_rfl))
      (.of_forall fun _ ↦ mem_range_self _)
  choose y hy using hmem
  have hfy : (fun e i ↦ f i e) ∘ y = fun t i ↦ w i t := funext hy
  have hyc : IsCadlag y := by
    refine (hf.isCadlag_comp_iff hc).1 (isCadlag_iff_forall.2 fun t ↦ ?_)
    choose b hb using fun i ↦ (w i).isCadlag.tendsto_nhdsLT t
    rw [hfy]
    exact ⟨continuousWithinAt_pi.2 fun i ↦ (w i).isCadlag.isRightContinuous t,
      b, tendsto_pi_nhds.2 hb⟩
  have hwy (i : ι) : Cadlag.map (f i) ⟨y, hyc⟩ = w i :=
    Cadlag.ext fun t ↦ by rw [Cadlag.map_apply _ (hfc i), Cadlag.coe_mk]; exact congrFun (hy t) i
  have hsum {i j : ι} (hij : i ≠ j) : Cadlag.map (f i + f j) ⟨y, hyc⟩ = z i j := by
    refine DFunLike.coe_injective ?_
    rw [Cadlag.coe_map_add _ (hfc i) (hfc j), hwy i, hwy j]
    exact ((hw i).coe_cadlag_eq_add (hw j) (hz hij) (hfc i) (hfc j)).symm
  exact ⟨⟨y, hyc⟩, hf.tendsto_cadlag_iff_cadlagMap_add.2
    ⟨by simpa only [hwy] using hw, fun i j hij ↦ by simpa only [hsum hij] using hz hij⟩⟩

/-- **Relative compactness of sets of càdlàg paths through coordinates and their pairwise sums.**
Suppose that the maps `f i` induce the topology of `E` and that the image of `E` in the product is
closed. A set of paths in `E` is relatively compact for the J1 topology if and only if its images
under every `f i`, and under every `f i + f j` with `i ≠ j`, are. -/
theorem isCompact_closure_cadlag_iff_cadlagMap_add [IsCancelAdd G]
    (hf : IsInducing fun e i ↦ f i e) (hc : IsClosed (range fun e i ↦ f i e)) {A : Set (Cadlag E)} :
    IsCompact (closure A) ↔ (∀ i, IsCompact (closure (Cadlag.map (f i) '' A))) ∧
      Pairwise fun i j ↦ IsCompact (closure (Cadlag.map (f i + f j) '' A)) := by
  have hfc : ∀ i, Continuous (f i) := continuous_pi_iff.1 hf.continuous
  refine ⟨fun h ↦ ⟨fun i ↦ h.closure_image (hfc i).cadlagMap.continuousOn,
      fun i j _ ↦ h.closure_image ((hfc i).add (hfc j)).cadlagMap.continuousOn⟩,
    fun ⟨hw, hz⟩ ↦ isCompact_iff_ultrafilter_le_nhds'.2 fun U hU ↦ ?_⟩
  -- Along an ultrafilter on `closure A`, the images of the paths converge.
  have hlim {g : E → G} (hg : Continuous g) (h : IsCompact (closure (Cadlag.map g '' A))) :
      ∃ w, Tendsto (Cadlag.map g) U (𝓝 w) := by
    have hUg : Cadlag.map g ⁻¹' closure (Cadlag.map g '' A) ∈ U :=
      mem_of_superset hU (closure_subset_preimage_closure_image hg.cadlagMap)
    exact (h.ultrafilter_le_nhds' (U.map _) hUg).imp fun _ ↦ And.right
  choose w hw using fun i ↦ hlim (hfc i) (hw i)
  have hz' (i j : ι) : ∃ v, i ≠ j → Tendsto (Cadlag.map (f i + f j)) U (𝓝 v) := by
    by_cases hij : i = j
    · exact ⟨w i, fun h ↦ (h hij).elim⟩
    · exact (hlim ((hfc i).add (hfc j)) (hz hij)).imp fun _ hv _ ↦ hv
  choose z hz using hz'
  obtain ⟨y, hy⟩ := hf.exists_tendsto_cadlag_of_cadlagMap_add hc (x := id) hw fun i j ↦ hz i j
  exact ⟨y, isClosed_closure.mem_of_tendsto hy hU, hy⟩

/-- **Tightness of laws of càdlàg paths through coordinates and their pairwise sums.** Suppose that
countably many maps `f i` induce the topology of `E` and that the image of `E` in the product is
closed, for instance that `E` is a finite product and the `f i` are its coordinates. A set of
measures on the càdlàg paths in `E` is tight for the J1 topology if and only if its images under
`x ↦ f i ∘ x` for every `i`, and under `x ↦ (f i + f j) ∘ x` for every `i ≠ j`, are. -/
theorem isTightMeasureSet_cadlag_iff_cadlagMap_add [IsCancelAdd G] [Countable ι]
    (hf : IsInducing fun e i ↦ f i e) (hc : IsClosed (range fun e i ↦ f i e))
    {S : Set (Measure (Cadlag E))} :
    IsTightMeasureSet S ↔ (∀ i, IsTightMeasureSet (Measure.map (Cadlag.map (f i)) '' S)) ∧
      Pairwise fun i j ↦
        IsTightMeasureSet (Measure.map (Cadlag.map (f i + f j)) '' S) := by
  have hfc : ∀ i, Continuous (f i) := continuous_pi_iff.1 hf.continuous
  refine ⟨fun h ↦ ⟨fun i ↦ h.map (hfc i).cadlagMap,
    fun i j _ ↦ h.map ((hfc i).add (hfc j)).cadlagMap⟩, fun ⟨hw, hz⟩ ↦ ?_⟩
  let g : ι ⊕ {p : ι × ι // p.1 ≠ p.2} → E → G :=
    Sum.elim f fun p ↦ f p.val.1 + f p.val.2
  have hg (k) : Continuous (g k) := Sum.rec hfc (fun p ↦ (hfc p.val.1).add (hfc p.val.2)) k
  refine isTightMeasureSet_of_forall_map (g := fun k ↦ Cadlag.map (g k))
    (fun k _ _ ↦ (hg k).cadlagMap.aemeasurable) (fun K hK ↦ ?_)
    (Sum.rec hw fun p ↦ hz p.property)
  have hsub (k) : Cadlag.map (g k) '' (⋂ k, Cadlag.map (g k) ⁻¹' K k) ⊆ K k :=
    image_subset_iff.2 (iInter_subset _ k)
  exact ⟨_, (hf.isCompact_closure_cadlag_iff_cadlagMap_add hc).2
    ⟨fun i ↦ (hK (.inl i)).closure_of_subset (hsub (.inl i)),
      fun i j hij ↦ (hK (.inr ⟨(i, j), hij⟩)).closure_of_subset (hsub (.inr ⟨(i, j), hij⟩))⟩,
    subset_closure⟩

/-- **Tightness of laws of images of càdlàg paths through coordinates and their pairwise sums.**
Suppose that countably many maps `f i` induce the topology of `E`, that the image of `E` in the
product is closed, and that `g : F → E` is continuous. For a set `S` of measures on the càdlàg paths
`x` in `F`, the laws of the paths `g ∘ x` are tight if and only if those of the paths `f i ∘ g ∘ x`
for every `i`, and of their sums for every `i ≠ j`, are. For `E = ι → G` and its coordinates, this
says when the laws of `(g i ∘ x)ᵢ` are tight. -/
theorem isTightMeasureSet_map_cadlagMap_iff_cadlagMap_add [IsCancelAdd G] [Countable ι]
    (hf : IsInducing fun e i ↦ f i e) (hc : IsClosed (range fun e i ↦ f i e)) {F : Type*}
    [PseudoEMetricSpace F] {g : F → E} (hg : Continuous g) {S : Set (Measure (Cadlag F))} :
    IsTightMeasureSet (Measure.map (Cadlag.map g) '' S) ↔
      (∀ i, IsTightMeasureSet (Measure.map (Cadlag.map (f i ∘ g)) '' S)) ∧
      Pairwise fun i j ↦
        IsTightMeasureSet (Measure.map (Cadlag.map (f i ∘ g + f j ∘ g)) '' S) := by
  have hfc : ∀ i, Continuous (f i) := continuous_pi_iff.1 hf.continuous
  have key {h : E → G} (hh : Continuous h) :
      Measure.map (Cadlag.map h) '' (Measure.map (Cadlag.map g) '' S) =
        Measure.map (Cadlag.map (h ∘ g)) '' S := by
    simp only [image_image, Measure.map_map hh.cadlagMap.measurable hg.cadlagMap.measurable,
      comp_def (Cadlag.map h), Cadlag.map_map _ _ hg]
  simp only [hf.isTightMeasureSet_cadlag_iff_cadlagMap_add hc, key (hfc _),
    key ((hfc _).add (hfc _)), Pi.add_comp]

end Topology.IsInducing
