/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Isolation
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.SingleCrossing
import TauCeti.Combinatorics.Quiver.Vertices

/-!
# Path products from local crossing formulas

A group-valued function locally constant off the walls of a finite polyhedral complex computes
the path product as the target value times the inverse source value if it satisfies this
formula at short crossings of regular wall points. In Kontsevich–Soibelman reconstruction,
the function is the negative factor of the element being reconstructed.

Adapted from `Mei/Geometry/ScatteringDiagram/LocalProduct.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Claude.
See also Tom Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*,
[arXiv:1603.00416](https://arxiv.org/abs/1603.00416), §3.4.
-/

public section

open Set Filter Topology
open TauCeti.WallComplement

namespace TauCeti.FinitePolyhedralComplex

variable {N V G : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)
  {x y : WallComplement (fun P : C.walls => (P : Set V))}

variable (p : AdmissiblePLPath x y)
variable [Group G] (ν : C.walls → V →ₗ[ℝ] ℝ) (label : C.walls → G) {F : V → G}
  (hF : ∀ θ, (∀ P : C.walls, θ ∉ (P : Set V)) → ∀ᶠ φ in 𝓝 θ, F φ = F θ)
  (hcross : ∀ (P : C.walls) (θ : V), θ ∈ (P : Set V) →
    θ ∉ singularSupport (fun Q : C.walls => (Q : Set V)) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (u v : WallComplement (fun Q : C.walls => (Q : Set V))),
      u.val ∈ Metric.ball θ ε → v.val ∈ Metric.ball θ ε →
      (∃ t, (P, t) ∈ crossings u v) →
      FreeGroup.lift label (C.crossingLetter ν u v P) = F v.val * (F u.val)⁻¹)

include hF hcross in
private theorem lift_segmentCrossingWord_eq_mul_inv_of_singleton (e : x ⟶ y)
    {P : C.walls} {t : ℝ} (he : C.orderedCrossings e = [(P, t)]) :
    FreeGroup.lift label (C.segmentCrossingWord ν e) = F y.val * (F x.val)⁻¹ := by
  have htime (a : C.walls × ℝ) (ha : a ∈ crossings x y) : a = (P, t) := by
    simpa only [he, List.mem_singleton] using (C.mem_orderedCrossings e a).mpr ha
  have ht : (P, t) ∈ crossings x y := (C.mem_orderedCrossings e _).mp (by simp [he])
  have htI := mem_Ioo_of_mem_crossings ht
  let γ : ℝ →ᵃ[ℝ] V := AffineMap.lineMap x.val y.val
  obtain ⟨ε, hε, hloc⟩ := hcross P (γ t) ((mem_crossings x y P t).mp ht).2
    (e.down.regular t (Ioo_subset_Icc_self htI))
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuous_iff.mp
    (AffineMap.lineMap_continuous (p := x.val) (q := y.val)) t ε hε
  have ht' := (mem_orderedCrossingTimes e t).mpr ⟨P, ht⟩
  obtain ⟨a, ha, u, v, e', hu, hv, he'⟩ :=
    exists_segmentCrossingEvents_eq_singleton ν e ht'
      (lt_min hδ (lt_min htI.1 (sub_pos.mpr htI.2)))
  have haδ := ha.2.trans_le (min_le_left _ _)
  have hat := (ha.2.trans_le (min_le_right _ _)).le
  have hu' : u.val ∈ Metric.ball (γ t) ε := hu ▸ hnear _ (by
    rw [Real.dist_eq, abs_of_nonpos (by linarith [ha.1])]
    linarith)
  have hv' : v.val ∈ Metric.ball (γ t) ε := hv ▸ hnear _ (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ha.1])]
    linarith)
  have hm : signedCrossingEvent ν x y t ∈ segmentCrossingEvents ν e' := by simp [he']
  rw [segmentCrossingEvents_def] at hm
  obtain ⟨s, -, hs⟩ := List.mem_map.mp hm
  rw [C.signedCrossingEvent_eq_singleton ν e ht] at hs
  have hm' := (mem_signedCrossingEvent ν u v s P _).mp (hs.symm ▸ Finset.mem_singleton_self _)
  have hletter : C.crossingLetter ν u v P = C.crossingLetter ν x y P := by
    rw [crossingLetter_eq_zpow, crossingLetter_eq_zpow, ← hm'.2]
  have hsingle : (Prod.snd '' crossings x y).Subsingleton := by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    rw [htime b hb, htime c hc]
  obtain ⟨hFu, hFv⟩ :=
    apply_eq_lineMap_of_subsingleton hF hsingle ht ha.1 (hat.trans (min_le_left _ _))
      (hat.trans (min_le_right _ _))
  simpa only [hletter, hu, hv, hFu, hFv, segmentCrossingWord_def, he, List.reverse_singleton,
    List.map_singleton, List.prod_singleton] using hloc u v hu' hv' ⟨s, hm'.1⟩

include hF hcross in
/-- The evaluated word of an admissible segment is the target value times the inverse source
value if the function is locally constant off the walls and has the prescribed jump at every
short crossing near a regular wall point. -/
theorem lift_segmentCrossingWord_eq_mul_inv_of_local (e : x ⟶ y) :
    FreeGroup.lift label (C.segmentCrossingWord ν e) = F y.val * (F x.val)⁻¹ := by
  obtain ⟨q, hq, hsmall⟩ := C.exists_segment_subdivision_subsingleton_crossings e
  rw [← Quiver.Path.crossingWord_toPath, ← hq.crossingWord_eq ν]
  clear hq e
  induction q with
  | nil => simp
  | @cons u v q f ih =>
    rw [← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.isChain_vertices_comp,
      Quiver.Path.vertices_toPath, List.isChain_pair] at hsmall
    have hf : FreeGroup.lift label (C.segmentCrossingWord ν f) = F v.val * (F u.val)⁻¹ := by
      obtain hnone | ⟨⟨P, t⟩, hsingle⟩ := hsmall.2.eq_empty_or_singleton
      · rw [C.segmentCrossingWord_eq_one_of_crossings_eq_empty ν f hnone, map_one,
          apply_eq_of_crossings_eq_empty hF hnone, mul_inv_cancel]
      · apply C.lift_segmentCrossingWord_eq_mul_inv_of_singleton ν label hF hcross f
        exact (C.orderedCrossings_eq_iff f [(P, t)]).mpr
          ⟨by simp, by simp [hsingle]⟩
    rw [Quiver.Path.crossingWord_cons, map_mul, hf, ih hsmall.1]
    group

variable {C} in
include hF hcross in
/-- Local signed crossing formulas determine the product of every admissible polygonal path
as the target value times the inverse source value. This gives endpoint independence. -/
theorem _root_.Quiver.Path.lift_crossingWord_eq_mul_inv_of_local :
    FreeGroup.lift label (p.crossingWord ν) = F y.val * (F x.val)⁻¹ := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Quiver.Path.crossingWord_cons, map_mul, ih,
      C.lift_segmentCrossingWord_eq_mul_inv_of_local ν label hF hcross e]
    group

end TauCeti.FinitePolyhedralComplex
