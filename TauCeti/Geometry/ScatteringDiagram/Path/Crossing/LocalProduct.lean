/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
import Mathlib.Topology.Algebra.Module.Cardinality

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

/-- If an admissible segment crosses two walls at different times, it can be split
at an allowed vertex between those times, with fewer crossings on each piece. -/
theorem exists_subdivide_orderedCrossings_length_lt (e : x ⟶ y)
    {P Q : C.walls} {s t : ℝ} (hs : (P, s) ∈ crossings x y) (ht : (Q, t) ∈ crossings x y)
    (hst : s < t) :
    ∃ (r : ℝ) (z : WallComplement (fun P : C.walls => (P : Set V))) (e₁ : x ⟶ z) (e₂ : z ⟶ y),
      r ∈ Ioo s t ∧ z.val = AffineMap.lineMap x.val y.val r ∧
        (C.orderedCrossings e₁).length < (C.orderedCrossings e).length ∧
        (C.orderedCrossings e₂).length < (C.orderedCrossings e).length := by
  let T := Prod.snd '' crossings x y
  have hd : Dense Tᶜ := (e.down.finite_crossings.image Prod.snd).countable.dense_compl ℝ
  obtain ⟨r, hrT, hr⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hst)
  have hrI : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨(mem_Ioo_of_mem_crossings hs).1.trans hr.1, hr.2.trans (mem_Ioo_of_mem_crossings ht).2⟩
  let z : WallComplement (fun P : C.walls => (P : Set V)) :=
    ⟨AffineMap.lineMap x.val y.val r, fun W hW =>
      hrT ⟨(W, r), (mem_crossings x y W r).mpr ⟨Ioo_subset_Icc_self hrI, hW⟩, rfl⟩⟩
  let e₁ : x ⟶ z := ⟨e.down.subdivide_left ⟨hrI.1, hrI.2.le⟩ rfl⟩
  let e₂ : z ⟶ y := ⟨e.down.subdivide_right ⟨hrI.1.le, hrI.2⟩ rfl⟩
  have hs₁ : (P, s / r) ∈ C.orderedCrossings e₁ := by
    rw [C.mem_orderedCrossings, mem_crossings_subdivide_left rfl ⟨hrI.1, hrI.2.le⟩]
    exact ⟨by simpa only [div_mul_cancel₀ _ hrI.1.ne'] using hs,
      (div_le_one hrI.1).mpr hr.1.le⟩
  have ht₂ : (Q, (t - r) / (1 - r)) ∈ C.orderedCrossings e₂ := by
    have hr' : 0 < 1 - r := sub_pos.mpr hrI.2
    have htime : 1 - (1 - (t - r) / (1 - r)) * (1 - r) = t := by
      field_simp [hr'.ne']
      ring
    rw [C.mem_orderedCrossings, mem_crossings_subdivide_right rfl ⟨hrI.1.le, hrI.2⟩, htime]
    exact ⟨ht, div_nonneg (sub_nonneg.mpr hr.2.le) hr'.le⟩
  have hlen : (C.orderedCrossings e).length =
      (C.orderedCrossings e₁).length + (C.orderedCrossings e₂).length := by
    rw [C.orderedCrossings_subdivide e e₁ e₂ hrI rfl, List.length_append, List.length_map,
      List.length_map]
  have hl₁ := List.length_pos_of_mem hs₁
  have hl₂ := List.length_pos_of_mem ht₂
  exact ⟨r, z, e₁, e₂, hr, rfl, by omega, by omega⟩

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
  obtain ⟨a, ha₀, ha⟩ := exists_between (lt_min hδ (lt_min htI.1 (sub_pos.mpr htI.2)))
  have haδ := ha.trans_le (min_le_left _ _)
  have hat := (ha.trans_le (min_le_right _ _)).le
  have hs : t - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [min_le_left t (1 - t)], by linarith [htI.2]⟩
  have hr : t + a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [htI.1], by linarith [min_le_right t (1 - t)]⟩
  have hoff {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hne : r ≠ t) (Q : C.walls) :
      γ r ∉ (Q : Set V) := fun hQ =>
    hne (congrArg Prod.snd (htime (Q, r) ((mem_crossings x y Q r).mpr ⟨hr, hQ⟩)))
  let u : WallComplement (fun P : C.walls => (P : Set V)) := ⟨γ (t - a), hoff hs (by linarith)⟩
  let v : WallComplement (fun P : C.walls => (P : Set V)) := ⟨γ (t + a), hoff hr (by linarith)⟩
  have hmid : (P, (1 / 2 : ℝ)) ∈ crossings u v := by
    have hparam : t - a + 1 / 2 * (t + a - (t - a)) = t := by ring
    rw [mem_crossings_subsegment hs hr rfl rfl, hparam]
    exact ⟨⟨by norm_num, by norm_num⟩, ht⟩
  have hu : u.val ∈ Metric.ball (γ t) ε := hnear _ (by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith)
  have hv : v.val ∈ Metric.ball (γ t) ε := hnear _ (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith)
  have hvelocity : v.val - u.val = (2 * a) • (y.val - x.val) := by
    simp only [u, v, γ, AffineMap.lineMap_apply_module']
    module
  have hletter : C.crossingLetter ν u v P = C.crossingLetter ν x y P := by
    simp only [crossingLetter_def, hvelocity, map_smul, smul_eq_mul,
      mul_pos_iff_of_pos_left (by positivity : 0 < 2 * a)]
  have hsingle : (Prod.snd '' crossings x y).Subsingleton := by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    rw [htime b hb, htime c hc]
  obtain ⟨hFu, hFv⟩ :=
    apply_eq_lineMap_of_subsingleton hF hsingle ht ha₀ (hat.trans (min_le_left _ _))
      (hat.trans (min_le_right _ _))
  simpa only [hletter, hFu, hFv, segmentCrossingWord_def, he, List.reverse_singleton,
    List.map_singleton, List.prod_singleton, u, v, γ] using hloc u v hu hv ⟨_, hmid⟩

include hF hcross in
/-- The evaluated word of an admissible segment is the target value times the inverse source
value if the function is locally constant off the walls and has the prescribed jump at every
short crossing near a regular wall point. -/
theorem lift_segmentCrossingWord_eq_mul_inv_of_local (e : x ⟶ y) :
    FreeGroup.lift label (C.segmentCrossingWord ν e) = F y.val * (F x.val)⁻¹ := by
  generalize hn : (C.orderedCrossings e).length = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    cases hc : C.orderedCrossings e with
    | nil =>
      have hnone : crossings x y = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        simpa only [hc, List.not_mem_nil] using (C.mem_orderedCrossings e a).mpr ha
      rw [C.segmentCrossingWord_eq_one_of_crossings_eq_empty ν e hnone, map_one,
        apply_eq_of_crossings_eq_empty hF hnone, mul_inv_cancel]
    | cons a l =>
      obtain ⟨P, s⟩ := a
      cases l with
      | nil => exact C.lift_segmentCrossingWord_eq_mul_inv_of_singleton ν label hF hcross e hc
      | cons b l =>
        obtain ⟨Q, t⟩ := b
        have hst : s < t := by
          have hp := C.pairwise_orderedCrossings e
          rw [hc, List.pairwise_cons] at hp
          exact hp.1 _ List.mem_cons_self
        have hs : (P, s) ∈ crossings x y := (C.mem_orderedCrossings e _).mp (by simp [hc])
        have ht : (Q, t) ∈ crossings x y := (C.mem_orderedCrossings e _).mp (by simp [hc])
        obtain ⟨r, z, e₁, e₂, hr, hz, hl, hr'⟩ :=
          C.exists_subdivide_orderedCrossings_length_lt e hs ht hst
        have hrI : r ∈ Icc (0 : ℝ) 1 :=
          ⟨((mem_Ioo_of_mem_crossings hs).1.trans hr.1).le,
            (hr.2.trans (mem_Ioo_of_mem_crossings ht).2).le⟩
        rw [C.segmentCrossingWord_subdivide ν e e₁ e₂ hrI hz, map_mul,
          ih _ (hn ▸ hl) e₁ rfl, ih _ (hn ▸ hr') e₂ rfl]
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
