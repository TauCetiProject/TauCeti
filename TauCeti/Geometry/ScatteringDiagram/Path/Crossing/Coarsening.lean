/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Subdivision
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Crossing words under subdivision of the wall complex

On a polygonal path admissible for both complexes, the ordered crossings of the coarser
complex are obtained by keeping the crossings whose fine walls lie in coarse walls, with
unchanged times. The induced map of free groups inverts a generator when the two
coorientations disagree and sends walls with no coarse wall to the identity.
The ordered path product is preserved when a fine wall inherits the label of its containing
wall, inverted if their coorientations disagree, and walls with no coarse wall carry the
identity. The label group may be noncommutative.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/Subdivision.lean` and
`Mei/Geometry/ScatteringDiagram/Refinement/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Claude.
The path-product comparison is the equivalence on common paths in
[Bridgeland, §2](https://arxiv.org/abs/1603.00416v4).
-/

public section

open Set TauCeti

noncomputable section

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {C D : FinitePolyhedralComplex h}

variable (C D) in
/-- Sends a fine wall generator to the containing wall, with inversion for disagreeing
coorientations, and to the identity when no wall contains it. -/
def wallCoarsening (ν : C.walls → V →ₗ[ℝ] ℝ) (μ : D.walls → V →ₗ[ℝ] ℝ) :
    FreeGroup C.walls →* FreeGroup D.walls := by
  classical
  exact FreeGroup.lift fun Q => match D.containingWall Q with
    | none => 1
    | some P => if ∃ c : ℝ, 0 < c ∧ ν Q = c • μ P then FreeGroup.of P else (FreeGroup.of P)⁻¹

variable (ν : C.walls → V →ₗ[ℝ] ℝ) (μ : D.walls → V →ₗ[ℝ] ℝ)

open scoped Classical in
/-- A fine wall inside a coarse wall maps to its generator or its inverse, according
to whether the normal is positively proportional. -/
theorem wallCoarsening_of_of_subset {Q : C.walls} {P : D.walls} (hQP : (Q : Set V) ⊆ P) :
    C.wallCoarsening D ν μ (FreeGroup.of Q) =
      if ∃ c : ℝ, 0 < c ∧ ν Q = c • μ P then FreeGroup.of P else (FreeGroup.of P)⁻¹ := by
  simp only [wallCoarsening, FreeGroup.lift_apply_of, containingWall_eq_some.mpr hQP]

/-- A wall contained in no coarse wall maps to the identity. -/
@[simp]
theorem wallCoarsening_of_of_forall_not_subset {Q : C.walls}
    (hQ : ∀ P : D.walls, ¬ (Q : Set V) ⊆ P) :
    C.wallCoarsening D ν μ (FreeGroup.of Q) = 1 := by
  simp only [wallCoarsening, FreeGroup.lift_apply_of, containingWall_eq_none.mpr hQ]

private theorem map_containingWall_eq_some {a : C.walls × ℝ} {b : D.walls × ℝ} :
    (D.containingWall a.1).map (·, a.2) = some b ↔ (a.1 : Set V) ⊆ b.1 ∧ a.2 = b.2 := by
  rcases b with ⟨P, t⟩
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, containingWall_eq_some]
  exact ⟨fun ⟨_, hQ, hQP, ht⟩ => ⟨hQP ▸ hQ, ht⟩, fun ⟨hP, ht⟩ => ⟨P, hP, rfl, ht⟩⟩

variable {x y : WallComplement (fun P : C.walls => (P : Set V))}
  {x' y' : WallComplement (fun P : D.walls => (P : Set V))}

/-- For a common admissible segment, replacing each crossed fine wall by its containing
coarse wall, when present, gives the coarse crossing list with the same times. -/
theorem orderedCrossings_coarsen (hCD : C.IsSubdivision D) (e : x ⟶ y) (e' : x' ⟶ y')
    (hx : x.val = x'.val) (hy : y.val = y'.val) :
    D.orderedCrossings e' = (C.orderedCrossings e).filterMap
      (fun a => (D.containingWall a.1).map (·, a.2)) := by
  refine C.orderedCrossings_eq_filterMap e e' _
    (fun _ _ hab => (map_containingWall_eq_some.mp hab).2) ?_
  rintro ⟨P, t⟩
  rw [WallComplement.mem_crossings, ← hx, ← hy]
  constructor
  · rintro ⟨⟨Q, u⟩, ha, hab⟩
    obtain ⟨hQP, rfl⟩ := map_containingWall_eq_some.mp hab
    obtain ⟨ht, htQ⟩ := (WallComplement.mem_crossings x y Q u).mp ha
    exact ⟨ht, hQP htQ⟩
  · rintro ⟨ht, hP⟩
    obtain ⟨Q, hQ, hQP, hxQ⟩ := hCD.exists_mem_cellsOfCodimension_subset P.property hP
    exact ⟨(⟨Q, hQ⟩, t), (WallComplement.mem_crossings x y _ t).mpr ⟨ht, hxQ⟩,
      map_containingWall_eq_some.mpr ⟨hQP, rfl⟩⟩

private theorem ker_eq_direction_of_le {Q : C.walls} {f : V →ₗ[ℝ] ℝ}
    (hf : LinearMap.ker f ≤ (affineSpan ℝ (Q : Set V)).direction) :
    LinearMap.ker f = (affineSpan ℝ (Q : Set V)).direction := by
  let := h.finiteDimensional
  have hdim := (mem_cellsOfCodimension.mp Q.property).2
  have hrange := (LinearMap.range f).finrank_le
  rw [Module.finrank_self] at hrange
  have hker := f.finrank_range_add_finrank_ker
  exact Submodule.eq_of_le_of_finrank_le hf (by omega)

private theorem wallCoarsening_crossingLetter {Q : C.walls} {P : D.walls}
    (hν : LinearMap.ker (ν Q) ≤ (affineSpan ℝ (Q : Set V)).direction)
    (hμ : LinearMap.ker (μ P) ≤ (affineSpan ℝ (P : Set V)).direction)
    (hQP : (Q : Set V) ⊆ P)
    (hx : x.val = x'.val) (hy : y.val = y'.val) (hv : ν Q (y.val - x.val) ≠ 0) :
    C.wallCoarsening D ν μ (C.crossingLetter ν x y Q) = D.crossingLetter μ x' y' P := by
  have hker : LinearMap.ker (μ P) = LinearMap.ker (ν Q) := by
    rw [ker_eq_direction_of_le hν, ker_eq_direction_of_le hμ,
      direction_eq_of_subset_of_mem_cellsOfCodimension Q.property P.property hQP]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (Module.Dual.mem_span_singleton_of_ker_le_ker hker.le)
  have heval : ν Q (y.val - x.val) = c * μ P (y.val - x.val) := by
    simp only [← hc, LinearMap.smul_apply, smul_eq_mul]
  have hmul := heval ▸ hv
  have hc0 := left_ne_zero_of_mul hmul
  have hμ0 := right_ne_zero_of_mul hmul
  have hpos : (∃ d : ℝ, 0 < d ∧ ν Q = d • μ P) ↔ 0 < c := by
    refine ⟨?_, fun hd => ⟨c, hd, hc.symm⟩⟩
    rintro ⟨d, hd, he⟩
    have hcd : c * μ P (y.val - x.val) = d * μ P (y.val - x.val) := by
      simpa only [LinearMap.smul_apply, smul_eq_mul] using
        congrArg (fun f : V →ₗ[ℝ] ℝ => f (y.val - x.val)) (hc.trans he)
    exact mul_right_cancel₀ hμ0 hcd ▸ hd
  rw [C.crossingLetter_eq_zpow, D.crossingLetter_eq_zpow, map_zpow,
    wallCoarsening_of_of_subset ν μ hQP, hpos, heval, ← hx, ← hy]
  exact ite_inv_zpow_ite_mul_pos hμ0 hc0 _

/-- Coarsening maps the crossing word of a common admissible segment to its coarse word. -/
theorem segmentCrossingWord_coarsen (hCD : C.IsSubdivision D)
    (hν : ∀ Q, LinearMap.ker (ν Q) ≤ (affineSpan ℝ (Q : Set V)).direction)
    (hμ : ∀ P, LinearMap.ker (μ P) ≤ (affineSpan ℝ (P : Set V)).direction)
    (e : x ⟶ y) (e' : x' ⟶ y') (hx : x.val = x'.val) (hy : y.val = y'.val) :
    D.segmentCrossingWord μ e' = C.wallCoarsening D ν μ (C.segmentCrossingWord ν e) := by
  rw [segmentCrossingWord_def, segmentCrossingWord_def, orderedCrossings_coarsen hCD e e' hx hy,
    ← List.filterMap_reverse, map_list_prod]
  -- Each fine crossing contributes a list of zero or one coarse letters.
  simp only [List.filterMap_eq_flatMap_toList, List.flatMap_def, List.map_flatten,
    List.prod_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply]
  cases hw : D.containingWall a.1 with
  | none =>
    have hQ := containingWall_eq_none.mp hw
    simp only [Option.map_none, Option.toList_none, List.map_nil, List.prod_nil,
      crossingLetter_eq_zpow, map_zpow, wallCoarsening_of_of_forall_not_subset ν μ hQ, one_zpow]
  | some P =>
    simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
      List.prod_singleton]
    exact (wallCoarsening_crossingLetter ν μ (hν a.1) (hμ P) (containingWall_eq_some.mp hw) hx hy
      (e.down.apply_sub_ne_zero_of_mem_crossings ((C.mem_orderedCrossings e a).mp
        (List.mem_reverse.mp ha)) (hν a.1))).symm

end TauCeti.FinitePolyhedralComplex

namespace Quiver.Path

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {C D : FinitePolyhedralComplex h}
  {x y : WallComplement (fun P : C.walls => (P : Set V))}
  {x' y' : WallComplement (fun P : D.walls => (P : Set V))}

/-- Coarsening maps the crossing word of a common admissible polygonal path to its coarse word. -/
theorem crossingWord_coarsen (hCD : C.IsSubdivision D) (ν : C.walls → V →ₗ[ℝ] ℝ)
    (μ : D.walls → V →ₗ[ℝ] ℝ)
    (hν : ∀ Q, LinearMap.ker (ν Q) ≤ (affineSpan ℝ (Q : Set V)).direction)
    (hμ : ∀ P, LinearMap.ker (μ P) ≤ (affineSpan ℝ (P : Set V)).direction)
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    q.crossingWord μ = C.wallCoarsening D ν μ (p.crossingWord ν) := by
  induction p generalizing x' y' with
  | nil =>
    cases q with
    | nil => simp
    | cons q e => simpa using congrArg List.length hpq
  | @cons z w p e ih =>
    cases q with
    | nil => simpa using congrArg List.length hpq
    | @cons z' w' q e' =>
      simp only [vertices_cons, List.concat_eq_append, List.map_append, List.map_cons,
        List.map_nil] at hpq
      obtain ⟨hpq, hw⟩ := List.append_singleton_inj.mp hpq
      have hz : z.val = z'.val := by
        have hlast := hpq
        rw [← p.dropLast_append_end_eq, ← q.dropLast_append_end_eq, List.map_append,
          List.map_append, List.map_singleton, List.map_singleton] at hlast
        exact (List.append_singleton_inj.mp hlast).2
      rw [crossingWord_cons, crossingWord_cons, map_mul, ih q hpq,
        FinitePolyhedralComplex.segmentCrossingWord_coarsen ν μ hCD hν hμ e e' hz
          hw]

open scoped Classical in
/-- Compatible subdivision preserves each path product. A fine wall in a coarse wall
inherits its label when their coorientations agree and its inverse when they oppose.
All other fine walls carry the identity. -/
theorem lift_crossingWord_eq_of_complex_subdivision {G : Type*} [Group G]
    (hCD : C.IsSubdivision D) (ν : C.walls → V →ₗ[ℝ] ℝ) (μ : D.walls → V →ₗ[ℝ] ℝ)
    (hν : ∀ Q, LinearMap.ker (ν Q) ≤ (affineSpan ℝ (Q : Set V)).direction)
    (hμ : ∀ P, LinearMap.ker (μ P) ≤ (affineSpan ℝ (P : Set V)).direction)
    (label : C.walls → G) (label' : D.walls → G)
    (hinherit : ∀ (Q : C.walls) (P : D.walls), (Q : Set V) ⊆ P →
      label Q = if ∃ c : ℝ, 0 < c ∧ ν Q = c • μ P then label' P else (label' P)⁻¹)
    (hnew : ∀ Q : C.walls, (∀ P : D.walls, ¬ (Q : Set V) ⊆ P) → label Q = 1)
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    FreeGroup.lift label (p.crossingWord ν) = FreeGroup.lift label' (q.crossingWord μ) := by
  rw [p.crossingWord_coarsen hCD ν μ hν hμ q hpq]
  symm
  apply FreeGroup.lift_unique ((FreeGroup.lift label').comp (C.wallCoarsening D ν μ))
  intro Q
  classical
  rw [MonoidHom.comp_apply]
  cases hw : D.containingWall Q with
  | none =>
    have hQ := FinitePolyhedralComplex.containingWall_eq_none.mp hw
    rw [FinitePolyhedralComplex.wallCoarsening_of_of_forall_not_subset ν μ hQ, map_one, hnew Q hQ]
  | some P =>
    have hQP := FinitePolyhedralComplex.containingWall_eq_some.mp hw
    rw [FinitePolyhedralComplex.wallCoarsening_of_of_subset ν μ hQP]
    simpa only [apply_ite, map_inv, FreeGroup.lift_apply_of] using (hinherit Q P hQP).symm

end Quiver.Path
