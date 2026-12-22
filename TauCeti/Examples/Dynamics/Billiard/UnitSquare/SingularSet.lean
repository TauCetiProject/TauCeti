/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.SingularSet
public import TauCeti.Examples.Dynamics.Billiard.UnitSquare.Basic
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# The singular set of the unit square

The reflections in the lines through the sides of the unit square preserve the lattice
`ℤ + iℤ`, and the lattice points of the square are its vertices. So a state `(x, v)` with `x` in
the open unit square is singular exactly when the line `x + ℝ v` contains a lattice point
(`TauCeti.Examples.UnitSquare.mk_mem_singularSet_iff`). In particular:

* `((1 + i)/2, exp(iπ/4))` is singular: it reaches the vertex `1 + i`
  (`TauCeti.Examples.UnitSquare.mk_centerPoint_mem_singularSet`).
* `(1/2 + i/4, exp(iπ/4))` is not singular
  (`TauCeti.Examples.UnitSquare.mk_quarterPoint_notMem_singularSet`).
* Every state with direction `1` and position on the bottom side is singular
  (`TauCeti.Examples.UnitSquare.mk_one_mem_singularSet_of_im_eq_zero`).
* The singular set is not closed (`TauCeti.Examples.UnitSquare.not_isClosed_singularSet`): the
  states at `1/2 + i/4` directed towards the lattice points `n + n i` are singular and converge to
  the regular state with direction `exp(iπ/4)`.
-/

open Complex Set Filter Topology ComplexConjugate

public noncomputable section

namespace TauCeti.Examples.UnitSquare

open PolygonalTable

/-- The lattice `ℤ + iℤ`. -/
def IsLatticePoint (z : ℂ) : Prop :=
  ∃ a b : ℤ, z = a + b * I

/-- A complex number is a lattice point when its real and imaginary parts are integers. -/
theorem isLatticePoint_iff {z : ℂ} : IsLatticePoint z ↔ ∃ a b : ℤ, z = a + b * I :=
  (Iff.rfl)

/-- Each side of the unit square starts at a lattice point, and its direction has square `±1`. -/
private theorem side_cases (s : unitSquareTable.Side) :
    IsLatticePoint s.start ∧ ((s.direction : ℂ) ^ 2 = 1 ∨ (s.direction : ℂ) ^ 2 = -1) := by
  obtain ⟨j, rfl⟩ := squareSide_surjective s
  have h0 : IsLatticePoint 0 := ⟨0, 0, by simp⟩
  have h1 : IsLatticePoint 1 := ⟨1, 0, by simp⟩
  have h2 : IsLatticePoint (1 + I) := ⟨1, 1, by simp⟩
  have h3 : IsLatticePoint I := ⟨0, 1, by simp⟩
  rw [Side.coe_direction, start_squareSide, finish_squareSide]
  fin_cases j <;> simp [h0, h1, h2, h3]

/-- The unfolding group of the unit square preserves the lattice. -/
private theorem isLatticePoint_apply_iff {g : ℂ ≃ᵃⁱ[ℝ] ℂ} (hg : g ∈ unitSquareTable.unfoldingGroup)
    (z : ℂ) : IsLatticePoint (g z) ↔ IsLatticePoint z := by
  rw [unfoldingGroup_def] at hg
  induction hg using Subgroup.closure_induction generalizing z with
  | mem g hg =>
    obtain ⟨s, rfl⟩ := hg
    have himp (z : ℂ) (hz : IsLatticePoint z) : IsLatticePoint (sideLineReflection s z) := by
      obtain ⟨⟨a, b, hab⟩, hd⟩ := side_cases s
      obtain ⟨c, d, rfl⟩ := hz
      rw [sideLineReflection_apply, Billiard.sideReflection_apply, hab]
      rcases hd with hd | hd <;> rw [hd]
      · refine ⟨c, 2 * b - d, ?_⟩
        simp only [map_sub, map_add, map_mul, map_intCast, conj_I]
        push_cast
        ring
      · refine ⟨2 * a - c, d, ?_⟩
        simp only [map_sub, map_add, map_mul, map_intCast, conj_I]
        push_cast
        ring
    refine ⟨fun h => ?_, himp z⟩
    have h' := himp _ h
    rwa [sideLineReflection_sideLineReflection] at h'
  | one => rw [AffineIsometryEquiv.coe_one, id]
  | mul g g' _ _ ih ih' => rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, ih, ih']
  | inv g _ ih =>
    rw [← ih, ← Function.comp_apply (f := g), ← AffineIsometryEquiv.coe_mul, mul_inv_cancel,
      AffineIsometryEquiv.coe_one, id]

/-- The vertices of the unit square are its lattice points. -/
theorem mem_vertexSet_unitSquareTable_iff {z : ℂ} (hz : z ∈ unitSquareTable.carrier) :
    z ∈ unitSquareTable.vertexSet ↔ IsLatticePoint z := by
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := unitSquareTable.mem_vertexSet_iff.1 h
    exact (side_cases s).1
  · rintro ⟨a, b, rfl⟩
    rw [carrier_unitSquareTable, mem_rectangle_iff (by simp) (by simp)] at hz
    simp only [zero_re, zero_im, add_re, add_im, one_re, one_im, I_re, I_im, add_zero, zero_add,
      intCast_re, intCast_im, mul_re, mul_im, mul_zero, mul_one, sub_zero] at hz
    norm_cast at hz
    obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := hz
    rw [vertexSet_unitSquareTable]
    interval_cases a <;> interval_cases b
    · exact ⟨0, by simp⟩
    · exact ⟨3, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩

/-- **The forward singular states of the unit square.** The trajectory of a state `(x, v)` with
interior position reaches a vertex exactly when the ray `x + t v`, `t > 0`, contains a lattice
point. -/
theorem mk_mem_forwardSingularSet_iff {p : unitSquareTable.carrier × Circle}
    (hp : (p.1 : ℂ) ∈ interior unitSquareTable.carrier) :
    PhaseSpace.mk p ∈ unitSquareTable.forwardSingularSet ↔
      ∃ t : ℝ, 0 < t ∧ IsLatticePoint (p.1 + t * (p.2 : ℂ)) := by
  classical
  have hin := pointsInward_of_mem_interior hp p.2
  have hrep : unitSquareTable.inwardRep ((p.1 : ℂ), p.2) = ((p.1 : ℂ), p.2) :=
    PointsInward.inwardRep_eq (q := ((p.1 : ℂ), p.2)) hin
  rw [← not_iff_not, mk_notMem_forwardSingularSet_iff, hrep]
  constructor
  · rintro hreg ⟨t, ht, hlat⟩
    obtain ⟨g, hg, hpos, -⟩ := hreg.exists_mem_unfoldingGroup_trajectory ht.le
    refine (hreg.trajectory ht.le).notMem_vertexSet ?_
    rw [mem_vertexSet_unitSquareTable_iff (hreg.trajectory_mem_carrier ht.le), hpos,
      isLatticePoint_apply_iff hg]
    exact hlat
  · intro h
    refine isForwardRegular_iff.2 ⟨hin, fun n => ?_⟩
    cases n with
    | zero =>
      rw [collisionState_zero]
      exact fun hv => Set.disjoint_left.1 disjoint_interior_frontier hp
        (unitSquareTable.vertexSet_subset_frontier hv)
    | succ n =>
      intro hn
      have hex : ∃ n, (unitSquareTable.collisionState ((p.1 : ℂ), p.2) (n + 1)).1 ∈
          unitSquareTable.vertexSet := ⟨n, hn⟩
      have hmin : ∀ k < Nat.find hex, (unitSquareTable.collisionState ((p.1 : ℂ), p.2) (k + 1)).1 ∉
          unitSquareTable.vertexSet := fun k hk => Nat.find_min hex hk
      have hin' : unitSquareTable.PointsInward ((p.1 : ℂ), p.2).1 ((p.1 : ℂ), p.2).2 := hin
      obtain ⟨g, hg, hpos, -⟩ := hin'.exists_mem_unfoldingGroup_collisionState_succ hmin
      have hv := Nat.find_spec hex
      rw [mem_vertexSet_unitSquareTable_iff (unitSquareTable.isClosed_carrier.frontier_subset
        (unitSquareTable.vertexSet_subset_frontier hv)), hpos, isLatticePoint_apply_iff hg] at hv
      exact h ⟨_, (collisionTime_nonneg _ _).trans_lt (hin'.collisionTime_lt_succ hmin), hv⟩

/-- **The singular states of the unit square**: a state `(x, v)` with interior position is singular
exactly when the line `x + ℝ v` contains a lattice point. -/
theorem mk_mem_singularSet_iff {p : unitSquareTable.carrier × Circle}
    (hp : (p.1 : ℂ) ∈ interior unitSquareTable.carrier) :
    PhaseSpace.mk p ∈ unitSquareTable.singularSet ↔
      ∃ t : ℝ, IsLatticePoint (p.1 + t * (p.2 : ℂ)) := by
  rw [mem_singularSet_iff, PhaseSpace.flip_mk, mk_mem_forwardSingularSet_iff hp,
    mk_mem_forwardSingularSet_iff (p := (p.1, -p.2)) hp]
  constructor
  · rintro (⟨t, -, h⟩ | ⟨t, -, h⟩)
    · exact ⟨t, h⟩
    · exact ⟨-t, by simpa using h⟩
  · rintro ⟨t, h⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact Or.inr ⟨-t, neg_pos.2 ht, by simpa using h⟩
    · rw [ofReal_zero, zero_mul, add_zero,
        ← mem_vertexSet_unitSquareTable_iff p.1.property] at h
      exact (Set.disjoint_left.1 disjoint_interior_frontier hp
        (unitSquareTable.vertexSet_subset_frontier h)).elim
    · exact Or.inl ⟨t, ht, h⟩

/-- A point of the open unit square, as a point of the table. -/
private theorem mem_interior_of_mem_Ioo {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    (x + y * I : ℂ) ∈ interior unitSquareTable.carrier := by
  rw [interior_carrier_unitSquareTable, mem_reProdIm]
  simpa using ⟨hx, hy⟩

/-- The center of the unit square, as a point of the table. -/
def centerPoint : unitSquareTable.carrier :=
  ⟨center, interior_subset center_mem_interior⟩

@[simp]
theorem coe_centerPoint : (centerPoint : ℂ) = center :=
  (rfl)

/-- The point `1/2 + i/4` of the unit square. -/
def quarterPoint : unitSquareTable.carrier :=
  ⟨((1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * I,
    interior_subset (mem_interior_of_mem_Ioo (by norm_num) (by norm_num))⟩

@[simp]
theorem coe_quarterPoint :
    (quarterPoint : ℂ) = ((1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * I :=
  (rfl)

/-- **From the center, the diagonal direction `exp(iπ/4)` is singular**: the trajectory reaches the
vertex `1 + i`. -/
theorem mk_centerPoint_mem_singularSet :
    PhaseSpace.mk (centerPoint, Circle.exp (Real.pi / 4)) ∈ unitSquareTable.singularSet := by
  refine (mk_mem_singularSet_iff center_mem_interior).2 ⟨√2 / 2, 1, 1, ?_⟩
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hdiag : √2 / 2 * (√2 / 2) = 1 / 2 := by linarith
  rw [coe_centerPoint, center]
  refine Complex.ext ?_ ?_
  · rw [add_re, re_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_re, Real.cos_pi_div_four, hdiag]
    norm_num
  · rw [add_im, im_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_im, Real.sin_pi_div_four, hdiag]
    norm_num

/-- **From `1/2 + i/4`, the direction `exp(iπ/4)` is regular**: the points `x + iy` of its line
satisfy `x − y = 1/4`, so none is a lattice point. -/
theorem mk_quarterPoint_notMem_singularSet :
    PhaseSpace.mk (quarterPoint, Circle.exp (Real.pi / 4)) ∉ unitSquareTable.singularSet := by
  rw [mk_mem_singularSet_iff (mem_interior_of_mem_Ioo (by norm_num) (by norm_num))]
  rintro ⟨t, a, b, h⟩
  rw [coe_quarterPoint] at h
  have hre := congrArg re h
  have him := congrArg im h
  rw [add_re _ (_ * _), re_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_re,
    Real.cos_pi_div_four] at hre
  rw [add_im _ (_ * _), im_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_im,
    Real.sin_pi_div_four] at him
  have hab : (4 * (a - b) : ℝ) = 1 := by
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, intCast_re,
      intCast_im] at hre him
    linarith
  norm_cast at hab
  omega

/-- **Every state with direction `1` and position on the bottom side is singular**: it runs along
the side, or its position is a vertex. -/
theorem mk_one_mem_singularSet_of_im_eq_zero {x : unitSquareTable.carrier} (hx : (x : ℂ).im = 0) :
    PhaseSpace.mk (x, 1) ∈ unitSquareTable.singularSet := by
  refine mem_singularSet_iff.2 (Or.inl ?_)
  by_cases hv : (x : ℂ) ∈ unitSquareTable.vertexSet
  · exact mk_mem_forwardSingularSet_of_mem_vertexSet hv
  have hstart : (squareSide 0).start = 0 := by simp
  have hfinish : (squareSide 0).finish = 1 := by simp
  have hs : (x : ℂ) ∈ unitSquareTable.sideInterior (squareSide 0) := by
    rw [sideInterior_eq_side_sdiff_vertexSet]
    refine ⟨?_, hv⟩
    have hmem : (x : ℂ) ∈ Rectangle 0 (1 + I) :=
      (Set.ext_iff.1 carrier_unitSquareTable _).1 x.property
    rw [mem_rectangle_iff (by simp) (by simp)] at hmem
    rw [side_eq_segment, hstart, hfinish, segment_eq_image']
    refine ⟨(x : ℂ).re, by simpa using hmem.1, ?_⟩
    apply Complex.ext <;> simp [hx]
  exact mk_mem_forwardSingularSet_of_mem_sideInterior hs
    (by simp [Side.coe_direction, hstart, hfinish])

/-- **The singular set of the unit square is not closed.** The states at `1/2 + i/4` directed
towards the lattice points `n + n i` are singular, and converge to the regular state with direction
`exp(iπ/4)`. -/
theorem not_isClosed_singularSet : ¬ IsClosed unitSquareTable.singularSet := by
  intro hc
  refine mk_quarterPoint_notMem_singularSet ?_
  set x : ℂ := (quarterPoint : ℂ) with hx
  -- The direction from `x` to `n + n i` has argument `arg (1 + i - x / n)`.
  have hlim : Tendsto (fun n : ℕ => (1 + I : ℂ) - x * ((n : ℝ)⁻¹ : ℝ)) atTop (𝓝 (1 + I)) := by
    have h := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using (h.const_mul x).const_sub (1 + I)
  have harg : arg (1 + I) = Real.pi / 4 := by
    have h := arg_mul_cos_add_sin_mul_I (r := √2) (θ := Real.pi / 4) (by positivity)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [← h]
    congr 1
    have h2 : ((√2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 := by
      norm_cast
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, mul_add,
      ← mul_assoc, h2, one_mul]
  have hdir : Tendsto (fun n : ℕ => Circle.exp (arg ((1 + I : ℂ) - x * ((n : ℝ)⁻¹ : ℝ)))) atTop
      (𝓝 (Circle.exp (Real.pi / 4))) := by
    rw [← harg]
    exact (Circle.exp.continuous.tendsto _).comp
      ((continuousAt_arg (by simp [mem_slitPlane_iff])).tendsto.comp hlim)
  refine hc.mem_of_tendsto ((PhaseSpace.continuous_mk.tendsto _).comp
    (tendsto_const_nhds.prodMk_nhds hdir)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine (mk_mem_singularSet_iff (mem_interior_of_mem_Ioo (by norm_num) (by norm_num))).2
    ⟨n * ‖(1 + I : ℂ) - x * ((n : ℝ)⁻¹ : ℝ)‖, n, n, ?_⟩
  dsimp only
  rw [← hx, ofReal_mul, mul_assoc, Circle.coe_exp, norm_mul_exp_arg_mul_I]
  push_cast
  field_simp
  ring

end TauCeti.Examples.UnitSquare
