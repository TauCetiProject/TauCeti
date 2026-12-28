/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CurveSystem
public import TauCeti.LowDimTopology.Heegaard.Grid.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.ToIntervalMod

/-!
# The grid circles on the torus

An `n × n` grid diagram is drawn on the torus `T² = ℝ² / ℤ²` with `n` horizontal circles
`α_r = {y = r / n}` and `n` vertical circles `β_c = {x = c / n}`, `r, c ∈ Fin n`. This file draws
these circles, as a system of circles `TauCeti.gridCurveSystem n` in the sense of
`TauCeti.LowDimTopology.Heegaard.CurveSystem`, and compares the intersection data extracted from
them with the incidence data of `TauCeti.GridDiagram.heegaardRegionSystem`, on which grid
homology is compared with the Heegaard Floer homology of the multi-pointed diagram.

The circle `α_r` is parametrized by `θ ↦ [(θ, r / n)]` and `β_c` by `θ ↦ [(c / n, θ)]`, for
`θ ∈ ℝ / ℤ`, so `α_r` is oriented to the right and `β_c` upwards, as in the region system.

* **Intersection points.** The circles `α_r` and `β_c` meet in the single point
  `x_{(c, r)} = [(c / n, r / n)]` (`TauCeti.gridTorusPoint`), and `(c, r) ↦ x_{(c, r)}` is a
  bijection from `Fin n × Fin n` onto the intersection points (`TauCeti.gridTorusPointEquiv`). It
  matches the labels: `x_{(c, r)}` lies on the `α`-circle `r` and the `β`-circle `c`
  (`TauCeti.alpha_gridTorusPointEquiv`, `TauCeti.beta_gridTorusPointEquiv`), as the point `(c, r)`
  of the region system does.
* **Successors.** Along the oriented circles, the next intersection point after `x_{(c, r)}` on
  `α_r` is `x_{(c + 1, r)}`, and on `β_c` it is `x_{(c, r + 1)}`, indices read cyclically
  (`TauCeti.alphaNext_gridTorusPointEquiv`, `TauCeti.betaNext_gridTorusPointEquiv`). These are the
  successor maps `alphaNext` and `betaNext` of the region system. The step uses the circular order
  of `ℝ / ℤ`: the parameters `c' / n` of the intersection points on `α_r` never lie strictly
  between `c / n` and `c / n + 1 / n` (`QuotientAddGroup.sbtw_coe_add_iff`).
* **Generators.** A generator of the drawn diagram, one intersection point on each circle, is a
  grid state (`TauCeti.gridStateEquivCurveGenerator`), and the grid states are the points of
  `T_α ∩ T_β` in the symmetric power `Sym^n(T²)` (`TauCeti.gridStateEquivPiInter`), the grid state
  `x` giving the unordered tuple of the points `x_{(x⁻¹ r, r)}`. This is the same identification
  as `TauCeti.GridDiagram.gridStateEquivGenerator` for the region system.

The complementary regions of the circles and the markings are compared in
`TauCeti.LowDimTopology.Heegaard.Grid.Torus.Region`.

## Main definitions

* `TauCeti.gridLineCoord`: the coordinate `c / n` of the `c`-th grid line on the circle, the image
  of `c` under `ZMod.toAddCircle` (`TauCeti.gridLineCoord_eq_toAddCircle`).
* `TauCeti.gridCurveSystem`: the horizontal and vertical grid circles on the torus.
* `TauCeti.gridTorusPoint`, `TauCeti.gridTorusPointEquiv`: the intersection points.
* `TauCeti.gridStateEquivCurveGenerator`, `TauCeti.gridStateEquivPiInter`: grid states are the
  generators of the drawn diagram, and the points of `T_α ∩ T_β`.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691), §2, where
  a grid diagram is drawn on the torus as a multi-pointed Heegaard diagram of `S³`.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, AMS, 2015, §4.1 (toroidal grid diagrams and grid states).
-/

public section

noncomputable section

open Set

namespace TauCeti

variable (n : ℕ)

/-- The coordinate `c / n` on the circle `ℝ / ℤ` of the `c`-th of `n` equally spaced grid
lines. -/
def gridLineCoord (c : Fin n) : UnitAddCircle :=
  ((c / n : ℝ) : UnitAddCircle)

variable {n} in
theorem gridLineCoord_def (c : Fin n) : gridLineCoord n c = ((c / n : ℝ) : UnitAddCircle) :=
  (rfl)

variable {n} in
/-- The grid line coordinate of `c` is the image of `c mod n` under `ZMod.toAddCircle`. -/
theorem gridLineCoord_eq_toAddCircle [NeZero n] (c : Fin n) :
    gridLineCoord n c = ZMod.toAddCircle (c : ZMod n) :=
  (ZMod.toAddCircle_natCast _).symm

/-- The grid line coordinates are distinct: `ZMod.toAddCircle` is injective. -/
theorem gridLineCoord_injective : Function.Injective (gridLineCoord n) := by
  intro c c' h
  have := c.neZero
  rw [gridLineCoord_eq_toAddCircle, gridLineCoord_eq_toAddCircle, ZMod.toAddCircle_inj] at h
  -- Both indices are below `n`, so they are their own residues modulo `n`.
  have hv := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt c.isLt, ZMod.val_cast_of_lt c'.isLt] at hv
  exact Fin.ext hv

/-- The horizontal circles `α_r = {y = r / n}`, `θ ↦ [(θ, r / n)]`, and the vertical circles
`β_c = {x = c / n}`, `θ ↦ [(c / n, θ)]`, of an `n × n` grid on the torus `T² = ℝ² / ℤ²`, as a
system of attaching circles. Each `α_r` meets each `β_c` in the single point
`TauCeti.gridTorusPoint n (c, r)`. -/
def gridCurveSystem : HeegaardCurveSystem n UnitAddCircle (UnitAddTorus (Fin 2)) where
  alpha :=
    { curve r θ := ![θ, gridLineCoord n r]
      curve_injective _ _ _ h := by simpa using congr_fun h 0
      pairwise_disjoint_range r r' hrr' := disjoint_left.2 fun _ ⟨_, h⟩ ⟨_, h'⟩ ↦
        hrr' <| (gridLineCoord_injective n) <| by simpa using (congr_fun (h.trans h'.symm) 1) }
  beta :=
    { curve c θ := ![gridLineCoord n c, θ]
      curve_injective _ _ _ h := by simpa using congr_fun h 1
      pairwise_disjoint_range c c' hcc' := disjoint_left.2 fun _ ⟨_, h⟩ ⟨_, h'⟩ ↦
        hcc' <| (gridLineCoord_injective n) <| by simpa using (congr_fun (h.trans h'.symm) 0) }
  finite_inter r c := by
    refine (finite_singleton
      (![gridLineCoord n c, gridLineCoord n r] : UnitAddTorus (Fin 2))).subset ?_
    rintro _ ⟨⟨θ, rfl⟩, φ, h⟩
    have h₀ := congr_fun h 0
    simp only [Matrix.cons_val_zero] at h₀
    rw [← h₀, mem_singleton_iff]

variable {n}

@[simp]
theorem gridCurveSystem_alpha_curve (r : Fin n) (θ : UnitAddCircle) :
    (gridCurveSystem n).alpha.curve r θ = ![θ, gridLineCoord n r] :=
  (rfl)

@[simp]
theorem gridCurveSystem_beta_curve (c : Fin n) (θ : UnitAddCircle) :
    (gridCurveSystem n).beta.curve c θ = ![gridLineCoord n c, θ] :=
  (rfl)

/-! ### The intersection points -/

variable (n) in
/-- The grid point `x_{(c, r)} = [(c / n, r / n)]` of the torus, where the vertical circle `β_c`
meets the horizontal circle `α_r`. -/
def gridTorusPoint (p : Fin n × Fin n) : UnitAddTorus (Fin 2) :=
  ![gridLineCoord n p.1, gridLineCoord n p.2]

@[simp]
theorem gridTorusPoint_apply_zero (p : Fin n × Fin n) :
    gridTorusPoint n p 0 = gridLineCoord n p.1 :=
  (rfl)

@[simp]
theorem gridTorusPoint_apply_one (p : Fin n × Fin n) :
    gridTorusPoint n p 1 = gridLineCoord n p.2 :=
  (rfl)

theorem gridTorusPoint_injective : Function.Injective (gridTorusPoint n) := by
  intro p q h
  have h₀ := congr_fun h 0
  have h₁ := congr_fun h 1
  simp only [gridTorusPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    (gridLineCoord_injective n).eq_iff] at h₀ h₁
  exact Prod.ext h₀ h₁

/-- The grid point `x_{(c, r)}` is the point of parameter `c / n` on the horizontal circle
`α_r`. -/
theorem gridTorusPoint_eq_alpha_curve (p : Fin n × Fin n) :
    gridTorusPoint n p = (gridCurveSystem n).alpha.curve p.2 (gridLineCoord n p.1) :=
  (rfl)

/-- The grid point `x_{(c, r)}` is the point of parameter `r / n` on the vertical circle `β_c`. -/
theorem gridTorusPoint_eq_beta_curve (p : Fin n × Fin n) :
    gridTorusPoint n p = (gridCurveSystem n).beta.curve p.1 (gridLineCoord n p.2) :=
  (rfl)

/-- A point of the vertical circle `β_c` lies on the horizontal circle `α_r` only at the grid point
`x_{(c, r)}`, and conversely. -/
theorem mem_range_alpha_curve_inter_range_beta_curve_iff {r c : Fin n}
    {x : UnitAddTorus (Fin 2)} :
    x ∈ range ((gridCurveSystem n).alpha.curve r) ∩ range ((gridCurveSystem n).beta.curve c) ↔
      x = gridTorusPoint n (c, r) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨θ, rfl⟩, φ, h⟩
    have h₀ := congr_fun h 0
    simp only [gridCurveSystem_alpha_curve, gridCurveSystem_beta_curve, Matrix.cons_val_zero]
      at h₀
    subst h₀
    exact (gridTorusPoint_eq_alpha_curve (c, r)).symm
  · rintro rfl
    exact ⟨⟨gridLineCoord n c, (gridTorusPoint_eq_alpha_curve (c, r)).symm⟩, gridLineCoord n r,
      (gridTorusPoint_eq_beta_curve (c, r)).symm⟩

/-- **The intersection points are the grid points.** -/
theorem mem_intersectionPoints_gridCurveSystem_iff {x : UnitAddTorus (Fin 2)} :
    x ∈ (gridCurveSystem n).intersectionPoints ↔ x ∈ range (gridTorusPoint n) := by
  rw [HeegaardCurveSystem.mem_intersectionPoints_iff_exists]
  simp only [mem_range_alpha_curve_inter_range_beta_curve_iff, mem_range, Prod.exists]
  exact ⟨fun ⟨r, c, h⟩ ↦ ⟨c, r, h.symm⟩, fun ⟨c, r, h⟩ ↦ ⟨r, c, h.symm⟩⟩

theorem gridTorusPoint_mem_intersectionPoints (p : Fin n × Fin n) :
    gridTorusPoint n p ∈ (gridCurveSystem n).intersectionPoints :=
  mem_intersectionPoints_gridCurveSystem_iff.2 ⟨p, rfl⟩

variable (n) in
/-- **The intersection points of the grid circles are indexed by `Fin n × Fin n`**: `(c, r)`
corresponds to the grid point `x_{(c, r)}` where `β_c` meets `α_r`, as in
`TauCeti.GridDiagram.heegaardRegionSystem`. -/
def gridTorusPointEquiv : Fin n × Fin n ≃ (gridCurveSystem n).intersectionPoints :=
  Equiv.ofBijective (fun p ↦ ⟨gridTorusPoint n p, gridTorusPoint_mem_intersectionPoints p⟩)
    ⟨fun _ _ h ↦ gridTorusPoint_injective (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨p, hp⟩ := mem_intersectionPoints_gridCurveSystem_iff.1 x.property
      exact ⟨p, Subtype.ext hp⟩⟩

@[simp]
theorem coe_gridTorusPointEquiv_apply (p : Fin n × Fin n) :
    (gridTorusPointEquiv n p : UnitAddTorus (Fin 2)) = gridTorusPoint n p :=
  (rfl)

/-- The grid point `x_{(c, r)}` lies on the horizontal circle `α_r`. -/
@[simp]
theorem alpha_gridTorusPointEquiv (p : Fin n × Fin n) :
    (gridCurveSystem n).toHeegaardIntersectionSystem.alpha (gridTorusPointEquiv n p) = p.2 :=
  (gridCurveSystem n).toHeegaardIntersectionSystem_alpha_eq_iff.2
    ⟨_, (gridTorusPoint_eq_alpha_curve p).symm⟩

/-- The grid point `x_{(c, r)}` lies on the vertical circle `β_c`. -/
@[simp]
theorem beta_gridTorusPointEquiv (p : Fin n × Fin n) :
    (gridCurveSystem n).toHeegaardIntersectionSystem.beta (gridTorusPointEquiv n p) = p.1 :=
  (gridCurveSystem n).toHeegaardIntersectionSystem_beta_eq_iff.2
    ⟨_, (gridTorusPoint_eq_beta_curve p).symm⟩

/-- An intersection point is the grid point indexed by its `β`- and `α`-labels. -/
@[simp]
theorem gridTorusPointEquiv_symm_apply (x : (gridCurveSystem n).intersectionPoints) :
    (gridTorusPointEquiv n).symm x =
      ((gridCurveSystem n).toHeegaardIntersectionSystem.beta x,
        (gridCurveSystem n).toHeegaardIntersectionSystem.alpha x) := by
  obtain ⟨p, rfl⟩ := (gridTorusPointEquiv n).surjective x
  simp

/-! ### The successors along the circles -/

/-- The grid line after the `c`-th is at `c / n + 1 / n` on the circle, also for the last line,
whose successor is the line `0`. -/
theorem gridLineCoord_finRotate (c : Fin n) :
    gridLineCoord n (finRotate n c) = ((c / n + 1 / n : ℝ) : UnitAddCircle) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero c.pos.ne'
  rw [gridLineCoord, coe_finRotate]
  split_ifs with h
  · -- The last line `m / (m + 1)` is followed by `1`, which is `0` on the circle.
    subst h
    have h₁ : ((Fin.last m : ℕ) / (m + 1 : ℕ) + 1 / (m + 1 : ℕ) : ℝ) = 1 := by
      field_simp
      simp
    rw [h₁, AddCircle.coe_period]
    simp
  · simp [add_div]

/-- No grid line lies strictly between the `c`-th grid line and the next one, in the circular
order of `ℝ / ℤ`. -/
private theorem not_sbtw_gridLineCoord (c c' : Fin n) :
    ¬sbtw (gridLineCoord n c) (gridLineCoord n c') (gridLineCoord n (finRotate n c)) := by
  intro h
  rcases le_or_gt n 1 with hn₁ | hn₁
  · have := Fin.subsingleton_iff_le_one.2 hn₁
    rw [Subsingleton.elim (finRotate n c) c] at h
    exact sbtw_irrefl_left_right h
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 c.pos
  have hδ : (1 / n : ℝ) < 1 := by
    rw [div_lt_one hn]
    exact_mod_cast hn₁
  rw [gridLineCoord_finRotate, gridLineCoord, gridLineCoord,
    QuotientAddGroup.sbtw_coe_add_iff (by positivity) hδ] at h
  obtain ⟨-, z, hz⟩ := (toIcoMod_eq_iff _).1
    (rfl : toIcoMod (Fact.out : (0 : ℝ) < 1) (c / n) (c' / n) = _)
  obtain ⟨h₁, h₂⟩ := h
  set t := toIcoMod (Fact.out : (0 : ℝ) < 1) (c / n) (c' / n)
  -- `t = (c' - n z) / n` would be a multiple of `1 / n` strictly between `c / n` and `(c + 1) / n`.
  rw [zsmul_eq_mul, mul_one] at hz
  refine ne_mul_intCast_of_mem_Ioo (p := (1 / n : ℝ)) (c := t) (by positivity) (m := (c : ℕ))
    ⟨?_, ?_⟩ (c' - n * z) ?_ <;> rw [one_div_mul_eq_div] <;> push_cast
  · exact h₁
  · rwa [add_div]
  · rw [sub_div, mul_div_cancel_left₀ _ hn.ne']
    linarith

/-- **The next grid line.** Among any set `P` of grid line coordinates, `(c + 1) / n` is the next
one after `c / n`: when the two coincide there is a single grid line, so `P` has at most one
element, and no point of `P` lies strictly between them. These are the conditions of
`TauCeti.HeegaardCurveSystem.coe_alphaNext_curve_eq_curve_iff` and its `β` twin. -/
private theorem gridLineCoord_finRotate_isNext {P : Set UnitAddCircle}
    (hP : P ⊆ range (gridLineCoord n)) (c : Fin n) :
    (gridLineCoord n (finRotate n c) = gridLineCoord n c → P.Subsingleton) ∧
      ∀ ψ ∈ P, ¬sbtw (gridLineCoord n c) ψ (gridLineCoord n (finRotate n c)) := by
  refine ⟨fun hc ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 <| by
      by_contra h
      have hc' : c ∈ (finRotate n).supportFinset := by
        rw [supportFinset_finRotate_of_le (by omega)]
        exact Finset.mem_univ c
      exact Equiv.Perm.mem_supportFinset_iff.1 hc' ((gridLineCoord_injective n) hc)
    rintro _ hθ _ hθ'
    obtain ⟨c, rfl⟩ := hP hθ
    obtain ⟨c', rfl⟩ := hP hθ'
    rw [Subsingleton.elim c c']
  · obtain ⟨c', rfl⟩ := hP hψ
    exact not_sbtw_gridLineCoord c c'

/-- Both coordinates of an intersection point are grid line coordinates. -/
private theorem apply_mem_range_gridLineCoord {x : UnitAddTorus (Fin 2)}
    (h : x ∈ (gridCurveSystem n).intersectionPoints) (i : Fin 2) :
    x i ∈ range (gridLineCoord n) := by
  obtain ⟨p, rfl⟩ := mem_intersectionPoints_gridCurveSystem_iff.1 h
  revert i
  exact Fin.forall_fin_two.2 ⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩

/-- **The successor along the horizontal circles.** The next intersection point after `x_{(c, r)}`
along the horizontal circle `α_r`, oriented to the right, is `x_{(c + 1, r)}`, the index `c` read
cyclically: this is the successor `alphaNext` of `TauCeti.GridDiagram.heegaardRegionSystem`. -/
@[simp]
theorem alphaNext_gridTorusPointEquiv (p : Fin n × Fin n) :
    (gridCurveSystem n).alphaNext (gridTorusPointEquiv n p) =
      gridTorusPointEquiv n (finRotate n p.1, p.2) := by
  have h := gridTorusPoint_eq_alpha_curve p ▸ gridTorusPoint_mem_intersectionPoints p
  -- Write `x_p` as the point of parameter `c / n` on `α_r`, the form the successor is read in.
  rw [show gridTorusPointEquiv n p = ⟨_, h⟩ from
    Subtype.ext ((coe_gridTorusPointEquiv_apply p).trans (gridTorusPoint_eq_alpha_curve p))]
  refine Subtype.ext ?_
  rw [coe_gridTorusPointEquiv_apply, gridTorusPoint_eq_alpha_curve,
    HeegaardCurveSystem.coe_alphaNext_curve_eq_curve_iff]
  obtain ⟨h₁, h₂⟩ := gridLineCoord_finRotate_isNext
    (P := (gridCurveSystem n).alpha.markedParams (gridCurveSystem n).intersectionPoints
      p.2)
    (fun _ hθ ↦ by simpa using
      apply_mem_range_gridLineCoord ((gridCurveSystem n).alpha.mem_markedParams.1 hθ) 0) p.1
  exact ⟨gridTorusPoint_eq_alpha_curve (finRotate n p.1, p.2) ▸
    gridTorusPoint_mem_intersectionPoints _, h₁,
    fun ψ hψ ↦ h₂ ψ ((gridCurveSystem n).alpha.mem_markedParams.2 hψ)⟩

/-- **The successor along the vertical circles.** The next intersection point after `x_{(c, r)}`
along the vertical circle `β_c`, oriented upwards, is `x_{(c, r + 1)}`, the index `r` read
cyclically: this is the successor `betaNext` of `TauCeti.GridDiagram.heegaardRegionSystem`. -/
@[simp]
theorem betaNext_gridTorusPointEquiv (p : Fin n × Fin n) :
    (gridCurveSystem n).betaNext (gridTorusPointEquiv n p) =
      gridTorusPointEquiv n (p.1, finRotate n p.2) := by
  have h := gridTorusPoint_eq_beta_curve p ▸ gridTorusPoint_mem_intersectionPoints p
  -- Write `x_p` as the point of parameter `r / n` on `β_c`, the form the successor is read in.
  rw [show gridTorusPointEquiv n p = ⟨_, h⟩ from
    Subtype.ext ((coe_gridTorusPointEquiv_apply p).trans (gridTorusPoint_eq_beta_curve p))]
  refine Subtype.ext ?_
  rw [coe_gridTorusPointEquiv_apply, gridTorusPoint_eq_beta_curve,
    HeegaardCurveSystem.coe_betaNext_curve_eq_curve_iff]
  obtain ⟨h₁, h₂⟩ := gridLineCoord_finRotate_isNext
    (P := (gridCurveSystem n).beta.markedParams (gridCurveSystem n).intersectionPoints
      p.1)
    (fun _ hθ ↦ by simpa using
      apply_mem_range_gridLineCoord ((gridCurveSystem n).beta.mem_markedParams.1 hθ) 1) p.2
  exact ⟨gridTorusPoint_eq_beta_curve (p.1, finRotate n p.2) ▸
    gridTorusPoint_mem_intersectionPoints _, h₁,
    fun ψ hψ ↦ h₂ ψ ((gridCurveSystem n).beta.mem_markedParams.2 hψ)⟩

/-! ### Generators -/

variable (n) in
/-- **Grid states are the generators of the drawn diagram.** The grid state `x`, which occupies
the row `x c` in the column `c`, chooses on the horizontal circle `α_r` the intersection point
`x_{(x⁻¹ r, r)}`. This matches `TauCeti.GridDiagram.gridStateEquivGenerator` for the region
system. -/
def gridStateEquivCurveGenerator :
    GridState n ≃ (gridCurveSystem n).toHeegaardIntersectionSystem.Generator where
  toFun x := ⟨x.toPerm.symm, fun r ↦ ⟨gridTorusPointEquiv n (x.toPerm.symm r, r),
    alpha_gridTorusPointEquiv _, beta_gridTorusPointEquiv _⟩⟩
  invFun g := ⟨g.1.symm⟩
  left_inv x := by simp
  right_inv g := (gridCurveSystem n).toHeegaardIntersectionSystem.point_injective <|
    funext fun r ↦ by
      rw [HeegaardIntersectionSystem.point_apply, HeegaardIntersectionSystem.point_apply,
        ← (gridTorusPointEquiv n).apply_symm_apply (g.2 r : (gridCurveSystem n).intersectionPoints),
        gridTorusPointEquiv_symm_apply, (g.2 r).property.1, (g.2 r).property.2]
      simp only [Equiv.symm_symm]

/-- The generator of a grid state matches the horizontal circle `α_r` with the vertical circle
`β_{x⁻¹ r}`. -/
@[simp]
theorem gridStateEquivCurveGenerator_fst (x : GridState n) :
    (gridStateEquivCurveGenerator n x).1 = x.toPerm.symm :=
  (rfl)

/-- The generator of a grid state chooses the grid point `x_{(x⁻¹ r, r)}` on the horizontal
circle `α_r`. -/
@[simp]
theorem coe_gridStateEquivCurveGenerator_snd_apply (x : GridState n) (r : Fin n) :
    ((gridStateEquivCurveGenerator n x).2 r : (gridCurveSystem n).intersectionPoints) =
      gridTorusPointEquiv n (x.toPerm.symm r, r) :=
  (rfl)

/-- The grid state of a generator sends each vertical circle to the horizontal circle it is
matched with. -/
@[simp]
theorem gridStateEquivCurveGenerator_symm_toPerm
    (g : (gridCurveSystem n).toHeegaardIntersectionSystem.Generator) :
    ((gridStateEquivCurveGenerator n).symm g).toPerm =
      ((gridCurveSystem n).toHeegaardIntersectionSystem.betaEquiv g).symm := by
  simp [gridStateEquivCurveGenerator, HeegaardIntersectionSystem.betaEquiv_eq_fst]

variable (n) in
/-- **Grid states are the points of `T_α ∩ T_β`.** The grid state `x` corresponds to the
unordered tuple of the grid points `x_{(x⁻¹ r, r)}`, one on each horizontal circle `α_r` and one
on each vertical circle, a point of the intersection of the tori `T_α = α₀ × ⋯ × α_{n-1}` and
`T_β = β₀ × ⋯ × β_{n-1}` in the symmetric power `Sym^n(T²)`. -/
def gridStateEquivPiInter :
    GridState n ≃
      ↥(Sym.pi (fun r ↦ range ((gridCurveSystem n).alpha.curve r)) ∩
        Sym.pi fun c ↦ range ((gridCurveSystem n).beta.curve c)) :=
  (gridStateEquivCurveGenerator n).trans (gridCurveSystem n).generatorEquiv

@[simp]
theorem coe_gridStateEquivPiInter_apply (x : GridState n) :
    (gridStateEquivPiInter n x : Sym (UnitAddTorus (Fin 2)) n) =
      Sym.ofFn fun r ↦ gridTorusPoint n (x.toPerm.symm r, r) := by
  simp [gridStateEquivPiInter, gridStateEquivCurveGenerator]

end TauCeti
