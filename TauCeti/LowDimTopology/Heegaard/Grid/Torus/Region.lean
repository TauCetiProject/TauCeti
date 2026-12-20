/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Grid.Torus.Basic
public import TauCeti.Topology.ConnectedComponents
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Order.Ring.Cast
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import Mathlib.Tactic.FinCases

/-!
# The regions of a grid diagram on the torus

The horizontal circles `α_r = {y = r / n}` and the vertical circles `β_c = {x = c / n}` of
`TauCeti.gridCurveSystem n` cut the torus `T² = ℝ² / ℤ²` into `n²` open squares. This file
identifies these squares with the regions of `TauCeti.GridDiagram.heegaardRegionSystem`, and the
`O`- and `X`-markings of a grid diagram with its basepoints.

**The equations of the circles.** A point `[v]` of the torus, `v ∈ ℝ²`, lies on a horizontal
circle exactly when `n v₁ ∈ ℤ`, and on a vertical circle exactly when `n v₀ ∈ ℤ`
(`TauCeti.coe_mem_alpha_support_gridCurveSystem_iff`,
`TauCeti.coe_mem_beta_support_gridCurveSystem_iff`).

**The regions.** For `(c, r) ∈ Fin n × Fin n`, `TauCeti.gridTorusRegion n (c, r)` is the image of
the open square `c < n v₀ < c + 1`, `r < n v₁ < r + 1`, whose lower-left corner is the grid point
`x_{(c, r)} = [(c / n, r / n)]`. These `n²` sets are open
(`TauCeti.isOpen_gridTorusRegion`), connected (`TauCeti.isConnected_gridTorusRegion`) and pairwise
disjoint (`TauCeti.pairwise_disjoint_gridTorusRegion`), and they cover the complement of the
circles exactly (`TauCeti.iUnion_gridTorusRegion`). So they are its connected components
(`TauCeti.connectedComponentIn_eq_gridTorusRegion`), and `p ↦ R_p` is a bijection from
`Fin n × Fin n` onto the components (`TauCeti.gridTorusRegionEquiv`). This is the indexing of the
regions of the region system, in which the region `(c, r)` is the square with lower-left corner
`(c, r)`.

**Incidences.** The arc of `α_r` from `x_p` to the next grid point is `x_p + (s, 0)`,
`0 < s < 1 / n`, and the arc of `β_c` from `x_p` is `x_p + (0, s)`. Pushed off these arcs to their
left, in the directions `(0, 1)` and `(-1, 0)`, and to their right, in the directions `(0, -1)`
and `(1, 0)`, by less than `1 / n`, the points land in the regions recorded as `alphaLeft p`,
`alphaRight p`, `betaLeft p` and `betaRight p` by the region system
(`TauCeti.GridDiagram.gridTorusPoint_add_mem_gridTorusRegion_alphaLeft` and its three companions).
The left normal of a direction `u` is its rotation `(-u₁, u₀)` by a quarter turn, for the standard
orientation of the torus.

**Markings.** The `O`-marking of the column `c` sits at the centre of the square `(c, O c)`, and
the `X`-marking at the centre of `(c, X c)` (`TauCeti.GridDiagram.torusMarking`). The basepoint
regions of the region system are the components of the complement of the circles containing
these markings (`TauCeti.GridDiagram.gridTorusRegionEquiv_symm_mk_torusMarking`).

The proofs follow those for the lens-space diagram in
`TauCeti.LowDimTopology.Heegaard.LensSpace.TorusRegion`.

## Main definitions

* `TauCeti.gridTorusRegion`: the open square `R_p` of the torus with lower-left corner `x_p`.
* `TauCeti.gridTorusRegionEquiv`: `Fin n × Fin n` is the set of connected components of the
  complement of the grid circles.
* `TauCeti.GridDiagram.torusMarking`: the `O`- and `X`-markings of a grid diagram on the torus.

## Main results

* `TauCeti.iUnion_gridTorusRegion`, `TauCeti.pairwise_disjoint_gridTorusRegion`: the squares
  partition the complement of the circles.
* `TauCeti.connectedComponentIn_eq_gridTorusRegion`: the squares are the connected components of
  the complement of the circles.
* `TauCeti.GridDiagram.gridTorusPoint_add_mem_gridTorusRegion_alphaLeft` and its three
  companions: the regions of `G.heegaardRegionSystem` to either side of its arcs are those of the
  torus.
* `TauCeti.GridDiagram.gridTorusRegionEquiv_symm_mk_torusMarking`: the basepoints of
  `G.heegaardRegionSystem` are the regions of the markings.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691), §2.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, AMS, 2015, §4.1.
-/

public section

noncomputable section

open Function Set

namespace TauCeti

variable (n : ℕ)

/-- The open square `c < n v₀ < c + 1`, `r < n v₁ < r + 1` of `ℝ²`. -/
private def gridSquare (p : Fin n × Fin n) : Set (Fin 2 → ℝ) :=
  (fun v ↦ (n : ℝ) * v 0) ⁻¹' Ioo (p.1 : ℝ) (p.1 + 1) ∩
    (fun v ↦ (n : ℝ) * v 1) ⁻¹' Ioo (p.2 : ℝ) (p.2 + 1)

/-- **The regions of a grid on the torus.** For `p = (c, r)`, the image `R_p` in the torus
`T² = ℝ² / ℤ²` of the open square `c < n v₀ < c + 1`, `r < n v₁ < r + 1`, whose lower-left corner
is the grid point `x_p = [(c / n, r / n)]`. These are the connected components of the complement
of the grid circles (`TauCeti.connectedComponentIn_eq_gridTorusRegion`). -/
def gridTorusRegion (p : Fin n × Fin n) : Set (UnitAddTorus (Fin 2)) :=
  (fun v : Fin 2 → ℝ ↦ fun i ↦ (v i : UnitAddCircle)) '' gridSquare n p

variable {n}

/-- A point lies in the region `R_{(c, r)}` exactly when it has a lift `v ∈ ℝ²` with
`c < n v₀ < c + 1` and `r < n v₁ < r + 1`. -/
theorem mem_gridTorusRegion_iff {p : Fin n × Fin n} {x : UnitAddTorus (Fin 2)} :
    x ∈ gridTorusRegion n p ↔
      ∃ v : Fin 2 → ℝ, (fun i ↦ (v i : UnitAddCircle)) = x ∧
        (p.1 : ℝ) < n * v 0 ∧ n * v 0 < p.1 + 1 ∧ (p.2 : ℝ) < n * v 1 ∧ n * v 1 < p.2 + 1 := by
  simp only [gridTorusRegion, gridSquare, mem_image, mem_inter_iff, mem_preimage, mem_Ioo]
  exact exists_congr fun v ↦ by tauto

/-- **A criterion for membership in `R_{(c, r)}`.** The image of a point `v ∈ ℝ²` lies in the
region `R_{(c, r)}` when its translate by an integer vector `k` lies in the open square
`c < n v₀ < c + 1`, `r < n v₁ < r + 1`. -/
theorem coe_mem_gridTorusRegion {p : Fin n × Fin n} {v : Fin 2 → ℝ} (k : Fin 2 → ℤ)
    (h₀ : (p.1 : ℝ) < n * (v 0 + k 0)) (h₁ : n * (v 0 + k 0) < p.1 + 1)
    (h₂ : (p.2 : ℝ) < n * (v 1 + k 1)) (h₃ : n * (v 1 + k 1) < p.2 + 1) :
    (fun i ↦ (v i : UnitAddCircle)) ∈ gridTorusRegion n p :=
  mem_gridTorusRegion_iff.2 ⟨v + fun i ↦ (k i : ℝ),
    (UnitAddTorus.coe_eq_coe_iff.2 ⟨k, rfl⟩).symm, h₀, h₁, h₂, h₃⟩

/-- The regions are open: each is the image of an open square under the open quotient map
`ℝ² → T²`. -/
theorem isOpen_gridTorusRegion (p : Fin n × Fin n) : IsOpen (gridTorusRegion n p) := by
  have h₀ : Continuous fun v : Fin 2 → ℝ ↦ (n : ℝ) * v 0 :=
    continuous_const.mul (continuous_apply 0)
  have h₁ : Continuous fun v : Fin 2 → ℝ ↦ (n : ℝ) * v 1 :=
    continuous_const.mul (continuous_apply 1)
  exact UnitAddTorus.isOpenQuotientMap_coe.isOpenMap _
    ((isOpen_Ioo.preimage h₀).inter (isOpen_Ioo.preimage h₁))

/-- The open squares are convex. -/
private theorem convex_gridSquare (p : Fin n × Fin n) : Convex ℝ (gridSquare n p) :=
  ((convex_Ioo _ _).is_linear_preimage ((n : ℝ) • LinearMap.proj 0).isLinear).inter
    ((convex_Ioo _ _).is_linear_preimage ((n : ℝ) • LinearMap.proj 1).isLinear)

/-- The grid point `x_{(c, r)}` moved by `(s, t)` is the image of `(c / n + s, r / n + t)`. -/
private theorem gridTorusPoint_add_eq (p : Fin n × Fin n) (s t : ℝ) :
    gridTorusPoint n p + ![(s : UnitAddCircle), (t : UnitAddCircle)] =
      fun i ↦ ((![p.1 / n + s, p.2 / n + t] i : ℝ) : UnitAddCircle) := by
  ext i
  fin_cases i <;> simp [gridLineCoord_def]

/-- **The region `R_p` is the square to the upper right of `x_p`.** The grid point `x_p` moved by
`(s, t)` with `0 < s, t < 1 / n` lies in the region `R_p`. -/
theorem gridTorusPoint_add_mem_gridTorusRegion (p : Fin n × Fin n) {s t : ℝ} (hs₀ : 0 < s)
    (hs : s < 1 / n) (ht₀ : 0 < t) (ht : t < 1 / n) :
    gridTorusPoint n p + ![(s : UnitAddCircle), (t : UnitAddCircle)] ∈ gridTorusRegion n p := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 p.1.pos
  rw [lt_div_iff₀' hn] at hs ht
  rw [gridTorusPoint_add_eq]
  refine coe_mem_gridTorusRegion 0 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Int.cast_zero,
      add_zero, mul_add, mul_div_cancel₀ _ hn.ne'] <;>
    linarith [mul_pos hn hs₀, mul_pos hn ht₀]

/-- The centre `x_p + (1 / (2 n), 1 / (2 n))` of the square `R_p` lies in it. -/
private theorem gridTorusPoint_add_centre_mem_gridTorusRegion (p : Fin n × Fin n) :
    gridTorusPoint n p +
        ![((1 / (2 * n) : ℝ) : UnitAddCircle), ((1 / (2 * n) : ℝ) : UnitAddCircle)] ∈
      gridTorusRegion n p := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 p.1.pos
  have h : (0 : ℝ) < 1 / (2 * n) := by positivity
  have h' : 1 / (2 * n) < (1 / n : ℝ) := by
    rw [one_div_lt_one_div (by positivity) hn]
    linarith
  exact gridTorusPoint_add_mem_gridTorusRegion p h h' h h'

/-- Each region `R_p` is nonempty. -/
theorem gridTorusRegion_nonempty (p : Fin n × Fin n) : (gridTorusRegion n p).Nonempty :=
  ⟨_, gridTorusPoint_add_centre_mem_gridTorusRegion p⟩

/-- The regions are connected: each is the image of a convex square. -/
theorem isConnected_gridTorusRegion (p : Fin n × Fin n) : IsConnected (gridTorusRegion n p) :=
  ⟨gridTorusRegion_nonempty p, (convex_gridSquare p).isPreconnected.image _
    UnitAddTorus.isOpenQuotientMap_coe.continuous.continuousOn⟩

/-- **The regions are pairwise disjoint.** Two lifts of a common point differ by an integer vector
`m`, and each coordinate of a lift determines its grid index. -/
theorem pairwise_disjoint_gridTorusRegion : Pairwise (Disjoint on (gridTorusRegion n)) := by
  intro p q hpq
  refine disjoint_left.2 fun x hp hq ↦ hpq ?_
  obtain ⟨v, rfl, hv₀, hv₁, hv₂, hv₃⟩ := mem_gridTorusRegion_iff.1 hp
  obtain ⟨w, hw, hw₀, hw₁, hw₂, hw₃⟩ := mem_gridTorusRegion_iff.1 hq
  obtain ⟨m, rfl⟩ := UnitAddTorus.coe_eq_coe_iff.1 hw.symm
  simp only [Pi.add_apply, mul_add] at hw₀ hw₁ hw₂ hw₃
  exact Prod.ext
    (Fin.ext (Nat.eq_of_mem_Ioo_of_add_mul_mem_Ioo p.1.isLt q.1.isLt (m 0) ⟨hv₀, hv₁⟩ ⟨hw₀, hw₁⟩))
    (Fin.ext (Nat.eq_of_mem_Ioo_of_add_mul_mem_Ioo p.2.isLt q.2.isLt (m 1) ⟨hv₂, hv₃⟩ ⟨hw₂, hw₃⟩))

/-! ### The complement of the circles -/

/-- A real `y` with `n y ∈ ℤ` reduces modulo one to a grid line coordinate `r / n`, and
conversely. -/
private theorem exists_intCast_eq_mul_iff [NeZero n] {y : ℝ} :
    (∃ m : ℤ, (m : ℝ) = n * y) ↔ ∃ r : Fin n, gridLineCoord n r = (y : UnitAddCircle) := by
  have h : (∃ m : ℤ, (m : ℝ) = n * y) ↔ n • (y : UnitAddCircle) = 0 := by
    simp only [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff, zsmul_eq_mul,
      mul_one]
  rw [h, AddCircle.nsmul_eq_zero_iff (NeZero.pos n)]
  simp only [gridLineCoord_def, mul_one]
  exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨⟨m, hm⟩, h⟩, fun ⟨r, h⟩ ↦ ⟨r, r.isLt, h⟩⟩

/-- **The equation of the horizontal circles.** A point `[v]` of the torus lies on one of the
horizontal circles `α_r = {y = r / n}` exactly when `n v₁` is an integer. -/
theorem coe_mem_alpha_support_gridCurveSystem_iff [NeZero n] (v : Fin 2 → ℝ) :
    (fun i ↦ (v i : UnitAddCircle)) ∈ (gridCurveSystem n).alpha.support ↔
      ∃ m : ℤ, (m : ℝ) = n * v 1 := by
  rw [exists_intCast_eq_mul_iff, CircleSystem.mem_support]
  refine exists_congr fun r ↦ ⟨fun ⟨θ, h⟩ ↦ ?_, fun h ↦ ⟨(v 0 : UnitAddCircle), ?_⟩⟩
  · simpa using congr_fun h 1
  · ext i
    fin_cases i
    · simp
    · simpa using h

/-- **The equation of the vertical circles.** A point `[v]` of the torus lies on one of the
vertical circles `β_c = {x = c / n}` exactly when `n v₀` is an integer. -/
theorem coe_mem_beta_support_gridCurveSystem_iff [NeZero n] (v : Fin 2 → ℝ) :
    (fun i ↦ (v i : UnitAddCircle)) ∈ (gridCurveSystem n).beta.support ↔
      ∃ m : ℤ, (m : ℝ) = n * v 0 := by
  rw [exists_intCast_eq_mul_iff, CircleSystem.mem_support]
  refine exists_congr fun c ↦ ⟨fun ⟨θ, h⟩ ↦ ?_, fun h ↦ ⟨(v 1 : UnitAddCircle), ?_⟩⟩
  · simpa using congr_fun h 0
  · ext i
    fin_cases i
    · simpa using h
    · simp

/-- **The regions cover the complement of the circles.** The union of the regions `R_p` is the
complement of the union of the horizontal and the vertical grid circles. -/
theorem iUnion_gridTorusRegion [NeZero n] :
    ⋃ p, gridTorusRegion n p =
      ((gridCurveSystem n).alpha.support ∪ (gridCurveSystem n).beta.support)ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff, mem_union, not_or]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨hα, hβ⟩ ↦ ?_⟩
  · obtain ⟨v, rfl, hv₀, hv₁, hv₂, hv₃⟩ := mem_gridTorusRegion_iff.1 hp
    -- No integer `m` lies strictly between the integers `k` and `k + 1`.
    have hint (k : ℕ) {x : ℝ} (h₀ : (k : ℝ) < x) (h₁ : x < k + 1) : ¬∃ m : ℤ, (m : ℝ) = x := by
      rintro ⟨m, rfl⟩
      have h₀' : (k : ℤ) < m := by exact_mod_cast h₀
      have h₁' : m < k + 1 := by exact_mod_cast h₁
      omega
    rw [coe_mem_alpha_support_gridCurveSystem_iff, coe_mem_beta_support_gridCurveSystem_iff]
    exact ⟨hint p.2 hv₂ hv₃, hint p.1 hv₀ hv₁⟩
  · -- Lift `x` to `w ∈ [0, 1)²`; then neither `n w₀` nor `n w₁` is an integer.
    obtain ⟨v, rfl⟩ := UnitAddTorus.surjective_coe x
    beta_reduce at hα hβ ⊢
    set w : Fin 2 → ℝ := fun i ↦ Int.fract (v i)
    have hw : (fun i ↦ (w i : UnitAddCircle)) = fun i ↦ (v i : UnitAddCircle) :=
      UnitAddTorus.coe_eq_coe_iff.2 ⟨fun i ↦ ⌊v i⌋, by ext i; simp [w, Int.fract_add_floor]⟩
    rw [← hw, coe_mem_alpha_support_gridCurveSystem_iff] at hα
    rw [← hw, coe_mem_beta_support_gridCurveSystem_iff] at hβ
    rw [← hw]
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hnw (i : Fin 2) : (n : ℝ) * w i ∈ Set.Ico (0 : ℝ) n :=
      ⟨mul_nonneg hn.le (Int.fract_nonneg _), mul_lt_of_lt_one_right hn (Int.fract_lt_one _)⟩
    obtain ⟨c, hc₀, hc₁⟩ := exists_fin_mem_Ioo_of_mem_Ico (hnw 0)
      fun m hm ↦ hβ ⟨m, by exact_mod_cast hm⟩
    obtain ⟨r, hr₀, hr₁⟩ := exists_fin_mem_Ioo_of_mem_Ico (hnw 1)
      fun m hm ↦ hα ⟨m, by exact_mod_cast hm⟩
    exact ⟨(c, r), coe_mem_gridTorusRegion 0 (by simpa using hc₀) (by simpa using hc₁)
      (by simpa using hr₀) (by simpa using hr₁)⟩

/-- **The regions are the connected components of the complement of the circles.** For `x` in the
region `R_p`, the connected component of `x` in the complement of the grid circles is `R_p`. -/
theorem connectedComponentIn_eq_gridTorusRegion [NeZero n] {p : Fin n × Fin n}
    {x : UnitAddTorus (Fin 2)} (hx : x ∈ gridTorusRegion n p) :
    connectedComponentIn ((gridCurveSystem n).alpha.support ∪ (gridCurveSystem n).beta.support)ᶜ
      x = gridTorusRegion n p := by
  rw [← iUnion_gridTorusRegion]
  exact (isConnected_gridTorusRegion p).isPreconnected.connectedComponentIn_iUnion_eq
    isOpen_gridTorusRegion pairwise_disjoint_gridTorusRegion hx

variable (n) in
/-- **The regions are the connected components.** `p ↦ R_p` is a bijection from `Fin n × Fin n`
onto the connected components of the complement of the grid circles: the component of `p` has the
carrier `R_p` (`TauCeti.carrierIn_gridTorusRegionEquiv`), and the component of a point of `R_p` is
that of `p` (`TauCeti.gridTorusRegionEquiv_symm_mk`). -/
def gridTorusRegionEquiv [NeZero n] :
    Fin n × Fin n ≃ ConnectedComponents
      ↥((gridCurveSystem n).alpha.support ∪ (gridCurveSystem n).beta.support)ᶜ :=
  (ConnectedComponents.equivOfIsOpenOfIsConnected isOpen_gridTorusRegion
    pairwise_disjoint_gridTorusRegion iUnion_gridTorusRegion isConnected_gridTorusRegion).symm

/-- The connected component of the complement of the grid circles corresponding to `p` is the
region `R_p`. -/
@[simp]
theorem carrierIn_gridTorusRegionEquiv [NeZero n] (p : Fin n × Fin n) :
    (gridTorusRegionEquiv n p).carrierIn = gridTorusRegion n p :=
  ConnectedComponents.carrierIn_equivOfIsOpenOfIsConnected_symm_apply _ _ _ _ p

/-- A point of the region `R_p` lies in the connected component of the complement of the grid
circles corresponding to `p`. -/
theorem gridTorusRegionEquiv_symm_mk [NeZero n] {p : Fin n × Fin n}
    (x : ↥((gridCurveSystem n).alpha.support ∪ (gridCurveSystem n).beta.support)ᶜ)
    (hx : (x : UnitAddTorus (Fin 2)) ∈ gridTorusRegion n p) :
    (gridTorusRegionEquiv n).symm (.mk x) = p :=
  ConnectedComponents.equivOfIsOpenOfIsConnected_mk _ _ _ _ x hx

/-! ### The regions to either side of the arcs, and the markings -/

/-- The grid point before `x_{(c, r)}` along a horizontal circle is `x_{(c, r)}` moved by
`(-1 / n, 0)`. -/
private theorem gridTorusPoint_finRotate_symm_fst_add (p : Fin n × Fin n) (s t : ℝ) :
    gridTorusPoint n ((finRotate n).symm p.1, p.2) +
        ![((1 / n + s : ℝ) : UnitAddCircle), (t : UnitAddCircle)] =
      gridTorusPoint n p + ![(s : UnitAddCircle), (t : UnitAddCircle)] := by
  have h := gridLineCoord_finRotate ((finRotate n).symm p.1)
  rw [Equiv.apply_symm_apply] at h
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, gridTorusPoint_apply_zero, Matrix.cons_val_zero, h,
      AddCircle.coe_add, gridLineCoord_def]
    abel
  · simp

/-- The grid point before `x_{(c, r)}` along a vertical circle is `x_{(c, r)}` moved by
`(0, -1 / n)`. -/
private theorem gridTorusPoint_finRotate_symm_snd_add (p : Fin n × Fin n) (s t : ℝ) :
    gridTorusPoint n (p.1, (finRotate n).symm p.2) +
        ![(s : UnitAddCircle), ((1 / n + t : ℝ) : UnitAddCircle)] =
      gridTorusPoint n p + ![(s : UnitAddCircle), (t : UnitAddCircle)] := by
  have h := gridLineCoord_finRotate ((finRotate n).symm p.2)
  rw [Equiv.apply_symm_apply] at h
  ext i
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Pi.add_apply, gridTorusPoint_apply_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, h, AddCircle.coe_add, gridLineCoord_def]
    abel

namespace GridDiagram

variable [NeZero n] (G : GridDiagram n)

/-- **The region to the left of an arc of `α`.** The arc of the horizontal circle `α_r` from the
grid point `x_p` to the next one consists of the points `x_p + (s, 0)`, `0 < s < 1 / n`. Pushed off
it in its left normal direction `(0, 1)` by `0 < ε < 1 / n`, they lie in the region `R_k` of the
torus for the region `k = alphaLeft p` of `G.heegaardRegionSystem`. -/
theorem gridTorusPoint_add_mem_gridTorusRegion_alphaLeft (p : Fin n × Fin n) {s ε : ℝ}
    (hs₀ : 0 < s) (hs : s < 1 / n) (hε₀ : 0 < ε) (hε : ε < 1 / n) :
    gridTorusPoint n p + ![(s : UnitAddCircle), (ε : UnitAddCircle)] ∈
      gridTorusRegion n (G.heegaardRegionSystem.alphaLeft p) := by
  rw [heegaardRegionSystem_alphaLeft]
  exact gridTorusPoint_add_mem_gridTorusRegion p hs₀ hs hε₀ hε

/-- **The region to the right of an arc of `α`.** The points `x_p + (s, 0)`, `0 < s < 1 / n`, of
the arc of the horizontal circle `α_r` from the grid point `x_p`, pushed off it in its right normal
direction `(0, -1)` by `0 < ε < 1 / n`, lie in the region `R_k` of the torus for the region
`k = alphaRight p` of `G.heegaardRegionSystem`. -/
theorem gridTorusPoint_add_mem_gridTorusRegion_alphaRight (p : Fin n × Fin n) {s ε : ℝ}
    (hs₀ : 0 < s) (hs : s < 1 / n) (hε₀ : 0 < ε) (hε : ε < 1 / n) :
    gridTorusPoint n p + ![(s : UnitAddCircle), ((-ε : ℝ) : UnitAddCircle)] ∈
      gridTorusRegion n (G.heegaardRegionSystem.alphaRight p) := by
  rw [heegaardRegionSystem_alphaRight, ← gridTorusPoint_finRotate_symm_snd_add,
    ← sub_eq_add_neg]
  exact gridTorusPoint_add_mem_gridTorusRegion _ hs₀ hs (by linarith) (by linarith)

/-- **The region to the left of an arc of `β`.** The arc of the vertical circle `β_c` from the
grid point `x_p` to the next one consists of the points `x_p + (0, s)`, `0 < s < 1 / n`. Pushed off
it in its left normal direction `(-1, 0)` by `0 < ε < 1 / n`, they lie in the region `R_k` of the
torus for the region `k = betaLeft p` of `G.heegaardRegionSystem`. -/
theorem gridTorusPoint_add_mem_gridTorusRegion_betaLeft (p : Fin n × Fin n) {s ε : ℝ}
    (hs₀ : 0 < s) (hs : s < 1 / n) (hε₀ : 0 < ε) (hε : ε < 1 / n) :
    gridTorusPoint n p + ![((-ε : ℝ) : UnitAddCircle), (s : UnitAddCircle)] ∈
      gridTorusRegion n (G.heegaardRegionSystem.betaLeft p) := by
  rw [heegaardRegionSystem_betaLeft, ← gridTorusPoint_finRotate_symm_fst_add,
    ← sub_eq_add_neg]
  exact gridTorusPoint_add_mem_gridTorusRegion _ (by linarith) (by linarith) hs₀ hs

/-- **The region to the right of an arc of `β`.** The points `x_p + (0, s)`, `0 < s < 1 / n`, of
the arc of the vertical circle `β_c` from the grid point `x_p`, pushed off it in its right normal
direction `(1, 0)` by `0 < ε < 1 / n`, lie in the region `R_k` of the torus for the region
`k = betaRight p` of `G.heegaardRegionSystem`. -/
theorem gridTorusPoint_add_mem_gridTorusRegion_betaRight (p : Fin n × Fin n) {s ε : ℝ}
    (hs₀ : 0 < s) (hs : s < 1 / n) (hε₀ : 0 < ε) (hε : ε < 1 / n) :
    gridTorusPoint n p + ![(ε : UnitAddCircle), (s : UnitAddCircle)] ∈
      gridTorusRegion n (G.heegaardRegionSystem.betaRight p) := by
  rw [heegaardRegionSystem_betaRight]
  exact gridTorusPoint_add_mem_gridTorusRegion p hε₀ hε hs₀ hs

/-- The markings of a grid diagram on the torus: the `O`-marking `Sum.inl c` of the column `c`
at the centre of the square `(c, O c)`, and the `X`-marking `Sum.inr c` at the centre of the
square `(c, X c)`. These are the basepoints `w` and `z` of the multi-pointed Heegaard diagram. -/
def torusMarking (w : Fin n ⊕ Fin n) : UnitAddTorus (Fin 2) :=
  gridTorusPoint n (G.heegaardRegionSystem.basepoint w) +
    ![((1 / (2 * n) : ℝ) : UnitAddCircle), ((1 / (2 * n) : ℝ) : UnitAddCircle)]

/-- The `O`-marking of the column `c` lies at the centre of the square `(c, O c)`. -/
theorem torusMarking_inl (c : Fin n) :
    G.torusMarking (Sum.inl c) = gridTorusPoint n (c, G.O c) +
      ![((1 / (2 * n) : ℝ) : UnitAddCircle), ((1 / (2 * n) : ℝ) : UnitAddCircle)] :=
  by rw [torusMarking, heegaardRegionSystem_basepoint_inl]

/-- The `X`-marking of the column `c` lies at the centre of the square `(c, X c)`. -/
theorem torusMarking_inr (c : Fin n) :
    G.torusMarking (Sum.inr c) = gridTorusPoint n (c, G.X c) +
      ![((1 / (2 * n) : ℝ) : UnitAddCircle), ((1 / (2 * n) : ℝ) : UnitAddCircle)] :=
  by rw [torusMarking, heegaardRegionSystem_basepoint_inr]

/-- A marking lies in the region of its basepoint. -/
theorem torusMarking_mem_gridTorusRegion (w : Fin n ⊕ Fin n) :
    G.torusMarking w ∈ gridTorusRegion n (G.heegaardRegionSystem.basepoint w) :=
  gridTorusPoint_add_centre_mem_gridTorusRegion _

/-- The markings lie off the grid circles. -/
theorem torusMarking_mem_compl (w : Fin n ⊕ Fin n) :
    G.torusMarking w ∈
      ((gridCurveSystem n).alpha.support ∪ (gridCurveSystem n).beta.support)ᶜ := by
  rw [← iUnion_gridTorusRegion]
  exact mem_iUnion_of_mem _ (G.torusMarking_mem_gridTorusRegion w)

/-- **The basepoints are the regions of the markings.** The connected component of the complement
of the grid circles containing the marking `w` is the region `basepoint w` of
`G.heegaardRegionSystem`: the square `(c, O c)` for the `O`-marking of the column `c`, and
`(c, X c)` for its `X`-marking. -/
theorem gridTorusRegionEquiv_symm_mk_torusMarking (w : Fin n ⊕ Fin n) :
    (gridTorusRegionEquiv n).symm (.mk ⟨G.torusMarking w, G.torusMarking_mem_compl w⟩) =
      G.heegaardRegionSystem.basepoint w :=
  gridTorusRegionEquiv_symm_mk _ (G.torusMarking_mem_gridTorusRegion w)

end GridDiagram

end TauCeti
