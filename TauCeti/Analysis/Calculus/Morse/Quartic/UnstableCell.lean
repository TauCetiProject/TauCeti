/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.Basic
public import TauCeti.Topology.Compactification.SeparationMatrix
public import TauCeti.Topology.Compactification.SeparationMatrix.Polytope

/-!
# The compactified unstable cell of the Euclidean quartic

The origin is the critical point of maximal index of the Euclidean quartic
`∑ i, (yᵢ² - 1)² / 4` on `ι → ℝ`. The points of the cube `[-1, 1]^ι` flowing backward to it form
the open cube `(-1, 1)^ι` (`TauCeti.tendsto_quarticWellSumFlow_atBot_zero_iff`): this is its
unstable cell. Every other critical point `p` has the unstable cell of the origin of the quartic
on its zero coordinates `{i // p i = 0}`, the other coordinates staying at `p i = ±1`. This file
constructs the compactification of the unstable cell by broken half-trajectories.

A point `y` of the open cell is the end of the half-trajectory from the origin through `y`. Along
it each coordinate with `y i ≠ 0` moves from `0` towards `±1`. As `y` approaches the boundary of
the cube, some coordinates reach `±1`, and the limiting broken half-trajectory remembers the order
and the time separations with which they arrived. The arrival is measured by the **arrival time**
`ψ(x) = -log (1 - x²) / 2` (`TauCeti.quarticCellTime`): it is smooth on `(-1, 1)`, vanishes at
`0` and tends to `∞` at `±1`, and it differs from the time coordinate `U(|x|)` of the flow by
`log |x|` (`TauCeti.intervalBaseTimeCoordinate_abs_eq_log_add_quarticCellTime`), which vanishes at
`±1`. Unlike `U(|x|)`, it stays finite where a coordinate has not left `0`.

The **compactified unstable cell** `TauCeti.quarticCompactifiedCell ι` is the closure of the graph
of `y ↦ separationMatrix (ψ ∘ y)` over the open cell, in `(ι → ℝ) × (ι → ι → EReal)`. Its points
are described by `TauCeti.mem_quarticCompactifiedCell_iff`: when finitely many coordinates of `y`
are at `±1`, a pair `(y, D)` lies in it exactly when `y` lies in the closed cube, the restriction
of `D` to the coordinates `{i // |y i| = 1}` that have arrived is an extended separation matrix
(`TauCeti.IsSeparationMatrix`), and the other entries of `D` are the differences `ψ(yᵢ) - ψ(yⱼ)`
of the extended arrival times (`TauCeti.quarticCellTimeEReal`, equal to `⊤` at `±1`). So:

* **Compactness.** The compactified cell is compact
  (`TauCeti.isCompact_quarticCompactifiedCell`) and projects onto the closed cube
  (`TauCeti.image_fst_quarticCompactifiedCell`).
* **The open cell.** The graph map `TauCeti.quarticCellPoint` is an embedding of the open cell
  (`TauCeti.isEmbedding_quarticCellPoint`) onto the part of the compactified cell over the open
  cube (`TauCeti.image_quarticCellPoint_eq_inter`), which is dense in it
  (`TauCeti.denseRange_quarticCellPoint`) and, for finite `ι`, open in it.
* **The fibres.** Over a point `y` of the closed cube with finitely many coordinates at `±1`, the
  compactified cell is homeomorphic to the extended separation matrices of the arrived coordinates
  (`TauCeti.quarticCompactifiedCellFiberHomeomorph`). Let `r` be the critical point with
  `r i = y i` when `|y i| = 1` and `r i = 0` otherwise, so that `y` lies in the unstable cell of
  `r`. The arrived coordinates are the moving coordinates of the trajectories from the origin to
  `r`, and their extended separation matrices form the compactified space of these trajectories
  (`TauCeti.Analysis.Calculus.Morse.Quartic.Compactification`). So, as a set, the compactified
  cell is the union over the critical points `r` of the products of the compactified trajectory
  spaces from the origin to `r` with the unstable cells of `r`.
* **Time separations.** On a sequence of points of the open cell converging in the compactified
  cell, the entries of the limit between arrived coordinates are the limits of the separations
  `U(|yᵢ|) - U(|yⱼ|)` of their time coordinates
  (`TauCeti.tendsto_intervalBaseTimeCoordinate_sub_of_tendsto_quarticCellPoint`), the time shifts
  of the trajectories through these points. So convergence in the compactified cell implies
  convergence of the time separations of the arriving coordinates, as used for the compactified
  trajectory spaces.

For the square, `ι` with two elements, the fibre over a point with at most one coordinate equal to
`±1` is a single point (`TauCeti.existsUnique_mem_quarticCompactifiedCell`), while over each of
the four vertices the entry `D i j` identifies the fibre with the closed interval
`EReal = [-∞, ∞]` (`TauCeti.quarticCompactifiedCellFiberHomeomorphEReal`); both come from the
fibre homeomorphism and the extended separation matrices on at most two indices
(`TauCeti.IsSeparationMatrix.eq_zero`, `TauCeti.isSeparationMatrixHomeomorphEReal`). So the
compactified cell is the square with its four vertices replaced by intervals, as in the octagon of
the vertex-truncated square; the endpoints `±∞` of such an interval are the two twice-broken
half-trajectories through the midpoints of the adjacent edges. In any dimension, the fibre over
a point of the cube with at most three coordinates at `±1` is the separation polytope of these
coordinates (`TauCeti.quarticCompactifiedCellFiberHomeomorphSeparationPolytope`,
`TauCeti.isSeparationMatrixHomeomorphSeparationPolytope`): for the cube `[-1, 1]³` it is a point
over the open faces of dimension two and three, a segment over the open edges, and a hexagon
over each of the eight vertices, whose six edges are the once-broken and whose six vertices the
twice-broken trajectories from the origin to the vertex. This file does not construct corner
charts of the compactified cell or its stratification by chains of critical points, whose
combinatorics is `TauCeti.Analysis.Calculus.Morse.Quartic.Faces`.

## Main definitions

* `TauCeti.quarticCellTime`, `TauCeti.quarticCellTimeEReal`: the arrival time and its extension
  by `⊤` at `±1`.
* `TauCeti.quarticCellPoint`: a point of the open cell with the separation matrix of its arrival
  times.
* `TauCeti.quarticCompactifiedCell`: the compactified unstable cell of the origin.
* `TauCeti.quarticCompactifiedCellFiberHomeomorph`: its fibre over a point of the cube.
* `TauCeti.quarticCompactifiedCellFiberHomeomorphSeparationPolytope`: its fibre over a point of
  the cube with at most three coordinates at `±1`, as a polytope.

## Main results

* `TauCeti.mem_quarticCompactifiedCell_iff`: the points of the compactified cell.
* `TauCeti.isCompact_quarticCompactifiedCell`, `TauCeti.image_fst_quarticCompactifiedCell`,
  `TauCeti.isEmbedding_quarticCellPoint`, `TauCeti.image_quarticCellPoint_eq_inter`,
  `TauCeti.denseRange_quarticCellPoint`: the compactified cell is compact, lies over the closed cube
  and contains the open cell as a dense subset, which is open for finite `ι`.
* `TauCeti.tendsto_intervalBaseTimeCoordinate_sub_of_tendsto_quarticCellPoint`: convergence in the
  compactified cell implies convergence of the time separations of the arriving coordinates.
* `TauCeti.existsUnique_mem_quarticCompactifiedCell`,
  `TauCeti.quarticCompactifiedCellFiberHomeomorphEReal`: the fibres over the points with at most
  one, and with exactly two, arrived coordinates.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (the compactified unstable manifolds, whose strata are
  products of trajectory spaces with an unstable manifold, and the comparison with cellular
  homology).
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. 18 (2012), 369–450, arXiv:1205.0713 (compactified trajectory and
  half-trajectory spaces with their broken ends).
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {ι : Type*}

/-! ### The arrival time of a coordinate -/

/-- The **arrival time** `ψ(x) = -log (1 - x²) / 2` of a coordinate `x ∈ (-1, 1)`. It vanishes at
`0`, tends to `∞` at `±1`, and differs from the time coordinate `U(|x|)` of the flow by `log |x|`
(`TauCeti.intervalBaseTimeCoordinate_abs_eq_log_add_quarticCellTime`). -/
def quarticCellTime (x : ℝ) : ℝ := -Real.log (1 - x ^ 2) / 2

theorem quarticCellTime_apply (x : ℝ) : quarticCellTime x = -Real.log (1 - x ^ 2) / 2 :=
  (rfl)

/-- In the open interval, `e^{2 ψ(x)} = 1 / (1 - x²)` for the arrival time `ψ`. -/
theorem exp_quarticCellTime_sq {x : ℝ} (hx : |x| < 1) :
    Real.exp (quarticCellTime x) ^ 2 = (1 - x ^ 2)⁻¹ := by
  have h : 0 < 1 - x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  rw [← Real.exp_natCast_mul, quarticCellTime_apply, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Real.exp_neg, Real.exp_log h]

@[simp]
theorem quarticCellTime_neg (x : ℝ) : quarticCellTime (-x) = quarticCellTime x := by
  simp [quarticCellTime_apply]

@[simp]
theorem quarticCellTime_zero : quarticCellTime 0 = 0 := by
  simp [quarticCellTime_apply]

/-- The time coordinate `U(|x|)` of the flow is the arrival time plus `log |x|`. -/
theorem intervalBaseTimeCoordinate_abs_eq_log_add_quarticCellTime (x : ℝ) :
    intervalBaseTimeCoordinate |x| = Real.log |x| + quarticCellTime x := by
  rw [intervalBaseTimeCoordinate_apply, quarticCellTime_apply, sq_abs]
  ring

/-- The arrival time is continuous on `(-1, 1)`. -/
theorem continuousOn_quarticCellTime : ContinuousOn quarticCellTime (Ioo (-1) 1) := by
  have h : ∀ x ∈ Ioo (-1 : ℝ) 1, 1 - x ^ 2 ≠ 0 := fun x hx ↦ by nlinarith [hx.1, hx.2]
  exact ((continuousOn_const.sub (continuousOn_pow 2)).log h).neg.div_const 2

/-- On `(-1, 1)` the arrival time is strictly increasing in the absolute value. -/
theorem quarticCellTime_lt_quarticCellTime_iff {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    quarticCellTime x < quarticCellTime y ↔ |x| < |y| := by
  have hx' : 0 < 1 - x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  have hy' : 0 < 1 - y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
  rw [quarticCellTime_apply, quarticCellTime_apply, div_lt_div_iff_of_pos_right two_pos,
    neg_lt_neg_iff, Real.log_lt_log_iff hy' hx', sub_lt_sub_iff_left, sq_lt_sq]

/-- For `c = ±1` and `s ≥ 0`, the point `c √(1 - e^{-2s})` has arrival time `s`. -/
theorem quarticCellTime_mul_sqrt {c : ℝ} (hc : |c| = 1) {s : ℝ} (hs : 0 ≤ s) :
    quarticCellTime (c * √(1 - Real.exp (-(2 * s)))) = s := by
  have h₀ : 0 ≤ 1 - Real.exp (-(2 * s)) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hc₂ : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
  rw [quarticCellTime_apply, mul_pow, hc₂, one_mul, Real.sq_sqrt h₀, sub_sub_cancel,
    Real.log_exp]
  ring

/-- The **extended arrival time**: the arrival time `ψ(x)` as an extended real on `(-1, 1)`, and
`⊤` at `±1`, where the coordinate has arrived. It is continuous on `[-1, 1]`
(`TauCeti.continuousOn_quarticCellTimeEReal`). -/
def quarticCellTimeEReal (x : ℝ) : EReal := if |x| = 1 then ⊤ else (quarticCellTime x : EReal)

theorem quarticCellTimeEReal_of_abs_eq_one {x : ℝ} (h : |x| = 1) : quarticCellTimeEReal x = ⊤ :=
  ite_eq_left h

theorem quarticCellTimeEReal_of_abs_ne_one {x : ℝ} (h : |x| ≠ 1) :
    quarticCellTimeEReal x = quarticCellTime x :=
  ite_eq_right h

@[simp]
theorem quarticCellTimeEReal_eq_top_iff {x : ℝ} : quarticCellTimeEReal x = ⊤ ↔ |x| = 1 := by
  by_cases h : |x| = 1
  · simp [quarticCellTimeEReal_of_abs_eq_one h, h]
  · simp [quarticCellTimeEReal_of_abs_ne_one h, h]

@[simp]
theorem quarticCellTimeEReal_ne_bot (x : ℝ) : quarticCellTimeEReal x ≠ ⊥ := by
  by_cases h : |x| = 1
  · simp [quarticCellTimeEReal_of_abs_eq_one h]
  · simp [quarticCellTimeEReal_of_abs_ne_one h]

/-- The extended arrival time depends only on the absolute value of the coordinate. -/
@[simp]
theorem quarticCellTimeEReal_abs (x : ℝ) : quarticCellTimeEReal |x| = quarticCellTimeEReal x := by
  simp only [quarticCellTimeEReal, abs_abs, quarticCellTime_apply, sq_abs]

/-- The extended arrival time is continuous on `[-1, 1]`: the arrival time tends to `⊤` at `±1`. -/
theorem continuousOn_quarticCellTimeEReal : ContinuousOn quarticCellTimeEReal (Icc (-1) 1) := by
  intro x hx
  by_cases h : |x| = 1
  · rw [ContinuousWithinAt, quarticCellTimeEReal_of_abs_eq_one h, EReal.tendsto_nhds_top_iff_real]
    intro r
    have hx₂ : 1 - x ^ 2 = 0 := by rw [← sq_abs, h]; ring
    have hlt : ∀ᶠ z in 𝓝 x, 1 - z ^ 2 < Real.exp (-(2 * r)) :=
      (by fun_prop : Continuous fun z : ℝ ↦ 1 - z ^ 2).continuousAt.eventually_lt
        continuousAt_const (by rw [hx₂]; exact Real.exp_pos _)
    filter_upwards [nhdsWithin_le_nhds hlt, self_mem_nhdsWithin] with z hz hzI
    by_cases hz₁ : |z| = 1
    · rw [quarticCellTimeEReal_of_abs_eq_one hz₁]
      exact EReal.coe_lt_top r
    · rw [quarticCellTimeEReal_of_abs_ne_one hz₁, EReal.coe_lt_coe_iff, quarticCellTime_apply]
      have hz₂ : |z| < 1 := lt_of_le_of_ne (abs_le.2 ⟨hzI.1, hzI.2⟩) hz₁
      have hpos : 0 < 1 - z ^ 2 := by nlinarith [abs_nonneg z, sq_abs z]
      have := (Real.log_lt_iff_lt_exp hpos).2 hz
      linarith
  · have hx' : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (lt_of_le_of_ne (abs_le.2 ⟨hx.1, hx.2⟩) h)
    refine ((continuous_coe_real_ereal.continuousAt.comp
      (continuousOn_quarticCellTime.continuousAt (Ioo_mem_nhds hx'.1 hx'.2))).congr ?_)
      |>.continuousWithinAt
    filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with z hz
    rw [Function.comp_apply, quarticCellTimeEReal_of_abs_ne_one (abs_lt.2 hz).ne]

/-- Differences of extended arrival times converge, unless both limits are `±1`. -/
private theorem tendsto_quarticCellTimeEReal_sub {α : Type*} {l : Filter α} {u v : α → ℝ}
    {a b : ℝ} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hu' : ∀ᶠ x in l, u x ∈ Icc (-1) 1) (hv' : ∀ᶠ x in l, v x ∈ Icc (-1) 1)
    (ha : a ∈ Icc (-1) 1) (hb : b ∈ Icc (-1) 1) (hab : |a| ≠ 1 ∨ |b| ≠ 1) :
    Tendsto (fun x ↦ quarticCellTimeEReal (u x) - quarticCellTimeEReal (v x)) l
      (𝓝 (quarticCellTimeEReal a - quarticCellTimeEReal b)) := by
  have hψu := (continuousOn_quarticCellTimeEReal a ha).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hu, hu'⟩)
  have hψv := (continuousOn_quarticCellTimeEReal b hb).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hv, hv'⟩)
  simp only [sub_eq_add_neg]
  refine EReal.Tendsto.add hψu ((continuous_neg.tendsto _).comp hψv) ?_
    (.inl (quarticCellTimeEReal_ne_bot a))
  rcases hab with h | h
  · exact .inl (by rwa [Ne, quarticCellTimeEReal_eq_top_iff])
  · exact .inr (by rwa [Ne, EReal.neg_eq_bot_iff, quarticCellTimeEReal_eq_top_iff])

/-! ### The compactified unstable cell -/

/-- The point of the compactified unstable cell recorded by a point `y` of the open cell: `y`
itself, with the separation matrix of the arrival times of its coordinates. -/
def quarticCellPoint (y : ι → ℝ) : (ι → ℝ) × (ι → ι → EReal) :=
  (y, separationMatrix fun i ↦ quarticCellTime (y i))

@[simp]
theorem quarticCellPoint_fst (y : ι → ℝ) : (quarticCellPoint y).1 = y :=
  (rfl)

@[simp]
theorem quarticCellPoint_snd (y : ι → ℝ) :
    (quarticCellPoint y).2 = separationMatrix fun i ↦ quarticCellTime (y i) :=
  (rfl)

/-- On the open cell, the entries of the separation matrix of the arrival times are the
differences of the extended arrival times. -/
private theorem separationMatrix_quarticCellTime_apply {y : ι → ℝ}
    (hy : y ∈ univ.pi fun _ ↦ Ioo (-1 : ℝ) 1) (i j : ι) :
    separationMatrix (fun i ↦ quarticCellTime (y i)) i j =
      quarticCellTimeEReal (y i) - quarticCellTimeEReal (y j) := by
  rw [separationMatrix_apply, quarticCellTimeEReal_of_abs_ne_one (abs_lt.2 (hy i trivial)).ne,
    quarticCellTimeEReal_of_abs_ne_one (abs_lt.2 (hy j trivial)).ne, EReal.coe_sub]

variable (ι) in
/-- The **compactified unstable cell** of the origin for the Euclidean quartic on `ι → ℝ`: the
closure of the points `TauCeti.quarticCellPoint y` of the open cell `(-1, 1)^ι`. Its points over
`y` are the extended separation matrices of the coordinates `{i // |y i| = 1}`
(`TauCeti.mem_quarticCompactifiedCell_iff`), which record the broken half-trajectories ending at
`y`. -/
def quarticCompactifiedCell : Set ((ι → ℝ) × (ι → ι → EReal)) :=
  closure (quarticCellPoint '' univ.pi fun _ ↦ Ioo (-1) 1)

variable (ι) in
theorem quarticCompactifiedCell_def :
    quarticCompactifiedCell ι = closure (quarticCellPoint '' univ.pi fun _ ↦ Ioo (-1) 1) :=
  (rfl)

variable (ι) in
theorem isClosed_quarticCompactifiedCell : IsClosed (quarticCompactifiedCell ι) :=
  isClosed_closure

/-- The points of the open cell lie in the compactified cell. -/
theorem quarticCellPoint_mem_quarticCompactifiedCell {y : ι → ℝ}
    (hy : y ∈ univ.pi fun _ ↦ Ioo (-1 : ℝ) 1) :
    quarticCellPoint y ∈ quarticCompactifiedCell ι :=
  subset_closure (mem_image_of_mem _ hy)

/-- **The open cell is dense in the compactified cell.** -/
theorem denseRange_quarticCellPoint :
    DenseRange fun y : univ.pi (fun _ : ι ↦ Ioo (-1 : ℝ) 1) ↦
      (⟨quarticCellPoint y, quarticCellPoint_mem_quarticCompactifiedCell y.property⟩ :
        quarticCompactifiedCell ι) := by
  rw [DenseRange, Subtype.dense_iff, ← range_comp]
  exact closure_mono (image_eq_range _ _).subset

/-- The points of the compactified cell lie over the closed cube, and the entries of `D` between
coordinates not both at `±1` are differences of extended arrival times. -/
private theorem of_mem_quarticCompactifiedCell {y : ι → ℝ} {D : ι → ι → EReal}
    (h : (y, D) ∈ quarticCompactifiedCell ι) :
    y ∈ Icc (-1) 1 ∧
      (∀ i j, (|y i| ≠ 1 ∨ |y j| ≠ 1) →
        D i j = quarticCellTimeEReal (y i) - quarticCellTimeEReal (y j)) := by
  have := mem_closure_iff_nhdsWithin_neBot.1 h
  set l := 𝓝[quarticCellPoint '' univ.pi fun _ ↦ Ioo (-1 : ℝ) 1] (y, D)
  have hl : Tendsto id l (𝓝 (y, D)) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hcoord (i : ι) : Tendsto (fun x : (ι → ℝ) × (ι → ι → EReal) ↦ x.1 i) l (𝓝 (y i)) :=
    tendsto_pi_nhds.1 hl.fst_nhds i
  have hentry (i j : ι) : Tendsto (fun x : (ι → ℝ) × (ι → ι → EReal) ↦ x.2 i j) l
      (𝓝 (D i j)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hl.snd_nhds i) j
  have hev : ∀ᶠ x in l, x.1 ∈ (univ.pi fun _ ↦ Ioo (-1 : ℝ) 1) ∧
      x.2 = separationMatrix fun i ↦ quarticCellTime (x.1 i) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨hz, rfl⟩
  have hIcc (i : ι) : ∀ᶠ x in l, x.1 i ∈ Icc (-1 : ℝ) 1 :=
    hev.mono fun x hx ↦ Ioo_subset_Icc_self (hx.1 i trivial)
  have hy (i : ι) : y i ∈ Icc (-1 : ℝ) 1 := isClosed_Icc.mem_of_tendsto (hcoord i) (hIcc i)
  refine ⟨⟨fun i ↦ (hy i).1, fun i ↦ (hy i).2⟩, fun i j hij ↦ ?_⟩
  refine tendsto_nhds_unique (hentry i j) <|
    (tendsto_quarticCellTimeEReal_sub (hcoord i) (hcoord j) (hIcc i) (hIcc j) (hy i) (hy j)
      hij).congr' ?_
  filter_upwards [hev] with x hx
  rw [hx.2, separationMatrix_quarticCellTime_apply hx.1]

/-- The points of the compactified unstable cell lie over the closed cube. -/
theorem mem_Icc_of_mem_quarticCompactifiedCell {y : ι → ℝ} {D : ι → ι → EReal}
    (h : (y, D) ∈ quarticCompactifiedCell ι) : y ∈ Icc (-1) 1 :=
  (of_mem_quarticCompactifiedCell h).1

/-- The coordinates of a point of the compactified unstable cell lie in `[-1, 1]`. -/
theorem abs_le_one_of_mem_quarticCompactifiedCell {y : ι → ℝ} {D : ι → ι → EReal}
    (h : (y, D) ∈ quarticCompactifiedCell ι) (k : ι) : |y k| ≤ 1 :=
  have hy := mem_Icc_of_mem_quarticCompactifiedCell h
  abs_le.2 ⟨hy.1 k, hy.2 k⟩

/-- At a point `(y, D)` of the compactified unstable cell, the entries of `D` between coordinates
not both at `±1` are differences of extended arrival times. -/
theorem apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell {y : ι → ℝ}
    {D : ι → ι → EReal} (h : (y, D) ∈ quarticCompactifiedCell ι) {i j : ι}
    (hij : |y i| ≠ 1 ∨ |y j| ≠ 1) :
    D i j = quarticCellTimeEReal (y i) - quarticCellTimeEReal (y j) :=
  (of_mem_quarticCompactifiedCell h).2 i j hij

/-- At a point `(y, D)` of the compactified unstable cell, a coordinate at `±1` has arrived
infinitely earlier than a coordinate not at `±1`. -/
theorem apply_eq_top_of_mem_quarticCompactifiedCell {y : ι → ℝ} {D : ι → ι → EReal}
    (h : (y, D) ∈ quarticCompactifiedCell ι) {i j : ι} (hi : |y i| = 1) (hj : |y j| ≠ 1) :
    D i j = ⊤ := by
  rw [apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell h (.inr hj),
    quarticCellTimeEReal_of_abs_eq_one hi, quarticCellTimeEReal_of_abs_ne_one hj,
    EReal.top_sub_coe]

/-- At a point `(y, D)` of the compactified unstable cell, a coordinate not at `±1` arrives
infinitely later than a coordinate at `±1`. -/
theorem apply_eq_bot_of_mem_quarticCompactifiedCell {y : ι → ℝ} {D : ι → ι → EReal}
    (h : (y, D) ∈ quarticCompactifiedCell ι) {i j : ι} (hi : |y i| ≠ 1) (hj : |y j| = 1) :
    D i j = ⊥ := by
  rw [apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell h (.inl hi),
    quarticCellTimeEReal_of_abs_eq_one hj, EReal.sub_top]

/-- At a point `(y, D)` of the compactified unstable cell, the entry of `D` between two coordinates
not at `±1` is the difference of their arrival times. -/
theorem apply_eq_coe_sub_of_mem_quarticCompactifiedCell {y : ι → ℝ} {D : ι → ι → EReal}
    (h : (y, D) ∈ quarticCompactifiedCell ι) {i j : ι} (hi : |y i| ≠ 1) (hj : |y j| ≠ 1) :
    D i j = ((quarticCellTime (y i) - quarticCellTime (y j) : ℝ) : EReal) := by
  rw [apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell h (.inl hi),
    quarticCellTimeEReal_of_abs_ne_one hi, quarticCellTimeEReal_of_abs_ne_one hj, EReal.coe_sub]

/-- At a point `(y, D)` of the compactified unstable cell, the whole matrix `D` is an extended
separation matrix. -/
theorem isSeparationMatrix_snd_of_mem_quarticCompactifiedCell {x : (ι → ℝ) × (ι → ι → EReal)}
    (hx : x ∈ quarticCompactifiedCell ι) : IsSeparationMatrix x.2 := by
  refine closure_minimal (t := Prod.snd ⁻¹' {D | IsSeparationMatrix D}) ?_
    (isClosed_setOf_isSeparationMatrix.preimage continuous_snd) hx
  rintro _ ⟨y, -, rfl⟩
  exact isSeparationMatrix_separationMatrix _

/-- Reindexing a point of the compactified unstable cell along any map of index types gives a point
of the compactified unstable cell. -/
theorem comp_mem_quarticCompactifiedCell {κ : Type*} (f : κ → ι)
    {x : (ι → ℝ) × (ι → ι → EReal)} (hx : x ∈ quarticCompactifiedCell ι) :
    ((fun k ↦ x.1 (f k)), fun k l ↦ x.2 (f k) (f l)) ∈ quarticCompactifiedCell κ := by
  refine map_mem_closure (f := fun x : (ι → ℝ) × (ι → ι → EReal) ↦
    ((fun k ↦ x.1 (f k)), fun k l ↦ x.2 (f k) (f l))) (by fun_prop) hx ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨fun k ↦ y (f k), fun k _ ↦ hy (f k) trivial, Prod.ext rfl (funext₂ fun k l ↦ by simp)⟩

/-- If a coordinate of a point of the compactified cell has arrived at `±1`, then some finite
nonempty set of coordinates has arrived infinitely earlier than all the others: those which are not
infinitely later than the given one. -/
theorem exists_finset_nonempty_forall_eq_top_of_mem_quarticCompactifiedCell [Finite ι]
    {x : (ι → ℝ) × (ι → ι → EReal)} (hx : x ∈ quarticCompactifiedCell ι) {i : ι}
    (hi : |x.1 i| = 1) :
    ∃ S : Finset ι, S.Nonempty ∧ ∀ i ∈ S, |x.1 i| = 1 ∧ ∀ j ∉ S, x.2 i j = ⊤ := by
  have hD := isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hx
  refine ⟨(Set.toFinite {j | x.2 i j ≠ ⊤}).toFinset, ⟨i, by simp [hD.apply_self]⟩, fun j hj ↦ ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hj
  refine ⟨?_, fun k hk ↦ hD.apply_eq_top_of_ne_bot_of_eq_top
    (mt hD.apply_eq_bot_iff.1 hj) (by simpa using hk)⟩
  by_contra hj₁
  exact hj (apply_eq_top_of_mem_quarticCompactifiedCell hx hi hj₁)

/-- The matrix with the entries of `E` between coordinates at `±1` and the differences of extended
arrival times elsewhere. -/
private def quarticCellExtend (y : ι → ℝ) (E : {i // |y i| = 1} → {i // |y i| = 1} → EReal) :
    ι → ι → EReal := fun i j ↦
  if h : |y i| = 1 ∧ |y j| = 1 then E ⟨i, h.1⟩ ⟨j, h.2⟩
  else quarticCellTimeEReal (y i) - quarticCellTimeEReal (y j)

private theorem quarticCellExtend_apply_of_abs_eq_one {y : ι → ℝ}
    (E : {i // |y i| = 1} → {i // |y i| = 1} → EReal) {i j : ι} (h : |y i| = 1 ∧ |y j| = 1) :
    quarticCellExtend y E i j = E ⟨i, h.1⟩ ⟨j, h.2⟩ :=
  dite_eq_left h

private theorem quarticCellExtend_apply_of_abs_ne_one {y : ι → ℝ}
    (E : {i // |y i| = 1} → {i // |y i| = 1} → EReal) {i j : ι} (h : |y i| ≠ 1 ∨ |y j| ≠ 1) :
    quarticCellExtend y E i j = quarticCellTimeEReal (y i) - quarticCellTimeEReal (y j) :=
  dite_eq_right (not_and_or.2 h)

/-- A matrix whose entries between coordinates not both at `±1` are differences of extended arrival
times is determined by its entries between the coordinates at `±1`. -/
private theorem eq_quarticCellExtend {y : ι → ℝ} {D : ι → ι → EReal}
    (hD : ∀ i j, (|y i| ≠ 1 ∨ |y j| ≠ 1) →
      D i j = quarticCellTimeEReal (y i) - quarticCellTimeEReal (y j)) :
    D = quarticCellExtend y fun i j ↦ D i j := funext₂ fun i j ↦ by
  by_cases h : |y i| = 1 ∧ |y j| = 1
  · rw [quarticCellExtend_apply_of_abs_eq_one _ h]
  · rw [quarticCellExtend_apply_of_abs_ne_one _ (not_and_or.1 h), hD i j (not_and_or.1 h)]

/-- The point of the open cell with arrival times `s` at the coordinates where `|y i| = 1`, moving
towards `y i`, and with the coordinates of `y` elsewhere. -/
private def quarticCellApprox (y : ι → ℝ) (s : {i // |y i| = 1} → ℝ) : ι → ℝ := fun k ↦
  if h : |y k| = 1 then y k * √(1 - Real.exp (-(2 * s ⟨k, h⟩))) else y k

private theorem quarticCellApprox_mem {y : ι → ℝ} (hy : y ∈ Icc (-1) 1)
    (s : {i // |y i| = 1} → ℝ) : quarticCellApprox y s ∈ univ.pi fun _ ↦ Ioo (-1 : ℝ) 1 :=
  fun k _ ↦ by
    by_cases h : |y k| = 1
    · rw [quarticCellApprox, dite_eq_left h]
      refine abs_lt.1 ?_
      rw [abs_mul, h, one_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' one_pos]
      linarith [Real.exp_pos (-(2 * s ⟨k, h⟩))]
    · rw [quarticCellApprox, dite_eq_right h]
      exact abs_lt.1 (lt_of_le_of_ne (abs_le.2 ⟨hy.1 k, hy.2 k⟩) h)

private theorem quarticCellTime_quarticCellApprox {y : ι → ℝ} {s : {i // |y i| = 1} → ℝ}
    {k : {i // |y i| = 1}} (hs : 0 ≤ s k) : quarticCellTime (quarticCellApprox y s k) = s k := by
  rw [quarticCellApprox, dite_eq_left k.property]
  exact quarticCellTime_mul_sqrt k.property hs

private theorem tendsto_quarticCellApprox {y : ι → ℝ} {s : ℕ → {i // |y i| = 1} → ℝ}
    (hs : ∀ k, Tendsto (fun n ↦ s n k) atTop atTop) :
    Tendsto (fun n ↦ quarticCellApprox y (s n)) atTop (𝓝 y) := tendsto_pi_nhds.2 fun k ↦ by
  by_cases h : |y k| = 1
  · simp only [quarticCellApprox, dite_eq_left h]
    have hexp : Tendsto (fun n ↦ Real.exp (-(2 * s n ⟨k, h⟩))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((hs _).const_mul_atTop two_pos)
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).sqrt).const_mul (y k)
  · simp only [quarticCellApprox, dite_eq_right h]
    exact tendsto_const_nhds

/-- Every extended separation matrix of the coordinates of `y` at `±1` is the limit of the
separation matrices of arrival times of points of the open cell converging to `y`. -/
private theorem quarticCellExtend_mem_quarticCompactifiedCell {y : ι → ℝ}
    [Finite {i // |y i| = 1}] (hy : y ∈ Icc (-1) 1)
    {E : {i // |y i| = 1} → {i // |y i| = 1} → EReal}
    (hE : IsSeparationMatrix E) : (y, quarticCellExtend y E) ∈ quarticCompactifiedCell ι := by
  have := Fintype.ofFinite {i // |y i| = 1}
  obtain ⟨τ, hτ⟩ := hE.exists_tendsto
  -- Shift the times of the approximating separation matrices to make them at least `n`, and
  -- give them to the arrived coordinates of points of the open cell.
  set s : ℕ → {i // |y i| = 1} → ℝ := fun n i ↦ τ n i + (n + ∑ k, |τ n k|) with hs_def
  have hs (n : ℕ) (i : {i // |y i| = 1}) : (n : ℝ) ≤ s n i := by
    have := Finset.single_le_sum (f := fun k ↦ |τ n k|) (fun k _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
    simp only [hs_def]
    linarith [neg_abs_le (τ n i)]
  have hz := tendsto_quarticCellApprox (y := y)
    fun k ↦ tendsto_atTop_mono (fun n ↦ hs n k) tendsto_natCast_atTop_atTop
  have hsep : Tendsto
      (fun n ↦ separationMatrix fun k ↦ quarticCellTime (quarticCellApprox y (s n) k)) atTop
      (𝓝 (quarticCellExtend y E)) := tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ by
    by_cases h : |y i| = 1 ∧ |y j| = 1
    · rw [quarticCellExtend_apply_of_abs_eq_one _ h]
      refine (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hτ ⟨i, h.1⟩) ⟨j, h.2⟩).congr fun n ↦ ?_
      rw [separationMatrix_apply, separationMatrix_apply,
        quarticCellTime_quarticCellApprox ((Nat.cast_nonneg n).trans (hs n ⟨i, h.1⟩)),
        quarticCellTime_quarticCellApprox ((Nat.cast_nonneg n).trans (hs n ⟨j, h.2⟩))]
      congr 1
      simp only [hs_def]
      ring
    · rw [quarticCellExtend_apply_of_abs_ne_one _ (not_and_or.1 h)]
      refine (tendsto_quarticCellTimeEReal_sub (tendsto_pi_nhds.1 hz i) (tendsto_pi_nhds.1 hz j)
        (.of_forall fun n ↦ Ioo_subset_Icc_self (quarticCellApprox_mem hy _ i trivial))
        (.of_forall fun n ↦ Ioo_subset_Icc_self (quarticCellApprox_mem hy _ j trivial))
        ⟨hy.1 i, hy.2 i⟩ ⟨hy.1 j, hy.2 j⟩ (not_and_or.1 h)).congr fun n ↦ ?_
      rw [separationMatrix_quarticCellTime_apply (quarticCellApprox_mem hy _)]
  exact mem_closure_of_tendsto (hz.prodMk_nhds hsep)
    (.of_forall fun n ↦ mem_image_of_mem quarticCellPoint (quarticCellApprox_mem hy _))

/-- **The points of the compactified unstable cell.** A pair `(y, D)` lies in the compactified
cell, when finitely many coordinates of `y` are at `±1`, exactly when `y` lies in the closed
cube, the entries of `D` between the coordinates at `±1`
form an extended separation matrix, and the other entries are differences of extended arrival
times. -/
theorem mem_quarticCompactifiedCell_iff {y : ι → ℝ} [Finite {i // |y i| = 1}]
    {D : ι → ι → EReal} :
    (y, D) ∈ quarticCompactifiedCell ι ↔
      y ∈ Icc (-1) 1 ∧
        (∀ i j, (|y i| ≠ 1 ∨ |y j| ≠ 1) →
          D i j = quarticCellTimeEReal (y i) - quarticCellTimeEReal (y j)) ∧
        IsSeparationMatrix fun i j : {i // |y i| = 1} ↦ D i j := by
  refine ⟨fun h ↦ ⟨(of_mem_quarticCompactifiedCell h).1, (of_mem_quarticCompactifiedCell h).2,
    (isSeparationMatrix_snd_of_mem_quarticCompactifiedCell h).comp Subtype.val⟩,
    fun ⟨hy, hD, hE⟩ ↦ ?_⟩
  rw [eq_quarticCellExtend hD]
  exact quarticCellExtend_mem_quarticCompactifiedCell hy hE

/-- The compactified unstable cell is compact. -/
theorem isCompact_quarticCompactifiedCell : IsCompact (quarticCompactifiedCell ι) :=
  (isCompact_Icc.prod isCompact_univ).of_isClosed_subset isClosed_closure fun x hx ↦
    ⟨mem_Icc_of_mem_quarticCompactifiedCell (y := x.1) (D := x.2) hx, trivial⟩

/-- The compactified unstable cell lies over the closed cube, and over each of its points. -/
theorem image_fst_quarticCompactifiedCell :
    Prod.fst '' quarticCompactifiedCell ι = Icc (-1) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_Icc_of_mem_quarticCompactifiedCell (y := x.1) (D := x.2) hx
  · -- The projection is closed, being the image of a compact set, and contains the open cube.
    have hcl : IsClosed (Prod.fst '' quarticCompactifiedCell ι) :=
      (isCompact_quarticCompactifiedCell.image continuous_fst).isClosed
    have hIcc : Icc (-1 : ι → ℝ) 1 = closure (univ.pi fun _ ↦ Ioo (-1 : ℝ) 1) := by
      rw [closure_pi_set, ← pi_univ_Icc]
      simp_rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
      rfl
    rw [hIcc]
    refine closure_minimal (fun y hy ↦ ?_) hcl
    exact ⟨_, quarticCellPoint_mem_quarticCompactifiedCell hy, rfl⟩

/-- **The open cell in the compactified cell**: its points are the points of the compactified cell
over the open cube. For finite `ι` the open cube is open, so the open cell is open in the
compactified cell. -/
theorem image_quarticCellPoint_eq_inter :
    quarticCellPoint '' (univ.pi fun _ ↦ Ioo (-1 : ℝ) 1) =
      quarticCompactifiedCell ι ∩ Prod.fst ⁻¹' univ.pi fun _ ↦ Ioo (-1 : ℝ) 1 := by
  refine Subset.antisymm (fun _ hx ↦ ⟨subset_closure hx, ?_⟩) ?_
  · obtain ⟨y, hy, rfl⟩ := hx
    exact hy
  · rintro ⟨y, D⟩ ⟨hx, hy⟩
    have hy' : y ∈ univ.pi fun _ ↦ Ioo (-1 : ℝ) 1 := hy
    refine ⟨y, hy', Prod.ext rfl (funext₂ fun i j ↦ ?_)⟩
    exact (separationMatrix_quarticCellTime_apply hy' i j).trans
      (apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx
        (.inl (abs_lt.2 (hy' i trivial)).ne)).symm

/-- **The open cell embeds in the compactified cell.** -/
theorem isEmbedding_quarticCellPoint :
    IsEmbedding fun y : univ.pi (fun _ : ι ↦ Ioo (-1 : ℝ) 1) ↦ quarticCellPoint (y : ι → ℝ) := by
  have hψ : Continuous fun y : univ.pi (fun _ : ι ↦ Ioo (-1 : ℝ) 1) ↦
      fun i ↦ quarticCellTime ((y : ι → ℝ) i) :=
    continuous_pi fun i ↦ continuousOn_quarticCellTime.comp_continuous
      ((continuous_apply i).comp continuous_subtypeVal) fun y ↦ y.property i trivial
  exact .of_comp (continuous_subtypeVal.prodMk (continuous_separationMatrix.comp hψ))
    continuous_fst IsEmbedding.subtypeVal

/-! ### Time separations -/

/-- **Convergence in the compactified cell gives convergence of time separations.** If points
`z a` of the open cell converge to `(y, D)` in the compactified cell, then for coordinates `i` and
`j` at `±1` the separations `U(|zᵢ|) - U(|zⱼ|)` of the time coordinates of the flow converge to
`D i j`. -/
theorem tendsto_intervalBaseTimeCoordinate_sub_of_tendsto_quarticCellPoint {α : Type*}
    {l : Filter α} {z : α → ι → ℝ} {y : ι → ℝ} {D : ι → ι → EReal}
    (h : Tendsto (fun a ↦ quarticCellPoint (z a)) l (𝓝 (y, D))) {i j : ι} (hi : |y i| = 1)
    (hj : |y j| = 1) :
    Tendsto (fun a ↦ ((intervalBaseTimeCoordinate |z a i| -
      intervalBaseTimeCoordinate |z a j| : ℝ) : EReal)) l (𝓝 (D i j)) := by
  have hψ : Tendsto (fun a ↦ ((quarticCellTime (z a i) - quarticCellTime (z a j) : ℝ) : EReal))
      l (𝓝 (D i j)) := by
    simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h.snd_nhds i) j
  have hz (k : ι) : Tendsto (fun a ↦ z a k) l (𝓝 (y k)) := by
    simpa using tendsto_pi_nhds.1 h.fst_nhds k
  have hlog (k : ι) (hk : |y k| = 1) :
      Tendsto (fun a ↦ Real.log |z a k|) l (𝓝 0) := by
    have := ((Real.continuousAt_log (by rw [hk]; exact one_ne_zero)).comp
      continuous_abs.continuousAt).tendsto.comp (hz k)
    rwa [Function.comp_apply, hk, Real.log_one] at this
  have hsum := EReal.Tendsto.add hψ
    (continuous_coe_real_ereal.continuousAt.tendsto.comp ((hlog i hi).sub (hlog j hj)))
    (.inr (by simp)) (.inr (by simp))
  rw [sub_zero, EReal.coe_zero, add_zero] at hsum
  refine hsum.congr fun a ↦ ?_
  rw [Function.comp_apply, ← EReal.coe_add,
    intervalBaseTimeCoordinate_abs_eq_log_add_quarticCellTime,
    intervalBaseTimeCoordinate_abs_eq_log_add_quarticCellTime]
  congr 1
  ring

/-! ### The fibres of the compactified cell -/

/-- **The fibre of the compactified unstable cell over a point `y` of the cube** is homeomorphic
to the extended separation matrices of the coordinates of `y` at `±1`, the compactified space of
trajectories from the origin to the critical point that `y` flows backward to. -/
def quarticCompactifiedCellFiberHomeomorph {y : ι → ℝ} [Finite {i // |y i| = 1}]
    (hy : y ∈ Icc (-1) 1) :
    {D : ι → ι → EReal // (y, D) ∈ quarticCompactifiedCell ι} ≃ₜ
      {E : {i // |y i| = 1} → {i // |y i| = 1} → EReal // IsSeparationMatrix E} where
  toFun D := ⟨fun i j ↦ D.val i j,
    (isSeparationMatrix_snd_of_mem_quarticCompactifiedCell D.property).comp Subtype.val⟩
  invFun E :=
    ⟨quarticCellExtend y E.val, quarticCellExtend_mem_quarticCompactifiedCell hy E.property⟩
  left_inv D := Subtype.ext (eq_quarticCellExtend fun _ _ ↦
    apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell D.property).symm
  right_inv E := Subtype.ext <| funext₂ fun i j ↦
    quarticCellExtend_apply_of_abs_eq_one _ ⟨i.property, j.property⟩
  continuous_toFun := (continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply_apply i.val j.val).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_pi fun i ↦ continuous_pi fun j ↦ by
    by_cases h : |y i| = 1 ∧ |y j| = 1
    · simp only [quarticCellExtend_apply_of_abs_eq_one _ h]
      exact (continuous_apply_apply _ _).comp continuous_subtypeVal
    · simp only [quarticCellExtend_apply_of_abs_ne_one _ (not_and_or.1 h)]
      exact continuous_const).subtype_mk _

@[simp]
theorem quarticCompactifiedCellFiberHomeomorph_apply_coe {y : ι → ℝ}
    [Finite {i // |y i| = 1}] (hy : y ∈ Icc (-1) 1)
    (D : {D : ι → ι → EReal // (y, D) ∈ quarticCompactifiedCell ι})
    (i j : {i // |y i| = 1}) :
    (quarticCompactifiedCellFiberHomeomorph hy D : _ → _ → EReal) i j = D.val i j :=
  (rfl)

/-- The point of the fibre given by an extended separation matrix `E` of the coordinates at `±1`
has the entries of `E` between these coordinates. -/
@[simp]
theorem quarticCompactifiedCellFiberHomeomorph_symm_apply_coe_of_abs_eq_one
    {y : ι → ℝ} [Finite {i // |y i| = 1}] (hy : y ∈ Icc (-1) 1)
    (E : {E : {i // |y i| = 1} → {i // |y i| = 1} → EReal // IsSeparationMatrix E}) {i j : ι}
    (hi : |y i| = 1) (hj : |y j| = 1) :
    ((quarticCompactifiedCellFiberHomeomorph hy).symm E : ι → ι → EReal) i j =
      E.val ⟨i, hi⟩ ⟨j, hj⟩ :=
  quarticCellExtend_apply_of_abs_eq_one _ ⟨hi, hj⟩

/-- The point of the fibre given by an extended separation matrix has, between coordinates not
both at `±1`, the differences of extended arrival times. -/
@[simp]
theorem quarticCompactifiedCellFiberHomeomorph_symm_apply_coe_of_abs_ne_one
    {y : ι → ℝ} [Finite {i // |y i| = 1}] (hy : y ∈ Icc (-1) 1)
    (E : {E : {i // |y i| = 1} → {i // |y i| = 1} → EReal // IsSeparationMatrix E}) {i j : ι}
    (h : |y i| ≠ 1 ∨ |y j| ≠ 1) :
    ((quarticCompactifiedCellFiberHomeomorph hy).symm E : ι → ι → EReal) i j =
      quarticCellTimeEReal (y i) - quarticCellTimeEReal (y j) :=
  quarticCellExtend_apply_of_abs_ne_one _ h

/-- Over a point of the cube with at most one coordinate at `±1`, the compactified unstable cell
has a single point. -/
theorem existsUnique_mem_quarticCompactifiedCell {y : ι → ℝ} (hy : y ∈ Icc (-1) 1)
    (hs : Subsingleton {i // |y i| = 1}) : ∃! D, (y, D) ∈ quarticCompactifiedCell ι := by
  have := hs
  obtain ⟨D, hD⟩ := (quarticCompactifiedCellFiberHomeomorph hy).symm
    ⟨separationMatrix 0, isSeparationMatrix_separationMatrix 0⟩
  refine ⟨D, hD, fun D' hD' ↦ congrArg Subtype.val
    ((quarticCompactifiedCellFiberHomeomorph hy).injective (a₁ := ⟨D', hD'⟩) (a₂ := ⟨D, hD⟩)
      (Subtype.ext ?_))⟩
  exact ((isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hD').comp
    Subtype.val).eq_zero.trans
      ((isSeparationMatrix_snd_of_mem_quarticCompactifiedCell hD).comp Subtype.val).eq_zero.symm

private theorem finite_of_forall_abs_eq_one_iff {y : ι → ℝ} {i j : ι}
    (hA : ∀ k, |y k| = 1 ↔ k = i ∨ k = j) : Finite {k // |y k| = 1} :=
  Set.Finite.to_subtype (s := {k | |y k| = 1}) <|
    (Set.toFinite {i, j}).subset fun k hk ↦ (hA k).1 hk

/-- **Over a point of the cube with exactly two coordinates `i ≠ j` at `±1`**, such as a vertex of
the square, the entry `D i j` is a homeomorphism from the fibre of the compactified unstable cell
onto the closed interval `EReal = [-∞, ∞]`. -/
def quarticCompactifiedCellFiberHomeomorphEReal {y : ι → ℝ} (hy : y ∈ Icc (-1) 1)
    {i j : ι} (hij : i ≠ j) (hA : ∀ k, |y k| = 1 ↔ k = i ∨ k = j) :
    {D : ι → ι → EReal // (y, D) ∈ quarticCompactifiedCell ι} ≃ₜ EReal :=
  have := finite_of_forall_abs_eq_one_iff hA
  (quarticCompactifiedCellFiberHomeomorph hy).trans <|
    isSeparationMatrixHomeomorphEReal (i := ⟨i, (hA i).2 (.inl rfl)⟩)
      (j := ⟨j, (hA j).2 (.inr rfl)⟩) (fun h ↦ hij (congrArg Subtype.val h)) fun k ↦
        ((hA k).1 k.property).imp Subtype.ext Subtype.ext

@[simp]
theorem quarticCompactifiedCellFiberHomeomorphEReal_apply {y : ι → ℝ}
    (hy : y ∈ Icc (-1) 1) {i j : ι} (hij : i ≠ j) (hA : ∀ k, |y k| = 1 ↔ k = i ∨ k = j)
    (D : {D : ι → ι → EReal // (y, D) ∈ quarticCompactifiedCell ι}) :
    quarticCompactifiedCellFiberHomeomorphEReal hy hij hA D = D.val i j := by
  have := finite_of_forall_abs_eq_one_iff hA
  rw [quarticCompactifiedCellFiberHomeomorphEReal, Homeomorph.trans_apply,
    isSeparationMatrixHomeomorphEReal_apply, quarticCompactifiedCellFiberHomeomorph_apply_coe]

/-- **The fibres of the compactified unstable cell over points with at most three coordinates
at `±1`.** Over such a point `y` of the cube, the separation polytope map of the entries between
the coordinates at `±1` is a homeomorphism from the fibre of the compactified unstable cell onto
the separation polytope of these coordinates. Over a vertex of `[-1, 1]³` this is the hexagon
`∑ i, x i = 0`, `|x i| ≤ 1` (`TauCeti.mem_separationPolytope_iff_forall_abs_le_one`), whose edges
are the trajectories broken once and whose vertices are those broken twice. -/
def quarticCompactifiedCellFiberHomeomorphSeparationPolytope {y : ι → ℝ}
    [Fintype {i // |y i| = 1}] (hy3 : Fintype.card {i // |y i| = 1} ≤ 3)
    (hy : y ∈ Icc (-1) 1) :
    {D : ι → ι → EReal // (y, D) ∈ quarticCompactifiedCell ι} ≃ₜ
      separationPolytope {i // |y i| = 1} :=
  (quarticCompactifiedCellFiberHomeomorph hy).trans
    (isSeparationMatrixHomeomorphSeparationPolytope hy3)

@[simp]
theorem quarticCompactifiedCellFiberHomeomorphSeparationPolytope_apply_coe {y : ι → ℝ}
    [Fintype {i // |y i| = 1}] (hy3 : Fintype.card {i // |y i| = 1} ≤ 3)
    (hy : y ∈ Icc (-1) 1)
    (D : {D : ι → ι → EReal // (y, D) ∈ quarticCompactifiedCell ι}) :
    (quarticCompactifiedCellFiberHomeomorphSeparationPolytope hy3 hy D :
        {i // |y i| = 1} → ℝ) =
      separationPolytopeMap fun i j : {i // |y i| = 1} ↦ D.val i j := by
  rw [quarticCompactifiedCellFiberHomeomorphSeparationPolytope, Homeomorph.trans_apply,
    isSeparationMatrixHomeomorphSeparationPolytope_apply_coe]
  exact congrArg separationPolytopeMap
    (funext₂ (quarticCompactifiedCellFiberHomeomorph_apply_coe hy D))

end TauCeti
