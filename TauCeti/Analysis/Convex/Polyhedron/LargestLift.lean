/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr
public import TauCeti.Topology.PL.Map
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Cone.Caratheodory
import TauCeti.Analysis.Convex.Polyhedron.LinearProgram
import TauCeti.Analysis.Convex.SubmoduleCover
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Algebra.Module.Baire
import TauCeti.Topology.Separation.Hausdorff

/-!
# Largest lifts

Let `M` be a matrix with rows indexed by a finite type `ι` and columns by `κ`, over a linearly
ordered field. For a right-hand side `r : ι → 𝕜` the *fibre* `{x | M *ᵥ x ≤ r}` is a polyhedron.
Every polyhedron `P = {(b, x) | M *ᵥ x + N *ᵥ b ≤ c}` with its projection `(b, x) ↦ b` arises this
way, its fibre over `b` being the fibre of `M` over `r = c - N *ᵥ b`. The main results assume
that `M *ᵥ u ≤ 0` forces `u = 0`: no fibre contains a ray, so the nonempty fibres are bounded.
This is a condition on `M` alone.

The *largest lift* of `r` for a linear objective `φ` (`Matrix.largestLift`) is the point of the
fibre over `r` at which `x ↦ φ ⬝ᵥ x` is largest. This file shows that it is well defined and
depends piecewise linearly on `r` when `φ` is generic.

* **Generic objectives.** A *fibre-edge direction* of `M` (`Matrix.IsEdgeDirection`) is a nonzero
  vector `u` such that the rows of `M` vanishing at `u` cut out exactly the line through `u`; the
  edges of all fibres point in these directions, and there are finitely many of them up to scaling.
  An objective is *generic* (`Matrix.IsGenericObjective`) when it vanishes on none of them. The
  real generic objectives are dense, since the others lie in finitely many hyperplanes
  (`Matrix.dense_setOf_isGenericObjective`); so every nonempty open cone of admissible objectives
  contains a generic one.
* **Existence and uniqueness.** If the fibres are bounded, every point of a nonempty fibre is
  dominated by a vertex, so the objective attains its maximum (`Matrix.exists_isMaxOn`, in
  `TauCeti.Analysis.Convex.Polyhedron.LinearProgram`). At a maximiser the objective is a
  nonnegative combination of the active rows (`Matrix.exists_nonneg_vecMul_eq_of_isMaxOn`), and for
  a generic objective the rows used in such a combination have no common nonzero zero, so the
  maximiser is unique (`Matrix.eq_of_isMaxOn_of_isGenericObjective`).
* **Chambers and coefficients.** A *dual feasible basis* (`Matrix.IsDualFeasibleBasis`) is a
  choice `e` of an invertible square block `M_e` of rows in which `φ` has nonnegative coefficients.
  On its *chamber* (`Matrix.liftChamber`), the cone of right-hand sides for which the solution
  `(M_e)⁻¹ *ᵥ (r ∘ e)` of the active system (`Matrix.basicLift`) lies in the fibre, this solution
  is the largest lift (`Matrix.largestLift_eq_basicLift`). For a generic objective the chambers
  cover every right-hand side with a nonempty fibre
  (`Matrix.exists_isDualFeasibleBasis_mem_liftChamber`), and the linear pieces agree on the
  chamber walls (`Matrix.basicLift_eq_of_mem_liftChamber`). Over `ℝ` the largest lift is
  therefore piecewise affine on finitely many polyhedral chambers, hence continuous
  (`Matrix.isPiecewiseAffineOn_largestLift`, `Matrix.continuousOn_largestLift`). It is
  positively homogeneous in the right-hand side (`Matrix.largestLift_smul`).
* **Integer pieces.** Parametrise the right-hand sides by `b ↦ T b`. Suppose that on a set of
  parameters, dense among those with nonempty fibre, the largest lift is given at each point by one
  of finitely many integer matrices; in Knutson–Tao's proof of saturation these are the forest
  lifts of the regular boundaries. Then so it is at every parameter with nonempty fibre, by
  continuity (`Matrix.exists_largestLift_eq_of_subset_closure`), and integer parameters have
  integer largest lifts (`Matrix.exists_largestLift_eq_intCast_mulVec`). Each chamber is convex
  (`Matrix.convex_liftChamber`), and a convex set covered by finitely many submodules lies in one
  of them, so the linear piece of each chamber is a single one of these matrices on the span of the
  chamber (`Matrix.exists_eqOn_basicLift_comp`,
  `Matrix.exists_eqOn_basicLift_comp_of_subset_closure`,
  `Matrix.exists_eqOn_basicLift_comp_intCast`).

The polyhedron `{(b, x) | 0 ≤ x ≤ b, x ≤ 1}` with the objective `x` has the largest lift
`x = min b 1` over `b ≥ 0` (`Matrix.largestLift_eq_min_one`), with two linear pieces `b` and `1`
agreeing at `b = 1`.

## Main definitions

* `Matrix.IsEdgeDirection`, `Matrix.IsGenericObjective`: fibre-edge directions and generic
  objectives.
* `Matrix.largestLift`: the largest lift of a right-hand side.
* `Matrix.IsDualFeasibleBasis`, `Matrix.basicLift`, `Matrix.liftChamber`: dual feasible bases,
  the solution of their active system, and their chambers.

## References

* A. Knutson and T. Tao, *The honeycomb model of $\mathrm{GL}_n(\mathbb{C})$ tensor products I:
  proof of the saturation conjecture*, J. Amer. Math. Soc. **12** (1999), 1055–1090, §§5–6.
* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapters 7, 8 and 11
  (linear programming duality, vertices, and bases of the simplex method).
-/

public section

open Set

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype κ] [Field 𝕜]

/-! ### Fibre-edge directions and generic objectives -/

/-- A *fibre-edge direction* of `M`: a nonzero vector `u` such that every vector annihilated by
the rows of `M` that annihilate `u` is a multiple of `u`. The edges of the polyhedra
`{x | M *ᵥ x ≤ r}` point in these directions. -/
def IsEdgeDirection (M : Matrix ι κ 𝕜) (u : κ → 𝕜) : Prop :=
  u ≠ 0 ∧ ∀ v : κ → 𝕜, (∀ i, (M *ᵥ u) i = 0 → (M *ᵥ v) i = 0) → ∃ t : 𝕜, v = t • u

/-- An objective `φ` is *generic* for `M` when `x ↦ φ ⬝ᵥ x` vanishes on no fibre-edge direction
of `M`. -/
def IsGenericObjective (M : Matrix ι κ 𝕜) (φ : κ → 𝕜) : Prop :=
  ∀ u, M.IsEdgeDirection u → φ ⬝ᵥ u ≠ 0

variable {M : Matrix ι κ 𝕜}

theorem isEdgeDirection_iff {u : κ → 𝕜} : M.IsEdgeDirection u ↔
    u ≠ 0 ∧ ∀ v : κ → 𝕜, (∀ i, (M *ᵥ u) i = 0 → (M *ᵥ v) i = 0) → ∃ t : 𝕜, v = t • u :=
  Iff.rfl

theorem isGenericObjective_iff {φ : κ → 𝕜} :
    M.IsGenericObjective φ ↔ ∀ u, M.IsEdgeDirection u → φ ⬝ᵥ u ≠ 0 :=
  Iff.rfl

/-- A nonzero vector vanishing at every row of `M` that vanishes at a fibre-edge direction `u` is a
nonzero multiple of `u`. In particular a fibre-edge direction is determined up to scaling by the
rows vanishing at it, so up to scaling there are finitely many. -/
theorem IsEdgeDirection.exists_ne_zero_and_eq_smul {u v : κ → 𝕜} (hu : M.IsEdgeDirection u)
    (hv : v ≠ 0) (huv : ∀ i, (M *ᵥ u) i = 0 → (M *ᵥ v) i = 0) :
    ∃ t : 𝕜, t ≠ 0 ∧ v = t • u := by
  obtain ⟨t, rfl⟩ := hu.2 v huv
  exact ⟨t, by rintro rfl; exact hv (zero_smul 𝕜 u), rfl⟩

/-- **Edge directions exist.** If `M` has trivial kernel, then every set of rows of `M` with a
common nonzero zero has a common zero which is a fibre-edge direction. -/
theorem exists_isEdgeDirection [Finite ι] (hM : ∀ v, M *ᵥ v = 0 → v = 0) {s : Set ι}
    {w : κ → 𝕜} (hw₀ : w ≠ 0) (hw : ∀ i ∈ s, (M *ᵥ w) i = 0) :
    ∃ u, M.IsEdgeDirection u ∧ ∀ i ∈ s, (M *ᵥ u) i = 0 := by
  classical
  have := Fintype.ofFinite ι
  -- Induct on the number of rows not vanishing at `w`: if `w` is not an edge direction, a
  -- combination of `w` with a non-multiple `v` vanishes at one more row.
  induction hn : (Finset.univ.filter fun i ↦ (M *ᵥ w) i ≠ 0).card using Nat.strong_induction_on
    generalizing w with
  | _ n ih =>
  by_cases hedge : M.IsEdgeDirection w
  · exact ⟨w, hedge, hw⟩
  obtain ⟨v, hv, hvw⟩ : ∃ v : κ → 𝕜, (∀ i, (M *ᵥ w) i = 0 → (M *ᵥ v) i = 0) ∧
      ∀ t : 𝕜, v ≠ t • w := by
    simpa [IsEdgeDirection, hw₀] using hedge
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (M *ᵥ w) i₀ ≠ 0 := by
    by_contra! h
    exact hw₀ (hM w (funext h))
  set v' := (M *ᵥ w) i₀ • v - (M *ᵥ v) i₀ • w
  have hMv' (i : ι) : (M *ᵥ v') i = (M *ᵥ w) i₀ * (M *ᵥ v) i - (M *ᵥ v) i₀ * (M *ᵥ w) i := by
    simp [v', mulVec_sub, mulVec_smul]
  have hv'₀ : v' ≠ 0 := by
    intro h
    refine hvw ((M *ᵥ v) i₀ / (M *ᵥ w) i₀) ?_
    rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 h, smul_smul, inv_mul_cancel₀ hi₀, one_smul]
  have hzero (i : ι) (hi : (M *ᵥ w) i = 0) : (M *ᵥ v') i = 0 := by
    rw [hMv', hi, hv i hi]
    ring
  refine ih _ ?_ hv'₀ (fun i hi ↦ hzero i (hw i hi)) rfl
  rw [← hn]
  refine Finset.card_lt_card ⟨fun i hi ↦ ?_, fun h ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h ↦ hi (hzero i h)
  · have := h (Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this (by rw [hMv']; ring)

/-- If `φ = y ᵥ* M` for a generic objective `φ` of a matrix with trivial kernel, the rows of `M`
on which `y` is nonzero have no common nonzero zero. -/
theorem IsGenericObjective.eq_zero_of_vecMul_eq [Fintype ι] (hM : ∀ v, M *ᵥ v = 0 → v = 0)
    {φ : κ → 𝕜} (hφ : M.IsGenericObjective φ) {y : ι → 𝕜} (hy : y ᵥ* M = φ) {w : κ → 𝕜}
    (hw : ∀ i, y i ≠ 0 → (M *ᵥ w) i = 0) : w = 0 := by
  by_contra hw₀
  obtain ⟨u, hu, hus⟩ := exists_isEdgeDirection hM (s := {i | y i ≠ 0}) hw₀ hw
  refine hφ u hu ?_
  rw [← hy, ← dotProduct_mulVec]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : y i = 0
  · simp [hi]
  · simp [hus i hi]

/-! ### Uniqueness of the maximiser -/

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **Uniqueness of the maximiser.** If `M` has trivial kernel and `φ` is a generic objective for
`M`, then `x ↦ φ ⬝ᵥ x` attains its maximum over a fibre `{x | M *ᵥ x ≤ r}` at most once. -/
theorem eq_of_isMaxOn_of_isGenericObjective [Finite ι] (hM : ∀ v, M *ᵥ v = 0 → v = 0)
    {φ : κ → 𝕜} (hφ : M.IsGenericObjective φ) {r : ι → 𝕜} {x z : κ → 𝕜} (hx : M *ᵥ x ≤ r)
    (hxmax : IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} x) (hz : M *ᵥ z ≤ r)
    (hzmax : IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} z) : x = z := by
  have := Fintype.ofFinite ι
  obtain ⟨y, hy, hyact, hyM⟩ := exists_nonneg_vecMul_eq_of_isMaxOn hx hxmax
  -- `y ⬝ᵥ M (z - x) = φ ⬝ᵥ (z - x) = 0` is a sum of nonpositive terms, so `z - x` is a common
  -- zero of the rows on which `y` is nonzero.
  have hterm (i : ι) : y i * (M *ᵥ (z - x)) i ≤ 0 := by
    by_cases hi : y i = 0
    · simp [hi]
    · rw [mulVec_sub, Pi.sub_apply, hyact i hi]
      exact mul_nonpos_of_nonneg_of_nonpos (hy i) (sub_nonpos.2 (hz i))
  have hsum : ∑ i, y i * (M *ᵥ (z - x)) i = 0 := by
    have h₁ := isMaxOn_iff.1 hxmax z hz
    have h₂ := isMaxOn_iff.1 hzmax x hx
    have : y ⬝ᵥ (M *ᵥ (z - x)) = 0 := by
      rw [dotProduct_mulVec, hyM, dotProduct_sub]
      linarith
    simpa [dotProduct] using this
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hterm i).1 hsum
  refine (sub_eq_zero.1 (hφ.eq_zero_of_vecMul_eq hM hyM fun i hi ↦ ?_)).symm
  exact (mul_eq_zero.1 (hzero i (Finset.mem_univ i))).resolve_left hi

/-! ### The largest lift -/

open Classical in
/-- The *largest lift* of the right-hand side `r` for the objective `φ`: a point of the fibre
`{x | M *ᵥ x ≤ r}` at which `x ↦ φ ⬝ᵥ x` is largest, and `0` if there is none. If the fibres of `M`
are bounded and `φ` is generic for `M`, it is the unique such point of every nonempty fibre
(`Matrix.eq_largestLift_iff`). -/
noncomputable def largestLift (M : Matrix ι κ 𝕜) (φ : κ → 𝕜) (r : ι → 𝕜) : κ → 𝕜 :=
  if h : ∃ x, M *ᵥ x ≤ r ∧ IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} x then h.choose else 0

variable {φ : κ → 𝕜} {r : ι → 𝕜} {x : κ → 𝕜}

omit [IsStrictOrderedRing 𝕜] in
/-- If the objective attains its maximum over the fibre, the largest lift is a maximiser. -/
theorem largestLift_spec (h : ∃ x, M *ᵥ x ≤ r ∧ IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} x) :
    M *ᵥ M.largestLift φ r ≤ r ∧
      IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} (M.largestLift φ r) := by
  unfold largestLift
  split_ifs
  exact h.choose_spec

omit [IsStrictOrderedRing 𝕜] in
/-- The largest lift of a right-hand side with empty fibre is `0`. -/
theorem largestLift_of_not_exists (h : ¬∃ x, M *ᵥ x ≤ r) : M.largestLift φ r = 0 := by
  unfold largestLift
  split_ifs with h'
  · obtain ⟨x, hx, -⟩ := h'
    exact absurd ⟨x, hx⟩ h
  · rfl

/-- If the fibres of `M` are bounded, the largest lift of a right-hand side with nonempty fibre lies
in the fibre. -/
theorem mulVec_largestLift_le [Finite ι] (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0) (hr : ∃ x, M *ᵥ x ≤ r) :
    M *ᵥ M.largestLift φ r ≤ r :=
  (largestLift_spec (exists_isMaxOn hM φ hr)).1

/-- If the fibres of `M` are bounded, the objective attains its maximum over a nonempty fibre at the
largest lift. -/
theorem isMaxOn_largestLift [Finite ι] (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0) (hr : ∃ x, M *ᵥ x ≤ r) :
    IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} (M.largestLift φ r) :=
  (largestLift_spec (exists_isMaxOn hM φ hr)).2

/-- For a generic objective of a matrix with trivial kernel, a maximiser over a fibre is the
largest lift. -/
theorem largestLift_eq_of_isMaxOn [Finite ι] (hM : ∀ v, M *ᵥ v = 0 → v = 0)
    (hφ : M.IsGenericObjective φ) (hx : M *ᵥ x ≤ r)
    (hmax : IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} x) : M.largestLift φ r = x :=
  have h := largestLift_spec ⟨x, hx, hmax⟩
  eq_of_isMaxOn_of_isGenericObjective hM hφ h.1 h.2 hx hmax

/-- **Characterization of the largest lift.** If the fibres of `M` are bounded and `φ` is generic
for `M`, the largest lift of a right-hand side with nonempty fibre is the unique point of the fibre
at which `x ↦ φ ⬝ᵥ x` is largest. -/
theorem eq_largestLift_iff [Finite ι] (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0)
    (hφ : M.IsGenericObjective φ) (hr : ∃ x, M *ᵥ x ≤ r) :
    x = M.largestLift φ r ↔ M *ᵥ x ≤ r ∧ IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} x := by
  refine ⟨?_, fun ⟨hx, hmax⟩ ↦ (largestLift_eq_of_isMaxOn (fun v hv ↦ hM v hv.le) hφ
    hx hmax).symm⟩
  rintro rfl
  exact ⟨mulVec_largestLift_le hM hr, isMaxOn_largestLift hM hr⟩

omit [IsStrictOrderedRing 𝕜] in
/-- If the fibres of `M` are bounded, the fibre over `0` is `{0}`, so the largest lift of `0` is
`0`. -/
theorem largestLift_zero (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0) : M.largestLift φ 0 = 0 :=
  hM _ (largestLift_spec ⟨0, by simp, isMaxOn_iff.2 fun z hz ↦ by simp [hM z hz]⟩).1

/-- **Homogeneity.** If the fibres of `M` are bounded and `φ` is generic for `M`, the largest lift
is positively homogeneous in the right-hand side. -/
theorem largestLift_smul [Finite ι] (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0)
    (hφ : M.IsGenericObjective φ) {t : 𝕜} (ht : 0 < t) (r : ι → 𝕜) :
    M.largestLift φ (t • r) = t • M.largestLift φ r := by
  -- Scaling by `t⁻¹` maps the fibre over `t • r` into the fibre over `r`.
  have hscale {z : κ → 𝕜} (hz : M *ᵥ z ≤ t • r) : M *ᵥ (t⁻¹ • z) ≤ r := by
    rw [mulVec_smul]
    calc t⁻¹ • (M *ᵥ z) ≤ t⁻¹ • t • r := smul_le_smul_of_nonneg_left hz (inv_nonneg.2 ht.le)
      _ = r := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  by_cases hr : ∃ x, M *ᵥ x ≤ r
  · refine largestLift_eq_of_isMaxOn (fun v hv ↦ hM v hv.le) hφ ?_ ?_
    · rw [mulVec_smul]
      exact smul_le_smul_of_nonneg_left (mulVec_largestLift_le hM hr) ht.le
    · refine isMaxOn_iff.2 fun z hz ↦ ?_
      have h := isMaxOn_iff.1 (isMaxOn_largestLift (φ := φ) hM hr) _ (hscale hz)
      simp only [dotProduct_smul, smul_eq_mul] at h ⊢
      calc φ ⬝ᵥ z = t * (t⁻¹ * φ ⬝ᵥ z) := by field_simp
        _ ≤ t * φ ⬝ᵥ M.largestLift φ r := mul_le_mul_of_nonneg_left h ht.le
  · rw [largestLift_of_not_exists hr, smul_zero,
      largestLift_of_not_exists fun ⟨z, hz⟩ ↦ hr ⟨_, hscale hz⟩]

/-! ### Dual feasible bases and their chambers -/

variable [DecidableEq κ]

/-- A *dual feasible basis* of `M` for the objective `φ`: a choice `e` of a row of `M` for every
column index, such that the square block `M_e` of these rows is invertible and the coefficients
`φ ᵥ* (M_e)⁻¹` of `φ` in its rows are nonnegative. -/
def IsDualFeasibleBasis (M : Matrix ι κ 𝕜) (φ : κ → 𝕜) (e : κ → ι) : Prop :=
  IsUnit (M.submatrix e id).det ∧ 0 ≤ φ ᵥ* (M.submatrix e id)⁻¹

omit [IsStrictOrderedRing 𝕜] in
theorem isDualFeasibleBasis_iff {e : κ → ι} : M.IsDualFeasibleBasis φ e ↔
    IsUnit (M.submatrix e id).det ∧ 0 ≤ φ ᵥ* (M.submatrix e id)⁻¹ :=
  Iff.rfl

/-- The solution `(M_e)⁻¹ *ᵥ (r ∘ e)` of the active system `M_e x = r ∘ e` of the rows `e`, as a
linear function of the right-hand side `r`. -/
noncomputable def basicLift (M : Matrix ι κ 𝕜) (e : κ → ι) : (ι → 𝕜) →ₗ[𝕜] κ → 𝕜 :=
  (M.submatrix e id)⁻¹.mulVecLin ∘ₗ LinearMap.funLeft 𝕜 𝕜 e

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
@[simp]
theorem basicLift_apply (e : κ → ι) (r : ι → 𝕜) :
    M.basicLift e r = (M.submatrix e id)⁻¹ *ᵥ (r ∘ e) :=
  (rfl)

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq κ] in
/-- Restricting `M` to the rows `e` restricts `M *ᵥ z` to them. -/
private theorem submatrix_id_mulVec (e : κ → ι) (z : κ → 𝕜) :
    M.submatrix e id *ᵥ z = (M *ᵥ z) ∘ e :=
  submatrix_mulVec_equiv M z e (Equiv.refl κ)

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- If the block `M_e` is invertible, the basic lift is the unique point at which the rows `e` are
active. -/
theorem basicLift_eq_iff {e : κ → ι} (he : IsUnit (M.submatrix e id).det) :
    M.basicLift e r = x ↔ ∀ k, (M *ᵥ x) (e k) = r (e k) := by
  rw [basicLift_apply]
  constructor
  · rintro rfl k
    have h := congrFun (submatrix_id_mulVec (M := M) e ((M.submatrix e id)⁻¹ *ᵥ (r ∘ e))) k
    rw [mulVec_mulVec, mul_nonsing_inv _ he, one_mulVec] at h
    exact h.symm
  · intro h
    have h' : M.submatrix e id *ᵥ x = r ∘ e := by
      rw [submatrix_id_mulVec]
      exact funext h
    rw [← h', mulVec_mulVec, nonsing_inv_mul _ he, one_mulVec]

/-- The *chamber* of `e`: the right-hand sides `r` whose fibre contains the basic lift of `r`. -/
def liftChamber (M : Matrix ι κ 𝕜) (e : κ → ι) : Set (ι → 𝕜) :=
  {r | M *ᵥ M.basicLift e r ≤ r}

omit [IsStrictOrderedRing 𝕜] in
@[simp]
theorem mem_liftChamber {e : κ → ι} : r ∈ M.liftChamber e ↔ M *ᵥ M.basicLift e r ≤ r :=
  Iff.rfl

/-- Chambers are closed under addition. -/
theorem add_mem_liftChamber {e : κ → ι} {r r' : ι → 𝕜} (hr : r ∈ M.liftChamber e)
    (hr' : r' ∈ M.liftChamber e) : r + r' ∈ M.liftChamber e := by
  rw [mem_liftChamber, map_add, mulVec_add]
  exact add_le_add hr hr'

/-- Chambers are closed under multiplication by nonnegative scalars. -/
theorem smul_mem_liftChamber {e : κ → ι} {t : 𝕜} (ht : 0 ≤ t) (hr : r ∈ M.liftChamber e) :
    t • r ∈ M.liftChamber e := by
  rw [mem_liftChamber, map_smul, mulVec_smul]
  exact smul_le_smul_of_nonneg_left hr ht

/-- Chambers are convex. -/
theorem convex_liftChamber (e : κ → ι) : Convex 𝕜 (M.liftChamber e) :=
  fun _ hr _ hr' _ _ ha hb _ ↦ add_mem_liftChamber (smul_mem_liftChamber ha hr)
    (smul_mem_liftChamber hb hr')

/-- **Weak duality for a basis.** For a dual feasible basis `e`, the objective is at most its value
at the basic lift of `r` on every point of the fibre over `r`. On the chamber of `e`, where the
basic lift lies in the fibre, it is therefore a maximiser. -/
theorem isMaxOn_basicLift {e : κ → ι} (he : M.IsDualFeasibleBasis φ e) (r : ι → 𝕜) :
    IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} (M.basicLift e r) := by
  -- With `y = φ ᵥ* (M_e)⁻¹ ≥ 0`, every point `z` of the fibre has
  -- `φ ⬝ᵥ z = y ⬝ᵥ M_e z ≤ y ⬝ᵥ (r ∘ e) = φ ⬝ᵥ basicLift e r`.
  have hφ (w : κ → 𝕜) :
      φ ⬝ᵥ w = (φ ᵥ* (M.submatrix e id)⁻¹) ⬝ᵥ (M.submatrix e id *ᵥ w) := by
    rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ he.1, vecMul_one]
  refine isMaxOn_iff.2 fun z hz ↦ ?_
  have hact := (basicLift_eq_iff (r := r) he.1).1 rfl
  rw [hφ, hφ]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (he.2 k)
  rw [submatrix_id_mulVec, submatrix_id_mulVec, Function.comp_apply, Function.comp_apply, hact k]
  exact hz (e k)

/-- **Coefficient extraction.** For a generic objective of a matrix with trivial kernel and a dual
feasible basis `e`, the largest lift agrees with the basic lift of `e` on the chamber of `e`. -/
theorem largestLift_eq_basicLift [Finite ι] (hM : ∀ v, M *ᵥ v = 0 → v = 0)
    (hφ : M.IsGenericObjective φ) {e : κ → ι} (he : M.IsDualFeasibleBasis φ e)
    (hr : r ∈ M.liftChamber e) : M.largestLift φ r = M.basicLift e r :=
  largestLift_eq_of_isMaxOn hM hφ hr (isMaxOn_basicLift he r)

/-- **Agreement on chamber walls.** For a generic objective of a matrix with trivial kernel, the
basic lifts of two dual feasible bases agree on the intersection of their chambers. -/
theorem basicLift_eq_of_mem_liftChamber [Finite ι] (hM : ∀ v, M *ᵥ v = 0 → v = 0)
    (hφ : M.IsGenericObjective φ) {e e' : κ → ι} (he : M.IsDualFeasibleBasis φ e)
    (he' : M.IsDualFeasibleBasis φ e') (hr : r ∈ M.liftChamber e)
    (hr' : r ∈ M.liftChamber e') : M.basicLift e r = M.basicLift e' r := by
  rw [← largestLift_eq_basicLift hM hφ he hr, largestLift_eq_basicLift hM hφ he' hr']

/-- **A chamber's piece is one of finitely many linear maps.** Let `M` have trivial kernel and `φ`
be generic for `M`, and parametrise the right-hand sides linearly by `T`. Suppose that at every
parameter `b` with `T b` in the chamber of a dual feasible basis `e`, the largest lift of `T b` is
`N j b` for one of finitely many linear maps `N j`, the index depending on `b`. Then a single `N j`
agrees with the linear piece `basicLift e ∘ T` on the span of all these parameters. -/
theorem exists_eqOn_basicLift_comp [Finite ι] (hM : ∀ v, M *ᵥ v = 0 → v = 0)
    (hφ : M.IsGenericObjective φ) {e : κ → ι} (he : M.IsDualFeasibleBasis φ e) {E J : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Finite J] {T : E →ₗ[𝕜] ι → 𝕜} {N : J → E →ₗ[𝕜] κ → 𝕜}
    (h : ∀ b, T b ∈ M.liftChamber e → ∃ j, M.largestLift φ (T b) = N j b) :
    ∃ j, EqOn (M.basicLift e ∘ₗ T) (N j) (Submodule.span 𝕜 (T ⁻¹' M.liftChamber e)) := by
  -- The parameters of the chamber form a convex set covered by the loci where the piece agrees
  -- with some `N j`; these loci are submodules, so one of them contains it.
  have hcover : T ⁻¹' M.liftChamber e ⊆ ⋃ j, (LinearMap.eqLocus (M.basicLift e ∘ₗ T) (N j)) := by
    intro b hb
    obtain ⟨j, hj⟩ := h b hb
    exact mem_iUnion.2 ⟨j, by simp [← hj, largestLift_eq_basicLift hM hφ he hb]⟩
  obtain ⟨j, hj⟩ := (((M.convex_liftChamber e).linear_preimage T).subset_iUnion_submodule_iff
    ⟨0, by simp⟩).1 hcover
  exact ⟨j, fun b hb ↦ Submodule.span_le.2 hj hb⟩

/-- **The chambers cover.** For a generic objective `φ` of a matrix `M` with trivial kernel, every
maximiser `x` of `φ` over a fibre is the basic lift of a dual feasible basis whose chamber contains
the right-hand side. -/
theorem exists_isDualFeasibleBasis_mem_liftChamber [Finite ι] (hM : ∀ v, M *ᵥ v = 0 → v = 0)
    (hφ : M.IsGenericObjective φ) (hx : M *ᵥ x ≤ r)
    (hmax : IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} x) :
    ∃ e : κ → ι, M.IsDualFeasibleBasis φ e ∧ r ∈ M.liftChamber e ∧ M.basicLift e r = x := by
  classical
  have := Fintype.ofFinite ι
  -- Optimality multipliers `y ≥ 0` on the active rows, thinned by Carathéodory's theorem to
  -- multipliers `y'` with linearly independent support.
  obtain ⟨y, hy, hyact, hyM⟩ := exists_nonneg_vecMul_eq_of_isMaxOn hx hmax
  obtain ⟨y', hy', hy'y, hsum, hli⟩ := TauCeti.exists_nonneg_sum_smul_eq_and_linearIndepOn M.row hy
  have hy'M : y' ᵥ* M = φ := by
    rw [vecMul_eq_sum, ← hyM, vecMul_eq_sum]
    simpa [row] using hsum
  -- By genericity the rows of the support have no common nonzero zero; they extend to an
  -- invertible square block `M_e`.
  have hcols : LinearIndependent 𝕜 Mᵀ.row := by
    rw [row_transpose, ← mulVec_injective_iff]
    intro u v huv
    exact sub_eq_zero.1 (hM _ (by rw [mulVec_sub, huv, sub_self]))
  obtain ⟨e, hse, hdet⟩ := exists_det_submatrix_ne_zero_of_linearIndepOn hcols
    (s := Function.support y') (by simpa [col_transpose] using hli)
  have hunit : IsUnit (M.submatrix e id).det := by
    rw [isUnit_iff_ne_zero, ← det_transpose, transpose_submatrix]
    exact hdet
  -- Every row of `e` lies in the support: otherwise the remaining rows of `M_e`, which contain the
  -- support, would have a common nonzero zero.
  have hsupp (k : κ) : y' (e k) ≠ 0 := by
    intro hk
    set u := (M.submatrix e id)⁻¹ *ᵥ Pi.single k 1
    have hMu : M.submatrix e id *ᵥ u = Pi.single k 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
    have hu : u = 0 := hφ.eq_zero_of_vecMul_eq hM hy'M fun i hi ↦ by
      obtain ⟨k', rfl⟩ := hse hi
      have hk' : k' ≠ k := by
        rintro rfl
        exact hi hk
      rw [← Function.comp_apply (f := M *ᵥ u), ← submatrix_id_mulVec, hMu,
        Pi.single_eq_of_ne hk']
    simpa [hu] using congrFun hMu k
  -- The coefficients of `φ` in the rows of `e` are `y' ∘ e ≥ 0`.
  have hφe : (y' ∘ e) ᵥ* M.submatrix e id = φ := by
    rw [← hy'M]
    ext j
    simp only [vecMul, dotProduct, submatrix_apply, id, Function.comp]
    exact Fintype.sum_of_injective e e.injective _ _
      (fun i hi ↦ by simp [Function.notMem_support.1 fun h ↦ hi (hse h)]) fun _ ↦ rfl
  have hbasic : M.basicLift e r = x := (basicLift_eq_iff hunit).2 fun k ↦
    hyact _ fun h ↦ hsupp k (hy'y _ h)
  refine ⟨e, ⟨hunit, ?_⟩, by rw [mem_liftChamber, hbasic]; exact hx, hbasic⟩
  rw [← hφe, vecMul_vecMul, mul_nonsing_inv _ hunit, vecMul_one]
  exact fun k ↦ hy' (e k)

end Matrix

/-! ### Real right-hand sides -/

namespace Matrix

variable {ι κ : Type*} [Finite ι] [Fintype κ] {M : Matrix ι κ ℝ} {φ : κ → ℝ}

/-- The chamber of `e` is a convex polyhedron. -/
theorem isConvexPolyhedron_liftChamber [DecidableEq κ] (M : Matrix ι κ ℝ) (e : κ → ι) :
    TauCeti.IsConvexPolyhedron (M.liftChamber e) := by
  let g (i : ι) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap
      (LinearMap.proj i ∘ₗ (M.mulVecLin ∘ₗ M.basicLift e - LinearMap.id))).toContinuousAffineMap
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext r
  simp [g, Pi.le_def]

/-- **The largest lift is piecewise linear.** If the fibres of a real matrix `M` are bounded and
`φ` is generic for `M`, the largest lift is piecewise affine on the right-hand sides with nonempty
fibre: it agrees with the linear basic lift of a dual feasible basis on each of the finitely many
polyhedral chambers, which cover these right-hand sides. -/
theorem isPiecewiseAffineOn_largestLift (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0)
    (hφ : M.IsGenericObjective φ) :
    TauCeti.IsPiecewiseAffineOn (M.largestLift φ) {r | ∃ x, M *ᵥ x ≤ r} := by
  classical
  have hker (v : κ → ℝ) (hv : M *ᵥ v = 0) : v = 0 := hM v hv.le
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := {e : κ → ι // M.IsDualFeasibleBasis φ e})
    (C := fun e ↦ M.liftChamber e)
    (A := fun e ↦ (LinearMap.toContinuousLinearMap (M.basicLift e)).toContinuousAffineMap)
    (fun e ↦ isConvexPolyhedron_liftChamber M e) ?_ ?_
  · rintro r hr
    obtain ⟨x, hx, hmax⟩ := exists_isMaxOn hM φ hr
    obtain ⟨e, he, hre, -⟩ := exists_isDualFeasibleBasis_mem_liftChamber hker hφ hx hmax
    exact mem_iUnion.2 ⟨⟨e, he⟩, hre⟩
  · rintro ⟨e, he⟩ r ⟨-, hr⟩
    simp [largestLift_eq_basicLift hker hφ he hr]

/-- If the fibres of a real matrix `M` are bounded and `φ` is generic for `M`, the largest lift is
continuous on the right-hand sides with nonempty fibre. -/
theorem continuousOn_largestLift (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0) (hφ : M.IsGenericObjective φ) :
    ContinuousOn (M.largestLift φ) {r | ∃ x, M *ᵥ x ≤ r} :=
  (isPiecewiseAffineOn_largestLift hM hφ).continuousOn

/-- **Generic objectives are dense.** For a real matrix `M`, the objectives that are generic for
`M` form a dense set: the others lie in finitely many hyperplanes, one orthogonal to each
fibre-edge direction of `M` up to scaling. -/
theorem dense_setOf_isGenericObjective (M : Matrix ι κ ℝ) :
    Dense {φ : κ → ℝ | M.IsGenericObjective φ} := by
  classical
  -- The finitely many sets of rows vanishing at some edge direction, and for each such set `s`
  -- the functional `φ ↦ u_s ⬝ᵥ φ` of a chosen edge direction `u_s` whose zero rows are `s`.
  let S := {s : Set ι // ∃ u, M.IsEdgeDirection u ∧ {i | (M *ᵥ u) i = 0} = s}
  let f (s : S) : (κ → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (dotProductEquiv ℝ κ s.property.choose)
  have hf (s : S) : f s ≠ 0 := fun h ↦ s.property.choose_spec.1.1 <| dotProduct_self_eq_zero.1 <| by
    simpa [f] using congrArg (· s.property.choose) h
  -- Every objective at which all these functionals are nonzero is generic.
  refine (ContinuousLinearMap.dense_setOf_forall_apply_ne_zero hf).mono fun φ hφ u hu hφu ↦ ?_
  let s : S := ⟨{i | (M *ᵥ u) i = 0}, u, hu, rfl⟩
  obtain ⟨hu', hset⟩ := s.property.choose_spec
  obtain ⟨t, ht, htu⟩ := hu'.exists_ne_zero_and_eq_smul hu.1 fun i hi ↦ by
    have : i ∈ {i | (M *ᵥ s.property.choose) i = 0} := hi
    rwa [hset] at this
  rw [htu, dotProduct_smul, smul_eq_mul] at hφu
  refine hφ s ?_
  simpa [f, dotProduct_comm] using (mul_eq_zero.1 hφu).resolve_left ht

/-! ### Integer pieces -/

/-- **Largest lifts given pointwise by finitely many maps.** Let the fibres of a real matrix `M` be
bounded and `φ` be generic for `M`, and parametrise the right-hand sides continuously by `T`. Let
`S` be a set of parameters with nonempty fibre, dense among all of them. If at every `b ∈ S` the
largest lift of `T b` is `N j b` for one of finitely many continuous maps `N j`, the index depending
on `b`, then the same holds at every parameter with nonempty fibre. -/
theorem exists_largestLift_eq_of_subset_closure (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0)
    (hφ : M.IsGenericObjective φ) {E J : Type*} [TopologicalSpace E] [Finite J] {T : E → ι → ℝ}
    (hT : Continuous T) {N : J → E → κ → ℝ} (hN : ∀ j, Continuous (N j)) {S : Set E}
    (hS : ∀ b ∈ S, ∃ j, M.largestLift φ (T b) = N j b) (hSK : S ⊆ {b | ∃ x, M *ᵥ x ≤ T b})
    (hKS : {b | ∃ x, M *ᵥ x ≤ T b} ⊆ closure S) {b : E} (hb : ∃ x, M *ᵥ x ≤ T b) :
    ∃ j, M.largestLift φ (T b) = N j b :=
  TauCeti.exists_eq_of_subset_closure hS
    ((continuousOn_largestLift hM hφ).comp hT.continuousOn fun _ h ↦ h)
    (fun j ↦ (hN j).continuousOn) hSK hKS hb

/-- **Integer largest lifts.** Let the fibres of a real matrix `M` be bounded and `φ` be generic for
`M`, and parametrise the right-hand sides continuously by `T`. Let `S` be a set of parameters with
nonempty fibre, dense among all of them, at each of which the largest lift is given by one of
finitely many integer matrices `A j`. Then at every integer parameter `b` with nonempty fibre the
largest lift is the integer vector `A j *ᵥ b` for one of them. -/
theorem exists_largestLift_eq_intCast_mulVec (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0)
    (hφ : M.IsGenericObjective φ) {β J : Type*} [Fintype β] [Finite J] {T : (β → ℝ) → ι → ℝ}
    (hT : Continuous T) {A : J → Matrix κ β ℤ} {S : Set (β → ℝ)}
    (hS : ∀ b ∈ S, ∃ j, M.largestLift φ (T b) = (A j).map (↑) *ᵥ b)
    (hSK : S ⊆ {b | ∃ x, M *ᵥ x ≤ T b}) (hKS : {b | ∃ x, M *ᵥ x ≤ T b} ⊆ closure S)
    {b : β → ℤ} (hb : ∃ x, M *ᵥ x ≤ T ((↑) ∘ b)) :
    ∃ j, M.largestLift φ (T ((↑) ∘ b)) = (↑) ∘ (A j *ᵥ b) := by
  obtain ⟨j, hj⟩ := exists_largestLift_eq_of_subset_closure hM hφ hT
    (fun j ↦ continuous_const.matrix_mulVec continuous_id) hS hSK hKS hb
  refine ⟨j, hj.trans (funext fun k ↦ ?_)⟩
  simpa using ((Int.castRingHom ℝ).map_mulVec (A j) b k).symm

/-- **Pieces of the largest lift given by finitely many linear maps.** Let the fibres of a real
matrix `M` be bounded and `φ` be generic for `M`, and parametrise the right-hand sides linearly by
`T` on a finite-dimensional space. Let `S` be a set of parameters with nonempty fibre, dense among
all of them, at each of which the largest lift is given by one of finitely many linear maps `N j`.
Then for every dual feasible basis `e`, the linear piece `basicLift e ∘ T` agrees with a single
`N j` on the span of the parameters in the chamber of `e`. -/
theorem exists_eqOn_basicLift_comp_of_subset_closure (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0)
    (hφ : M.IsGenericObjective φ) [DecidableEq κ] {e : κ → ι} (he : M.IsDualFeasibleBasis φ e)
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [Finite J] {T : E →ₗ[ℝ] ι → ℝ}
    {N : J → E →ₗ[ℝ] κ → ℝ} {S : Set E} (hS : ∀ b ∈ S, ∃ j, M.largestLift φ (T b) = N j b)
    (hSK : S ⊆ {b | ∃ x, M *ᵥ x ≤ T b}) (hKS : {b | ∃ x, M *ᵥ x ≤ T b} ⊆ closure S) :
    ∃ j, EqOn (M.basicLift e ∘ₗ T) (N j) (Submodule.span ℝ (T ⁻¹' M.liftChamber e)) :=
  exists_eqOn_basicLift_comp (fun v hv ↦ hM v hv.le) hφ he fun _ hb ↦
    exists_largestLift_eq_of_subset_closure hM hφ (LinearMap.continuous_of_finiteDimensional T)
      (fun j ↦ (N j).continuous_of_finiteDimensional) hS hSK hKS ⟨_, mem_liftChamber.1 hb⟩

/-- **Integer pieces of the largest lift.** Let the fibres of a real matrix `M` be bounded and `φ`
be generic for `M`, and parametrise the right-hand sides linearly by `T`. Let `S` be a set of
parameters with nonempty fibre, dense among all of them, at each of which the largest lift is given
by one of finitely many integer matrices `A j`. Then for every dual feasible basis `e`, the linear
piece `basicLift e ∘ T` agrees with a single integer matrix `A j` on the span of the parameters in
the chamber of `e`. -/
theorem exists_eqOn_basicLift_comp_intCast (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0)
    (hφ : M.IsGenericObjective φ) [DecidableEq κ] {e : κ → ι} (he : M.IsDualFeasibleBasis φ e)
    {β J : Type*} [Fintype β] [Finite J] {T : (β → ℝ) →ₗ[ℝ] ι → ℝ} {A : J → Matrix κ β ℤ}
    {S : Set (β → ℝ)} (hS : ∀ b ∈ S, ∃ j, M.largestLift φ (T b) = (A j).map (↑) *ᵥ b)
    (hSK : S ⊆ {b | ∃ x, M *ᵥ x ≤ T b}) (hKS : {b | ∃ x, M *ᵥ x ≤ T b} ⊆ closure S) :
    ∃ j, EqOn (M.basicLift e ∘ₗ T) ((A j).map (↑)).mulVecLin
      (Submodule.span ℝ (T ⁻¹' M.liftChamber e)) :=
  exists_eqOn_basicLift_comp_of_subset_closure (N := fun j ↦ ((A j).map (↑)).mulVecLin) hM hφ he
    hS hSK hKS

/-! ### An example -/

section Example

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The polyhedron `{(b, x) | 0 ≤ x ≤ b, x ≤ 1}` with the objective `x` has the largest lift
`x = min b 1` over every `b ≥ 0`. Its fibre over `b` is the fibre of the column `(-1, 1, 1)` over
`(0, b, 1)`. -/
theorem largestLift_eq_min_one {b : 𝕜} (hb : 0 ≤ b) :
    (!![-1; 1; 1] : Matrix (Fin 3) (Fin 1) 𝕜).largestLift ![1] ![0, b, 1] = ![min b 1] := by
  set M : Matrix (Fin 3) (Fin 1) 𝕜 := !![-1; 1; 1]
  have hMv (v : Fin 1 → 𝕜) : M *ᵥ v = ![-v 0, v 0, v 0] := by
    ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  have hle (v : Fin 1 → 𝕜) : M *ᵥ v ≤ ![0, b, 1] ↔ 0 ≤ v 0 ∧ v 0 ≤ b ∧ v 0 ≤ 1 := by
    simp [hMv, Pi.le_def, Fin.forall_fin_succ]
  refine largestLift_eq_of_isMaxOn (fun v hv ↦ ?_) (fun u hu ↦ ?_) ?_ ?_
  · ext i
    fin_cases i
    simpa [hMv] using congrFun hv 1
  · -- Every nonzero vector of `𝕜¹` has nonzero first coordinate.
    refine fun h ↦ hu.1 (funext fun i ↦ ?_)
    fin_cases i
    simpa [dotProduct] using h
  · simp [hle, hb]
  · refine isMaxOn_iff.2 fun z hz ↦ ?_
    obtain ⟨-, hzb, hz1⟩ := (hle z).1 hz
    simpa [dotProduct] using le_min hzb hz1

end Example

end Matrix
