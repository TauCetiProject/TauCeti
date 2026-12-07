/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr
public import TauCeti.Topology.PL.Map
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.GDelta.Basic
import TauCeti.Analysis.Convex.Cone.Caratheodory
import TauCeti.Analysis.Convex.Polyhedron.Extreme
import TauCeti.Analysis.Convex.Polyhedron.IntegralVertex
import TauCeti.Geometry.Convex.Cone.Farkas
import TauCeti.LinearAlgebra.Matrix.Rank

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
  dominated by a vertex, so the objective attains its maximum (`Matrix.exists_isMaxOn`). At a
  maximiser the objective is a nonnegative combination of the active rows
  (`Matrix.exists_nonneg_vecMul_eq_of_isMaxOn`), and for a generic objective the rows used in such
  a combination have no common nonzero zero, so the maximiser is unique
  (`Matrix.eq_of_isMaxOn_of_isGenericObjective`).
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
  proof of the saturation conjecture*, J. Amer. Math. Soc. **12** (1999), 1055–1090, §5.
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

/-! ### Maximisers of a linear objective on a fibre -/

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The fibre `{x | M *ᵥ x ≤ r}` is the polyhedron cut out by the half-spaces
`-r i ≤ -(M *ᵥ x) i`. -/
private theorem setOf_mulVec_le_eq_polyhedron (r : ι → 𝕜) :
    {x | M *ᵥ x ≤ r} = TauCeti.polyhedron (fun i ↦ -(LinearMap.proj i ∘ₗ M.mulVecLin)) (-r) := by
  ext x
  simp [Pi.le_def]

/-- Moving from a point of a fibre in a direction that does not increase any active row stays in
the fibre for a short positive time. -/
private theorem exists_pos_mulVec_add_smul_le [Finite ι] {r : ι → 𝕜} {x u : κ → 𝕜}
    (hx : M *ᵥ x ≤ r) (hu : ∀ i, (M *ᵥ x) i = r i → (M *ᵥ u) i ≤ 0) :
    ∃ t : 𝕜, 0 < t ∧ M *ᵥ (x + t • u) ≤ r := by
  have hxP : x ∈ TauCeti.polyhedron (fun i ↦ -(LinearMap.proj i ∘ₗ M.mulVecLin)) (-r) := by
    rw [← setOf_mulVec_le_eq_polyhedron]
    exact hx
  obtain ⟨t, ht, hslack⟩ := TauCeti.exists_pos_forall_add_smul_mem_polyhedron hxP u
  refine ⟨t, ht, ?_⟩
  have hmem := hslack t (abs_of_pos ht).le fun j hj ↦ by
    have hj' : (M *ᵥ x) j = r j := by simpa using hj
    simpa using mul_nonneg ht.le (neg_nonneg.2 (hu j hj'))
  rw [← setOf_mulVec_le_eq_polyhedron] at hmem
  exact hmem

/-- **Optimality conditions.** If `x ↦ φ ⬝ᵥ x` attains its maximum over the fibre
`{x | M *ᵥ x ≤ r}` at `x`, then `φ` is a nonnegative combination `y ᵥ* M` of the rows of `M`
active at `x`. -/
theorem exists_nonneg_vecMul_eq_of_isMaxOn [Fintype ι] {r : ι → 𝕜} {φ x : κ → 𝕜}
    (hx : M *ᵥ x ≤ r) (hmax : IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} x) :
    ∃ y : ι → 𝕜, 0 ≤ y ∧ (∀ i, y i ≠ 0 → (M *ᵥ x) i = r i) ∧ y ᵥ* M = φ := by
  classical
  -- The matrix of the active rows, with the inactive rows replaced by zero.
  set M' : Matrix ι κ 𝕜 := of fun i k ↦ if (M *ᵥ x) i = r i then M i k else 0
  have hM' (u : κ → 𝕜) (i : ι) :
      (M' *ᵥ u) i = if (M *ᵥ x) i = r i then (M *ᵥ u) i else 0 := by
    simp only [M', mulVec, dotProduct, of_apply]
    split_ifs <;> simp
  -- No direction that does not increase the active rows increases the objective.
  have hdual : ∀ u, M' *ᵥ u ≤ 0 → φ ⬝ᵥ u ≤ 0 := by
    intro u hu
    obtain ⟨t, ht, hmem⟩ := exists_pos_mulVec_add_smul_le hx fun i hi ↦ by
      simpa [hM', hi] using hu i
    have := isMaxOn_iff.1 hmax _ hmem
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
    nlinarith
  obtain ⟨y, hy, hyM⟩ := (forall_dotProduct_nonpos_iff_exists_vecMul_eq M' φ).1 hdual
  refine ⟨fun i ↦ if (M *ᵥ x) i = r i then y i else 0, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [hy i, le_rfl]
  · by_contra h
    simp [h] at hi
  · rw [← hyM]
    ext k
    simp only [vecMul, dotProduct, M', of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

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

/-- One step towards a vertex. Let `v` be a common zero of the rows active at a point `z` of a
fibre, along which some row increases. Moving from `z` along `v` up to the first row that becomes
active stays in the fibre and leaves strictly fewer rows inactive. -/
private theorem exists_add_smul_mem_card_lt [Fintype ι] {r : ι → 𝕜} {z v : κ → 𝕜}
    (hz : M *ᵥ z ≤ r) (hv : ∀ i, (M *ᵥ z) i = r i → (M *ᵥ v) i = 0) (hS : ∃ i, 0 < (M *ᵥ v) i) :
    ∃ t : 𝕜, 0 ≤ t ∧ M *ᵥ (z + t • v) ≤ r ∧
      (Finset.univ.filter fun i ↦ (M *ᵥ (z + t • v)) i < r i).card <
        (Finset.univ.filter fun i ↦ (M *ᵥ z) i < r i).card := by
  classical
  set S := Finset.univ.filter fun i ↦ 0 < (M *ᵥ v) i
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hS
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  -- The first row to become active along `v`.
  obtain ⟨i₀, hi₀S, hi₀⟩ := S.exists_min_image (fun i ↦ (r i - (M *ᵥ z) i) / (M *ᵥ v) i) hSne
  have hi₀pos : 0 < (M *ᵥ v) i₀ := (Finset.mem_filter.1 hi₀S).2
  set t := (r i₀ - (M *ᵥ z) i₀) / (M *ᵥ v) i₀
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 (hz i₀)) hi₀pos.le
  have hMz' (i : ι) : (M *ᵥ (z + t • v)) i = (M *ᵥ z) i + t * (M *ᵥ v) i := by
    simp [mulVec_add, mulVec_smul]
  have hz' : M *ᵥ (z + t • v) ≤ r := by
    intro i
    rw [hMz']
    rcases le_or_gt ((M *ᵥ v) i) 0 with h | h
    · nlinarith [hz i]
    · have := hi₀ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      rw [le_div_iff₀ h] at this
      linarith
  have hact₀ : (M *ᵥ (z + t • v)) i₀ = r i₀ := by
    rw [hMz', div_mul_cancel₀ _ hi₀pos.ne', add_sub_cancel]
  -- The row `i₀` becomes active, and the active rows of `z` stay active.
  refine ⟨t, ht, hz', Finset.card_lt_card ⟨fun i hi ↦ ?_, fun h ↦ ?_⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine lt_of_le_of_ne (hz i) fun h ↦ hi.ne' ?_
    rw [hMz', hv i h, mul_zero, add_zero, h]
  · have hi₀z : (M *ᵥ z) i₀ < r i₀ :=
      lt_of_le_of_ne (hz i₀) fun h' ↦ hi₀pos.ne' (hv i₀ h')
    have h₀ := h (Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀z⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀
    exact h₀.ne hact₀

/-- **Vertices dominate.** If the fibres of `M` are bounded, that is `M *ᵥ u ≤ 0` forces `u = 0`,
then for every point `z` of a fibre some vertex `x` of the fibre has `φ ⬝ᵥ z ≤ φ ⬝ᵥ x`. -/
theorem exists_mem_extremePoints_dotProduct_le [Finite ι] (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0)
    (φ : κ → 𝕜) {r : ι → 𝕜} {z : κ → 𝕜} (hz : M *ᵥ z ≤ r) :
    ∃ x ∈ extremePoints 𝕜 {x | M *ᵥ x ≤ r}, φ ⬝ᵥ z ≤ φ ⬝ᵥ x := by
  classical
  have := Fintype.ofFinite ι
  -- Induct on the number of rows inactive at `z`: unless `z` is a vertex, move from `z` along a
  -- common zero of its active rows, without decreasing the objective, until a further row becomes
  -- active.
  induction hn : (Finset.univ.filter fun i ↦ (M *ᵥ z) i < r i).card using Nat.strong_induction_on
    generalizing z with
  | _ n ih =>
  by_cases hvert : ∀ c : κ → 𝕜, (∀ i, (M *ᵥ z) i = r i → (M *ᵥ c) i = 0) → c = 0
  · exact ⟨z, (mem_extremePoints_iff_forall_tight hz).2 hvert, le_rfl⟩
  obtain ⟨c, hc, hc₀⟩ : ∃ c : κ → 𝕜, (∀ i, (M *ᵥ z) i = r i → (M *ᵥ c) i = 0) ∧ c ≠ 0 := by
    by_contra! h
    exact hvert h
  -- A common zero `v` of the active rows along which the objective does not decrease.
  obtain ⟨v, hv, hv₀, hφv⟩ : ∃ v : κ → 𝕜, (∀ i, (M *ᵥ z) i = r i → (M *ᵥ v) i = 0) ∧ v ≠ 0 ∧
      0 ≤ φ ⬝ᵥ v := by
    rcases le_total 0 (φ ⬝ᵥ c) with h | h
    · exact ⟨c, hc, hc₀, h⟩
    · exact ⟨-c, fun i hi ↦ by simp [mulVec_neg, hc i hi], neg_ne_zero.2 hc₀, by simpa using h⟩
  -- Some row increases strictly along `v`, since the fibres are bounded.
  obtain ⟨t, ht, hz', hlt⟩ := exists_add_smul_mem_card_lt hz hv <| by
    by_contra! h
    exact hv₀ (hM v h)
  obtain ⟨x, hx, hle⟩ := ih _ (hn ▸ hlt) hz' rfl
  refine ⟨x, hx, le_trans ?_ hle⟩
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith

/-- **Existence of a maximiser.** If the fibres of `M` are bounded, that is `M *ᵥ u ≤ 0` forces
`u = 0`, then every linear objective attains its maximum over every nonempty fibre. -/
theorem exists_isMaxOn [Finite ι] (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0) (φ : κ → 𝕜) {r : ι → 𝕜}
    (hr : ∃ x, M *ᵥ x ≤ r) : ∃ x, M *ᵥ x ≤ r ∧ IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} x := by
  obtain ⟨z, hz⟩ := hr
  obtain ⟨x₀, hx₀, -⟩ := exists_mem_extremePoints_dotProduct_le hM φ hz
  have hfin : (extremePoints 𝕜 {x | M *ᵥ x ≤ r}).Finite := by
    rw [setOf_mulVec_le_eq_polyhedron]
    exact TauCeti.finite_extremePoints_polyhedron
  obtain ⟨x, hx, hxmax⟩ := Set.exists_max_image _ (φ ⬝ᵥ ·) hfin ⟨x₀, hx₀⟩
  refine ⟨x, hx.1, isMaxOn_iff.2 fun y hy ↦ ?_⟩
  obtain ⟨y', hy', hle⟩ := exists_mem_extremePoints_dotProduct_le hM φ hy
  exact hle.trans (hxmax y' hy')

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

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- If the block `M_e` is invertible, the basic lift is the unique point at which the rows `e` are
active. -/
theorem basicLift_eq_iff {e : κ → ι} (he : IsUnit (M.submatrix e id).det) :
    M.basicLift e r = x ↔ ∀ k, (M *ᵥ x) (e k) = r (e k) := by
  have hsub (z : κ → 𝕜) : M.submatrix e id *ᵥ z = fun k ↦ (M *ᵥ z) (e k) := by
    ext k
    simp [mulVec, dotProduct]
  rw [basicLift_apply]
  constructor
  · rintro rfl k
    rw [← congrFun (hsub _) k, mulVec_mulVec, mul_nonsing_inv _ he, one_mulVec,
      Function.comp_apply]
  · intro h
    have h' : M.submatrix e id *ᵥ x = r ∘ e := by
      rw [hsub]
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
  have h₁ : (M.submatrix e id *ᵥ z) k = (M *ᵥ z) (e k) := by simp [mulVec, dotProduct]
  have h₂ : (M.submatrix e id *ᵥ M.basicLift e r) k = (M *ᵥ M.basicLift e r) (e k) := by
    simp [mulVec, dotProduct]
  rw [h₁, h₂, hact k]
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
      simpa [mulVec, dotProduct, Pi.single_apply, hk'] using congrFun hMu k'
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
  -- For every set `s` of rows, the hyperplane orthogonal to a chosen edge direction whose zero
  -- rows are `s`, if there is one.
  let H (s : Set ι) : Set (κ → ℝ) :=
    if h : ∃ u, M.IsEdgeDirection u ∧ {i | (M *ᵥ u) i = 0} = s then {φ | φ ⬝ᵥ h.choose = 0}
    else ∅
  have hclosed (s : Set ι) : IsClosed (H s) := by
    unfold H
    split_ifs
    · exact isClosed_eq (continuous_id.dotProduct continuous_const) continuous_const
    · exact isClosed_empty
  have hnowhere (s : Set ι) : IsNowhereDense (H s) := by
    rw [(hclosed s).isNowhereDense_iff]
    unfold H
    split_ifs with h
    · -- The hyperplane is a proper subspace, since it does not contain `h.choose ≠ 0`.
      set u := h.choose
      have hu₀ : u ≠ 0 := h.choose_spec.1.1
      have hker : {φ : κ → ℝ | φ ⬝ᵥ u = 0} = LinearMap.ker (dotProductEquiv ℝ κ u) := by
        ext φ
        simp [dotProduct_comm]
      rw [hker]
      by_contra hint
      have htop := Submodule.eq_top_of_nonempty_interior' _ (ne_empty_iff_nonempty.1 hint)
      refine hu₀ (dotProduct_self_eq_zero.1 ?_)
      have hmem : u ∈ LinearMap.ker (dotProductEquiv ℝ κ u) := htop ▸ Submodule.mem_top
      simpa using hmem
    · exact interior_empty
  -- Every non-generic objective lies in one of these hyperplanes.
  have hcover : {φ : κ → ℝ | M.IsGenericObjective φ}ᶜ ⊆ ⋃ s, H s := by
    intro φ hφ
    obtain ⟨u, hu, hφu⟩ : ∃ u, M.IsEdgeDirection u ∧ φ ⬝ᵥ u = 0 := by
      simpa [IsGenericObjective] using hφ
    have h : ∃ u', M.IsEdgeDirection u' ∧ {i | (M *ᵥ u') i = 0} = {i | (M *ᵥ u) i = 0} :=
      ⟨u, hu, rfl⟩
    refine mem_iUnion.2 ⟨{i | (M *ᵥ u) i = 0}, ?_⟩
    unfold H
    split_ifs
    obtain ⟨hu', hset⟩ := h.choose_spec
    obtain ⟨t, ht, htu⟩ := hu'.exists_ne_zero_and_eq_smul hu.1 fun i hi ↦ by
      have : i ∈ {i | (M *ᵥ h.choose) i = 0} := hi
      rwa [hset] at this
    rw [htu, dotProduct_smul, smul_eq_mul] at hφu
    exact (mul_eq_zero.1 hφu).resolve_left ht
  have hdense := (isClosed_isNowhereDense_iff_compl.1
    ⟨isClosed_iUnion_of_finite hclosed, IsNowhereDense.iUnion hnowhere⟩).2
  exact hdense.mono (compl_subset_comm.1 hcover)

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
