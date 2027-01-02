/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Data.Pi.Interval
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum
import TauCeti.Data.Int.SumSquares

/-!
# Integer points in Euclidean balls

This file defines the lattice point `TauCeti.latticePoint j` of `EuclideanSpace ℝ ι` with integer
coordinates `j : ι → ℤ`. A closed ball of radius `R ≥ 0` about the origin contains finitely many
lattice points, and at most `(e (1 + √π R / √n))ⁿ` of them, where `n` is the cardinality of `ι`.
For `R` of order at least `√n` this is of order `(C R / √n)ⁿ`, like the volume of the ball, while
the packing bound for `1`-separated points only gives `(1 + 2 R)ⁿ`. Counts of this kind bound the
size of nets made of normalized integer points.

The proof uses an exponential weight. Each lattice point `latticePoint p` of the ball has
`1 ≤ exp (t (R² - ‖latticePoint p‖²))` for `t ≥ 0`. The sum of these weights over the integer
points of a box is `exp (t R²)` times the `n`-th power of a one-dimensional Gaussian sum, which
`Real.sum_exp_neg_mul_int_sq_le` bounds by `1 + √(π / t)`. The choice `t = n / R²` gives the
bound.

Rounding the coordinates of a real vector `x` gives an integer point at squared distance at most
`(1 / 8) * ∑ k, (1 - cos (2π x k))` from `x`, so `x` is close to the integer lattice wherever this
sum is small. In small-ball estimates, a product of moduli of characteristic functions is bounded
by an average, over a symmetrization variable `w`, of the exponential of minus such a sum. For each
fixed `w`, the frequencies at which the sum is small are therefore those whose dilation is close to
the integer lattice. This is how small-ball estimates reach the arithmetic structure of the
coefficients.

## Main definitions

* `TauCeti.latticePoint j`: the point of `EuclideanSpace ℝ ι` with integer coordinates `j`.

## Main results

* `TauCeti.tsum_add_smul_latticePoint`: shifting by a lattice vector preserves the sum over
  lattice translates.
* `TauCeti.latticePoint_injective`: distinct integer vectors have distinct lattice points.
* `TauCeti.range_latticePoint`: the lattice points form the integer span of the standard basis.
* `TauCeti.latticePoint_single`: the lattice point of `m eᵢ` is `m eᵢ`.
* `TauCeti.tendsto_inv_smul_latticePoint_floor`: as `R → ∞`, the lower corners `R⁻¹ ⌊R x⌋` of
  the cells of side `R⁻¹` containing `x` tend to `x`.
* `TauCeti.norm_smul_latticePoint_floor_sub_le`: the corner `ε ⌊ε⁻¹ ξ⌋` of the cell of side
  `ε > 0` containing `ξ` lies within `√n ε` of `ξ`.
* `TauCeti.abs_inv_smul_latticePoint_le_one_iff_mem_Icc`: for `L > 0`, the rescaled lattice points
  `L⁻¹ • latticePoint x` in the cube `[-1, 1]ⁿ` are those of the integer points `x` of the box of
  radius `⌊L⌋`.
* `TauCeti.injective_of_norm_latticePoint_eq_two_pow`: integer points whose lattice points have
  the norms `2^j` are distinct.
* `TauCeti.norm_le_norm_latticePoint` and `TauCeti.norm_latticePoint_le`: the supremum norm of
  `j : ι → ℤ` is at most the Euclidean norm of its lattice point, which is at most `card ι` times
  the supremum norm.
* `TauCeti.finite_setOf_norm_latticePoint_le`: a closed ball contains finitely many lattice
  points, so a family on `ι → ℤ` that vanishes outside a ball is summable
  (`TauCeti.summable_of_forall_lt_norm_latticePoint`).
* `TauCeti.card_le_of_forall_norm_latticePoint_le`: the bound `(e (1 + √π R / √n))ⁿ`.
* `TauCeti.exists_lt_abs_of_notMem_piFinset_Icc_ceil`: an integer vector outside the box
  `[-⌈R⌉, ⌈R⌉]^ι` has a coordinate with absolute value greater than `R`.
* `TauCeti.lt_norm_of_notMem_piFinset_Icc_ceil`: an integer vector outside the box
  `[-⌈R⌉, ⌈R⌉]^ι` has supremum norm greater than `R`.
* `TauCeti.exists_finset_le_card_and_forall_norm_latticePoint_mem`: conversely, for
  `R ≥ 8 √n` the annulus `3R/4 ≤ ‖latticePoint p‖ ≤ R` contains at least `(R / (8 √n))ⁿ` lattice
  points.
* `LinearIsometry.exists_perm_units_of_forall_latticePoint`: a linear isometry of `ℝⁿ` that maps
  integer points to integer points is a signed permutation of the coordinates.
* `EuclideanSpace.eight_mul_norm_sub_latticePoint_round_sq_le_sum_one_sub_cos`: the distance to
  the rounded integer point through `∑ k, (1 - cos (2π x k))`.

## References

* M. Rudelson and R. Vershynin, *Smallest singular value of a random rectangular matrix*,
  Comm. Pure Appl. Math. 62 (2009), proof of Lemma 4.7, where a bound of this order is used.
-/

public section

open Finset Real

namespace TauCeti

/-- The point of `EuclideanSpace ℝ ι` with integer coordinates `j`. -/
noncomputable def latticePoint {ι : Type*} (j : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (j i : ℝ)

@[simp]
theorem latticePoint_apply {ι : Type*} (j : ι → ℤ) (i : ι) : latticePoint j i = j i :=
  (rfl)

/-- The coordinate vector of a lattice point is its integer vector cast to `ℝ`. -/
@[simp]
theorem ofLp_latticePoint {ι : Type*} (j : ι → ℤ) :
    WithLp.ofLp (latticePoint j) = fun i ↦ (j i : ℝ) :=
  (rfl)

/-- The lattice point of `j + k` is the sum of the lattice points of `j` and `k`. -/
theorem latticePoint_add {ι : Type*} (j k : ι → ℤ) :
    latticePoint (j + k) = latticePoint j + latticePoint k := by
  ext i
  simp

/-- Shifting the base point by a lattice vector permutes the terms of the sum over translates. -/
theorem tsum_add_smul_latticePoint {ι : Type*} {c : ℝ} {α : Type*}
    [AddCommMonoid α] [TopologicalSpace α]
    (φ : EuclideanSpace ℝ ι → α) (ω : EuclideanSpace ℝ ι) (k : ι → ℤ) :
    ∑' j, φ (ω + c • latticePoint k + c • latticePoint j) =
      ∑' j, φ (ω + c • latticePoint j) := by
  simp only [add_assoc, ← smul_add, ← latticePoint_add]
  exact (Equiv.addLeft k).tsum_eq fun j ↦ φ (ω + c • latticePoint j)

theorem latticePoint_sub {ι : Type*} (j j' : ι → ℤ) :
    latticePoint (j - j') = latticePoint j - latticePoint j' := by
  ext i
  simp

/-- The lattice point of the zero integer vector is the origin. -/
@[simp]
theorem latticePoint_zero {ι : Type*} : latticePoint (0 : ι → ℤ) = 0 := by
  ext i
  simp

/-- The lattice point of `-j` is the negative of the lattice point of `j`. -/
theorem latticePoint_neg {ι : Type*} (j : ι → ℤ) : latticePoint (-j) = -latticePoint j := by
  ext i
  simp

/-- Distinct integer vectors have distinct lattice points. -/
theorem latticePoint_injective {ι : Type*} : Function.Injective (latticePoint (ι := ι)) :=
  fun _ _ h ↦ funext fun i ↦ by simpa using congrArg (· i) h

/-- A lattice point is the origin only for the zero integer vector. -/
@[simp]
theorem latticePoint_eq_zero_iff {ι : Type*} {j : ι → ℤ} : latticePoint j = 0 ↔ j = 0 :=
  latticePoint_injective.eq_iff' latticePoint_zero

/-- The lattice point of the integer vector `m eᵢ` is the vector `m eᵢ` of `EuclideanSpace ℝ ι`. -/
@[simp]
theorem latticePoint_single {ι : Type*} [DecidableEq ι] (i : ι) (m : ℤ) :
    latticePoint (Pi.single i m) = EuclideanSpace.single i (m : ℝ) := by
  ext k
  by_cases h : k = i
  · subst h
    simp
  · simp [h]

/-- Integer points `ν j` whose lattice points have norms `‖latticePoint (ν j)‖ = 2^j` are distinct,
since their norms are. -/
theorem injective_of_norm_latticePoint_eq_two_pow {ι : Type*} [Fintype ι] {ν : ℕ → ι → ℤ}
    (hν : ∀ j, ‖latticePoint (ν j)‖ = 2 ^ j) : Function.Injective ν := fun j k h ↦
  Nat.pow_right_injective le_rfl (by exact_mod_cast (hν j).symm.trans (h ▸ hν k))

/-- The lattice point with coordinates `j` is the integer combination `∑ i, j i • eᵢ` of the
standard basis vectors. -/
theorem latticePoint_eq_sum {ι : Type*} [Fintype ι] (j : ι → ℤ) :
    latticePoint j = ∑ i, (j i : ℝ) • EuclideanSpace.basisFun ι ℝ i := by
  classical
  ext k
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply]

/-- The points with integer coordinates are the integer span of the standard basis. -/
theorem range_latticePoint {ι : Type*} [Fintype ι] :
    Set.range (latticePoint (ι := ι)) =
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) :
        Set (EuclideanSpace ℝ ι)) := by
  -- Adapt the coordinate argument of Pi.coe_span_int_basisFun to the Euclidean basis.
  ext x
  rw [SetLike.mem_coe, (EuclideanSpace.basisFun ι ℝ).toBasis.mem_span_iff_repr_mem ℤ]
  simp [PiLp.ext_iff, Classical.skolem]

open Filter Topology in
/-- As `R → ∞`, the lower corners `R⁻¹ ⌊R x⌋` of the cells `∏ᵢ [nᵢ / R, (nᵢ + 1) / R)` containing
`x` tend to `x`. -/
theorem tendsto_inv_smul_latticePoint_floor {ι α : Type*} {l : Filter α} {R : α → ℝ}
    (hR : Tendsto R l atTop) (x : EuclideanSpace ℝ ι) :
    Tendsto (fun k ↦ (R k)⁻¹ • latticePoint fun i ↦ ⌊R k * x i⌋) l (𝓝 x) := by
  have hcoord (y : ℝ) : Tendsto (fun k ↦ (R k)⁻¹ * ⌊R k * y⌋) l (𝓝 y) := by
    have hinv : Tendsto (fun k ↦ y - (R k)⁻¹) l (𝓝 y) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hR)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [hR.eventually_gt_atTop 0] with k hk
    · have hy : y - (R k)⁻¹ = (R k)⁻¹ * (R k * y - 1) := by field_simp
      rw [hy]
      exact mul_le_mul_of_nonneg_left (by linarith [Int.lt_floor_add_one (R k * y)])
        (inv_nonneg.2 hk.le)
    · have hy : y = (R k)⁻¹ * (R k * y) := by field_simp
      conv_rhs => rw [hy]
      exact mul_le_mul_of_nonneg_left (Int.floor_le _) (inv_nonneg.2 hk.le)
  have h := ((PiLp.continuous_toLp 2 _).tendsto (WithLp.ofLp x)).comp
    (tendsto_pi_nhds.2 fun i ↦ hcoord (x i))
  convert h using 2 with k
  ext i
  simp [latticePoint_apply]

variable {ι : Type*} [Fintype ι]

/-- For `L > 0`, the rescaled lattice point `L⁻¹ • latticePoint x` lies in the cube `[-1, 1]ⁿ`
exactly when `x` lies in the box `[-⌊L⌋, ⌊L⌋]ⁿ` of integer vectors. -/
theorem abs_inv_smul_latticePoint_le_one_iff_mem_Icc [DecidableEq ι] {L : ℝ} (hL : 0 < L)
    {x : ι → ℤ} :
    (∀ i, |(L⁻¹ • latticePoint x) i| ≤ 1) ↔ x ∈ Icc (-(⌊L⌋₊ : ι → ℤ)) ⌊L⌋₊ := by
  rw [mem_Icc_neg_iff_forall_abs_le]
  refine forall_congr' fun i ↦ ?_
  have hscale : |(L⁻¹ • latticePoint x) i| ≤ 1 ↔ |(x i : ℝ)| ≤ L := by
    simp [abs_mul, abs_of_pos hL, inv_mul_le_one₀ hL]
  rw [hscale, Pi.natCast_apply, Int.natCast_floor_eq_floor hL.le, Int.le_floor, Int.cast_abs]

/-- The corner `ε ⌊ε⁻¹ ξ⌋` of the lattice cell containing `ξ` at mesh `ε > 0` lies within `√n ε` of
`ξ`, where `n` is the cardinality of `ι`. -/
theorem norm_smul_latticePoint_floor_sub_le {ε : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ ι) :
    ‖ε • latticePoint (fun i ↦ ⌊ε⁻¹ * ξ i⌋) - ξ‖ ≤ √(Fintype.card ι) * ε := by
  have hcoord (i : ι) : ‖(ε • latticePoint (fun i ↦ ⌊ε⁻¹ * ξ i⌋) - ξ) i‖ ^ 2 ≤ ε ^ 2 := by
    have hξ : ε * (ε⁻¹ * ξ i) = ξ i := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le (ε⁻¹ * ξ i)) hε.le
    have h₂ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (ε⁻¹ * ξ i)) hε
    rw [hξ] at h₁
    rw [mul_add, hξ, mul_one] at h₂
    simp only [PiLp.sub_apply, PiLp.smul_apply, latticePoint_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  calc ‖ε • latticePoint (fun i ↦ ⌊ε⁻¹ * ξ i⌋) - ξ‖
      ≤ √(Fintype.card ι * ε ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans ?_)
        simp
    _ = √(Fintype.card ι) * ε := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε.le]

/-- An integer vector outside the box `[-⌈R⌉, ⌈R⌉]^ι` has a coordinate whose absolute value
is greater than `R`. -/
theorem exists_lt_abs_of_notMem_piFinset_Icc_ceil [DecidableEq ι] {R : ℝ} {n : ι → ℤ}
    (hn : n ∉ Fintype.piFinset fun _ : ι ↦ Icc (-⌈R⌉ : ℤ) ⌈R⌉) :
    ∃ i, R < |(n i : ℝ)| := by
  simp only [Fintype.mem_piFinset, not_forall] at hn
  obtain ⟨i, hi⟩ := hn
  rw [mem_Icc, ← abs_le, not_le] at hi
  have h : (⌈R⌉ : ℝ) < |(n i : ℝ)| := by exact_mod_cast hi
  exact ⟨i, (Int.le_ceil _).trans_lt h⟩

/-- An integer vector outside the box `[-⌈R⌉, ⌈R⌉]^ι` has supremum norm greater than `R`. -/
theorem lt_norm_of_notMem_piFinset_Icc_ceil [DecidableEq ι] {R : ℝ} {n : ι → ℤ}
    (hn : n ∉ Fintype.piFinset fun _ : ι ↦ Icc (-⌈R⌉ : ℤ) ⌈R⌉) : R < ‖n‖ := by
  obtain ⟨i, hi⟩ := exists_lt_abs_of_notMem_piFinset_Icc_ceil hn
  calc R < |(n i : ℝ)| := hi
    _ = ‖n i‖ := (Int.norm_eq_abs _).symm
    _ ≤ ‖n‖ := norm_le_pi_norm n i

/-- The supremum norm of an integer vector is at most the Euclidean norm of its lattice point. -/
theorem norm_le_norm_latticePoint (j : ι → ℤ) : ‖j‖ ≤ ‖latticePoint j‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
    simpa [Int.norm_eq_abs] using PiLp.norm_apply_le (latticePoint j) i

/-- The Euclidean norm of a lattice point is at most `card ι` times the supremum norm of its integer
coordinates. -/
theorem norm_latticePoint_le (j : ι → ℤ) : ‖latticePoint j‖ ≤ Fintype.card ι * ‖j‖ := by
  rw [latticePoint_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(j i : ℝ) • EuclideanSpace.basisFun ι ℝ i‖ ≤ ∑ _i : ι, ‖j‖ :=
        sum_le_sum fun i _ ↦ by
          simpa [norm_smul, Int.norm_eq_abs] using norm_le_pi_norm j i
    _ = Fintype.card ι * ‖j‖ := by simp

/-- Rounding the coordinates of a real vector `x` gives the integer point
`latticePoint fun k ↦ round (x k)`, at squared distance at most
`(1 / 8) * ∑ k, (1 - cos (2π x k))` from `x`. So `x` is close to an integer point wherever this
trigonometric sum is small. -/
theorem _root_.EuclideanSpace.eight_mul_norm_sub_latticePoint_round_sq_le_sum_one_sub_cos
    (x : EuclideanSpace ℝ ι) :
    8 * ‖x - latticePoint fun k ↦ round (x k)‖ ^ 2 ≤ ∑ k, (1 - cos (2 * π * x k)) := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hx : |2 * π * (x k - round (x k))| ≤ π := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [abs_sub_round (x k), pi_pos]
  have h := cos_le_one_sub_mul_cos_sq hx
  have h8 : 2 / π ^ 2 * (2 * π * (x k - round (x k))) ^ 2 = 8 * (x k - round (x k)) ^ 2 := by
    field_simp
    ring
  have hshift : 2 * π * (x k - round (x k)) = 2 * π * x k - round (x k) * (2 * π) := by ring
  rw [h8, hshift, cos_sub_int_mul_two_pi] at h
  simp only [PiLp.sub_apply, latticePoint_apply]
  linarith

/-- The coordinates of a lattice point of the closed ball of radius `R` about the origin lie in
`[-⌈R⌉₊, ⌈R⌉₊]`. -/
private theorem mem_Icc_of_norm_latticePoint_le {p : ι → ℤ} {R : ℝ}
    (hp : ‖latticePoint p‖ ≤ R) (i : ι) :
    p i ∈ Icc (-(⌈R⌉₊ : ℤ)) ⌈R⌉₊ := by
  have hi := (PiLp.norm_apply_le (latticePoint p) i).trans (hp.trans (Nat.le_ceil R))
  rw [latticePoint_apply, Real.norm_eq_abs, ← Int.cast_abs] at hi
  exact mem_Icc.2 (abs_le.1 (by exact_mod_cast hi))

/-- A closed ball about the origin of `EuclideanSpace ℝ ι` contains finitely many lattice
points. -/
theorem finite_setOf_norm_latticePoint_le (R : ℝ) :
    {p : ι → ℤ | ‖latticePoint p‖ ≤ R}.Finite :=
  (Set.Finite.pi' fun _ ↦ (Icc (-(⌈R⌉₊ : ℤ)) ⌈R⌉₊).finite_toSet).subset
    fun _ hp i ↦ mem_Icc_of_norm_latticePoint_le hp i

/-- A single finite set of indices covers every translate of the integer lattice inside the
ball of radius `R`. Translating by `⌊a⌋ - a` instead of `-a` keeps all the candidate points
within radius `R + 2 √(card ι)`, uniformly in `a`. -/
theorem exists_finset_cover_latticePoint_sub (R : ℝ) :
    ∃ S : Finset (ι → ℤ), ∀ a : EuclideanSpace ℝ ι,
      (∀ m ∈ S, ‖latticePoint m + (latticePoint (fun j ↦ ⌊a j⌋) - a)‖ ≤
        R + 2 * √(Fintype.card ι)) ∧
      ∀ z : ι → ℤ, ‖latticePoint z - a‖ ≤ R →
        ∃ m ∈ S, latticePoint m + (latticePoint (fun j ↦ ⌊a j⌋) - a) = latticePoint z - a := by
  classical
  refine ⟨(finite_setOf_norm_latticePoint_le (R + √(Fintype.card ι))).toFinset, fun a ↦ ?_⟩
  have ha : ‖latticePoint (fun j ↦ ⌊a j⌋) - a‖ ≤ √(Fintype.card ι) := by
    simpa using norm_smul_latticePoint_floor_sub_le zero_lt_one a
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · intro m hm
    rw [two_mul, ← add_assoc]
    exact (norm_add_le _ _).trans (add_le_add hm ha)
  · intro z hz
    refine ⟨z - fun j ↦ ⌊a j⌋, ?_, ?_⟩
    · rw [latticePoint_sub, ← sub_sub_sub_cancel_right _ _ a]
      exact (norm_sub_le _ _).trans (add_le_add hz ha)
    · rw [latticePoint_sub, sub_add_sub_cancel]

/-- A family indexed by the integer vectors that vanishes at the lattice points outside a ball about
the origin is summable, since only finitely many of its terms are nonzero. -/
theorem summable_of_forall_lt_norm_latticePoint {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {c : (ι → ℤ) → M} {R : ℝ} (hc : ∀ p, R < ‖latticePoint p‖ → c p = 0) : Summable c :=
  summable_of_hasFiniteSupport <| (finite_setOf_norm_latticePoint_le R).subset fun p hp ↦
    not_lt.1 fun h ↦ hp (hc p h)

/-- A finite set of lattice points of the closed ball of radius `R ≥ 0` about the origin of
`EuclideanSpace ℝ ι` has at most `(e (1 + √π R / √n))ⁿ` elements, where `n` is the cardinality
of `ι`. -/
theorem card_le_of_forall_norm_latticePoint_le {s : Finset (ι → ℤ)} {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ p ∈ s, ‖latticePoint p‖ ≤ R) :
    (s.card : ℝ) ≤ (rexp 1 * (1 + √π * R / √(Fintype.card ι))) ^ Fintype.card ι := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using card_le_one_of_subsingleton s
  rcases hR.eq_or_lt with rfl | hR
  · -- Only the origin lies in the ball of radius zero.
    have hs0 : s ⊆ {0} := fun p hp ↦ by
      have h := congrArg (fun x : EuclideanSpace ℝ ι ↦ fun i ↦ x i) (norm_le_zero_iff.1 (hs p hp))
      simpa [funext_iff] using h
    calc
      (s.card : ℝ) ≤ 1 := by exact_mod_cast (card_le_card hs0).trans (card_singleton _).le
      _ ≤ _ := by simp
  set n := Fintype.card ι
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  set t : ℝ := n / R ^ 2 with ht_def
  have ht : 0 < t := by positivity
  have htR : t * R ^ 2 = n := div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne')
  have hπt : π / t = (√π * R / √n) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt pi_pos.le, Real.sq_sqrt hn.le, ht_def]
    field_simp
  -- Each lattice point of the ball has weight `exp (t (R² - ‖p‖²)) ≥ 1`.
  have hweight : ∀ p ∈ s, 1 ≤ rexp (t * R ^ 2) * ∏ i, rexp (-t * (p i : ℝ) ^ 2) := by
    intro p hp
    have hsq : ∑ i, (p i : ℝ) ^ 2 ≤ R ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hs p hp) 2
      simpa [EuclideanSpace.real_norm_sq_eq] using h
    rw [← exp_sum, ← exp_add, ← mul_sum]
    exact one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hsq ht.le])
  have hsB : s ⊆ Fintype.piFinset fun _ ↦ Icc (-(⌈R⌉₊ : ℤ)) ⌈R⌉₊ := fun p hp ↦
    Fintype.mem_piFinset.2 (mem_Icc_of_norm_latticePoint_le (hs p hp))
  calc
    (s.card : ℝ) = ∑ _p ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ p ∈ s, rexp (t * R ^ 2) * ∏ i, rexp (-t * (p i : ℝ) ^ 2) := sum_le_sum hweight
    _ ≤ ∑ p ∈ Fintype.piFinset fun _ ↦ Icc (-(⌈R⌉₊ : ℤ)) ⌈R⌉₊,
          rexp (t * R ^ 2) * ∏ i, rexp (-t * (p i : ℝ) ^ 2) :=
      sum_le_sum_of_subset_of_nonneg hsB fun _ _ _ ↦ by positivity
    _ = rexp (t * R ^ 2) *
        (∑ k ∈ Icc (-(⌈R⌉₊ : ℤ)) ⌈R⌉₊, rexp (-t * (k : ℝ) ^ 2)) ^ n := by
      have h := sum_prod_piFinset (Icc (-(⌈R⌉₊ : ℤ)) ⌈R⌉₊)
        fun (_ : ι) (k : ℤ) ↦ rexp (-t * (k : ℝ) ^ 2)
      rw [← mul_sum, h, prod_const, card_univ]
    _ ≤ rexp (t * R ^ 2) * (1 + √π * R / √n) ^ n := by
      gcongr
      calc
        _ ≤ 1 + √(π / t) := sum_exp_neg_mul_int_sq_le ht _
        _ = 1 + √π * R / √n := by rw [hπt, Real.sqrt_sq (by positivity)]
    _ = (rexp 1 * (1 + √π * R / √n)) ^ n := by rw [htR, mul_pow, exp_one_pow]

/-- A box of lattice points in a thick annulus. If `ι` is nonempty of cardinality `d` and
`R ≥ 8 √d`, there are at least `(R / (8 √d))^d` integer points `n` with
`3R/4 ≤ ‖latticePoint n‖ ≤ R`: those whose coordinates all lie in `[3t/4, t]`, `t = R / √d`. -/
theorem exists_finset_le_card_and_forall_norm_latticePoint_mem [Nonempty ι] {R : ℝ}
    (hR : 8 * √(Fintype.card ι : ℝ) ≤ R) :
    ∃ s : Finset (ι → ℤ), (R / (8 * √(Fintype.card ι : ℝ))) ^ Fintype.card ι ≤ s.card ∧
      ∀ n ∈ s, 3 / 4 * R ≤ ‖latticePoint n‖ ∧ ‖latticePoint n‖ ≤ R := by
  classical
  set K : ℕ := Fintype.card ι
  have hK : (0 : ℝ) < K := by exact_mod_cast Fintype.card_pos
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hK
  set t : ℝ := R / √K
  have ht : 8 ≤ t := by rw [le_div_iff₀ hsK]; linarith
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  set α : ℤ := ⌈3 / 4 * t⌉
  set β : ℤ := ⌊t⌋
  -- `K t² = R²`.
  have hKt : (K : ℝ) * t ^ 2 = R ^ 2 := by
    rw [div_pow, Real.sq_sqrt hK.le]
    field_simp
  refine ⟨Fintype.piFinset fun _ ↦ Finset.Icc α β, ?_, fun n hn ↦ ?_⟩
  · -- The box has `(β + 1 - α)^K` points, and `β + 1 - α > t/4 - 1 ≥ t/8`.
    have hαβ : t / 8 ≤ ((β + 1 - α : ℤ) : ℝ) := by
      have h₁ := Int.lt_floor_add_one t
      have h₂ := Int.ceil_lt_add_one (3 / 4 * t)
      push_cast
      linarith
    have hcard : ((Fintype.piFinset fun _ : ι ↦ Finset.Icc α β).card : ℝ) =
        ((β + 1 - α : ℤ) : ℝ) ^ K := by
      have h0 : 0 ≤ β + 1 - α := by
        have := (by positivity : (0 : ℝ) < t / 8).trans_le hαβ
        exact_mod_cast this.le
      simp [Fintype.card_piFinset, Int.card_Icc, K, ← Int.cast_natCast (R := ℝ),
        Int.toNat_of_nonneg h0]
    rw [hcard, mul_comm, ← div_div]
    gcongr
  · have hn' : ∀ i, (3 / 4 * t) ≤ (n i : ℝ) ∧ (n i : ℝ) ≤ t := fun i ↦ by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hn i)
      exact ⟨(Int.le_ceil _).trans (by exact_mod_cast h₁),
        (by exact_mod_cast h₂ : (n i : ℝ) ≤ β).trans (Int.floor_le t)⟩
    have hnorm : ‖latticePoint n‖ = √(∑ i, (n i : ℝ) ^ 2) := by
      simp [EuclideanSpace.norm_eq, latticePoint_apply]
    have hlo : (3 / 4 * R) ^ 2 ≤ ∑ i, (n i : ℝ) ^ 2 := by
      calc (3 / 4 * R) ^ 2 = ∑ _i : ι, (3 / 4 * t) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← hKt]
            ring
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (by positivity) (hn' i).1 2
    have hhi : ∑ i, (n i : ℝ) ^ 2 ≤ R ^ 2 := by
      calc ∑ i, (n i : ℝ) ^ 2 ≤ ∑ _i : ι, t ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ ((by positivity : (0 : ℝ) ≤ 3 / 4 * t).trans (hn' i).1) (hn' i).2 2
        _ = R ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hKt]
    rw [hnorm]
    exact ⟨Real.le_sqrt_of_sq_le hlo, Real.sqrt_le_iff.2 ⟨hR0, hhi⟩⟩

/-- **Linear isometries preserving the integer points.** A linear isometry of `ℝⁿ` that maps
integer points to integer points is a signed permutation of the coordinates. -/
theorem _root_.LinearIsometry.exists_perm_units_of_forall_latticePoint
    (g : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hg : ∀ x : ι → ℤ, ∃ y : ι → ℤ, g (latticePoint x) = latticePoint y) :
    ∃ (σ : Equiv.Perm ι) (ε : ι → ℤˣ), ∀ y i, g y i = ((ε i : ℤ) : ℝ) * y (σ i) := by
  classical
  -- The image of each basis vector is an integer point of norm `1`, hence `±` a basis vector.
  have h (i : ι) : ∃ (j : ι) (u : ℤˣ), g (EuclideanSpace.single i 1) =
      EuclideanSpace.single j ((u : ℤ) : ℝ) := by
    obtain ⟨y, hy⟩ := hg (Pi.single i 1)
    have hnorm : ‖latticePoint y‖ = 1 := by simp [← hy]
    have hsum : ∑ j, y j ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hnorm
      exact_mod_cast (by simpa using hnorm : ∑ j, (y j : ℝ) ^ 2 = 1)
    rw [latticePoint_single, Int.cast_one] at hy
    obtain ⟨j, rfl | rfl⟩ := sum_sq_eq_one_iff.mp hsum
    · exact ⟨j, 1, by simpa using hy⟩
    · refine ⟨j, -1, ?_⟩
      rw [hy, ← Pi.single_neg, latticePoint_single]
      simp
  choose τ u hτ using h
  have hinj : Function.Injective τ := fun i j hij ↦ by
    by_contra hne
    have h0 := g.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [hτ, hτ, hij] at h0
    simp [EuclideanSpace.inner_single_left, hne] at h0
  let e : Equiv.Perm ι := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e.symm, fun i ↦ u (e.symm i), fun y i ↦ ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  have hy : y = ∑ k, y k • EuclideanSpace.single k (1 : ℝ) := by
    ext l
    simp [Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [hτ, e, mul_comm]
  · intro k _ hk
    simp [hτ, e, hinj.eq_iff, hk.symm]
  · simp

end TauCeti
