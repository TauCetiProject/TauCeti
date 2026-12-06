/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Combinatorics.Expanders.RotationMap.Basic

import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Convex.DoublyStochasticMatrix

/-!
# Spectral parameter of a rotation map

Using the normalized adjacency matrix `TauCeti.normAdj`, we define the variational
parameter `TauCeti.secondEigenvalue`. We show that its defining values are bounded above
(`TauCeti.bddAbove_secondEigenvalue_values`), bound each admissible value by the parameter
(`TauCeti.abs_dotProduct_normAdj_mulVec_le_secondEigenvalue`), characterize upper bounds
(`TauCeti.secondEigenvalue_le_iff`), and prove nonnegativity
(`TauCeti.secondEigenvalue_nonneg`).

Without normalizing, `|x ⬝ᵥ (M *ᵥ x)| ≤ λ * (x ⬝ᵥ x)` for every zero-sum `x`, where `M` is the
normalized adjacency matrix and `λ` the parameter
(`TauCeti.abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul`). For an involution, `M` is
symmetric and preserves the zero-sum vectors, and a polarization argument turns this into the
operator bound `‖M x‖ ≤ λ ‖x‖` on them (`TauCeti.normAdj_mulVec_dotProduct_normAdj_mulVec_le`,
and `TauCeti.norm_toLp_normAdj_mulVec_le` in Euclidean norm). Since `M` is then doubly
stochastic, `λ ≤ 1` (`TauCeti.secondEigenvalue_le_one`). With at least two vertices, `λ` is the
largest absolute value of an eigenvalue of `M` with an eigenvector of coordinate sum zero
(`TauCeti.isGreatest_secondEigenvalue`): the supremum is attained on the compact set of
admissible vectors, and a maximizer is an eigenvector. Finally `λ` depends only on the adjacency
counts (`TauCeti.secondEigenvalue_eq_of_adjCount_eq`). These bounds are the input to the
estimates for powers and zig-zag products of rotation maps.

For an involutive rotation map with at least two vertices and at least one port, this is
the spectral expansion parameter λ(G) of Reingold, Vadhan, and Wigderson (Definition 2.2):
the largest absolute eigenvalue on the zero-sum subspace, or the second-largest absolute
eigenvalue counting multiplicities. It is the parameter used in zig-zag product bounds.
For a general rotation map, the definition is variational and does not assert an
eigenvalue interpretation.

## References

* O. Reingold, S. Vadhan, and A. Wigderson, *Entropy waves, the zig-zag graph product,
  and new constant-degree expanders*, Ann. of Math. 155 (2002), Definition 2.2.
* S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*,
  Bull. Amer. Math. Soc. 43 (2006), §2.4.
-/

public section

open scoped BigOperators Matrix

namespace TauCeti

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]

/-- The supremum of the absolute quadratic form of `normAdj R` over real vectors
with coordinate sum zero and squared Euclidean norm at most one. For an involutive
rotation map with at least two vertices and a nonempty port type, this is the second-largest
absolute eigenvalue of `normAdj R` (counting multiplicities), the spectral expansion
parameter λ(G) of Reingold, Vadhan, and Wigderson (Definition 2.2). No eigenvalue
interpretation is assumed for arbitrary `R`. -/
noncomputable def secondEigenvalue (R : V × P → V × P) : ℝ :=
  sSup {a : ℝ | ∃ x : V → ℝ, (∑ v, x v) = 0 ∧ (∑ v, (x v) ^ 2) ≤ 1 ∧
    a = |x ⬝ᵥ (normAdj R *ᵥ x)|}

/-- The absolute quadratic-form values defining `secondEigenvalue R` are bounded above. -/
theorem bddAbove_secondEigenvalue_values (R : V × P → V × P) :
    BddAbove {a : ℝ | ∃ x : V → ℝ, (∑ v, x v) = 0 ∧ (∑ v, (x v) ^ 2) ≤ 1 ∧
      a = |x ⬝ᵥ (normAdj R *ᵥ x)|} := by
  refine ⟨∑ i, ∑ j, |normAdj R i j|, ?_⟩
  rintro a ⟨x, _, hx, rfl⟩
  have hx_abs (i : V) : |x i| ≤ 1 := by
    have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (by simpa only [one_pow] using hi.trans hx) zero_le_one
  have hrow (i : V) : |(normAdj R *ᵥ x) i| ≤ ∑ j, |normAdj R i j| := by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx_abs j)
  calc
    |x ⬝ᵥ (normAdj R *ᵥ x)| ≤ ∑ i, |x i * (normAdj R *ᵥ x) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |normAdj R i j| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx_abs i)).trans (hrow i)

/-- The absolute quadratic-form value of a zero-sum vector of squared norm at most one
is at most `secondEigenvalue R`. -/
theorem abs_dotProduct_normAdj_mulVec_le_secondEigenvalue (R : V × P → V × P)
    {x : V → ℝ} (hx : (∑ v, x v) = 0) (hx1 : (∑ v, (x v) ^ 2) ≤ 1) :
    |x ⬝ᵥ (normAdj R *ᵥ x)| ≤ secondEigenvalue R := by
  rw [secondEigenvalue]
  exact le_csSup (bddAbove_secondEigenvalue_values R) ⟨x, hx, hx1, rfl⟩

-- Not @[simp]: rewriting would expand a scalar inequality into a universally quantified bound.
/-- An upper bound for `secondEigenvalue R` is exactly a bound on the absolute quadratic
form over all zero-sum vectors of squared norm at most one. -/
theorem secondEigenvalue_le_iff (R : V × P → V × P) {c : ℝ} :
    secondEigenvalue R ≤ c ↔
      ∀ x : V → ℝ, (∑ v, x v) = 0 → (∑ v, (x v) ^ 2) ≤ 1 →
        |x ⬝ᵥ (normAdj R *ᵥ x)| ≤ c := by
  refine ⟨fun h x hx hx1 ↦ (abs_dotProduct_normAdj_mulVec_le_secondEigenvalue R hx hx1).trans h, ?_⟩
  intro h
  rw [secondEigenvalue]
  refine csSup_le ⟨0, 0, by simp, by simp, by simp⟩ ?_
  rintro a ⟨x, hx, hx1, rfl⟩
  exact h x hx hx1

/-- The spectral parameter `secondEigenvalue R` is nonnegative. -/
@[simp] theorem secondEigenvalue_nonneg (R : V × P → V × P) : 0 ≤ secondEigenvalue R := by
  simpa using
    abs_dotProduct_normAdj_mulVec_le_secondEigenvalue R (x := 0) (by simp) (by simp)

/-- The defining bound of `secondEigenvalue R`, without normalizing the vector: for `x` with
coordinate sum zero, `|x ⬝ᵥ (normAdj R *ᵥ x)| ≤ secondEigenvalue R * (x ⬝ᵥ x)`. -/
theorem abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul (R : V × P → V × P)
    {x : V → ℝ} (hx : ∑ v, x v = 0) :
    |x ⬝ᵥ (normAdj R *ᵥ x)| ≤ secondEigenvalue R * (x ⬝ᵥ x) := by
  have hs : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (x v)
  rcases hs.eq_or_lt with hs0 | hs0
  · simp [dotProduct_self_eq_zero.1 hs0.symm]
  -- Normalize `x` by `c = √(x ⬝ᵥ x)` and apply the defining bound.
  set c := √(x ⬝ᵥ x)
  have hc : 0 < c := Real.sqrt_pos.2 hs0
  have hcs : c ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hs
  have key := abs_dotProduct_normAdj_mulVec_le_secondEigenvalue R (x := c⁻¹ • x)
    (by simp [← Finset.mul_sum, hx])
    (by
      have hsq : ∑ v, x v ^ 2 = c ^ 2 := by simp only [hcs, dotProduct, sq]
      simp [mul_pow, ← Finset.mul_sum, hsq, hc.ne'])
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, abs_mul, abs_of_pos (by positivity), ← sq, inv_pow, hcs] at key
  rwa [inv_mul_le_iff₀ hs0, mul_comm] at key

/-- The spectral parameter of an involution is at most one: its normalized adjacency matrix is
doubly stochastic, or zero when there are no ports. -/
theorem secondEigenvalue_le_one {R : V × P → V × P} (hR : Function.Involutive R) :
    secondEigenvalue R ≤ 1 := by
  rw [secondEigenvalue_le_iff]
  intro x _ hx1
  have hxx : x ⬝ᵥ x ≤ 1 := by simpa only [dotProduct, sq] using hx1
  cases isEmpty_or_nonempty P
  · simp
  · exact (Matrix.abs_dotProduct_mulVec_le_of_mem_doublyStochastic
      (normAdj_mem_doublyStochastic hR) x).trans hxx

/-- An eigenvalue of `normAdj R` with an eigenvector of coordinate sum zero is at most
`secondEigenvalue R` in absolute value. -/
theorem abs_le_secondEigenvalue_of_mulVec_eq_smul (R : V × P → V × P) {x : V → ℝ} {μ : ℝ}
    (hx0 : x ≠ 0) (hx : ∑ v, x v = 0) (hμ : normAdj R *ᵥ x = μ • x) :
    |μ| ≤ secondEigenvalue R := by
  have hpos : 0 < x ⬝ᵥ x :=
    (Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (x v)).lt_of_ne
      (Ne.symm (mt dotProduct_self_eq_zero.1 hx0))
  have key := abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R hx
  rw [hμ, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hpos] at key
  exact le_of_mul_le_mul_right key hpos

/-- The normalized adjacency matrix of an involution is symmetric as a bilinear form. -/
private theorem dotProduct_normAdj_mulVec_comm {R : V × P → V × P} (hR : Function.Involutive R)
    (u w : V → ℝ) : u ⬝ᵥ (normAdj R *ᵥ w) = w ⬝ᵥ (normAdj R *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_normAdj hR).eq,
    dotProduct_comm]

/-- On vectors with coordinate sum zero, the normalized adjacency matrix of an involution
scales the sum of squares by at most `secondEigenvalue R ^ 2`. -/
theorem normAdj_mulVec_dotProduct_normAdj_mulVec_le {R : V × P → V × P}
    (hR : Function.Involutive R) {x : V → ℝ} (hx : ∑ v, x v = 0) :
    (normAdj R *ᵥ x) ⬝ᵥ (normAdj R *ᵥ x) ≤ secondEigenvalue R ^ 2 * (x ⬝ᵥ x) := by
  have hy : ∑ v, (normAdj R *ᵥ x) v = 0 := sum_normAdj_mulVec_eq_zero hR hx
  have hxy := dotProduct_normAdj_mulVec_comm hR x (normAdj R *ᵥ x)
  -- Polarization: compare the quadratic form at `t • y + x` and at `t • y - x`, `y = M x`.
  have hpol (t : ℝ) : 2 * t * ((normAdj R *ᵥ x) ⬝ᵥ (normAdj R *ᵥ x)) ≤
      secondEigenvalue R * (t ^ 2 * ((normAdj R *ᵥ x) ⬝ᵥ (normAdj R *ᵥ x)) + x ⬝ᵥ x) := by
    have h₁ := abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R
      (x := t • (normAdj R *ᵥ x) + x) (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy])
    have h₂ := abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R
      (x := t • (normAdj R *ᵥ x) - x) (by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hy])
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hxy, dotProduct_comm (normAdj R *ᵥ x) x] at h₁ h₂
    linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
  rcases (secondEigenvalue_nonneg R).eq_or_lt with hl | hl
  · have h := hpol 1
    rw [← hl] at h ⊢
    nlinarith
  · have h := hpol (secondEigenvalue R)⁻¹
    have hexp : secondEigenvalue R * ((secondEigenvalue R)⁻¹ ^ 2 *
        ((normAdj R *ᵥ x) ⬝ᵥ (normAdj R *ᵥ x)) + x ⬝ᵥ x) =
        (secondEigenvalue R)⁻¹ * ((normAdj R *ᵥ x) ⬝ᵥ (normAdj R *ᵥ x)) +
          secondEigenvalue R * (x ⬝ᵥ x) := by
      field_simp
    have key : (secondEigenvalue R)⁻¹ * ((normAdj R *ᵥ x) ⬝ᵥ (normAdj R *ᵥ x)) ≤
        secondEigenvalue R * (x ⬝ᵥ x) := by
      linarith
    calc (normAdj R *ᵥ x) ⬝ᵥ (normAdj R *ᵥ x)
        = secondEigenvalue R * ((secondEigenvalue R)⁻¹ *
            ((normAdj R *ᵥ x) ⬝ᵥ (normAdj R *ᵥ x))) := by field_simp
      _ ≤ secondEigenvalue R * (secondEigenvalue R * (x ⬝ᵥ x)) := by gcongr
      _ = secondEigenvalue R ^ 2 * (x ⬝ᵥ x) := by ring

/-- On vectors with coordinate sum zero, the normalized adjacency matrix of an involution
has Euclidean operator norm at most `secondEigenvalue R`. -/
theorem norm_toLp_normAdj_mulVec_le {R : V × P → V × P} (hR : Function.Involutive R)
    {x : V → ℝ} (hx : ∑ v, x v = 0) :
    ‖WithLp.toLp 2 (normAdj R *ᵥ x)‖ ≤ secondEigenvalue R * ‖WithLp.toLp 2 x‖ := by
  have hnorm (z : V → ℝ) : ‖WithLp.toLp 2 z‖ ^ 2 = z ⬝ᵥ z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (secondEigenvalue_nonneg R) (norm_nonneg _)) two_ne_zero, mul_pow, hnorm, hnorm]
  exact normAdj_mulVec_dotProduct_normAdj_mulVec_le hR hx

/-- If the quadratic form of `ε • normAdj R`, `|ε| = 1`, reaches `secondEigenvalue R * (x ⬝ᵥ x)`
at a vector `x` of coordinate sum zero, then `x` is an eigenvector of `normAdj R` for
`ε * secondEigenvalue R`. -/
private theorem normAdj_mulVec_eq_smul_of_dotProduct_eq {R : V × P → V × P}
    (hR : Function.Involutive R) {ε : ℝ} (hε : |ε| = 1) {x : V → ℝ} (hx : ∑ v, x v = 0)
    (heq : ε * (x ⬝ᵥ (normAdj R *ᵥ x)) = secondEigenvalue R * (x ⬝ᵥ x)) :
    normAdj R *ᵥ x = (ε * secondEigenvalue R) • x := by
  -- The form `y ↦ λ (y ⬝ᵥ y) - ε (y ⬝ᵥ M y)` is nonnegative on zero-sum vectors and vanishes
  -- at `x`, so `z = λ x - ε M x` is orthogonal to itself.
  have hpsd {y : V → ℝ} (hy : ∑ v, y v = 0) :
      0 ≤ secondEigenvalue R * (y ⬝ᵥ y) - ε * (y ⬝ᵥ (normAdj R *ᵥ y)) := by
    have h := abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R hy
    have := le_abs_self (ε * (y ⬝ᵥ (normAdj R *ᵥ y)))
    rw [abs_mul, hε, one_mul] at this
    linarith
  set z := secondEigenvalue R • x - ε • (normAdj R *ᵥ x) with hz_def
  have hz : ∑ v, z v = 0 := by
    simp [z, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, sum_normAdj_mulVec_eq_zero hR hx]
  have hzz : z ⬝ᵥ z = secondEigenvalue R * (x ⬝ᵥ z) - ε * (z ⬝ᵥ (normAdj R *ᵥ x)) := by
    rw [show z ⬝ᵥ z = z ⬝ᵥ (secondEigenvalue R • x - ε • (normAdj R *ᵥ x)) from
      congrArg (z ⬝ᵥ ·) hz_def]
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm z x]
  -- Along `x - t • z` the form is `t ^ 2 * k - 2 * t * (z ⬝ᵥ z)` with `k ≥ 0`.
  have hline (t : ℝ) : 0 ≤ t ^ 2 * (secondEigenvalue R * (z ⬝ᵥ z) -
      ε * (z ⬝ᵥ (normAdj R *ᵥ z))) - 2 * t * (z ⬝ᵥ z) := by
    have h := hpsd (y := x - t • z) (by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hz])
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm z x,
      dotProduct_normAdj_mulVec_comm hR x z] at h
    have e : 2 * t * (z ⬝ᵥ z) =
        2 * t * (secondEigenvalue R * (x ⬝ᵥ z) - ε * (z ⬝ᵥ (normAdj R *ᵥ x))) := by
      rw [hzz]
    linarith
  have hk := hpsd hz
  have hs : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (z v)
  set k := secondEigenvalue R * (z ⬝ᵥ z) - ε * (z ⬝ᵥ (normAdj R *ᵥ z))
  have h := hline ((z ⬝ᵥ z) / (k + 1))
  have hs0 : z ⬝ᵥ z = 0 := by
    have hk1 : 0 < k + 1 := by linarith
    have : (z ⬝ᵥ z) ^ 2 * (k + 2) ≤ 0 := by
      field_simp at h
      nlinarith
    nlinarith
  have hz0 : secondEigenvalue R • x = ε • (normAdj R *ᵥ x) :=
    sub_eq_zero.1 (dotProduct_self_eq_zero.1 hs0)
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  rw [mul_smul, hz0, smul_smul, hεε, one_smul]

/-- A vector of coordinate sum zero at which the quadratic form of `normAdj R` reaches
`± secondEigenvalue R * (x ⬝ᵥ x)`, nonzero when there are at least two vertices. For positive
`secondEigenvalue R` it maximizes the absolute quadratic form on a compact set. -/
private theorem exists_dotProduct_normAdj_mulVec_eq [Nontrivial V] (R : V × P → V × P) :
    ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧ ∃ ε : ℝ, |ε| = 1 ∧
      ε * (x ⬝ᵥ (normAdj R *ᵥ x)) = secondEigenvalue R * (x ⬝ᵥ x) := by
  rcases (secondEigenvalue_nonneg R).eq_or_lt with hl | hl
  · -- Any nonzero zero-sum vector works when the parameter vanishes.
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    set x : V → ℝ := Pi.single a 1 - Pi.single b 1
    have hx : ∑ v, x v = 0 := by simp [x, Finset.sum_sub_distrib]
    have hx0 : x ≠ 0 := fun h ↦ by simpa [x, hab] using congrFun h a
    have h := abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R hx
    rw [← hl, zero_mul, abs_nonpos_iff] at h
    exact ⟨x, hx0, hx, 1, abs_one, by rw [h, ← hl]; ring⟩
  -- Otherwise maximize the absolute quadratic form on the admissible compact set.
  have hK : IsCompact {x : V → ℝ | ∑ v, x v = 0 ∧ ∑ v, x v ^ 2 ≤ 1} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq (continuous_finsetSum _ fun v _ ↦ continuous_apply v)
        continuous_const).inter (isClosed_le
          (continuous_finsetSum _ fun v _ ↦ (continuous_apply v).pow 2) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : V → ℝ)) (r := 1)).subset ?_
      rintro x ⟨-, hx1⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro v
      have hv : x v ^ 2 ≤ ∑ j, x j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ v)
      exact (Real.norm_eq_abs _).trans_le
        (abs_le_of_sq_le_sq (by simpa only [one_pow] using hv.trans hx1) zero_le_one)
  obtain ⟨x, ⟨hx, hx1⟩, hmax⟩ := hK.exists_isMaxOn ⟨0, by simp, by simp⟩
    (by fun_prop : Continuous fun x : V → ℝ ↦ |x ⬝ᵥ (normAdj R *ᵥ x)|).continuousOn
  have hval : |x ⬝ᵥ (normAdj R *ᵥ x)| = secondEigenvalue R := by
    refine le_antisymm (abs_dotProduct_normAdj_mulVec_le_secondEigenvalue R hx hx1) ?_
    rw [secondEigenvalue_le_iff]
    exact fun y hy hy1 ↦ hmax ⟨hy, hy1⟩
  -- The maximizer is a unit vector: otherwise scaling it up would increase the form.
  have hxx : x ⬝ᵥ x = 1 := by
    have h := abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R hx
    rw [hval] at h
    have : x ⬝ᵥ x ≤ 1 := by simpa only [dotProduct, sq] using hx1
    nlinarith
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hxx
  rcases abs_cases (x ⬝ᵥ (normAdj R *ᵥ x)) with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨x, hx0, hx, 1, abs_one, by rw [hxx, ← hval, h]; ring⟩
  · exact ⟨x, hx0, hx, -1, by simp, by rw [hxx, ← hval, h]; ring⟩

/-- With at least two vertices, the spectral parameter of an involution is the largest absolute
value of an eigenvalue of `normAdj R` with an eigenvector of coordinate sum zero. -/
theorem isGreatest_secondEigenvalue [Nontrivial V] {R : V × P → V × P}
    (hR : Function.Involutive R) :
    IsGreatest {a : ℝ | ∃ (μ : ℝ) (x : V → ℝ), x ≠ 0 ∧ ∑ v, x v = 0 ∧
      normAdj R *ᵥ x = μ • x ∧ a = |μ|} (secondEigenvalue R) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx0, hx, ε, hε, heq⟩ := exists_dotProduct_normAdj_mulVec_eq R
    refine ⟨ε * secondEigenvalue R, x, hx0, hx,
      normAdj_mulVec_eq_smul_of_dotProduct_eq hR hε hx heq, ?_⟩
    rw [abs_mul, hε, one_mul, abs_of_nonneg (secondEigenvalue_nonneg R)]
  · rintro a ⟨μ, x, hx0, hx, hμ, rfl⟩
    exact abs_le_secondEigenvalue_of_mulVec_eq_smul R hx0 hx hμ

/-- The spectral parameter depends only on the adjacency counts, even for rotation maps with
different port types. -/
theorem secondEigenvalue_eq_of_adjCount_eq {P' : Type*} [Fintype P'] {R : V × P → V × P}
    {R' : V × P' → V × P'} (h : adjCount R = adjCount R') :
    secondEigenvalue R = secondEigenvalue R' := by
  rw [secondEigenvalue, secondEigenvalue, normAdj_eq_of_adjCount_eq h]

end TauCeti
