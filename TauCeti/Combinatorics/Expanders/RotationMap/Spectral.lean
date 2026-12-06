/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Combinatorics.Expanders.RotationMap.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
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
(`TauCeti.isGreatest_secondEigenvalue`): restricted to the zero-sum subspace, `M` is a symmetric
operator, and the supremum and infimum of its Rayleigh quotient there are eigenvalues. Finally
`λ` depends only on the adjacency counts (`TauCeti.secondEigenvalue_eq_of_adjCount_eq`). These
bounds are the input to the estimates for powers and zig-zag products of rotation maps.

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
  have hs : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg x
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
    (by simpa using dotProduct_self_star_nonneg x : 0 ≤ x ⬝ᵥ x).lt_of_ne
      (Ne.symm (mt dotProduct_self_eq_zero.1 hx0))
  have key := abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R hx
  rw [hμ, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hpos] at key
  exact le_of_mul_le_mul_right key hpos

/-- On vectors with coordinate sum zero, the normalized adjacency matrix of an involution
scales the sum of squares by at most `secondEigenvalue R ^ 2`. -/
theorem normAdj_mulVec_dotProduct_normAdj_mulVec_le {R : V × P → V × P}
    (hR : Function.Involutive R) {x : V → ℝ} (hx : ∑ v, x v = 0) :
    (normAdj R *ᵥ x) ⬝ᵥ (normAdj R *ᵥ x) ≤ secondEigenvalue R ^ 2 * (x ⬝ᵥ x) := by
  have hy : ∑ v, (normAdj R *ᵥ x) v = 0 := sum_normAdj_mulVec_eq_zero hR hx
  have hxy := (isSymm_normAdj hR).dotProduct_mulVec_comm (x := x) (y := normAdj R *ᵥ x)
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

/-- With at least two vertices, the quadratic form of the normalized adjacency matrix of an
involution lies, on vectors of coordinate sum zero, between two eigenvalues with eigenvectors of
coordinate sum zero: the infimum and supremum of its Rayleigh quotient on the zero-sum subspace,
by Mathlib's Rayleigh-quotient theory for symmetric operators. -/
private theorem exists_eigenvalues_le_dotProduct_normAdj_mulVec_le [Nontrivial V]
    {R : V × P → V × P} (hR : Function.Involutive R) :
    ∃ μ₁ μ₂ : ℝ, (∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧ normAdj R *ᵥ x = μ₁ • x) ∧
      (∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧ normAdj R *ᵥ x = μ₂ • x) ∧
      ∀ x : V → ℝ, ∑ v, x v = 0 →
        μ₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (normAdj R *ᵥ x) ∧ x ⬝ᵥ (normAdj R *ᵥ x) ≤ μ₂ * (x ⬝ᵥ x) := by
  -- Restrict `normAdj R` to the zero-sum subspace `K` of Euclidean space, where it is symmetric.
  set K : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ WithLp.toLp 2 (1 : V → ℝ))ᗮ
  have hK (x : EuclideanSpace ℝ V) : x ∈ K ↔ ∑ v, x.ofLp v = 0 := by
    simp [K, Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hinv (x : EuclideanSpace ℝ V) (hx : x ∈ K) : Matrix.toEuclideanLin (normAdj R) x ∈ K := by
    rw [hK] at hx ⊢
    simpa using sum_normAdj_mulVec_eq_zero hR hx
  set T := (Matrix.toEuclideanLin (normAdj R)).restrict hinv
  have hT : T.IsSymmetric := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_normAdj hR))).restrict_invariant hinv
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have : Nontrivial K := by
    refine nontrivial_of_ne ⟨WithLp.toLp 2 (Pi.single a 1 - Pi.single b 1),
      (hK _).2 (by simp [Finset.sum_sub_distrib])⟩ 0 fun h ↦ ?_
    simpa [hab] using congrArg (fun y : K ↦ (y : EuclideanSpace ℝ V).ofLp a) h
  have heig {μ : ℝ} (h : Module.End.HasEigenvalue T μ) :
      ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧ normAdj R *ᵥ x = μ • x := by
    obtain ⟨y, hy, hy0⟩ := h.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hy
    refine ⟨(y : EuclideanSpace ℝ V).ofLp, by simpa using hy0, (hK _).1 y.prop, ?_⟩
    simpa [T] using congrArg (fun z : K ↦ (z : EuclideanSpace ℝ V).ofLp) hy
  -- The Rayleigh quotient of `T` at `y` is that of `normAdj R` at the underlying vector.
  have hq (y : K) : RCLike.re (inner ℝ (T y) y) / ‖y‖ ^ 2 =
      (y : EuclideanSpace ℝ V).ofLp ⬝ᵥ (normAdj R *ᵥ (y : EuclideanSpace ℝ V).ofLp) /
        ((y : EuclideanSpace ℝ V).ofLp ⬝ᵥ (y : EuclideanSpace ℝ V).ofLp) := by
    rw [← Submodule.norm_coe, EuclideanSpace.real_norm_sq_eq]
    simp [T, Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sq]
  have hbd (y : K) : |RCLike.re (inner ℝ (T y) y) / ‖y‖ ^ 2| ≤ secondEigenvalue R := by
    have hs : 0 ≤ (y : EuclideanSpace ℝ V).ofLp ⬝ᵥ (y : EuclideanSpace ℝ V).ofLp := by
      simpa using dotProduct_self_star_nonneg (y : EuclideanSpace ℝ V).ofLp
    rw [hq, abs_div, abs_of_nonneg hs]
    exact div_le_of_le_mul₀ hs (secondEigenvalue_nonneg R)
      (abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R ((hK _).1 y.prop))
  refine ⟨_, _, heig hT.hasEigenvalue_iInf_of_finiteDimensional,
    heig hT.hasEigenvalue_iSup_of_finiteDimensional, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hy0 : (⟨WithLp.toLp 2 x, (hK _).2 hx⟩ : K) ≠ 0 := fun h ↦ hx0 <| by
    simpa using congrArg (fun z : K ↦ (z : EuclideanSpace ℝ V).ofLp) h
  have hpos : 0 < x ⬝ᵥ x := (by simpa using dotProduct_self_star_nonneg x : 0 ≤ x ⬝ᵥ x).lt_of_ne
    (Ne.symm (mt dotProduct_self_eq_zero.1 hx0))
  have h₁ := ciInf_le ⟨-secondEigenvalue R, by rintro _ ⟨z, rfl⟩; exact neg_le_of_abs_le (hbd z)⟩
    (⟨_, hy0⟩ : {y : K // y ≠ 0})
  have h₂ := le_ciSup
    ⟨secondEigenvalue R, by rintro _ ⟨z, rfl⟩; exact (le_abs_self _).trans (hbd z)⟩
    (⟨_, hy0⟩ : {y : K // y ≠ 0})
  rw [hq] at h₁ h₂
  exact ⟨(le_div_iff₀ hpos).1 h₁, (div_le_iff₀ hpos).1 h₂⟩

/-- With at least two vertices, the spectral parameter of an involution is the largest absolute
value of an eigenvalue of `normAdj R` with an eigenvector of coordinate sum zero. -/
theorem isGreatest_secondEigenvalue [Nontrivial V] {R : V × P → V × P}
    (hR : Function.Involutive R) :
    IsGreatest {a : ℝ | ∃ (μ : ℝ) (x : V → ℝ), x ≠ 0 ∧ ∑ v, x v = 0 ∧
      normAdj R *ᵥ x = μ • x ∧ a = |μ|} (secondEigenvalue R) := by
  refine ⟨?_, ?_⟩
  swap
  · rintro a ⟨μ, x, hx0, hx, hμ, rfl⟩
    exact abs_le_secondEigenvalue_of_mulVec_eq_smul R hx0 hx hμ
  obtain ⟨μ₁, μ₂, ⟨x₁, hx₁0, hx₁, hμ₁⟩, ⟨x₂, hx₂0, hx₂, hμ₂⟩, hb⟩ :=
    exists_eigenvalues_le_dotProduct_normAdj_mulVec_le hR
  -- Every admissible quadratic-form value is at most `max |μ₁| |μ₂|`.
  have hle : secondEigenvalue R ≤ max |μ₁| |μ₂| := by
    rw [secondEigenvalue_le_iff]
    intro x hx hx1
    obtain ⟨h₁, h₂⟩ := hb x hx
    have hxx : x ⬝ᵥ x ≤ 1 := by simpa only [dotProduct, sq] using hx1
    have hs : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg x
    rw [abs_le]
    constructor <;> nlinarith [le_max_left |μ₁| |μ₂|, le_max_right |μ₁| |μ₂|, neg_abs_le μ₁,
      le_abs_self μ₂, abs_nonneg μ₁]
  rcases le_max_iff.mp hle with h | h
  · exact ⟨μ₁, x₁, hx₁0, hx₁, hμ₁,
      le_antisymm h (abs_le_secondEigenvalue_of_mulVec_eq_smul R hx₁0 hx₁ hμ₁)⟩
  · exact ⟨μ₂, x₂, hx₂0, hx₂, hμ₂,
      le_antisymm h (abs_le_secondEigenvalue_of_mulVec_eq_smul R hx₂0 hx₂ hμ₂)⟩

/-- The spectral parameter depends only on the adjacency counts, even for rotation maps with
different port types. -/
theorem secondEigenvalue_eq_of_adjCount_eq {P' : Type*} [Fintype P'] {R : V × P → V × P}
    {R' : V × P' → V × P'} (h : adjCount R = adjCount R') :
    secondEigenvalue R = secondEigenvalue R' := by
  rw [secondEigenvalue, secondEigenvalue, normAdj_eq_of_adjCount_eq h]

end TauCeti
