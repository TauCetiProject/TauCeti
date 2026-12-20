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
import TauCeti.Analysis.InnerProductSpace.PiL2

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
symmetric and preserves the zero-sum vectors, so it restricts to a symmetric operator on the
zero-sum subspace. Since the operator norm of a symmetric operator is the supremum of its absolute
Rayleigh quotient, this gives the operator bound `‖M x‖ ≤ λ ‖x‖` on zero-sum vectors
(`TauCeti.norm_toLp_normAdj_mulVec_le`, and `TauCeti.normAdj_mulVec_dotProduct_normAdj_mulVec_le`
with dot products). Since `M` is then doubly stochastic when there is a port, and zero
otherwise, `λ ≤ 1` (`TauCeti.secondEigenvalue_le_one`). With at least two vertices, `λ` is the
largest absolute value of an eigenvalue of `M` with an eigenvector of coordinate sum zero
(`TauCeti.isGreatest_secondEigenvalue`): restricted to the zero-sum subspace, `M` is a symmetric
operator, and the supremum and infimum of its Rayleigh quotient there are eigenvalues. Finally
`λ` depends only on the adjacency counts (`TauCeti.secondEigenvalue_eq_of_adjCount_eq`). These
bounds are the input to the estimates for powers and zig-zag products of rotation maps.

`TauCeti.relabelPorts e R` renames the ports of a rotation map `R : V × P → V × P` along an
equivalence `e : P ≃ P'`; it preserves involutivity and adjacency counts, hence also
the spectral parameter (`TauCeti.secondEigenvalue_relabelPorts`).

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

/-- With at most one vertex, the spectral parameter vanishes: the only vector of coordinate sum
zero is `0`. -/
@[simp] theorem secondEigenvalue_eq_zero_of_subsingleton [Subsingleton V] (R : V × P → V × P) :
    secondEigenvalue R = 0 := by
  refine le_antisymm ((secondEigenvalue_le_iff R).2 fun x hx _ ↦ ?_) (secondEigenvalue_nonneg R)
  have hx0 : x = 0 := funext fun v ↦ by rwa [Fintype.sum_subsingleton _ v] at hx
  simp [hx0]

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
  have hq : (c⁻¹ • x) ⬝ᵥ (normAdj R *ᵥ c⁻¹ • x) = x ⬝ᵥ (normAdj R *ᵥ x) / (x ⬝ᵥ x) := by
    rw [← hcs]
    simp [Matrix.mulVec_smul, div_eq_inv_mul, sq, mul_assoc]
  rwa [hq, abs_div, abs_of_pos hs0, div_le_iff₀ hs0] at key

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
  have hpos : 0 < x ⬝ᵥ x := by simpa using Matrix.dotProduct_self_star_pos_iff.2 hx0
  have key := abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R hx
  rw [hμ, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hpos] at key
  exact le_of_mul_le_mul_right key hpos

/-- The zero-sum subspace of `EuclideanSpace ℝ V`, the orthogonal complement of the constants. -/
private noncomputable def zeroSumSubspace (V : Type*) [Fintype V] :
    Submodule ℝ (EuclideanSpace ℝ V) :=
  (ℝ ∙ WithLp.toLp 2 (1 : V → ℝ))ᗮ

/-- For an involution, `normAdj R` restricts to a symmetric operator on the zero-sum subspace,
whose Rayleigh quotient at `y` is the quotient `x ⬝ᵥ (normAdj R *ᵥ x) / (x ⬝ᵥ x)` of the
coordinates `x` of `y`, and so is bounded in absolute value by `secondEigenvalue R`. -/
private theorem exists_isSymmetric_restrict_normAdj {R : V × P → V × P}
    (hR : Function.Involutive R) :
    ∃ T : zeroSumSubspace V →ₗ[ℝ] zeroSumSubspace V, T.IsSymmetric ∧
      (∀ y, (T y : EuclideanSpace ℝ V).ofLp = normAdj R *ᵥ (y : EuclideanSpace ℝ V).ofLp) ∧
      (∀ y, RCLike.re (inner ℝ (T y) y) / ‖y‖ ^ 2 =
        (y : EuclideanSpace ℝ V).ofLp ⬝ᵥ (normAdj R *ᵥ (y : EuclideanSpace ℝ V).ofLp) /
          ((y : EuclideanSpace ℝ V).ofLp ⬝ᵥ (y : EuclideanSpace ℝ V).ofLp)) ∧
      ∀ y, |RCLike.re (inner ℝ (T y) y) / ‖y‖ ^ 2| ≤ secondEigenvalue R := by
  have hinv (x : EuclideanSpace ℝ V) (hx : x ∈ zeroSumSubspace V) :
      Matrix.toEuclideanLin (normAdj R) x ∈ zeroSumSubspace V := by
    rw [zeroSumSubspace, EuclideanSpace.mem_orthogonal_singleton_toLp_one_iff] at hx ⊢
    simpa using sum_normAdj_mulVec_eq_zero hR hx
  set T := (Matrix.toEuclideanLin (normAdj R)).restrict hinv
  have hT : T.IsSymmetric := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_normAdj hR))).restrict_invariant hinv
  have hq (y : zeroSumSubspace V) : RCLike.re (inner ℝ (T y) y) / ‖y‖ ^ 2 =
      (y : EuclideanSpace ℝ V).ofLp ⬝ᵥ (normAdj R *ᵥ (y : EuclideanSpace ℝ V).ofLp) /
        ((y : EuclideanSpace ℝ V).ofLp ⬝ᵥ (y : EuclideanSpace ℝ V).ofLp) := by
    rw [← Submodule.norm_coe, EuclideanSpace.real_norm_sq_eq]
    simp [T, Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sq]
  refine ⟨T, hT, fun y ↦ by simp [T], hq, fun y ↦ ?_⟩
  have hs : 0 ≤ (y : EuclideanSpace ℝ V).ofLp ⬝ᵥ (y : EuclideanSpace ℝ V).ofLp := by
    simpa using dotProduct_self_star_nonneg (y : EuclideanSpace ℝ V).ofLp
  rw [hq, abs_div, abs_of_nonneg hs]
  exact div_le_of_le_mul₀ hs (secondEigenvalue_nonneg R)
    (abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R
      (EuclideanSpace.mem_orthogonal_singleton_toLp_one_iff.1 y.prop))

/-- On vectors with coordinate sum zero, the normalized adjacency matrix of an involution
has Euclidean operator norm at most `secondEigenvalue R`. -/
theorem norm_toLp_normAdj_mulVec_le {R : V × P → V × P} (hR : Function.Involutive R)
    {x : V → ℝ} (hx : ∑ v, x v = 0) :
    ‖WithLp.toLp 2 (normAdj R *ᵥ x)‖ ≤ secondEigenvalue R * ‖WithLp.toLp 2 x‖ := by
  obtain ⟨T, hT, hTapp, -, hbd⟩ := exists_isSymmetric_restrict_normAdj hR
  -- The operator norm of a symmetric operator is the supremum of its absolute Rayleigh quotient.
  have hnorm : ‖LinearMap.toContinuousLinearMap T‖ ≤ secondEigenvalue R :=
    (ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hT).trans_le (ciSup_le hbd)
  set y : zeroSumSubspace V :=
    ⟨WithLp.toLp 2 x, EuclideanSpace.mem_orthogonal_singleton_toLp_one_iff.2 hx⟩
  have hTy : (T y : EuclideanSpace ℝ V) = WithLp.toLp 2 (normAdj R *ᵥ x) := by
    rw [← WithLp.toLp_ofLp (p := 2) (T y : EuclideanSpace ℝ V), hTapp]
  calc ‖WithLp.toLp 2 (normAdj R *ᵥ x)‖ = ‖LinearMap.toContinuousLinearMap T y‖ := by
        rw [LinearMap.coe_toContinuousLinearMap', ← Submodule.norm_coe, hTy]
    _ ≤ ‖LinearMap.toContinuousLinearMap T‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ secondEigenvalue R * ‖WithLp.toLp 2 x‖ := by
        rw [← Submodule.norm_coe]
        gcongr

/-- On vectors with coordinate sum zero, the normalized adjacency matrix of an involution
scales the sum of squares by at most `secondEigenvalue R ^ 2`. -/
theorem normAdj_mulVec_dotProduct_normAdj_mulVec_le {R : V × P → V × P}
    (hR : Function.Involutive R) {x : V → ℝ} (hx : ∑ v, x v = 0) :
    (normAdj R *ᵥ x) ⬝ᵥ (normAdj R *ᵥ x) ≤ secondEigenvalue R ^ 2 * (x ⬝ᵥ x) := by
  have hnorm (z : V → ℝ) : ‖WithLp.toLp 2 z‖ ^ 2 = z ⬝ᵥ z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [← hnorm, ← hnorm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_normAdj_mulVec_le hR hx) 2

/-- With at least two vertices, the Rayleigh quotient `x ⬝ᵥ (M *ᵥ x) / (x ⬝ᵥ x)` of the normalized
adjacency matrix `M` of an involution lies, on nonzero vectors `x` of coordinate sum zero, between
two eigenvalues `μ₁` and `μ₂` with eigenvectors of coordinate sum zero: the infimum and supremum
of the Rayleigh quotient on the zero-sum subspace, by Mathlib's Rayleigh-quotient theory for
symmetric operators. The bounds are stated multiplied by `x ⬝ᵥ x`, so they hold for every zero-sum
`x`. -/
private theorem exists_eigenvalues_le_dotProduct_normAdj_mulVec_le [Nontrivial V]
    {R : V × P → V × P} (hR : Function.Involutive R) :
    ∃ μ₁ μ₂ : ℝ, (∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧ normAdj R *ᵥ x = μ₁ • x) ∧
      (∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧ normAdj R *ᵥ x = μ₂ • x) ∧
      ∀ x : V → ℝ, ∑ v, x v = 0 →
        μ₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (normAdj R *ᵥ x) ∧ x ⬝ᵥ (normAdj R *ᵥ x) ≤ μ₂ * (x ⬝ᵥ x) := by
  obtain ⟨T, hT, hTapp, hq, hbd⟩ := exists_isSymmetric_restrict_normAdj hR
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have : Nontrivial (zeroSumSubspace V) := by
    refine nontrivial_of_ne ⟨WithLp.toLp 2 (Pi.single a 1 - Pi.single b 1),
      EuclideanSpace.mem_orthogonal_singleton_toLp_one_iff.2 (by simp [Finset.sum_sub_distrib])⟩
      0 fun h ↦ ?_
    rw [← Submodule.coe_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero] at h
    simpa [hab] using congr_fun h a
  have heig {μ : ℝ} (h : Module.End.HasEigenvalue T μ) :
      ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧ normAdj R *ᵥ x = μ • x := by
    obtain ⟨y, hy, hy0⟩ := h.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hy
    refine ⟨(y : EuclideanSpace ℝ V).ofLp, by simpa using hy0,
      EuclideanSpace.mem_orthogonal_singleton_toLp_one_iff.1 y.prop, ?_⟩
    rw [← hTapp, hy]
    simp
  refine ⟨_, _, heig hT.hasEigenvalue_iInf_of_finiteDimensional,
    heig hT.hasEigenvalue_iSup_of_finiteDimensional, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  set y : zeroSumSubspace V :=
    ⟨WithLp.toLp 2 x, EuclideanSpace.mem_orthogonal_singleton_toLp_one_iff.2 hx⟩
  have hy0 : y ≠ 0 := by simpa [y, ← Submodule.coe_eq_zero] using hx0
  have hpos : 0 < x ⬝ᵥ x := by simpa using Matrix.dotProduct_self_star_pos_iff.2 hx0
  have h₁ := ciInf_le ⟨-secondEigenvalue R, by rintro _ ⟨z, rfl⟩; exact neg_le_of_abs_le (hbd z)⟩
    (⟨y, hy0⟩ : {y : zeroSumSubspace V // y ≠ 0})
  have h₂ := le_ciSup
    ⟨secondEigenvalue R, by rintro _ ⟨z, rfl⟩; exact (le_abs_self _).trans (hbd z)⟩
    (⟨y, hy0⟩ : {y : zeroSumSubspace V // y ≠ 0})
  simp only at h₁ h₂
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

namespace TauCeti

variable {V P P' : Type*}

/-- Relabel the ports of a rotation map `R : V × P → V × P` along an equivalence `e : P ≃ P'`:
the conjugate of `R` by `Equiv.prodCongr (Equiv.refl V) e`. -/
def relabelPorts (e : P ≃ P') (R : V × P → V × P) : V × P' → V × P' :=
  (Equiv.prodCongr (Equiv.refl V) e).conj R

/-- Applying `relabelPorts e R` translates the port back along `e.symm`, applies `R`, and
translates the arrival port forward along `e`. -/
@[simp] theorem relabelPorts_apply (e : P ≃ P') (R : V × P → V × P) (x : V × P') :
    relabelPorts e R x = ((R (x.1, e.symm x.2)).1, e (R (x.1, e.symm x.2)).2) := (rfl)

/-- A port-relabeled rotation map is involutive if and only if the original rotation map is
involutive. -/
@[simp] theorem relabelPorts_involutive_iff (e : P ≃ P') (R : V × P → V × P) :
    Function.Involutive (relabelPorts e R) ↔ Function.Involutive R := by
  let a := Equiv.prodCongr (Equiv.refl V) e
  have hid : a.conj id = id := funext a.apply_symm_apply
  rw [Function.involutive_iff_iter_2_eq_id, Function.involutive_iff_iter_2_eq_id]
  -- The iterates hide the compositions needed to rewrite by conj_comp on the relabeled map.
  change a.conj R ∘ a.conj R = id ↔ R ∘ R = id
  rw [← Equiv.conj_comp, ← hid, a.conj.injective.eq_iff]

/-- Relabeling ports preserves the adjacency count matrix. -/
@[simp] theorem adjCount_relabelPorts [DecidableEq V] [Fintype P] [Fintype P']
    (e : P ≃ P') (R : V × P → V × P) :
    adjCount (relabelPorts e R) = adjCount R := by
  ext v w
  simp only [adjCount_apply, relabelPorts_apply]
  exact Finset.card_equiv e.symm fun p' ↦ by simp

/-- Relabeling ports preserves the spectral parameter `secondEigenvalue`. -/
@[simp] theorem secondEigenvalue_relabelPorts [Fintype V] [DecidableEq V] [Fintype P] [Fintype P']
    (e : P ≃ P') (R : V × P → V × P) :
    secondEigenvalue (relabelPorts e R) = secondEigenvalue R :=
  secondEigenvalue_eq_of_adjCount_eq (adjCount_relabelPorts e R)

end TauCeti
