/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.FunctionalCalculus
public import TauCeti.Algebra.Jordan.SquareCone
public import TauCeti.Analysis.Normed.Order.OrderUnit

/-!
# The order-unit norm of a Euclidean Jordan algebra

The squares of a finite-dimensional formally real unital Jordan algebra `J` are the nonnegative
elements of a partial order. A scalar multiple `r • 1` of the unit is above `x` in this order
exactly when no eigenvalue of `x` exceeds `r`. Over the real numbers the unit is therefore an
Archimedean order unit, and its order-unit norm is the largest absolute value of an eigenvalue.

The order on `J` is not a global instance, because it would compete with existing orders on
algebras such as `ℝ`. The norm is accordingly defined as a seminorm on `J`, and its interval
formula is stated with the relation `squareConeLe`.

## Main definitions

* `TauCeti.Jordan.orderUnitNorm J`: the order-unit norm of `1`, as a `Seminorm ℝ J`.

## Main results

* `TauCeti.Jordan.squareConeLe_smul_one_iff`, `TauCeti.Jordan.smul_one_squareConeLe_iff`:
  comparison with a multiple of the unit is a bound on the eigenvalues.
* `TauCeti.Jordan.isArchimedeanOrderUnit_one`: the unit is an Archimedean order unit.
* `TauCeti.Jordan.orderUnitNorm_le_iff`, `TauCeti.Jordan.isGreatest_orderUnitNorm`: the
  order-unit norm of `x` is the maximum of `|μ|` over the eigenvalues `μ` of `x`.
* `TauCeti.Jordan.isOrderUnitNorm_one`: it is an order-unit norm in the sense of
  `TauCeti.IsOrderUnitNorm`.
* `TauCeti.Jordan.orderUnitNorm_mul_self`, `TauCeti.Jordan.orderUnitNorm_mul_self_le_add_mul_self`,
  `TauCeti.Jordan.orderUnitNorm_mul_le`: the norm laws `‖x²‖ = ‖x‖²`, `‖x²‖ ≤ ‖x² + y²‖` and
  `‖x y‖ ≤ ‖x‖ ‖y‖` of a JB-algebra.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Chapter III.
* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Chapter 3.
-/

public section

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

section Scalar

variable {K J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J]
  [IsFormallyReal J] {x : J} {r : K}

/-- An element lies below `r • 1` exactly when none of its eigenvalues exceeds `r`. -/
theorem squareConeLe_smul_one_iff :
    squareConeLe x (r • (1 : J)) ↔ ∀ μ ∈ spectralEigenvalues K x, μ ≤ r := by
  have h : r • (1 : J) - x = spectralMap K ((fun _ ↦ r) - id) x := by
    rw [spectralMap_sub, spectralMap_const, spectralMap_id]
  rw [squareConeLe_iff, mem_squareCone, h,
    isSquare_iff_forall_mem_spectralEigenvalues_nonneg (K := K)]
  simp

/-- An element lies above `r • 1` exactly when all its eigenvalues are at least `r`. -/
theorem smul_one_squareConeLe_iff :
    squareConeLe (r • (1 : J)) x ↔ ∀ μ ∈ spectralEigenvalues K x, r ≤ μ := by
  have h : x - r • (1 : J) = spectralMap K (id - fun _ ↦ r) x := by
    rw [spectralMap_sub, spectralMap_const, spectralMap_id]
  rw [squareConeLe_iff, mem_squareCone, h,
    isSquare_iff_forall_mem_spectralEigenvalues_nonneg (K := K)]
  simp

/-- An element lies between `-(r • 1)` and `r • 1` exactly when all its eigenvalues have absolute
value at most `r`. -/
theorem neg_smul_one_squareConeLe_and_squareConeLe_smul_one_iff :
    squareConeLe (-(r • (1 : J))) x ∧ squareConeLe x (r • (1 : J)) ↔
      ∀ μ ∈ spectralEigenvalues K x, |μ| ≤ r := by
  rw [← neg_smul, smul_one_squareConeLe_iff, squareConeLe_smul_one_iff]
  simp only [abs_le, forall₂_and]

end Scalar

section Norm

variable (J : Type*) [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J] [IsCommJordan J]
  [Module.Finite ℝ J] [IsFormallyReal J]

/-- The unit of a Euclidean Jordan algebra is an Archimedean order unit for the order whose
nonnegative elements are the squares. -/
theorem isArchimedeanOrderUnit_one :
    letI := squareConePartialOrder ℝ J
    IsArchimedeanOrderUnit (1 : J) := by
  let _ := squareConePartialOrder ℝ J
  refine { exists_neg_smul_le_le_smul := fun x ↦ ?_, le_zero_of_forall_le_smul := fun {x} hx ↦ ?_ }
  · obtain ⟨M, hM⟩ := ((spectralEigenvalues ℝ x).image fun μ ↦ |μ|).exists_le
    refine ⟨max M 1, lt_max_of_lt_right one_pos, ?_⟩
    rw [squareConePartialOrder_le_iff, squareConePartialOrder_le_iff,
      neg_smul_one_squareConeLe_and_squareConeLe_smul_one_iff]
    exact fun μ hμ ↦ le_max_of_le_left (hM _ (Finset.mem_image_of_mem _ hμ))
  · rw [← zero_smul ℝ (1 : J), squareConePartialOrder_le_iff, squareConeLe_smul_one_iff]
    refine fun μ hμ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact squareConeLe_smul_one_iff.1 (squareConePartialOrder_le_iff.1 (hx ε hε)) μ hμ

/-- The order-unit norm of a Euclidean Jordan algebra: the order-unit seminorm of `1` for the
order whose nonnegative elements are the squares. It is bundled as a seminorm, and it is definite
by `TauCeti.Jordan.orderUnitNorm_eq_zero_iff`. -/
noncomputable def orderUnitNorm : Seminorm ℝ J :=
  letI := squareConePartialOrder ℝ J
  haveI := isOrderedAddMonoid_squareConePartialOrder ℝ J
  haveI := isOrderedModule_squareConePartialOrder ℝ J
  orderUnitSeminorm (isArchimedeanOrderUnit_one J).toIsOrderUnit

variable {J} {x y : J} {r : ℝ}

/-- The interval formula: `x` has order-unit norm at most `r ≥ 0` exactly when it lies between
`-(r • 1)` and `r • 1`. -/
theorem orderUnitNorm_le_iff_squareConeLe (hr : 0 ≤ r) :
    orderUnitNorm J x ≤ r ↔
      squareConeLe (-(r • (1 : J))) x ∧ squareConeLe x (r • (1 : J)) := by
  let _ := squareConePartialOrder ℝ J
  have := isOrderedAddMonoid_squareConePartialOrder ℝ J
  have := isOrderedModule_squareConePartialOrder ℝ J
  rw [← squareConePartialOrder_le_iff (K := ℝ), ← squareConePartialOrder_le_iff (K := ℝ)]
  exact (isArchimedeanOrderUnit_one J).orderUnitSeminorm_le_iff hr

/-- The order-unit norm is at most `r ≥ 0` exactly when every eigenvalue has absolute value at
most `r`. -/
theorem orderUnitNorm_le_iff (hr : 0 ≤ r) :
    orderUnitNorm J x ≤ r ↔ ∀ μ ∈ spectralEigenvalues ℝ x, |μ| ≤ r :=
  (orderUnitNorm_le_iff_squareConeLe hr).trans
    neg_smul_one_squareConeLe_and_squareConeLe_smul_one_iff

/-- Every eigenvalue is bounded in absolute value by the order-unit norm. -/
theorem abs_le_orderUnitNorm {μ : ℝ} (hμ : μ ∈ spectralEigenvalues ℝ x) :
    |μ| ≤ orderUnitNorm J x :=
  (orderUnitNorm_le_iff (apply_nonneg _ x)).1 le_rfl μ hμ

/-- The order-unit norm is the sup norm of the coefficients in any complete system. -/
theorem orderUnitNorm_eq_norm_of_isCompleteSystem {ι : Type*} [Fintype ι] {p : ι → J} {a : ι → ℝ}
    (hp : IsCompleteSystem p) (hx : x = ∑ i, a i • p i) : orderUnitNorm J x = ‖a‖ := by
  have h {μ : ℝ} := mem_spectralEigenvalues_iff_of_isCompleteSystem hp hx (μ := μ)
  refine le_antisymm ((orderUnitNorm_le_iff (norm_nonneg a)).2 fun μ hμ ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (apply_nonneg _ x)).2 fun i ↦ abs_le_orderUnitNorm (h.2 ⟨i, rfl⟩))
  obtain ⟨i, rfl⟩ := h.1 hμ
  exact norm_le_pi_norm a i

/-- In a nontrivial algebra the order-unit norm is attained: it is the largest absolute value of
an eigenvalue. -/
theorem isGreatest_orderUnitNorm [Nontrivial J] (x : J) :
    IsGreatest ((fun μ ↦ |μ|) '' (spectralEigenvalues ℝ x : Set ℝ)) (orderUnitNorm J x) := by
  refine ⟨?_, Set.forall_mem_image.2 fun μ hμ ↦ abs_le_orderUnitNorm hμ⟩
  obtain ⟨n, p, a, hp, -, hx⟩ := spectralResolution ℝ x
  have : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one_ne_zero (hp.sum_eq_one.symm.trans (Finset.sum_of_isEmpty _))
  obtain ⟨i, hi⟩ := (IsGreatest.pi_norm a).1
  exact ⟨a i, (mem_spectralEigenvalues_iff_of_isCompleteSystem hp hx).2 ⟨i, rfl⟩,
    hi.trans (orderUnitNorm_eq_norm_of_isCompleteSystem hp hx).symm⟩

/-- The order-unit norm is definite. -/
@[simp]
theorem orderUnitNorm_eq_zero_iff : orderUnitNorm J x = 0 ↔ x = 0 := by
  let _ := squareConePartialOrder ℝ J
  have := isOrderedAddMonoid_squareConePartialOrder ℝ J
  have := isOrderedModule_squareConePartialOrder ℝ J
  exact (isArchimedeanOrderUnit_one J).orderUnitSeminorm_eq_zero_iff

variable (J) in
/-- In a nontrivial algebra the unit has order-unit norm one. -/
@[simp]
theorem orderUnitNorm_one [Nontrivial J] : orderUnitNorm J 1 = 1 := by
  let _ := squareConePartialOrder ℝ J
  have := isOrderedAddMonoid_squareConePartialOrder ℝ J
  have := isOrderedModule_squareConePartialOrder ℝ J
  exact (isArchimedeanOrderUnit_one J).orderUnitSeminorm_self one_ne_zero

variable (J) in
/-- The norm `orderUnitNorm J` is the order-unit norm of `1` for the order whose nonnegative
elements are the squares. -/
theorem isOrderUnitNorm_one [Nontrivial J] :
    letI := squareConePartialOrder ℝ J
    letI : Norm J := ⟨orderUnitNorm J⟩
    IsOrderUnitNorm (1 : J) := by
  let _ := squareConePartialOrder ℝ J
  let _ : Norm J := ⟨orderUnitNorm J⟩
  refine ⟨orderUnitNorm_one J, fun hr ↦ (orderUnitNorm_le_iff_squareConeLe hr).trans ?_⟩
  rw [squareConePartialOrder_le_iff, squareConePartialOrder_le_iff]

/-- Below a square, the order-unit norm is monotone: if `0 ≤ x ≤ y` then `‖x‖ ≤ ‖y‖`. -/
theorem orderUnitNorm_le_of_squareConeLe (hx : x ∈ squareCone J) (hxy : squareConeLe x y) :
    orderUnitNorm J x ≤ orderUnitNorm J y := by
  have hy : 0 ≤ orderUnitNorm J y := apply_nonneg _ y
  refine (orderUnitNorm_le_iff hy).2 fun μ hμ ↦ ?_
  rw [abs_of_nonneg ((isSquare_iff_forall_mem_spectralEigenvalues_nonneg x).1
    (mem_squareCone.1 hx) μ hμ)]
  exact squareConeLe_smul_one_iff.1
    (hxy.trans ℝ ((orderUnitNorm_le_iff_squareConeLe hy).1 le_rfl).2) μ hμ

/-- The order-unit norm of a square is the square of the order-unit norm. -/
theorem orderUnitNorm_mul_self (x : J) : orderUnitNorm J (x * x) = orderUnitNorm J x ^ 2 := by
  have h {μ : ℝ} :
      μ ∈ spectralEigenvalues ℝ (x * x) ↔ ∃ t ∈ spectralEigenvalues ℝ x, t * t = μ := by
    have h := mem_spectralEigenvalues_spectralMap (id * id) x (μ := μ)
    rwa [spectralMap_mul, spectralMap_id] at h
  refine le_antisymm ((orderUnitNorm_le_iff (sq_nonneg _)).2 fun μ hμ ↦ ?_)
    ((Real.le_sqrt (apply_nonneg _ x) (apply_nonneg _ _)).1
      ((orderUnitNorm_le_iff (Real.sqrt_nonneg _)).2 fun t ht ↦ Real.abs_le_sqrt ?_))
  · obtain ⟨t, ht, rfl⟩ := h.1 hμ
    rw [abs_mul, ← sq]
    exact pow_le_pow_left₀ (abs_nonneg t) (abs_le_orderUnitNorm ht) 2
  · rw [sq]
    exact (le_abs_self _).trans (abs_le_orderUnitNorm (h.2 ⟨t, ht, rfl⟩))

/-- The order-unit norm of a square does not decrease when another square is added. -/
theorem orderUnitNorm_mul_self_le_add_mul_self (x y : J) :
    orderUnitNorm J (x * x) ≤ orderUnitNorm J (x * x + y * y) :=
  orderUnitNorm_le_of_squareConeLe (mem_squareCone.2 (.mul_self x))
    (squareConeLe_iff.2 (by rw [add_sub_cancel_left]; exact mem_squareCone.2 (.mul_self y)))

/-- A nonzero idempotent has order-unit norm one. -/
theorem _root_.IsIdempotentElem.orderUnitNorm_eq_one {p : J} (hp : IsIdempotentElem p)
    (hp₀ : p ≠ 0) : orderUnitNorm J p = 1 := by
  have h := orderUnitNorm_mul_self p
  rw [hp.eq, sq, eq_comm, mul_eq_left₀ (orderUnitNorm_eq_zero_iff.not.2 hp₀)] at h
  exact h

private theorem orderUnitNorm_mul_le_one (hx : orderUnitNorm J x ≤ 1)
    (hy : orderUnitNorm J y ≤ 1) : orderUnitNorm J (x * y) ≤ 1 := by
  -- Both squares in `4 • (x * y) = (x + y) * (x + y) - (x - y) * (x - y)` lie below `4 • 1`.
  have hle {z : J} (hz : orderUnitNorm J z ≤ 2) : squareConeLe (z * z) ((4 : ℝ) • (1 : J)) := by
    refine ((orderUnitNorm_le_iff_squareConeLe (by norm_num)).1 ?_).2
    rw [orderUnitNorm_mul_self]
    nlinarith [apply_nonneg (orderUnitNorm J) z]
  have hadd := hle ((map_add_le_add _ x y).trans (by linarith))
  have hsub := hle ((map_sub_le_add _ x y).trans (by linarith))
  have h4 : orderUnitNorm J ((4 : ℝ) • (x * y)) ≤ 4 := by
    have hxy : (4 : ℝ) • (x * y) = (x + y) * (x + y) - (x - y) * (x - y) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, mul_comm y x]
      module
    rw [orderUnitNorm_le_iff_squareConeLe (by norm_num), squareConeLe_iff, squareConeLe_iff, hxy]
    constructor
    · convert add_mem_squareCone ℝ (squareConeLe_iff.1 hsub) (mem_squareCone.2 (.mul_self (x + y)))
        using 1
      abel
    · convert add_mem_squareCone ℝ (squareConeLe_iff.1 hadd) (mem_squareCone.2 (.mul_self (x - y)))
        using 1
      abel
  rw [map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)] at h4
  linarith

/-- The order-unit norm is submultiplicative for the Jordan product. -/
theorem orderUnitNorm_mul_le (x y : J) :
    orderUnitNorm J (x * y) ≤ orderUnitNorm J x * orderUnitNorm J y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hx' : 0 < orderUnitNorm J x :=
    (apply_nonneg _ x).lt_of_ne' (orderUnitNorm_eq_zero_iff.not.2 hx)
  have hy' : 0 < orderUnitNorm J y :=
    (apply_nonneg _ y).lt_of_ne' (orderUnitNorm_eq_zero_iff.not.2 hy)
  have hunit {z : J} (hz : 0 < orderUnitNorm J z) :
      orderUnitNorm J ((orderUnitNorm J z)⁻¹ • z) ≤ 1 := by
    rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hz.le, inv_mul_cancel₀ hz.ne']
  have h := orderUnitNorm_mul_le_one (hunit hx') (hunit hy')
  rw [smul_mul_smul_comm, map_smul_eq_mul, ← mul_inv, norm_inv,
    Real.norm_of_nonneg (mul_pos hx' hy').le, inv_mul_le_one₀ (mul_pos hx' hy')] at h
  exact h

end Norm

end TauCeti.Jordan
