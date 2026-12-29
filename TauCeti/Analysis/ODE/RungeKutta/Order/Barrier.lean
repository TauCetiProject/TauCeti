/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Order.Defect
import TauCeti.Analysis.ODE.RungeKutta.Order.Bound

/-!
# The first Butcher barrier

An explicit Runge–Kutta method of order `p` has at least `p` stages, and for `p ≤ 4` there are
methods with exactly `p` stages. From order five on this fails: an explicit tableau that satisfies
the tree conditions through `p ≥ 5` has at least `p + 1` stages.

The proof assumes `p` stages and compares products of a row vector and a column vector. Write
`c = A 𝟙`, and number the stages `1, …, p`. Since `A` is strictly lower triangular, the rows

  `bᵀ A ^ (p - 3)`, `bᵀ A ^ (p - 4) (C - c₄)` and `bᵀ A ^ (p - 4)`, `bᵀ A ^ (p - 5) (C - c₅)`

are supported on the first three, respectively the first four stages, for `C` the diagonal matrix
of `c`, and the columns

  `A c`, `(C - c₂) c` and `A A c`, `A (C - c₂) c`

vanish at the first two, respectively the first three stages. So a product of one of the rows with
one of the columns of the same group has a single term, and the matrix of the four products of a
group has determinant zero. The tree conditions give the values of the products, and the two
determinants give `c₄ = 1` and `c₅ = 1`. Then `bᵀ A ^ (p - 5) (C - 1)` is supported on the first
three stages, so its product with `A A c` is zero, while the tree conditions give it the value
`(4 - p) / p!`.

## Main results

* `TauCeti.ButcherTableau.add_one_le_of_treeConditions_of_isExplicit`: the tree conditions through
  `p ≥ 5` of an explicit `s`-stage tableau imply `p + 1 ≤ s`.
* `TauCeti.ButcherTableau.HasOrder.add_one_le_of_isExplicit`: an explicit `s`-stage method of order
  `p ≥ 5` has `p + 1 ≤ s`.

## References

* J. C. Butcher, *On the attainable order of Runge–Kutta methods*, Math. Comp. **19** (1965),
  408–417.
* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*, 2nd ed.,
  Springer, 1993, Theorem II.5.1, p. 173.
* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Theorem 324B, p. 201.
-/

public section

open Matrix

namespace TauCeti

namespace ButcherTableau

variable {s p : ℕ} {T : ButcherTableau s}

/-- If at every index but `j` two rows or two columns vanish, then the determinant of the four
products of a row and a column is zero. -/
private theorem dotProduct_mul_dotProduct_eq (j : Fin s) {r r' w w' : Fin s → ℝ}
    (h : ∀ i, i ≠ j → r i = 0 ∧ r' i = 0 ∨ w i = 0 ∧ w' i = 0) :
    (r ⬝ᵥ w) * (r' ⬝ᵥ w') = (r ⬝ᵥ w') * (r' ⬝ᵥ w) := by
  have key {x y : Fin s → ℝ} (hxy : ∀ i, i ≠ j → x i = 0 ∨ y i = 0) : x ⬝ᵥ y = x j * y j :=
    Finset.sum_eq_single j (fun i _ hi ↦ mul_eq_zero.2 (hxy i hi)) (by simp)
  rw [key fun i hi ↦ (h i hi).imp And.left And.left,
    key fun i hi ↦ (h i hi).imp And.right And.right,
    key fun i hi ↦ (h i hi).imp And.left And.right,
    key fun i hi ↦ (h i hi).imp And.right And.left]
  ring

/-- The product of the row `bᵀ A ^ k (C - x)` with a column. -/
private theorem dotProduct_vecMul_mul_sub (c : Fin s → ℝ) (x : ℝ) (k : ℕ) (v : Fin s → ℝ) :
    (fun i ↦ (T.b ᵥ* T.A ^ k) i * (c i - x)) ⬝ᵥ v =
      T.b ⬝ᵥ (T.A ^ k *ᵥ (c * v)) - x * T.b ⬝ᵥ (T.A ^ k *ᵥ v) := by
  rw [dotProduct_mulVec, dotProduct_mulVec]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For an explicit tableau with `s` stages the row `bᵀ A ^ k (C - c_j)`, where `j` is the last
stage at which `bᵀ A ^ k` need not vanish, vanishes at the last `k + 1` stages. -/
private theorem IsExplicit.vecMul_pow_apply_mul_sub_eq_zero (hT : T.IsExplicit) (c : Fin s → ℝ)
    {k : ℕ} {i j : Fin s} (hj : s = j + k + 1) (hi : j ≤ i) :
    (T.b ᵥ* T.A ^ k) i * (c i - c j) = 0 := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [sub_self, mul_zero]
  · rw [hT.vecMul_pow_apply_eq_zero _ (by omega), zero_mul]

/-- Let `j'` be the last stage at which `bᵀ A ^ k` need not vanish and `j` the stage before it. If
`w` and `w'` vanish before stage `j`, then the products of the two rows `bᵀ A ^ k (C - c_j')` and
`bᵀ A ^ (k + 1)` with the two columns `w` and `w'` have determinant zero. -/
private theorem IsExplicit.det_products_eq_zero (hT : T.IsExplicit) (c : Fin s → ℝ) {k : ℕ}
    {j j' : Fin s} (hj : (j' : ℕ) = j + 1) (hs : s = j' + k + 1) {w w' : Fin s → ℝ}
    (hw : ∀ i : Fin s, (i : ℕ) < j → w i = 0) (hw' : ∀ i : Fin s, (i : ℕ) < j → w' i = 0) :
    (T.b ⬝ᵥ (T.A ^ k *ᵥ (c * w)) - c j' * T.b ⬝ᵥ (T.A ^ k *ᵥ w)) * T.b ⬝ᵥ (T.A ^ (k + 1) *ᵥ w') =
      (T.b ⬝ᵥ (T.A ^ k *ᵥ (c * w')) - c j' * T.b ⬝ᵥ (T.A ^ k *ᵥ w')) *
        T.b ⬝ᵥ (T.A ^ (k + 1) *ᵥ w) := by
  rw [← dotProduct_vecMul_mul_sub, ← dotProduct_vecMul_mul_sub,
    dotProduct_mulVec _ (T.A ^ (k + 1)), dotProduct_mulVec _ (T.A ^ (k + 1))]
  refine dotProduct_mul_dotProduct_eq j fun i hi ↦ ?_
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
  · exact .inr ⟨hw i h, hw' i h⟩
  · exact .inl ⟨hT.vecMul_pow_apply_mul_sub_eq_zero c hs (Fin.le_def.2 (by omega)),
      hT.vecMul_pow_apply_eq_zero _ (by omega)⟩

/-- The tree conditions in the form used below: for a tree with `p - k - r` vertices the value of
`bᵀ A ^ k Φ(t)` as a multiple of `1 / p!`. -/
private theorem TreeConditions.dotProduct_pow_mulVec_eq (hp : T.TreeConditions p) (t : ButcherTree)
    {k r : ℕ} (hk : t.order + k + r = p) {v : Fin s → ℝ} (hv : t.out.stageWeight T = v) {a : ℕ}
    (ha : t.order.factorial = a * t.density) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ v) = a * p.descFactorial r * (1 / p.factorial) := by
  have h : (p - r).factorial * p.descFactorial r = p.factorial :=
    Nat.factorial_mul_descFactorial (by omega)
  have h₁ : p.descFactorial r ≠ 0 := fun h' ↦ Nat.factorial_ne_zero p (by rw [← h, h', mul_zero])
  have h₂ : (t.density : ℝ) ≠ 0 := Nat.cast_ne_zero.2 t.density_pos.ne'
  rw [← hv, hp.dotProduct_pow_mulVec_stageWeight (by omega), ← h, ha,
    show t.order + k = p - r by omega]
  push_cast
  field_simp

section Values

variable {c : Fin s → ℝ}

/-- The value of `bᵀ A ^ k` on `A 𝟙`. -/
private theorem TreeConditions.value_rowSum (hp : T.TreeConditions p)
    (hc : T.A *ᵥ 1 = c) (k r : ℕ) (h : 2 + k + r = p) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ c) = p.descFactorial r * (1 / p.factorial) := by
  simpa using hp.dotProduct_pow_mulVec_eq (.node (.node 0 ::ₘ 0)) (a := 1)
    (by simpa using h)
    (by simp only [ButcherTree.stageWeight_out_node_zero, ButcherTree.stageWeight_out_node_cons,
      hc, mul_one])
    (by simp)

/-- The value of `bᵀ A ^ k` on `c ^ 2`, for `c = A 𝟙`. -/
private theorem TreeConditions.value_rowSum_mul_rowSum (hp : T.TreeConditions p)
    (hc : T.A *ᵥ 1 = c) (k r : ℕ) (h : 3 + k + r = p) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ (c * c)) = 2 * p.descFactorial r * (1 / p.factorial) :=
  hp.dotProduct_pow_mulVec_eq (.node (.node 0 ::ₘ .node 0 ::ₘ 0))
    (by simpa using h)
    (by simp only [ButcherTree.stageWeight_out_node_zero, ButcherTree.stageWeight_out_node_cons,
      hc, mul_one])
    (by simp [Nat.factorial])

/-- The value of `bᵀ A ^ k` on `c (A c)`, for `c = A 𝟙`. -/
private theorem TreeConditions.value_rowSum_mul_mulVec (hp : T.TreeConditions p)
    (hc : T.A *ᵥ 1 = c) (k r : ℕ) (h : 4 + k + r = p) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ (c * T.A *ᵥ c)) = 3 * p.descFactorial r * (1 / p.factorial) :=
  hp.dotProduct_pow_mulVec_eq (.node (.node 0 ::ₘ .unary (.node 0) ::ₘ 0))
    (by simpa using h)
    (by simp only [ButcherTree.stageWeight_out_node_zero, ButcherTree.stageWeight_out_node_cons,
      ButcherTree.stageWeight_out_unary, hc, mul_one])
    (by simp [Nat.factorial])

/-- The value of `bᵀ A ^ k` on `c ^ 3`, for `c = A 𝟙`. -/
private theorem TreeConditions.value_rowSum_mul_rowSum_mul_rowSum (hp : T.TreeConditions p)
    (hc : T.A *ᵥ 1 = c) (k r : ℕ) (h : 4 + k + r = p) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ (c * (c * c))) = 6 * p.descFactorial r * (1 / p.factorial) :=
  hp.dotProduct_pow_mulVec_eq (.node (.node 0 ::ₘ .node 0 ::ₘ .node 0 ::ₘ 0))
    (by simpa using h)
    (by simp only [ButcherTree.stageWeight_out_node_zero, ButcherTree.stageWeight_out_node_cons,
      hc, mul_one])
    (by simp [Nat.factorial])

/-- The value of `bᵀ A ^ k` on `c (A (c ^ 2))`, for `c = A 𝟙`. -/
private theorem TreeConditions.value_rowSum_mul_mulVec_mul (hp : T.TreeConditions p)
    (hc : T.A *ᵥ 1 = c) (k r : ℕ) (h : 5 + k + r = p) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ (c * T.A *ᵥ (c * c))) = 8 * p.descFactorial r * (1 / p.factorial) :=
  hp.dotProduct_pow_mulVec_eq (.node (.node 0 ::ₘ .node (.node 0 ::ₘ .node 0 ::ₘ 0) ::ₘ 0))
    (by simpa using h)
    (by simp only [ButcherTree.stageWeight_out_node_zero, ButcherTree.stageWeight_out_node_cons,
      hc, mul_one])
    (by simp [Nat.factorial])

/-- The value of `bᵀ A ^ k` on `c (A A c)`, for `c = A 𝟙`. -/
private theorem TreeConditions.value_rowSum_mul_mulVec_mulVec (hp : T.TreeConditions p)
    (hc : T.A *ᵥ 1 = c) (k r : ℕ) (h : 5 + k + r = p) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ (c * T.A *ᵥ (T.A *ᵥ c))) = 4 * p.descFactorial r * (1 / p.factorial) :=
  hp.dotProduct_pow_mulVec_eq (.node (.node 0 ::ₘ .unary (.unary (.node 0)) ::ₘ 0))
    (by simpa using h)
    (by simp only [ButcherTree.stageWeight_out_node_zero, ButcherTree.stageWeight_out_node_cons,
      ButcherTree.stageWeight_out_unary, hc, mul_one])
    (by simp [Nat.factorial])

end Values

/-- Applying `A ^ k` to `A v` gives `A ^ (k + 1) v`. -/
private theorem pow_mulVec_mulVec (k : ℕ) (v : Fin s → ℝ) :
    T.A ^ k *ᵥ (T.A *ᵥ v) = T.A ^ (k + 1) *ᵥ v := by
  rw [mulVec_mulVec, ← pow_succ]

section Barrier

variable {q : ℕ} {T : ButcherTableau (q + 5)}

/-- With `p = q + 5` stages, `c₂ ≠ 0`. -/
private theorem rowSum_one_ne_zero (hT : T.IsExplicit) (hp : T.TreeConditions (q + 5)) :
    (T.A *ᵥ 1) 1 ≠ 0 := by
  intro h0
  have h := hp.value_rowSum rfl (q + 3) 0 (by omega)
  -- The row `bᵀ A ^ (p - 2)` lives on the first two stages, and `c` vanishes there.
  rw [dotProduct_mulVec, dotProduct, Finset.sum_eq_zero fun i _ ↦ ?_, eq_comm,
    Nat.descFactorial_zero] at h
  · exact absurd h (by positivity)
  · rcases lt_trichotomy (i : ℕ) 1 with hi | hi | hi
    · rw [hT.mulVec_apply_eq_zero (k := 0) (by simp) hi, mul_zero]
    · rw [show i = 1 from Fin.ext hi, h0, mul_zero]
    · rw [hT.vecMul_pow_apply_eq_zero _ (by omega), zero_mul]

/-- If `(1 / (q + 5)!) ^ 2 (q + 5) y (x - 1) = 0` and `y ≠ 0`, then `x = 1`. -/
private theorem eq_one_of_mul_sub_one_eq_zero {x y : ℝ} (hy : y ≠ 0)
    (h : (1 / ((q + 5).factorial : ℝ)) ^ 2 * (q + 5) * y * (x - 1) = 0) : x = 1 := by
  have hq : (q : ℝ) + 5 ≠ 0 := by positivity
  simpa [Nat.factorial_ne_zero, hq, hy, sub_eq_zero] using h

/-- The column `A c` vanishes at the first two stages. -/
private theorem mulVec_rowSum_apply_eq_zero (hT : T.IsExplicit) (i : Fin (q + 5))
    (hi : (i : ℕ) < 2) : (T.A *ᵥ (T.A *ᵥ 1)) i = 0 :=
  hT.mulVec_apply_eq_zero (fun _ ↦ hT.mulVec_apply_eq_zero (by simp)) hi

/-- The column `(C - c₂) c` vanishes at the first two stages. -/
private theorem rowSum_mul_sub_apply_eq_zero (hT : T.IsExplicit) (i : Fin (q + 5))
    (hi : (i : ℕ) < 2) :
    ((T.A *ᵥ 1) * (T.A *ᵥ 1) - (T.A *ᵥ 1) 1 • T.A *ᵥ 1) i = 0 := by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · simp [hT.mulVec_apply_eq_zero (v := 1) (k := 0) (by simp) hi]
  · simp [show i = 1 from Fin.ext hi]

/-- With `p = q + 5` stages, `c₄ = 1`. -/
private theorem rowSum_three_eq_one (hT : T.IsExplicit) (hp : T.TreeConditions (q + 5)) :
    (T.A *ᵥ 1) 3 = 1 := by
  have hc₂ := rowSum_one_ne_zero hT hp
  -- The rows `bᵀ A ^ (p - 4) (C - c₄)`, `bᵀ A ^ (p - 3)` and the columns `A c`, `(C - c₂) c`.
  have hdet := hT.det_products_eq_zero (T.A *ᵥ 1) (k := q + 1) (j := 2) (j' := 3) rfl
    (by have : ((3 : Fin (q + 5)) : ℕ) = 3 := rfl; omega)
    (mulVec_rowSum_apply_eq_zero hT) (rowSum_mul_sub_apply_eq_zero hT)
  generalize hc : T.A *ᵥ (1 : Fin (q + 5) → ℝ) = c at *
  simp only [mul_sub, mul_smul_comm, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, pow_mulVec_mulVec] at hdet
  -- The values of the products, from the tree conditions.
  rw [hp.value_rowSum hc (q + 1) 2 (by omega), hp.value_rowSum_mul_rowSum hc (q + 1) 1 (by omega),
    hp.value_rowSum_mul_mulVec hc (q + 1) 0 (by omega),
    hp.value_rowSum_mul_rowSum_mul_rowSum hc (q + 1) 0 (by omega),
    hp.value_rowSum hc (q + 2) 1 (by omega), hp.value_rowSum_mul_rowSum hc (q + 2) 0 (by omega),
    hp.value_rowSum hc (q + 3) 0 (by omega)] at hdet
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at hdet
  push_cast [show q + 5 - 1 = q + 4 by omega] at hdet
  exact eq_one_of_mul_sub_one_eq_zero hc₂ (by linear_combination hdet)

/-- With `p = q + 5` stages, `c₅ = 1`. -/
private theorem rowSum_four_eq_one (hT : T.IsExplicit) (hp : T.TreeConditions (q + 5)) :
    (T.A *ᵥ 1) 4 = 1 := by
  have hc₂ := rowSum_one_ne_zero hT hp
  -- The rows `bᵀ A ^ (p - 5) (C - c₅)`, `bᵀ A ^ (p - 4)` and the columns `A A c`, `A (C - c₂) c`.
  have hdet := hT.det_products_eq_zero (T.A *ᵥ 1) (k := q) (j := 3) (j' := 4) rfl
    (by have : ((4 : Fin (q + 5)) : ℕ) = 4 := rfl; omega)
    (fun _ ↦ hT.mulVec_apply_eq_zero (mulVec_rowSum_apply_eq_zero hT))
    (fun _ ↦ hT.mulVec_apply_eq_zero (rowSum_mul_sub_apply_eq_zero hT))
  generalize hc : T.A *ᵥ (1 : Fin (q + 5) → ℝ) = c at *
  simp only [mul_sub, mul_smul_comm, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, pow_mulVec_mulVec] at hdet
  -- The values of the products, from the tree conditions.
  rw [hp.value_rowSum_mul_mulVec_mul hc q 0 (by omega),
    hp.value_rowSum_mul_mulVec_mulVec hc q 0 (by omega),
    hp.value_rowSum_mul_mulVec hc q 1 (by omega),
    hp.value_rowSum_mul_rowSum hc (q + 1) 1 (by omega), hp.value_rowSum hc (q + 1) 2 (by omega),
    hp.value_rowSum_mul_rowSum hc (q + 2) 0 (by omega), hp.value_rowSum hc (q + 2) 1 (by omega),
    hp.value_rowSum hc (q + 3) 0 (by omega)] at hdet
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at hdet
  push_cast [show q + 5 - 1 = q + 4 by omega] at hdet
  exact eq_one_of_mul_sub_one_eq_zero hc₂ (by linear_combination hdet)

/-- A tableau with `p = q + 5` stages does not satisfy the tree conditions through `p`. -/
private theorem not_treeConditions_of_isExplicit (hT : T.IsExplicit) :
    ¬T.TreeConditions (q + 5) := by
  intro hp
  have hc₄ := rowSum_three_eq_one hT hp
  have hc₅ := rowSum_four_eq_one hT hp
  -- The row `bᵀ A ^ (p - 5) (C - 1)` vanishes from the fourth stage on, and `A A c` at the first
  -- three.
  have h0 : (fun i ↦ (T.b ᵥ* T.A ^ q) i * ((T.A *ᵥ 1) i - (T.A *ᵥ 1) 4)) ⬝ᵥ
      T.A *ᵥ (T.A *ᵥ (T.A *ᵥ 1)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases lt_trichotomy (i : ℕ) 3 with h | h | h
    · exact mul_eq_zero_of_right _
        (hT.mulVec_apply_eq_zero (mulVec_rowSum_apply_eq_zero hT) h)
    · simp [show i = 3 from Fin.ext h, hc₄, hc₅]
    · have h4 : ((4 : Fin (q + 5)) : ℕ) = 4 := rfl
      exact mul_eq_zero_of_left
        (hT.vecMul_pow_apply_mul_sub_eq_zero _ (by omega) (Fin.le_def.2 (by omega))) _
  rw [dotProduct_vecMul_mul_sub, hc₅, one_mul, pow_mulVec_mulVec, pow_mulVec_mulVec,
    hp.value_rowSum_mul_mulVec_mulVec rfl q 0 (by omega),
    hp.value_rowSum rfl (q + 2) 1 (by omega), ← sub_mul,
    mul_eq_zero, Nat.descFactorial_zero, Nat.descFactorial_one] at h0
  refine h0.elim (fun h ↦ ?_) (by positivity)
  push_cast at h
  linarith [q.cast_nonneg (α := ℝ)]

end Barrier

/-- **The first Butcher barrier.** An explicit tableau that satisfies the tree conditions through
`p ≥ 5` has at least `p + 1` stages. For `p = 4` the bound fails: `TauCeti.ButcherTableau.rk4` has
four stages and order four. -/
theorem add_one_le_of_treeConditions_of_isExplicit (hT : T.IsExplicit) (h5 : 5 ≤ p)
    (hp : T.TreeConditions p) : p + 1 ≤ s := by
  refine (le_of_treeConditions_of_isExplicit hT hp).lt_of_ne ?_
  rintro rfl
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' h5
  exact not_treeConditions_of_isExplicit hT hp

/-- **The first Butcher barrier for the order.** An explicit Runge–Kutta method of order `p ≥ 5`
has at least `p + 1` stages. -/
theorem HasOrder.add_one_le_of_isExplicit (hT : T.IsExplicit) (h5 : 5 ≤ p) (hp : T.HasOrder p) :
    p + 1 ≤ s :=
  add_one_le_of_treeConditions_of_isExplicit hT h5 (hp.treeConditions hT)

end ButcherTableau

end TauCeti
