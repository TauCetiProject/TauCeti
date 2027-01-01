/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Root.Cells
public import TauCeti.Geometry.RealAlgebraic.Stack.Root.Compare
public import TauCeti.Geometry.RealAlgebraic.Stack.Root.Point
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.Geometry.RealAlgebraic.Stack.Sign

/-!
# Indexed roots of the families `(X² - y, X)` and `(X, X²)`

This file works out the description of the cells of a delineation by indexed root expressions on
two small families, exercising the general statements of
`TauCeti.Geometry.RealAlgebraic.Stack.Root.Index`, `...Root.Cells`, `...Root.Point` and
`...Root.Compare`. For `p : ℝ[X]` with `m` distinct real roots, the indexed root expression
`root(p, b)` is `p.roots.toFinset.orderEmbOfFin h b` for `h : #p.roots.toFinset = m`, the `b`-th
distinct real root of `p` in increasing order, indexed from `0`.

**The family `(X² - y, X)` over `y ∈ (0, ∞)`.** Its stack is `-√y < 0 < √y`
(`TauCeti.sqrtExampleDelineation`).

* The root positions of `X² - y` are the sections `0` and `2`, and that of `X` is the section `1`.
* The sector `-√y < t < 0` is the set where neither member vanishes and `X² - y` and `X` have `1`
  and `0` distinct roots below the height. There the sign formula gives `X² - y` the sign
  `sign 1 * (-1) ^ 1 = -1`; for comparison, `X²` has the sign `sign 1 * (-1) ^ 2 = 1` below `0`.
* The cell of the point `(1, 1/2)` is `0 < t < √y`, bounded below by `root(X, 0) = 0` and above by
  `root(X² - y, 1) = √y`; the cell of the point `(1, 0)` is the section `t = 0`.
* The regions `t < root(X, 0)`, `t = root(X, 0)` and `root(X, 0) < t` cover the fiber over `y = 1`
  and are pairwise disjoint there, hence on the whole cylinder. The region
  `root(X² - y, 0) < t < root(X² - y, 1)` is the union of two sectors and one section.

**The family `(X, X²)` over any base.** Its stack has the single section `t = 0`, a simple root of
`X` and a double root of `X²` (`TauCeti.sharedRootExampleDelineation`). That section is the graph
of `root(X, 0)` and also of `root(X², 0)`; the points `(x, 0)` lie in no sector; and labelling the
cell of `(x, 0)` by either member gives the same section.

## References

* E. Ábrahám, J. H. Davenport, M. England and G. Kremer, *Deciding the consistency of non-linear
  real arithmetic constraints with a conflict driven search using cylindrical algebraic
  coverings*, J. Log. Algebr. Methods Program. 119 (2021), Definition 6.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- The family `(X² - y, X)` of real polynomials over the base `y ∈ (0, ∞)`. -/
noncomputable def sqrtExampleFamily (k : Fin 2) (y : Set.Ioi (0 : ℝ)) : ℝ[X] :=
  ![X ^ 2 - C y.val, X] k

/-- The first member of the family is `X² - y`. -/
theorem sqrtExampleFamily_zero (y : Set.Ioi (0 : ℝ)) :
    sqrtExampleFamily 0 y = X ^ 2 - C y.val :=
  (rfl)

/-- The second member of the family is `X`. -/
theorem sqrtExampleFamily_one (y : Set.Ioi (0 : ℝ)) : sqrtExampleFamily 1 y = X :=
  (rfl)

/-- `X² - y = (X + √y) (X - √y)` for `y ≥ 0`. -/
private theorem X_sq_sub_C_eq_mul {y : ℝ} (hy : 0 ≤ y) :
    (X ^ 2 - C y : ℝ[X]) = (X - C (-√y)) * (X - C √y) := by
  have h : C y = C √y * C √y := by rw [← C_mul, Real.mul_self_sqrt hy]
  rw [h, C_neg]
  ring

/-- The real roots of `X² - y`, with multiplicity, are `-√y` and `√y`. -/
theorem roots_sqrtExampleFamily_zero (y : Set.Ioi (0 : ℝ)) :
    (sqrtExampleFamily 0 y).roots = {-√y.val, √y.val} := by
  rw [sqrtExampleFamily_zero, X_sq_sub_C_eq_mul (le_of_lt y.property),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rfl

/-- The only real root of `X` is `0`, simple. -/
theorem roots_sqrtExampleFamily_one (y : Set.Ioi (0 : ℝ)) :
    (sqrtExampleFamily 1 y).roots = {0} := by
  rw [sqrtExampleFamily_one, roots_X]

/-- The distinct real roots of `X² - y` are `-√y` and `√y`. -/
theorem roots_toFinset_sqrtExampleFamily_zero (y : Set.Ioi (0 : ℝ)) :
    (sqrtExampleFamily 0 y).roots.toFinset = {-√y.val, √y.val} := by
  rw [roots_sqrtExampleFamily_zero]
  simp

/-- The only distinct real root of `X` is `0`. -/
theorem roots_toFinset_sqrtExampleFamily_one (y : Set.Ioi (0 : ℝ)) :
    (sqrtExampleFamily 1 y).roots.toFinset = {0} := by
  rw [roots_sqrtExampleFamily_one]
  simp

private theorem sqrt_pos_of_mem_Ioi (y : Set.Ioi (0 : ℝ)) : 0 < √y.val :=
  Real.sqrt_pos.2 y.property

private theorem continuous_sqrtExampleRoot (i : Fin 3) :
    Continuous fun y : Set.Ioi (0 : ℝ) ↦ ![-√y.val, 0, √y.val] i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

private theorem strictMono_sqrtExampleRoot (y : Set.Ioi (0 : ℝ)) :
    StrictMono fun i : Fin 3 ↦ ![-√y.val, 0, √y.val] i := by
  have h := sqrt_pos_of_mem_Ioi y
  refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
  fin_cases i <;> simp [h]

private theorem rootMultiplicity_sqrtExampleRoot (k : Fin 2) (i : Fin 3) (y : Set.Ioi (0 : ℝ)) :
    (sqrtExampleFamily k y).rootMultiplicity (![-√y.val, 0, √y.val] i) =
      ![![1, 0, 1], ![0, 1, 0]] k i := by
  classical
  have h := sqrt_pos_of_mem_Ioi y
  have h₁ : -√y.val ≠ √y.val := by linarith
  have h₂ : √y.val ≠ -√y.val := by linarith
  rw [← count_roots]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · rw [roots_sqrtExampleFamily_zero]
    fin_cases i <;> simp [h.ne, h.ne', h₁, h₂]
  · rw [roots_sqrtExampleFamily_one]
    fin_cases i <;> simp [h.ne']

private theorem exists_sqrtExampleRoot_eq (k : Fin 2) (y : Set.Ioi (0 : ℝ))
    (hk : sqrtExampleFamily k y ≠ 0) (t : ℝ) (ht : (sqrtExampleFamily k y).IsRoot t) :
    ∃ i : Fin 3, ![-√y.val, 0, √y.val] i = t := by
  have hmem := (mem_roots hk).2 ht
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · rw [roots_sqrtExampleFamily_zero] at hmem
    rcases Multiset.mem_cons.1 hmem with rfl | hmem
    · exact ⟨0, rfl⟩
    · exact ⟨2, (Multiset.mem_singleton.1 hmem).symm⟩
  · rw [roots_sqrtExampleFamily_one] at hmem
    exact ⟨1, (Multiset.mem_singleton.1 hmem).symm⟩

private theorem sqrtExampleFamily_ne_zero (k : Fin 2) (y : Set.Ioi (0 : ℝ)) :
    sqrtExampleFamily k y ≠ 0 := by
  fin_cases k
  · exact X_pow_sub_C_ne_zero two_pos _
  · exact X_ne_zero

private theorem continuous_eval_sqrtExampleFamily (k : Fin 2) :
    Continuous fun z : Set.Ioi (0 : ℝ) × ℝ ↦ (sqrtExampleFamily k z.1).eval z.2 := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · simp only [sqrtExampleFamily_zero, eval_sub, eval_pow, eval_X, eval_C]
    fun_prop
  · simp only [sqrtExampleFamily_one, eval_X]
    fun_prop

/-- The delineation of `(X² - y, X)` over `(0, ∞)`: the stack `-√y < 0 < √y`, in which `X² - y`
has simple roots at the outer sections and `X` a simple root at the middle one. -/
noncomputable def sqrtExampleDelineation : Delineation sqrtExampleFamily where
  count := 3
  root i y := ![-√y.val, 0, √y.val] i
  continuous_root := continuous_sqrtExampleRoot
  strictMono_root := strictMono_sqrtExampleRoot
  multiplicity k i := ![![1, 0, 1], ![0, 1, 0]] k i
  rootMultiplicity_root := rootMultiplicity_sqrtExampleRoot
  exists_root_eq := exists_sqrtExampleRoot_eq
  exists_multiplicity_pos i := by fin_cases i <;> simp
  eq_zero_or_ne_zero k := .inr (sqrtExampleFamily_ne_zero k)
  natDegree_eq k y y' := by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · simp only [sqrtExampleFamily_zero, natDegree_X_pow_sub_C]
    · simp only [sqrtExampleFamily_one]
  signInvariant_sectionSet k i := by
    have := Subtype.preconnectedSpace (isPreconnected_Ioi (a := (0 : ℝ)))
    refine signInvariant_eval_sectionSet (I := {i | 0 < ![![1, 0, 1], ![0, 1, 0]] k i})
      (continuous_eval_sqrtExampleFamily k) (continuous_sqrtExampleRoot i)
      (fun y ↦ (strictMono_sqrtExampleRoot y).injective) (.inr (sqrtExampleFamily_ne_zero k))
      fun y hk t ↦ ?_
    exact (isRoot_iff_of_rootMultiplicity (fun i ↦ rootMultiplicity_sqrtExampleRoot k i y)
      (exists_sqrtExampleRoot_eq k y hk) hk t).trans (by simp only [Set.mem_ofPred_eq, and_comm])
  signInvariant_sectorSet k _ := by
    have := Subtype.preconnectedSpace (isPreconnected_Ioi (a := (0 : ℝ)))
    exact signInvariant_eval_sectorSet (continuous_eval_sqrtExampleFamily k)
      continuous_sqrtExampleRoot strictMono_sqrtExampleRoot (.inr (sqrtExampleFamily_ne_zero k))
      (exists_sqrtExampleRoot_eq k)

/-- The stack of `(X² - y, X)` has three sections. -/
theorem sqrtExampleDelineation_count : sqrtExampleDelineation.count = 3 :=
  (rfl)

/-- The sections of the stack of `(X² - y, X)` are `-√y < 0 < √y`. -/
theorem sqrtExampleDelineation_root (i : Fin sqrtExampleDelineation.count)
    (y : Set.Ioi (0 : ℝ)) :
    sqrtExampleDelineation.root i y =
      ![-√y.val, 0, √y.val] (Fin.cast sqrtExampleDelineation_count i) :=
  (rfl)

/-- `X² - y` has multiplicities `(1, 0, 1)` and `X` has multiplicities `(0, 1, 0)` on the three
sections. -/
theorem sqrtExampleDelineation_multiplicity (k : Fin 2) (i : Fin sqrtExampleDelineation.count) :
    sqrtExampleDelineation.multiplicity k i =
      ![![1, 0, 1], ![0, 1, 0]] k (Fin.cast sqrtExampleDelineation_count i) :=
  (rfl)

private theorem forall_fin_sqrtExampleDelineation_count
    {p : Fin sqrtExampleDelineation.count → Prop} :
    (∀ i, p i) ↔ p (Fin.cast sqrtExampleDelineation_count.symm 0) ∧
      p (Fin.cast sqrtExampleDelineation_count.symm 1) ∧
      p (Fin.cast sqrtExampleDelineation_count.symm 2) := by
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, fun ⟨h₀, h₁, h₂⟩ i ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast sqrtExampleDelineation_count.symm j = i :=
    ⟨Fin.cast sqrtExampleDelineation_count i, rfl⟩
  fin_cases j <;> assumption

private theorem exists_fin_sqrtExampleDelineation_count
    {p : Fin sqrtExampleDelineation.count → Prop} :
    (∃ i, p i) ↔ p (Fin.cast sqrtExampleDelineation_count.symm 0) ∨
      p (Fin.cast sqrtExampleDelineation_count.symm 1) ∨
      p (Fin.cast sqrtExampleDelineation_count.symm 2) := by
  rw [← not_iff_not, not_exists, forall_fin_sqrtExampleDelineation_count]
  tauto

/-! ### Root positions -/

/-- The root positions of `X² - y` are the outer sections `0` and `2` of the stack. -/
theorem map_valEmbedding_rootIndices_sqrtExampleDelineation_zero :
    (sqrtExampleDelineation.rootIndices 0).map Fin.valEmbedding = {0, 2} := by
  ext n
  simp only [mem_map, Delineation.mem_rootIndices, exists_fin_sqrtExampleDelineation_count,
    sqrtExampleDelineation_multiplicity, Fin.cast_cast, Fin.cast_eq_self, Fin.valEmbedding_apply,
    Fin.val_cast, mem_insert, mem_singleton]
  simp [eq_comm]

/-- The root position of `X` is the middle section `1` of the stack. -/
theorem map_valEmbedding_rootIndices_sqrtExampleDelineation_one :
    (sqrtExampleDelineation.rootIndices 1).map Fin.valEmbedding = {1} := by
  ext n
  simp only [mem_map, Delineation.mem_rootIndices, exists_fin_sqrtExampleDelineation_count,
    sqrtExampleDelineation_multiplicity, Fin.cast_cast, Fin.cast_eq_self, Fin.valEmbedding_apply,
    Fin.val_cast, mem_singleton]
  simp [eq_comm]

/-! ### Sectors, counts and signs -/

private theorem val_one_sqrtExampleDelineation :
    ((1 : Fin (sqrtExampleDelineation.count + 1)) : ℕ) = 1 := by
  rw [Fin.val_one', sqrtExampleDelineation_count]

/-- The sector `1` of the stack is the region `-√y < t < 0`. -/
theorem sectorSet_sqrtExampleDelineation_one :
    sectorSet sqrtExampleDelineation.root 1 = {z | -√z.1.val < z.2 ∧ z.2 < 0} := by
  ext z
  simp only [mem_sectorSet, forall_fin_sqrtExampleDelineation_count, sqrtExampleDelineation_root,
    Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_cast, val_one_sqrtExampleDelineation,
    Fin.cast_cast, Fin.cast_eq_self, Set.mem_ofPred_eq, Matrix.cons_val]
  constructor
  · rintro ⟨⟨h₀, -, -⟩, -, h₁, -⟩
    exact ⟨h₀ (by decide), h₁ (by decide)⟩
  · rintro ⟨h₀, h₁⟩
    refine ⟨⟨fun _ ↦ h₀, fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide)⟩,
      fun h' ↦ absurd h' (by decide), fun _ ↦ h₁, fun _ ↦ h₁.trans (sqrt_pos_of_mem_Ioi z.1)⟩

private theorem card_filter_castSucc_lt_rootIndices {X ι : Type*} [TopologicalSpace X]
    {P : ι → X → ℝ[X]} (D : Delineation P) (k : ι) (j : Fin (D.count + 1)) :
    #{i ∈ D.rootIndices k | i.castSucc < j} =
      #{n ∈ (D.rootIndices k).map Fin.valEmbedding | n < j.val} := by
  rw [filter_map, card_map]
  simp only [Function.comp_def, Fin.valEmbedding_apply, Fin.lt_def, Fin.val_castSucc]

/-- **Sector `1` by root counts.** A point lies in the sector `-√y < t < 0` exactly when neither
member vanishes there and `X² - y` and `X` have `1` and `0` distinct roots below it. -/
theorem mem_sectorSet_sqrtExampleDelineation_one_iff {z : Set.Ioi (0 : ℝ) × ℝ} :
    z ∈ sectorSet sqrtExampleDelineation.root 1 ↔ (∀ k, (sqrtExampleFamily k z.1).eval z.2 ≠ 0) ∧
      #{r ∈ (sqrtExampleFamily 0 z.1).roots.toFinset | r < z.2} = 1 ∧
      #{r ∈ (sqrtExampleFamily 1 z.1).roots.toFinset | r < z.2} = 0 := by
  have hroot (k : Fin 2) : z.2 ∉ (sqrtExampleFamily k z.1).roots.toFinset ↔
      (sqrtExampleFamily k z.1).eval z.2 ≠ 0 := by
    rw [Multiset.mem_toFinset, mem_roots (sqrtExampleFamily_ne_zero k z.1), IsRoot.def]
  rw [sqrtExampleDelineation.mem_sectorSet_iff, Fin.forall_fin_two, Fin.forall_fin_two, hroot,
    hroot, card_filter_castSucc_lt_rootIndices, card_filter_castSucc_lt_rootIndices,
    map_valEmbedding_rootIndices_sqrtExampleDelineation_zero,
    map_valEmbedding_rootIndices_sqrtExampleDelineation_one, val_one_sqrtExampleDelineation]
  simp only [show #{n ∈ ({0, 2} : Finset ℕ) | n < 1} = 1 by decide,
    show #{n ∈ ({1} : Finset ℕ) | n < 1} = 0 by decide]
  tauto

/-- **The sign formula on sector `1`.** The exponent of the sign formula for `X² - y` on the
sector `-√y < t < 0` is `1`: of the root positions `0` and `2` of `X² - y`, only the simple
root at `2` lies above the sector. -/
theorem sum_multiplicity_sqrtExampleDelineation_zero :
    ∑ i : Fin sqrtExampleDelineation.count with 1 ≤ i.castSucc,
      sqrtExampleDelineation.multiplicity 0 i = 1 := by
  rw [sum_filter, ← (finCongr sqrtExampleDelineation_count).symm.sum_comp, Fin.sum_univ_three]
  simp [sqrtExampleDelineation_multiplicity, Fin.le_def, sqrtExampleDelineation_count]

/-- **The sign on sector `1`.** On the sector `-√y < t < 0` the member `X² - y` has the sign
`sign 1 * (-1) ^ 1 = -1` given by its leading coefficient and the exponent
`TauCeti.sum_multiplicity_sqrtExampleDelineation_zero`; indeed `t² - y < 0` there. -/
theorem sign_eval_sqrtExampleFamily_zero_of_mem_sectorSet_one {z : Set.Ioi (0 : ℝ) × ℝ}
    (hz : z ∈ sectorSet sqrtExampleDelineation.root 1) :
    SignType.sign ((sqrtExampleFamily 0 z.1).eval z.2) = -1 := by
  rw [sqrtExampleDelineation.sign_eval_of_mem_sectorSet hz, sqrtExampleFamily_zero,
    leadingCoeff_X_pow_sub_C two_pos, sum_multiplicity_sqrtExampleDelineation_zero]
  simp

/-- For `t < 0`, the exponent of the sign formula for `X²` at `t` is `2`: its only root `0` lies
above `t`, with multiplicity `2`. -/
theorem sum_rootMultiplicity_X_sq_of_neg {t : ℝ} (ht : t < 0) :
    ∑ r ∈ (X ^ 2 : ℝ[X]).roots.toFinset with t < r, (X ^ 2 : ℝ[X]).rootMultiplicity r = 2 := by
  classical
  rw [roots_X_pow, Multiset.toFinset_nsmul _ _ two_ne_zero, Multiset.toFinset_singleton,
    filter_singleton, ite_eq_left ht, sum_singleton, ← count_roots, roots_X_pow]
  simp

/-- For `t < 0`, the sign formula gives `X²` the positive sign `sign 1 * (-1) ^ 2` at `t`. -/
theorem sign_eval_X_sq_of_neg {t : ℝ} (ht : t < 0) :
    SignType.sign ((X ^ 2 : ℝ[X]).eval t) = 1 := by
  have hnot : t ∉ (X ^ 2 : ℝ[X]).roots.toFinset := by
    rw [roots_X_pow, Multiset.toFinset_nsmul _ _ two_ne_zero, Multiset.toFinset_singleton,
      mem_singleton]
    exact ht.ne
  rw [sign_eval_of_notMem_roots_toFinset _ hnot, sum_rootMultiplicity_X_sq_of_neg ht,
    leadingCoeff_X_pow]
  simp

/-! ### Indexed root expressions -/

/-- `X² - y` has two distinct real roots over every point of `(0, ∞)`. -/
theorem card_roots_toFinset_sqrtExampleFamily_zero (y : Set.Ioi (0 : ℝ)) :
    #(sqrtExampleFamily 0 y).roots.toFinset = 2 := by
  have h := sqrt_pos_of_mem_Ioi y
  rw [roots_toFinset_sqrtExampleFamily_zero, card_pair (by linarith)]

/-- `X` has one distinct real root over every point of `(0, ∞)`. -/
theorem card_roots_toFinset_sqrtExampleFamily_one (y : Set.Ioi (0 : ℝ)) :
    #(sqrtExampleFamily 1 y).roots.toFinset = 1 := by
  rw [roots_toFinset_sqrtExampleFamily_one, card_singleton]

private theorem orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero_of_val_eq_zero
    {y : Set.Ioi (0 : ℝ)} {m : ℕ} (h : #(sqrtExampleFamily 0 y).roots.toFinset = m) {b : Fin m}
    (hb : b.val = 0) : (sqrtExampleFamily 0 y).roots.toFinset.orderEmbOfFin h b = -√y.val := by
  have hy := sqrt_pos_of_mem_Ioi y
  rw [orderEmbOfFin_eq_iff, roots_toFinset_sqrtExampleFamily_zero, hb, filter_insert,
    filter_singleton]
  simp [show ¬ √y.val < -√y.val by linarith]

private theorem orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero_of_val_eq_one
    {y : Set.Ioi (0 : ℝ)} {m : ℕ} (h : #(sqrtExampleFamily 0 y).roots.toFinset = m) {b : Fin m}
    (hb : b.val = 1) : (sqrtExampleFamily 0 y).roots.toFinset.orderEmbOfFin h b = √y.val := by
  have hy := sqrt_pos_of_mem_Ioi y
  rw [orderEmbOfFin_eq_iff, roots_toFinset_sqrtExampleFamily_zero, hb, filter_insert,
    filter_singleton]
  simp [show -√y.val < √y.val by linarith]

private theorem orderEmbOfFin_roots_toFinset_sqrtExampleFamily_one_eq_zero
    {y : Set.Ioi (0 : ℝ)} {m : ℕ} (h : #(sqrtExampleFamily 1 y).roots.toFinset = m) (b : Fin m) :
    (sqrtExampleFamily 1 y).roots.toFinset.orderEmbOfFin h b = 0 := by
  have hb : b.val = 0 := by
    have hm : m = 1 := h.symm.trans (card_roots_toFinset_sqrtExampleFamily_one y)
    have := b.isLt
    omega
  rw [orderEmbOfFin_eq_iff, roots_toFinset_sqrtExampleFamily_one, hb]
  simp

/-- The indexed root expressions of `X² - y` are `root(X² - y, 0) = -√y` and
`root(X² - y, 1) = √y`. -/
theorem orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero (y : Set.Ioi (0 : ℝ)) :
    ⇑((sqrtExampleFamily 0 y).roots.toFinset.orderEmbOfFin
      (card_roots_toFinset_sqrtExampleFamily_zero y)) = ![-√y.val, √y.val] := by
  ext b
  fin_cases b
  exacts [orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero_of_val_eq_zero _ rfl,
    orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero_of_val_eq_one _ rfl]

/-- The indexed root expression of `X` is `root(X, 0) = 0`. -/
theorem orderEmbOfFin_roots_toFinset_sqrtExampleFamily_one (y : Set.Ioi (0 : ℝ)) (b : Fin 1) :
    (sqrtExampleFamily 1 y).roots.toFinset.orderEmbOfFin
      (card_roots_toFinset_sqrtExampleFamily_one y) b = 0 :=
  orderEmbOfFin_roots_toFinset_sqrtExampleFamily_one_eq_zero _ b

private theorem iUnion_roots_toFinset_sqrtExampleFamily (y : Set.Ioi (0 : ℝ)) :
    ⋃ k, ((sqrtExampleFamily k y).roots.toFinset : Set ℝ) = {-√y.val, 0, √y.val} := by
  ext t
  simp only [Set.mem_iUnion, Fin.exists_fin_two, roots_toFinset_sqrtExampleFamily_zero,
    roots_toFinset_sqrtExampleFamily_one, coe_insert, coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-! ### The cell of a point -/

/-- **The sector of `(1, 1/2)`.** The root data set of the point `(1, 1/2)` is the region
`0 < t < √y` between the indexed root expressions `root(X, 0) = 0` and `root(X² - y, 1) = √y`.
These bounds are the largest root below `1/2` and the smallest root above `1/2` of the members
over `y = 1`. -/
theorem rootDataSet_sqrtExampleFamily_one_half :
    rootDataSet sqrtExampleFamily (⟨1, Set.mem_Ioi.2 one_pos⟩, 1 / 2) =
      {z | 0 < z.2 ∧ z.2 < √z.1.val} := by
  have h0 : (sqrtExampleFamily 0 ⟨1, Set.mem_Ioi.2 one_pos⟩).roots.toFinset = {-1, 1} := by
    simp [roots_toFinset_sqrtExampleFamily_zero]
  have h1 := roots_toFinset_sqrtExampleFamily_one ⟨1, Set.mem_Ioi.2 one_pos⟩
  have hU := iUnion_roots_toFinset_sqrtExampleFamily ⟨1, Set.mem_Ioi.2 one_pos⟩
  simp only [Real.sqrt_one] at hU
  obtain ⟨hb₁, hb₂, hE⟩ := sqrtExampleDelineation.rootDataSet_eq_setOf_lt_lt
    (w := (⟨1, Set.mem_Ioi.2 one_pos⟩, 1 / 2)) (k₁ := 1) (k₂ := 0) (t₁ := 0) (t₂ := 1)
    (a₁ := 0) (a₂ := 1)
    (by simp only [Fin.forall_fin_two, h0, h1]; norm_num)
    (by
      rw [hU]
      refine ⟨by norm_num, fun r ⟨hr, hlt⟩ ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Iio] at hr hlt
      rcases hr with rfl | rfl | rfl <;> linarith)
    (by simp only [h1, mem_singleton]) (by simp [h1])
    (by
      rw [hU]
      refine ⟨by norm_num, fun r ⟨hr, hlt⟩ ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ioi] at hr hlt
      rcases hr with rfl | rfl | rfl <;> linarith)
    (by simp [h0]) (by norm_num [h0, filter_insert, filter_singleton])
  rw [hE]
  ext z
  simp only [Set.mem_ofPred_eq, orderEmbOfFin_roots_toFinset_sqrtExampleFamily_one_eq_zero]
  rw [orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero_of_val_eq_one (b := ⟨1, hb₂⟩) _ rfl]

/-- **The section of `(1, 0)`.** The height `0` is the `0`-th distinct root of `X` over
`y = 1`, so the root data set of `(1, 0)` is the section `t = root(X, 0) = 0`. -/
theorem rootDataSet_sqrtExampleFamily_one_zero :
    rootDataSet sqrtExampleFamily (⟨1, Set.mem_Ioi.2 one_pos⟩, 0) = {z | z.2 = 0} := by
  obtain ⟨hb, hE⟩ := sqrtExampleDelineation.rootDataSet_eq_setOf_snd_eq
    (w := (⟨1, Set.mem_Ioi.2 one_pos⟩, 0)) (k := 1) (a := 0)
    (by simp only [roots_toFinset_sqrtExampleFamily_one, mem_singleton])
    (by simp [roots_toFinset_sqrtExampleFamily_one])
  rw [hE]
  ext z
  simp only [Set.mem_ofPred_eq, orderEmbOfFin_roots_toFinset_sqrtExampleFamily_one_eq_zero]

/-! ### Comparing indexed root expressions across the base -/

/-- Membership in the regions `t < 0`, `t = 0` and `0 < t`, bounded by `root(X, 0) = 0`, depends
only on how the height compares with the indexed root expressions. -/
private theorem forall_compare_eq_imp_mem {c : Fin 3} {z w : Set.Ioi (0 : ℝ) × ℝ}
    (h : ∀ (k : Fin 2) (b : Fin #(sqrtExampleDelineation.rootIndices k)),
      compare z.2 ((sqrtExampleFamily k z.1).roots.toFinset.orderEmbOfFin
        (sqrtExampleDelineation.card_roots_toFinset k z.1) b) =
      compare w.2 ((sqrtExampleFamily k w.1).roots.toFinset.orderEmbOfFin
        (sqrtExampleDelineation.card_roots_toFinset k w.1) b))
    (hz : z ∈ ![{z | z.2 < 0}, {z | z.2 = 0}, {z | 0 < z.2}] c) :
    w ∈ ![{z : Set.Ioi (0 : ℝ) × ℝ | z.2 < 0}, {z | z.2 = 0}, {z | 0 < z.2}] c := by
  have hpos : 0 < #(sqrtExampleDelineation.rootIndices 1) := by
    rw [← sqrtExampleDelineation.card_roots_toFinset 1 z.1,
      card_roots_toFinset_sqrtExampleFamily_one]
    exact one_pos
  have hc := h 1 ⟨0, hpos⟩
  simp only [orderEmbOfFin_roots_toFinset_sqrtExampleFamily_one_eq_zero] at hc
  fin_cases c
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Set.mem_ofPred_eq] at hz ⊢
    exact compare_lt_iff_lt.1 (hc ▸ compare_lt_iff_lt.2 hz)
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_ofPred_eq] at hz ⊢
    exact compare_eq_iff_eq.1 (hc ▸ compare_eq_iff_eq.2 hz)
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Set.mem_ofPred_eq] at hz ⊢
    exact compare_gt_iff_gt.1 (hc ▸ compare_gt_iff_gt.2 hz)

/-- **Lifting a covering of one fiber.** The regions `t < root(X, 0)`, `t = root(X, 0)` and
`root(X, 0) < t` cover the fiber over `y = 1`, hence the whole cylinder. -/
theorem iUnion_sqrtExampleFamily_compare_root_eq_univ :
    ⋃ c, ![{z : Set.Ioi (0 : ℝ) × ℝ | z.2 < (sqrtExampleFamily 1 z.1).roots.toFinset.orderEmbOfFin
          (card_roots_toFinset_sqrtExampleFamily_one z.1) 0},
        {z | z.2 = (sqrtExampleFamily 1 z.1).roots.toFinset.orderEmbOfFin
          (card_roots_toFinset_sqrtExampleFamily_one z.1) 0},
        {z | (sqrtExampleFamily 1 z.1).roots.toFinset.orderEmbOfFin
          (card_roots_toFinset_sqrtExampleFamily_one z.1) 0 < z.2}] c = Set.univ := by
  simp only [orderEmbOfFin_roots_toFinset_sqrtExampleFamily_one_eq_zero]
  refine sqrtExampleDelineation.iUnion_eq_univ_of_forall_mk_mem_iUnion
    (fun c z w h hz ↦ forall_compare_eq_imp_mem h hz) (x := ⟨1, Set.mem_Ioi.2 one_pos⟩)
    fun t ↦ Set.mem_iUnion.2 ?_
  rcases lt_trichotomy t 0 with ht | ht | ht
  exacts [⟨0, ht⟩, ⟨1, ht⟩, ⟨2, ht⟩]

/-- **Lifting disjointness on one fiber.** The regions `t < root(X, 0)`, `t = root(X, 0)` and
`root(X, 0) < t` are pairwise disjoint on the fiber over `y = 1`, hence on the whole cylinder. -/
theorem pairwise_disjoint_sqrtExampleFamily_compare_root :
    Pairwise (Function.onFun Disjoint ![{z : Set.Ioi (0 : ℝ) × ℝ |
          z.2 < (sqrtExampleFamily 1 z.1).roots.toFinset.orderEmbOfFin
            (card_roots_toFinset_sqrtExampleFamily_one z.1) 0},
        {z | z.2 = (sqrtExampleFamily 1 z.1).roots.toFinset.orderEmbOfFin
          (card_roots_toFinset_sqrtExampleFamily_one z.1) 0},
        {z | (sqrtExampleFamily 1 z.1).roots.toFinset.orderEmbOfFin
          (card_roots_toFinset_sqrtExampleFamily_one z.1) 0 < z.2}]) := by
  simp only [orderEmbOfFin_roots_toFinset_sqrtExampleFamily_one_eq_zero]
  refine sqrtExampleDelineation.pairwise_disjoint_of_pairwise_disjoint_preimage_mk
    (fun c z w h hz ↦ forall_compare_eq_imp_mem h hz) (x := ⟨1, Set.mem_Ioi.2 one_pos⟩) ?_
  intro c c' hcc'
  rw [Function.onFun, Set.disjoint_left]
  intro t ht ht'
  fin_cases c <;> fin_cases c' <;> simp_all <;> linarith

private theorem val_two_sqrtExampleDelineation :
    ((2 : Fin (sqrtExampleDelineation.count + 1)) : ℕ) = 2 := by
  simp [sqrtExampleDelineation_count]

private theorem rootOrderEmb_sqrtExampleDelineation_zero_of_val_eq_zero
    {b : Fin #(sqrtExampleDelineation.rootIndices 0)} (hb : b.val = 0) :
    sqrtExampleDelineation.rootOrderEmb 0 b = Fin.cast sqrtExampleDelineation_count.symm 0 := by
  refine (sqrtExampleDelineation.strictMono_root ⟨1, Set.mem_Ioi.2 one_pos⟩).injective ?_
  rw [← sqrtExampleDelineation.orderEmbOfFin_roots_toFinset,
    orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero_of_val_eq_zero _ hb,
    sqrtExampleDelineation_root]
  simp

private theorem rootOrderEmb_sqrtExampleDelineation_zero_of_val_eq_one
    {b : Fin #(sqrtExampleDelineation.rootIndices 0)} (hb : b.val = 1) :
    sqrtExampleDelineation.rootOrderEmb 0 b = Fin.cast sqrtExampleDelineation_count.symm 2 := by
  refine (sqrtExampleDelineation.strictMono_root ⟨1, Set.mem_Ioi.2 one_pos⟩).injective ?_
  rw [← sqrtExampleDelineation.orderEmbOfFin_roots_toFinset,
    orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero_of_val_eq_one _ hb,
    sqrtExampleDelineation_root]
  simp

/-- **A region between indexed roots is a union of cells.** The region
`root(X² - y, 0) < t < root(X² - y, 1)` is the union of the middle section `t = 0` and the two
sectors `1` and `2` on either side of it. -/
theorem setOf_mem_Ioo_sqrtExampleFamily_zero :
    {z : Set.Ioi (0 : ℝ) × ℝ | z.2 ∈ Set.Ioo
        ((sqrtExampleFamily 0 z.1).roots.toFinset.orderEmbOfFin
          (card_roots_toFinset_sqrtExampleFamily_zero z.1) 0)
        ((sqrtExampleFamily 0 z.1).roots.toFinset.orderEmbOfFin
          (card_roots_toFinset_sqrtExampleFamily_zero z.1) 1)} =
      sectionSet sqrtExampleDelineation.root (Fin.cast sqrtExampleDelineation_count.symm 1) ∪
        (sectorSet sqrtExampleDelineation.root 1 ∪ sectorSet sqrtExampleDelineation.root 2) := by
  have h2 : 1 < #(sqrtExampleDelineation.rootIndices 0) := by
    rw [← sqrtExampleDelineation.card_roots_toFinset 0 ⟨1, Set.mem_Ioi.2 one_pos⟩,
      card_roots_toFinset_sqrtExampleFamily_zero]
    exact one_lt_two
  have hD := sqrtExampleDelineation.setOf_mem_Ioo_eq_biUnion_sectionSet_union_biUnion_sectorSet
    (k := 0) (k' := 0) ⟨0, zero_lt_one.trans h2⟩ ⟨1, h2⟩
  rw [rootOrderEmb_sqrtExampleDelineation_zero_of_val_eq_zero rfl,
    rootOrderEmb_sqrtExampleDelineation_zero_of_val_eq_one rfl] at hD
  have hIoo : Set.Ioo (Fin.cast sqrtExampleDelineation_count.symm 0)
      (Fin.cast sqrtExampleDelineation_count.symm 2) =
        {Fin.cast sqrtExampleDelineation_count.symm 1} := by
    ext l
    simp only [Set.mem_Ioo, Set.mem_singleton_iff, Fin.lt_def, Fin.ext_iff, Fin.val_cast]
    simp
    omega
  have hIoc : Set.Ioc (Fin.cast sqrtExampleDelineation_count.symm 0).castSucc
      (Fin.cast sqrtExampleDelineation_count.symm 2).castSucc =
        {1, 2} := by
    ext j
    simp only [Set.mem_Ioc, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.lt_def, Fin.le_def,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_cast, val_one_sqrtExampleDelineation,
      val_two_sqrtExampleDelineation, Fin.isValue, Fin.val_zero, Fin.val_two]
    omega
  rw [hIoo, hIoc, Set.biUnion_singleton, Set.biUnion_insert, Set.biUnion_singleton] at hD
  rw [← hD]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  rw [orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero_of_val_eq_zero (b := 0) _ rfl,
    orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero_of_val_eq_one (b := 1) _ rfl,
    orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero_of_val_eq_zero (b := ⟨0, _⟩) _ rfl,
    orderEmbOfFin_roots_toFinset_sqrtExampleFamily_zero_of_val_eq_one (b := ⟨1, h2⟩) _ rfl]

/-! ### The family `(X, X²)`: members sharing a root -/

section SharedRoot

variable {B : Type*}

/-- The constant family `(X, X²)` over a base `B`. Both members have the single root `0`. -/
noncomputable def sharedRootExampleFamily (k : Fin 2) (_ : B) : ℝ[X] :=
  ![X, X ^ 2] k

/-- The first member of the family is `X`. -/
theorem sharedRootExampleFamily_zero (x : B) : sharedRootExampleFamily 0 x = X :=
  (rfl)

/-- The second member of the family is `X²`. -/
theorem sharedRootExampleFamily_one (x : B) : sharedRootExampleFamily 1 x = X ^ 2 :=
  (rfl)

private theorem roots_sharedRootExampleFamily (k : Fin 2) (x : B) :
    (sharedRootExampleFamily k x).roots = ![1, 2] k • {0} := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · simp [sharedRootExampleFamily_zero, roots_X]
  · simp [sharedRootExampleFamily_one]

/-- The only distinct real root of `X` and of `X²` is `0`. -/
theorem roots_toFinset_sharedRootExampleFamily (k : Fin 2) (x : B) :
    (sharedRootExampleFamily k x).roots.toFinset = {0} := by
  rw [roots_sharedRootExampleFamily, Multiset.toFinset_nsmul _ _ (by fin_cases k <;> simp),
    Multiset.toFinset_singleton]

private theorem sharedRootExampleFamily_ne_zero (k : Fin 2) (x : B) :
    sharedRootExampleFamily k x ≠ 0 := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  exacts [X_ne_zero, pow_ne_zero 2 X_ne_zero]

/-- The sign of `(X, X²)` at a height depends only on the sign of the height. -/
private theorem sign_eval_sharedRootExampleFamily (k : Fin 2) (x : B) (t : ℝ) :
    SignType.sign ((sharedRootExampleFamily k x).eval t) = SignType.sign t ^ ![1, 2] k := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · simp [sharedRootExampleFamily_zero]
  · simp [sharedRootExampleFamily_one, sign_pow]

/-- Both members of `(X, X²)` have one distinct real root over every point. -/
theorem card_roots_toFinset_sharedRootExampleFamily (k : Fin 2) (x : B) :
    #(sharedRootExampleFamily k x).roots.toFinset = 1 := by
  rw [roots_toFinset_sharedRootExampleFamily, card_singleton]

private theorem orderEmbOfFin_roots_toFinset_sharedRootExampleFamily {k : Fin 2} {x : B} {m : ℕ}
    (h : #(sharedRootExampleFamily k x).roots.toFinset = m) (b : Fin m) :
    (sharedRootExampleFamily k x).roots.toFinset.orderEmbOfFin h b = 0 := by
  have hb : b.val = 0 := by
    have hm : m = 1 := h.symm.trans (card_roots_toFinset_sharedRootExampleFamily k x)
    have := b.isLt
    omega
  rw [orderEmbOfFin_eq_iff, roots_toFinset_sharedRootExampleFamily, hb]
  simp

variable [TopologicalSpace B]

/-- The delineation of `(X, X²)`: a single section `t = 0`, a simple root of `X` and a double root
of `X²`. -/
noncomputable def sharedRootExampleDelineation :
    Delineation (sharedRootExampleFamily (B := B)) where
  count := 1
  root _ _ := 0
  continuous_root _ := continuous_const
  strictMono_root _ := Subsingleton.strictMono _
  multiplicity k _ := ![1, 2] k
  rootMultiplicity_root k _ x := by
    classical
    rw [← count_roots, roots_sharedRootExampleFamily]
    simp
  exists_root_eq k x hk t ht := by
    have h := (mem_roots hk).2 ht
    rw [roots_sharedRootExampleFamily] at h
    exact ⟨0, (Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul h)).symm⟩
  exists_multiplicity_pos _ := ⟨0, one_pos⟩
  eq_zero_or_ne_zero k := .inr (sharedRootExampleFamily_ne_zero k)
  natDegree_eq _ _ _ := rfl
  signInvariant_sectionSet k _ := signInvariant_def.2 fun z hz w hw ↦ by
    rw [sign_eval_sharedRootExampleFamily, sign_eval_sharedRootExampleFamily, ← mem_sectionSet.1 hz,
      ← mem_sectionSet.1 hw]
  signInvariant_sectorSet k j := signInvariant_def.2 fun z hz w hw ↦ by
    rw [sign_eval_sharedRootExampleFamily, sign_eval_sharedRootExampleFamily]
    fin_cases j
    · have hz' := (mem_sectorSet.1 hz).2 0 (Fin.zero_le _)
      have hw' := (mem_sectorSet.1 hw).2 0 (Fin.zero_le _)
      simp only [sign_neg hz', sign_neg hw']
    · have hz' := (mem_sectorSet.1 hz).1 0 (Fin.castSucc_lt_last 0)
      have hw' := (mem_sectorSet.1 hw).1 0 (Fin.castSucc_lt_last 0)
      simp only [sign_pos hz', sign_pos hw']

/-- The stack of `(X, X²)` has a single section. -/
theorem sharedRootExampleDelineation_count :
    (sharedRootExampleDelineation (B := B)).count = 1 :=
  (rfl)

/-- The single section of the stack of `(X, X²)` is `t = 0`. -/
theorem sharedRootExampleDelineation_root (i : Fin (sharedRootExampleDelineation (B := B)).count)
    (x : B) : sharedRootExampleDelineation.root i x = 0 :=
  (rfl)

/-- On the single section, `X` has multiplicity `1` and `X²` multiplicity `2`. -/
theorem sharedRootExampleDelineation_multiplicity (k : Fin 2)
    (i : Fin (sharedRootExampleDelineation (B := B)).count) :
    sharedRootExampleDelineation.multiplicity k i = ![1, 2] k :=
  (rfl)

/-- **Sections shared by two members.** The single section of the stack of `(X, X²)` is the graph
of `root(X, 0)` and also the graph of `root(X², 0)`. -/
theorem sectionSet_sharedRootExampleDelineation (k : Fin 2)
    (i : Fin (sharedRootExampleDelineation (B := B)).count) :
    sectionSet sharedRootExampleDelineation.root i = {z : B × ℝ |
      z.2 = (sharedRootExampleFamily k z.1).roots.toFinset.orderEmbOfFin
        (card_roots_toFinset_sharedRootExampleFamily k z.1) 0} := by
  ext z
  simp only [mem_sectionSet, sharedRootExampleDelineation_root, Set.mem_ofPred_eq,
    orderEmbOfFin_roots_toFinset_sharedRootExampleFamily, eq_comm]

/-- **A root shared by two members lies in no sector.** The height `0` is a root of both `X` and
`X²`, so the point `(x, 0)` lies in no sector of the stack of `(X, X²)`. -/
theorem mk_zero_notMem_sectorSet_sharedRootExampleDelineation (x : B)
    (j : Fin ((sharedRootExampleDelineation (B := B)).count + 1)) :
    (x, 0) ∉ sectorSet sharedRootExampleDelineation.root j := by
  rw [sharedRootExampleDelineation.mem_sectorSet_iff]
  exact fun h ↦ (h 0).1 (by simp [roots_toFinset_sharedRootExampleFamily])

/-- **The section of `(x, 0)` under either label.** The height `0` is the `0`-th distinct root of
each of `X` and `X²` over `x`, and labelling the cell of `(x, 0)` by either member gives the same
section `t = 0`. -/
theorem rootDataSet_sharedRootExampleFamily (x : B) (k : Fin 2) :
    rootDataSet sharedRootExampleFamily (x, 0) = {z : B × ℝ |
      z.2 = (sharedRootExampleFamily k z.1).roots.toFinset.orderEmbOfFin
        (card_roots_toFinset_sharedRootExampleFamily k z.1) 0} := by
  obtain ⟨hb, hE⟩ := sharedRootExampleDelineation.rootDataSet_eq_setOf_snd_eq
    (w := (x, 0)) (k := k) (a := 0)
    (by simp only [roots_toFinset_sharedRootExampleFamily, mem_singleton])
    (by simp [roots_toFinset_sharedRootExampleFamily])
  rw [hE]
  ext z
  simp only [Set.mem_ofPred_eq, orderEmbOfFin_roots_toFinset_sharedRootExampleFamily]

end SharedRoot

end TauCeti
