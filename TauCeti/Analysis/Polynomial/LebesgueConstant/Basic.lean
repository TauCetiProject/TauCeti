/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.TietzeExtension
import TauCeti.LinearAlgebra.Lagrange

/-!
# The Lebesgue function and Lebesgue constant

Given a finite family of nodes `v : ι → ℝ` indexed by `s : Finset ι`, the **Lebesgue function**
`TauCeti.lebesgueFunction s v x = ∑ i ∈ s, |(Lagrange.basis s v i).eval x|` sums the absolute
values of the Lagrange basis polynomials at `x`. Its supremum over a compact interval `[a, b]` is
the **Lebesgue constant** `TauCeti.lebesgueConstant a b s v`.

When the nodes lie in `[a, b]`, the Lebesgue constant is the operator norm of Lagrange
interpolation on `C([a, b], ℝ)` equipped with the supremum norm: every continuous function `f` has
interpolant of norm at most `Λ * ‖f‖`, and some continuous function of norm at most `1` attains the
equality `‖p_f‖ = Λ` (`TauCeti.norm_interpolate_le_and_exists_eq`). The Lebesgue function is
invariant under nondegenerate affine changes of variables (`c ≠ 0`), and the Lebesgue constant is
invariant under orientation-preserving affine changes of variables (`0 < c`).

## Main declarations

* `TauCeti.lebesgueFunction`: the Lebesgue function `x ↦ ∑ i ∈ s, |(Lagrange.basis s v i).eval x|`.
* `TauCeti.lebesgueConstant`: the Lebesgue constant `sSup (lebesgueFunction s v '' Set.Icc a b)`.
* `TauCeti.one_le_lebesgueConstant`: lower bound `1 ≤ lebesgueConstant a b s v` when an injective
  node lies in `[a, b]`.
* `TauCeti.lebesgueFunction_affine`: invariance of `lebesgueFunction` under nondegenerate (`c ≠ 0`)
  affine maps.
* `TauCeti.lebesgueConstant_affine`: invariance of `lebesgueConstant` under orientation-preserving
  (`0 < c`) affine maps.
* `TauCeti.norm_interpolate_le_lebesgueConstant_mul_norm`,
  `TauCeti.exists_norm_le_one_norm_interpolate_eq_lebesgueConstant`,
  `TauCeti.norm_interpolate_le_and_exists_eq`: the Lebesgue constant equals the operator norm of
  Lagrange interpolation on `C(Set.Icc a b, ℝ)`.

## References

* Q. Sun, *Elementary Approximation Theory*, Higher Education Press, 2011, §3.7.
* T. J. Rivlin, *An Introduction to the Approximation of Functions*, Blaisdell, 1969, Chapter 1.
* L. Brutman, *Lebesgue functions and Lebesgue constants in polynomial interpolation*, J. Inequal.
  Appl. 1 (1997), 321–343.
-/

public section

noncomputable section

open Finset Polynomial Set

namespace TauCeti

/-- The Lebesgue function of the nodes `v : ι → ℝ` on `s : Finset ι`:
`x ↦ ∑ i ∈ s, |(Lagrange.basis s v i).eval x|`. -/
def lebesgueFunction {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, |(Lagrange.basis s v i).eval x|

/-- The defining formula of `lebesgueFunction`. -/
theorem lebesgueFunction_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ) (x : ℝ) :
    lebesgueFunction s v x = ∑ i ∈ s, |(Lagrange.basis s v i).eval x| :=
  (rfl)

@[simp]
theorem lebesgueFunction_empty {ι : Type*} [DecidableEq ι] (v : ι → ℝ) (x : ℝ) :
    lebesgueFunction ∅ v x = 0 := by
  simp [lebesgueFunction_def]

@[simp]
theorem lebesgueFunction_singleton {ι : Type*} [DecidableEq ι] (i : ι) (v : ι → ℝ) (x : ℝ) :
    lebesgueFunction {i} v x = 1 := by
  simp [lebesgueFunction_def]

/-- The Lebesgue function is everywhere nonnegative. -/
theorem lebesgueFunction_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ) (x : ℝ) :
    0 ≤ lebesgueFunction s v x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The Lebesgue function is continuous on `ℝ`. -/
theorem continuous_lebesgueFunction {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ) :
    Continuous (lebesgueFunction s v) := by
  rw [funext (lebesgueFunction_def s v)]
  fun_prop

/-- At any distinct node `v i` with `i ∈ s`, the Lebesgue function equals `1`. -/
theorem lebesgueFunction_at_node {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}
    (hv : Set.InjOn v s) {i : ι} (hi : i ∈ s) :
    lebesgueFunction s v (v i) = 1 := by
  rw [lebesgueFunction_def, ← Finset.add_sum_erase _ _ hi,
    Lagrange.eval_basis_self hv hi, abs_one, add_eq_left]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hj).1 hi, abs_zero]

/-- The Lebesgue function is invariant under nondegenerate affine changes of variables. -/
theorem lebesgueFunction_affine {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ)
    {c : ℝ} (hc : c ≠ 0) (d x : ℝ) :
    lebesgueFunction s (fun j ↦ c * v j + d) (c * x + d) = lebesgueFunction s v x := by
  simp only [lebesgueFunction_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Lagrange.basis_comp_C_mul_X_add_C s v i hc d]
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

/-- The Lebesgue constant on `[a, b]`: the supremum of the Lebesgue function over `Set.Icc a b`. -/
def lebesgueConstant {ι : Type*} [DecidableEq ι] (a b : ℝ) (s : Finset ι) (v : ι → ℝ) : ℝ :=
  sSup (lebesgueFunction s v '' Icc a b)

/-- The defining formula of `lebesgueConstant`. -/
theorem lebesgueConstant_def {ι : Type*} [DecidableEq ι] (a b : ℝ) (s : Finset ι) (v : ι → ℝ) :
    lebesgueConstant a b s v = sSup (lebesgueFunction s v '' Icc a b) :=
  (rfl)

/-- The Lebesgue constant is nonnegative. -/
theorem lebesgueConstant_nonneg {ι : Type*} [DecidableEq ι] (a b : ℝ) (s : Finset ι) (v : ι → ℝ) :
    0 ≤ lebesgueConstant a b s v := by
  rw [lebesgueConstant_def]
  exact Real.sSup_nonneg <| by
    rintro _ ⟨x, -, rfl⟩
    exact lebesgueFunction_nonneg s v x

/-- When `b < a`, the interval `[a, b]` is empty and the Lebesgue constant is `0`. -/
theorem lebesgueConstant_eq_zero_of_lt {ι : Type*} [DecidableEq ι] {a b : ℝ} (h : b < a)
    (s : Finset ι) (v : ι → ℝ) :
    lebesgueConstant a b s v = 0 := by
  rw [lebesgueConstant_def, Icc_eq_empty_of_lt h, Set.image_empty, Real.sSup_empty]

@[simp]
theorem lebesgueConstant_empty {ι : Type*} [DecidableEq ι] (a b : ℝ) (v : ι → ℝ) :
    lebesgueConstant a b (∅ : Finset ι) v = 0 := by
  rcases lt_or_ge b a with h | h
  · exact lebesgueConstant_eq_zero_of_lt h ∅ v
  · rw [lebesgueConstant_def]
    have hne : (lebesgueFunction (∅ : Finset ι) v '' Icc a b).Nonempty :=
      ⟨_, a, left_mem_Icc.mpr h, rfl⟩
    refine le_antisymm (csSup_le hne ?_) ?_
    · rintro _ ⟨x, -, rfl⟩
      simp
    · exact Real.sSup_nonneg <| by rintro _ ⟨x, -, rfl⟩; simp

/-- At every point `x ∈ [a, b]`, the Lebesgue function is at most the Lebesgue constant. -/
theorem lebesgueFunction_le_lebesgueConstant {ι : Type*} [DecidableEq ι] {a b : ℝ}
    (s : Finset ι) (v : ι → ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    lebesgueFunction s v x ≤ lebesgueConstant a b s v := by
  rw [lebesgueConstant_def]
  exact le_csSup
    (isCompact_Icc.bddAbove_image (continuous_lebesgueFunction s v).continuousOn)
    ⟨x, hx, rfl⟩

/-- If `v` is injective on `s` and at least one node `v i` (`i ∈ s`) lies in `[a, b]`, then
`1 ≤ lebesgueConstant a b s v`. -/
theorem one_le_lebesgueConstant {ι : Type*} [DecidableEq ι] {a b : ℝ} {s : Finset ι}
    {v : ι → ℝ} (hv : Set.InjOn v s) {i : ι} (hi : i ∈ s) (hvi : v i ∈ Icc a b) :
    1 ≤ lebesgueConstant a b s v :=
  (lebesgueFunction_at_node hv hi).symm.trans_le (lebesgueFunction_le_lebesgueConstant s v hvi)

/-- If `lebesgueFunction s v x ≤ M` for all `x ∈ [a, b]` (with `a ≤ b`), then the Lebesgue
constant is at most `M`. -/
theorem lebesgueConstant_le {ι : Type*} [DecidableEq ι] {a b : ℝ} (hab : a ≤ b)
    (s : Finset ι) (v : ι → ℝ) {M : ℝ} (hM : ∀ x ∈ Icc a b, lebesgueFunction s v x ≤ M) :
    lebesgueConstant a b s v ≤ M := by
  rw [lebesgueConstant_def]
  refine csSup_le ⟨_, a, left_mem_Icc.mpr hab, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- For a single node on a nonempty interval `[a, b]` (`a ≤ b`), the Lebesgue constant is `1`. -/
theorem lebesgueConstant_singleton {ι : Type*} [DecidableEq ι] {a b : ℝ} (hab : a ≤ b)
    (i : ι) (v : ι → ℝ) :
    lebesgueConstant a b {i} v = 1 :=
  le_antisymm (lebesgueConstant_le hab _ _ fun x _ ↦ by simp)
    ((lebesgueFunction_singleton i v a).symm.trans_le
      (lebesgueFunction_le_lebesgueConstant {i} v (Set.left_mem_Icc.mpr hab)))

/-- The Lebesgue constant is invariant under orientation-preserving affine transformations of the
nodes and interval. -/
theorem lebesgueConstant_affine {ι : Type*} [DecidableEq ι] (a b : ℝ) (s : Finset ι) (v : ι → ℝ)
    {c : ℝ} (hc : 0 < c) (d : ℝ) :
    lebesgueConstant (c * a + d) (c * b + d) s (fun j ↦ c * v j + d) =
      lebesgueConstant a b s v := by
  rw [lebesgueConstant_def, lebesgueConstant_def]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(x - d) / c, ?_, ?_⟩
    · refine ⟨?_, ?_⟩ <;> [rw [le_div_iff₀ hc]; rw [div_le_iff₀ hc]] <;> linarith [hx.1, hx.2]
    · have hx' : c * ((x - d) / c) + d = x := by field_simp; ring
      rw [← lebesgueFunction_affine s v hc.ne' d ((x - d) / c), hx']
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c * x + d, ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, ?_⟩
    exact lebesgueFunction_affine s v hc.ne' d x

/-- Upper bound for the operator norm of Lagrange interpolation on `C([a, b], ℝ)` in terms of the
Lebesgue constant. -/
theorem norm_interpolate_le_lebesgueConstant_mul_norm {a b : ℝ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → Icc a b) (f : C(Icc a b, ℝ)) :
    ‖(Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
        (Icc a b)‖ ≤ lebesgueConstant a b s (fun i ↦ (v i : ℝ)) * ‖f‖ := by
  refine (ContinuousMap.norm_le _
    (mul_nonneg (lebesgueConstant_nonneg a b s _) (norm_nonneg f))).mpr fun x ↦ ?_
  simp only [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
    Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Real.norm_eq_abs]
  calc |∑ i ∈ s, f (v i) * (Lagrange.basis s (fun i ↦ (v i : ℝ)) i).eval (x : ℝ)|
      ≤ ∑ i ∈ s, |f (v i) * (Lagrange.basis s (fun i ↦ (v i : ℝ)) i).eval (x : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, |f (v i)| * |(Lagrange.basis s (fun i ↦ (v i : ℝ)) i).eval (x : ℝ)| := by
        simp_rw [abs_mul]
    _ ≤ ∑ i ∈ s, ‖f‖ * |(Lagrange.basis s (fun i ↦ (v i : ℝ)) i).eval (x : ℝ)| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (v i))
          (abs_nonneg _)
    _ = ‖f‖ * lebesgueFunction s (fun i ↦ (v i : ℝ)) (x : ℝ) := by
        rw [← Finset.mul_sum, lebesgueFunction_def]
    _ ≤ ‖f‖ * lebesgueConstant a b s (fun i ↦ (v i : ℝ)) :=
        mul_le_mul_of_nonneg_left (lebesgueFunction_le_lebesgueConstant s _ x.property)
          (norm_nonneg f)
    _ = lebesgueConstant a b s (fun i ↦ (v i : ℝ)) * ‖f‖ := mul_comm _ _

/-- Fiber identity: if `f` agrees on each node fiber with the sign of the fiber sum of basis
polynomials at `x₀`, then `∑ i ∈ s, f (v i) * ℓᵢ(x₀) = lebesgueFunction s v x₀`. -/
private lemma sum_mul_eval_basis_eq_lebesgueFunction {a b : ℝ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → Icc a b) (x₀ : ℝ) (f : C(Icc a b, ℝ))
    (hfval : ∀ i ∈ s, f (v i) =
      if 0 ≤ ∑ j ∈ {j ∈ s | v j = v i}, (Lagrange.basis s (fun k ↦ (v k : ℝ)) j).eval x₀
      then 1 else -1) :
    ∑ i ∈ s, f (v i) * (Lagrange.basis s (fun k ↦ (v k : ℝ)) i).eval x₀ =
      lebesgueFunction s (fun k ↦ (v k : ℝ)) x₀ := by
  rw [lebesgueFunction_def]
  have hsum₁ : ∑ i ∈ s, f (v i) * (Lagrange.basis s (fun k ↦ (v k : ℝ)) i).eval x₀ =
      ∑ y ∈ s.image v,
        ∑ i ∈ {i ∈ s | v i = y}, f (v i) * (Lagrange.basis s (fun k ↦ (v k : ℝ)) i).eval x₀ :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem v hi) _).symm
  have hsum₂ : ∑ i ∈ s, |(Lagrange.basis s (fun k ↦ (v k : ℝ)) i).eval x₀| =
      ∑ y ∈ s.image v,
        ∑ i ∈ {i ∈ s | v i = y}, |(Lagrange.basis s (fun k ↦ (v k : ℝ)) i).eval x₀| :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem v hi) _).symm
  rw [hsum₁, hsum₂]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  set fib := {i ∈ s | v i = y} with hfib
  let σy : ℝ := if 0 ≤ ∑ j ∈ fib, (Lagrange.basis s (fun k ↦ (v k : ℝ)) j).eval x₀ then 1 else -1
  have hσy : ∀ i ∈ fib, f (v i) = σy := fun i hi ↦ by
    obtain ⟨his, hvy⟩ := Finset.mem_filter.mp hi
    rw [hfval i his]
    simp only [σy, hfib, hvy]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hσy i hi], ← Finset.mul_sum]
  by_cases hcard : fib.card ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0]; simp
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
      rw [hi, Finset.sum_singleton, Finset.sum_singleton]
      dsimp only [σy]
      rw [hi, Finset.sum_singleton]
      split_ifs with hpos
      · rw [one_mul, abs_of_nonneg hpos]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hpos)]
  · have hcard2 : 1 < fib.card := lt_of_not_ge hcard
    have hzero : ∀ i ∈ fib, (Lagrange.basis s (fun k ↦ (v k : ℝ)) i).eval x₀ = 0 := by
      intro i hi
      obtain ⟨j, hj, hij⟩ := Finset.exists_mem_ne hcard2 i
      have hjs := (Finset.mem_filter.mp hj).1
      have hveq : (v i : ℝ) = (v j : ℝ) := congrArg Subtype.val
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      rw [Lagrange.basis_eq_zero_of_ne_of_eq hjs hij.symm hveq, eval_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero, Finset.sum_eq_zero fun i hi ↦ by
      rw [hzero i hi, abs_zero]]

/-- Tietze extension of the fiber sign function at `x₀` to `C(Icc a b, ℝ)` with norm at most `1`. -/
private lemma exists_sign_extension_Icc {a b : ℝ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → Icc a b) (x₀ : ℝ) :
    ∃ f : C(Icc a b, ℝ), ‖f‖ ≤ 1 ∧ ∀ i ∈ s,
      f (v i) =
        if 0 ≤ ∑ j ∈ {j ∈ s | v j = v i}, (Lagrange.basis s (fun k ↦ (v k : ℝ)) j).eval x₀
        then 1 else -1 := by
  let T : Set (Icc a b) := ↑(s.image v)
  have hTclosed : IsClosed T := (s.image v).finite_toSet.isClosed
  let σ : T → ℝ := fun y ↦
    if 0 ≤ ∑ j ∈ {j ∈ s | v j = y.val}, (Lagrange.basis s (fun k ↦ (v k : ℝ)) j).eval x₀
    then 1 else -1
  have : Finite T := (s.image v).finite_toSet
  let σbcf : BoundedContinuousFunction T ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨σ, continuous_of_discreteTopology⟩
  obtain ⟨g, hgmem, hgext⟩ :=
    BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding
      σbcf (a := -1) (b := 1) (fun y ↦ by
        simp only [σbcf, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, σ]
        split_ifs <;> norm_num) (by norm_num) hTclosed.isClosedEmbedding_subtypeVal
  refine ⟨g.toContinuousMap, (ContinuousMap.norm_le g.toContinuousMap zero_le_one).mpr fun y ↦ ?_,
    fun i hi ↦ ?_⟩
  · simpa [Real.norm_eq_abs, abs_le] using hgmem y
  · have hcomp := congrFun hgext ⟨v i, Finset.mem_coe.mpr (Finset.mem_image_of_mem v hi)⟩
    simpa [σbcf, σ] using hcomp

/-- Attainment of the Lebesgue constant as the norm of a Lagrange interpolant of a continuous
function of norm at most `1`. -/
theorem exists_norm_le_one_norm_interpolate_eq_lebesgueConstant {a b : ℝ} {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (v : ι → Icc a b) :
    ∃ f : C(Icc a b, ℝ), ‖f‖ ≤ 1 ∧
      ‖(Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
          (Icc a b)‖ = lebesgueConstant a b s (fun i ↦ (v i : ℝ)) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, _⟩
  · refine ⟨0, by simp, ?_⟩
    rw [Lagrange.interpolate_empty, lebesgueConstant_empty, norm_eq_zero]
    ext; simp
  have hne : (Icc a b).Nonempty := ⟨(v i₀ : ℝ), (v i₀).property⟩
  obtain ⟨x₀, hx₀, hx₀max⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_lebesgueFunction s (fun i ↦ (v i : ℝ))).continuousOn
  have hΛ : lebesgueFunction s (fun i ↦ (v i : ℝ)) x₀ =
      lebesgueConstant a b s (fun i ↦ (v i : ℝ)) :=
    le_antisymm (lebesgueFunction_le_lebesgueConstant s _ hx₀)
      (lebesgueConstant_le (hne.elim fun _ h ↦ h.1.trans h.2) s _ fun x hx ↦ hx₀max hx)
  obtain ⟨f, hfnorm, hfval⟩ := exists_sign_extension_Icc s v x₀
  refine ⟨f, hfnorm, le_antisymm ?_ ?_⟩
  · exact (norm_interpolate_le_lebesgueConstant_mul_norm s v f).trans
      (mul_le_of_le_one_right (lebesgueConstant_nonneg a b s _) hfnorm)
  · have hval : (Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).eval x₀ =
        lebesgueConstant a b s (fun i ↦ (v i : ℝ)) := by
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      simp_rw [eval_mul, eval_C]
      rw [sum_mul_eval_basis_eq_lebesgueFunction s v x₀ f hfval, hΛ]
    have hnorm_ge : |(Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).eval x₀| ≤
        ‖(Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
            (Icc a b)‖ := by
      simpa [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Real.norm_eq_abs]
        using ContinuousMap.norm_coe_le_norm
          ((Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
            (Icc a b))
          ⟨x₀, hx₀⟩
    calc lebesgueConstant a b s (fun i ↦ (v i : ℝ))
        = |(Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).eval x₀| := by
          rw [hval, abs_of_nonneg (lebesgueConstant_nonneg a b s _)]
      _ ≤ _ := hnorm_ge

/-- **Operator norm characterization of the Lebesgue constant.** Interpolation at nodes `v i` in
`[a, b]` multiplies supremum norms on `C([a, b], ℝ)` by at most `Λ = lebesgueConstant a b s v`,
and there exists `f : C([a, b], ℝ)` with `‖f‖ ≤ 1` whose interpolant has norm equal to `Λ`. -/
theorem norm_interpolate_le_and_exists_eq {a b : ℝ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → Icc a b) :
    (∀ f : C(Icc a b, ℝ),
      ‖(Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
          (Icc a b)‖ ≤ lebesgueConstant a b s (fun i ↦ (v i : ℝ)) * ‖f‖) ∧
    ∃ f : C(Icc a b, ℝ), ‖f‖ ≤ 1 ∧
      ‖(Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
          (Icc a b)‖ = lebesgueConstant a b s (fun i ↦ (v i : ℝ)) :=
  ⟨norm_interpolate_le_lebesgueConstant_mul_norm s v,
    exists_norm_le_one_norm_interpolate_eq_lebesgueConstant s v⟩

end TauCeti
