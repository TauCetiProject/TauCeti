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
equality `‖p_f‖ = Λ` (`TauCeti.norm_interpolate_le_and_exists_eq`). Both the Lebesgue function and
the Lebesgue constant are invariant under nondegenerate affine changes of variables.

## Main declarations

* `TauCeti.lebesgueFunction`: the Lebesgue function `x ↦ ∑ i ∈ s, |(Lagrange.basis s v i).eval x|`.
* `TauCeti.lebesgueConstant`: the Lebesgue constant `sSup (lebesgueFunction s v '' Set.Icc a b)`.
* `TauCeti.lebesgueFunction_affine`, `TauCeti.lebesgueConstant_affine`: invariance under affine
  transformations of the nodes and interval.
* `TauCeti.norm_interpolate_le_and_exists_eq`: the Lebesgue constant equals the operator norm of
  Lagrange interpolation on `C(Set.Icc a b, ℝ)`.

## References

* L. N. Trefethen and J. A. C. Weideman, *Two results on polynomial interpolation in equally spaced
  points*, J. Approx. Theory 65 (1991), 247–260.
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
theorem lebesgueConstant_of_lt {ι : Type*} [DecidableEq ι] {a b : ℝ} (h : b < a)
    (s : Finset ι) (v : ι → ℝ) :
    lebesgueConstant a b s v = 0 := by
  rw [lebesgueConstant_def, Icc_eq_empty_of_lt h, Set.image_empty, Real.sSup_empty]

@[simp]
theorem lebesgueConstant_empty {ι : Type*} [DecidableEq ι] (a b : ℝ) (v : ι → ℝ) :
    lebesgueConstant a b (∅ : Finset ι) v = 0 := by
  rcases lt_or_ge b a with h | h
  · exact lebesgueConstant_of_lt h ∅ v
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

/-- If `lebesgueFunction s v x ≤ M` for all `x ∈ [a, b]` (with `a ≤ b`), then the Lebesgue
constant is at most `M`. -/
theorem lebesgueConstant_le {ι : Type*} [DecidableEq ι] {a b : ℝ} (hab : a ≤ b)
    (s : Finset ι) (v : ι → ℝ) {M : ℝ} (hM : ∀ x ∈ Icc a b, lebesgueFunction s v x ≤ M) :
    lebesgueConstant a b s v ≤ M := by
  rw [lebesgueConstant_def]
  refine csSup_le ⟨_, a, left_mem_Icc.mpr hab, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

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
          (Icc a b)‖ = lebesgueConstant a b s (fun i ↦ (v i : ℝ)) := by
  have hle : ∀ f : C(Icc a b, ℝ),
      ‖(Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
          (Icc a b)‖ ≤ lebesgueConstant a b s (fun i ↦ (v i : ℝ)) * ‖f‖ := by
    intro f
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
  refine ⟨hle, ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, _⟩
  · refine ⟨0, by simp, ?_⟩
    rw [Lagrange.interpolate_empty, lebesgueConstant_empty, norm_eq_zero]
    ext; simp
  -- `[a, b]` is nonempty because `v i₀ ∈ [a, b]`.
  have hne : (Icc a b).Nonempty := ⟨(v i₀ : ℝ), (v i₀).property⟩
  obtain ⟨x₀, hx₀, hx₀max⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_lebesgueFunction s (fun i ↦ (v i : ℝ))).continuousOn
  have hΛ : lebesgueFunction s (fun i ↦ (v i : ℝ)) x₀ =
      lebesgueConstant a b s (fun i ↦ (v i : ℝ)) :=
    le_antisymm (lebesgueFunction_le_lebesgueConstant s _ hx₀)
      (lebesgueConstant_le (hne.elim fun _ h ↦ h.1.trans h.2) s _ fun x hx ↦ hx₀max hx)
  -- Define sign choices on the finite closed set of node points in `[a, b]`.
  let T : Set (Icc a b) := ↑(s.image v)
  have hTclosed : IsClosed T := (s.image v).finite_toSet.isClosed
  let σ : T → ℝ := fun y ↦
    if 0 ≤ ∑ i ∈ s with v i = y.val, (Lagrange.basis s (fun i ↦ (v i : ℝ)) i).eval x₀ then 1 else -1
  have : Finite T := (s.image v).finite_toSet
  let σbcf : BoundedContinuousFunction T ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨σ, continuous_of_discreteTopology⟩
  obtain ⟨g, hgmem, hgext⟩ :=
    BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding
      σbcf (a := -1) (b := 1) (fun y ↦ by
        change σ y ∈ Icc (-1 : ℝ) 1
        dsimp only [σ]
        split_ifs <;> norm_num) (by norm_num) hTclosed.isClosedEmbedding_subtypeVal
  let f : C(Icc a b, ℝ) := g.toContinuousMap
  have hfnorm : ‖f‖ ≤ 1 := by
    refine (ContinuousMap.norm_le f zero_le_one).mpr fun y ↦ ?_
    simpa [f, Real.norm_eq_abs, abs_le] using hgmem y
  refine ⟨f, hfnorm, le_antisymm ?_ ?_⟩
  · exact (hle f).trans (mul_le_of_le_one_right (lebesgueConstant_nonneg a b s _) hfnorm)
  · have hfval (i : ι) (hi : i ∈ s) :
        f (v i) = σ ⟨v i, Finset.mem_coe.mpr (Finset.mem_image_of_mem v hi)⟩ := by
      have hcomp := congrFun hgext ⟨v i, Finset.mem_coe.mpr (Finset.mem_image_of_mem v hi)⟩
      simpa [f, σbcf] using hcomp
    have hval : (Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).eval x₀ =
        lebesgueConstant a b s (fun i ↦ (v i : ℝ)) := by
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      simp_rw [eval_mul, eval_C]
      rw [← hΛ, lebesgueFunction_def]
      have hsum₁ : ∑ i ∈ s, f (v i) * (Lagrange.basis s (fun i ↦ (v i : ℝ)) i).eval x₀ =
          ∑ y ∈ s.image v,
            ∑ i ∈ s with v i = y, f (v i) * (Lagrange.basis s (fun i ↦ (v i : ℝ)) i).eval x₀ := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem v hi) _
      have hsum₂ : ∑ i ∈ s, |(Lagrange.basis s (fun i ↦ (v i : ℝ)) i).eval x₀| =
          ∑ y ∈ s.image v,
            ∑ i ∈ s with v i = y, |(Lagrange.basis s (fun i ↦ (v i : ℝ)) i).eval x₀| := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem v hi) _
      rw [hsum₁, hsum₂]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hσy : ∀ i ∈ s.filter (fun i ↦ v i = y),
          f (v i) = σ ⟨y, Finset.mem_coe.mpr hy⟩ := by
        intro i hi
        obtain ⟨his, hvy⟩ := Finset.mem_filter.mp hi
        rw [hfval i his]
        congr 1
        exact Subtype.ext hvy
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hσy i hi], ← Finset.mul_sum]
      set fib := s.filter (fun i ↦ v i = y)
      by_cases hcard : fib.card ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
        · rw [Finset.card_eq_zero.mp hc0]; simp
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
          rw [hi, Finset.sum_singleton, Finset.sum_singleton]
          dsimp only [σ]
          rw [show {j ∈ s | v j = y} = {i} from hi, Finset.sum_singleton]
          split_ifs with hpos
          · rw [one_mul, abs_of_nonneg hpos]
          · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hpos)]
      · have hcard2 : 1 < fib.card := lt_of_not_ge hcard
        have hzero : ∀ i ∈ fib, (Lagrange.basis s (fun j ↦ (v j : ℝ)) i).eval x₀ = 0 := by
          intro i hi
          obtain ⟨j, hj, hij⟩ := Finset.exists_mem_ne hcard2 i
          have hjs := (Finset.mem_filter.mp hj).1
          have hveq : (v i : ℝ) = (v j : ℝ) := by
            rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
          rw [Lagrange.basis_eq_zero_of_ne_of_eq hjs hij.symm hveq, eval_zero]
        rw [Finset.sum_eq_zero hzero, mul_zero, Finset.sum_eq_zero fun i hi ↦ by
          rw [hzero i hi, abs_zero]]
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

end TauCeti
