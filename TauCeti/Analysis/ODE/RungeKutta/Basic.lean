/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Module.Torsion.Field
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Butcher tableaux and the stage equations of Runge–Kutta methods

A Runge–Kutta method with `s` stages for the differential equation `y' = f(t, y)` is given by its
Butcher tableau `(A, b, c)`, with `A` an `s × s` real matrix and `b`, `c` real vectors. One step
of size `h` from `(t, y)` first solves the stage equations

  `k i = f (t + c i * h) (y + h • ∑ j, A i j • k j)`, for every stage `i`,

for the stage vector `k : Fin s → E`, and then moves to `y + h • ∑ i, b i • k i`. The method is a
one-step method with increment function `(t, y, h) ↦ ∑ i, b i • k i`.

The stage equations are a fixed-point problem, which need not have a solution, nor a unique one.
The increment function is defined with the stage vector when it exists and is unique, and with
the junk value `0` otherwise. For an explicit tableau, one whose matrix `A` is strictly lower
triangular, the stage equations are solved stage by stage, so their solution always exists and
is unique, with no hypothesis on `f`.

## Main declarations

* `TauCeti.ButcherTableau s`: a Butcher tableau with `s` stages.
* `TauCeti.ButcherTableau.IsExplicit`: the matrix `A` is strictly lower triangular.
* `TauCeti.ButcherTableau.stageMap`: the map whose fixed points solve the stage equations.
* `TauCeti.ButcherTableau.IsStage`: `k` solves the stage equations.
* `TauCeti.ButcherTableau.stages`: the unique solution of the stage equations, or `0`.
* `TauCeti.ButcherTableau.increment`: the increment function `∑ i, b i • stages i`.

## Main results

* `TauCeti.ButcherTableau.existsUnique_isStage_of_isExplicit`: an explicit tableau has exactly
  one stage vector, for every field, point and step.
* `TauCeti.ButcherTableau.IsExplicit.pow_eq_zero`: the matrix of an explicit tableau with `s`
  stages satisfies `A ^ s = 0`.
* `TauCeti.ButcherTableau.isStage_autonomous_iff`: under `c i = ∑ j, A i j`, the stages of the
  autonomous system `(t, y)' = (1, f(t, y))` are the vectors `(1, k i)` with `k` a stage vector of
  `y' = f(t, y)`.
* `TauCeti.ButcherTableau.isStage_neg_comp_neg_iff`,
  `TauCeti.ButcherTableau.increment_neg_comp_neg`: time reversal; the stage vectors and the
  increment of the reversed field `(r, v) ↦ -f (-r) v` with step `h` are the negatives of those of
  `f` with step `-h`.
* `TauCeti.ButcherTableau.isStage_map_iff`, `TauCeti.ButcherTableau.increment_map`: Runge–Kutta
  methods commute with linear changes of variables; a linear equivalence that takes one field to
  another takes the stage vectors and the increments of the first to those of the second.
* `TauCeti.ButcherTableau.isStage_iff_of_isExplicit`: for an explicit tableau the stage equations
  only involve earlier stages.
* `TauCeti.ButcherTableau.IsExplicit.stages_eq_stageMap_iterate`: for an explicit tableau with
  `s` stages the stage vector is the `s`-th iterate of `stageMap` from any starting vector.
* `TauCeti.ButcherTableau.IsExplicit.pow_apply_eq_zero`,
  `TauCeti.ButcherTableau.IsExplicit.vecMul_pow_apply_eq_zero` and
  `TauCeti.ButcherTableau.IsExplicit.mulVec_apply_eq_zero`: the zero entries of the powers of the
  matrix of an explicit tableau and of their products with vectors.
* `TauCeti.ButcherTableau.isStage_zero_right_iff` and
  `TauCeti.ButcherTableau.increment_zero_right`: at step `0` the unique stage vector is constant,
  equal to `f t y`, and the increment is `(∑ i, b i) • f t y`.
* `TauCeti.ButcherTableau.forall_increment_zero_right_eq_iff`: the method is consistent with `f`
  exactly when `∑ i, b i = 1` or `f = 0`.
* `TauCeti.ButcherTableau.continuous_increment_of_isExplicit`: for an explicit tableau and a
  jointly continuous field the increment function is jointly continuous.

## References

* J. C. Butcher, *Runge–Kutta methods*, Scholarpedia **2**(9):3147, 2007, section
  Runge-Kutta methods.
* J. M. Sanz-Serna, *Symplectic Runge–Kutta schemes for adjoint equations, automatic
  differentiation, optimal control and more*, arXiv:1503.04021, 2015, (2.4)–(2.6).
* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959, 2024,
  Definition 2.13.
-/

public section

open Function
open scoped Matrix

namespace TauCeti

/-- A **Butcher tableau** with `s` stages: the Runge–Kutta matrix `A`, the weights `b` and the
nodes `c`. -/
@[ext]
structure ButcherTableau (s : ℕ) where
  /-- The Runge–Kutta matrix. -/
  A : Matrix (Fin s) (Fin s) ℝ
  /-- The weights. -/
  b : Fin s → ℝ
  /-- The nodes. -/
  c : Fin s → ℝ

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A tableau is **explicit** when its matrix `A` is strictly lower triangular: `A i j = 0`
whenever `i ≤ j`. -/
def IsExplicit : Prop := ∀ i j, i ≤ j → T.A i j = 0

variable {T} in
theorem isExplicit_iff : T.IsExplicit ↔ ∀ i j, i ≤ j → T.A i j = 0 := Iff.rfl

/-- The **stage map** of the tableau for the field `f` at time `t`, point `y` and step `h`: it
sends `k` to `i ↦ f (t + c i * h) (y + h • ∑ j, A i j • k j)`. Its fixed points are the solutions
of the stage equations. -/
def stageMap (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) (k : Fin s → E) : Fin s → E :=
  fun i ↦ f (t + T.c i * h) (y + h • ∑ j, T.A i j • k j)

@[simp]
theorem stageMap_apply (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) (k : Fin s → E) (i : Fin s) :
    T.stageMap f t y h k i = f (t + T.c i * h) (y + h • ∑ j, T.A i j • k j) := (rfl)

/-- `k` is a **stage vector**: it solves the stage equations
`k i = f (t + c i * h) (y + h • ∑ j, A i j • k j)` for every stage `i`. -/
def IsStage (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) (k : Fin s → E) : Prop :=
  ∀ i, k i = f (t + T.c i * h) (y + h • ∑ j, T.A i j • k j)

variable {T} {f : ℝ → E → E} {t : ℝ} {y : E} {h : ℝ} {k : Fin s → E}

theorem isStage_iff :
    T.IsStage f t y h k ↔ ∀ i, k i = f (t + T.c i * h) (y + h • ∑ j, T.A i j • k j) := Iff.rfl

/-- **The stages of the autonomous form.** Under the row-sum condition `c i = ∑ j, A i j`, the
vectors `(1, k i)` solve the stage equations of the autonomous system `(t, y)' = (1, f(t, y))` from
`(t, y)` exactly when the `k i` solve those of `y' = f(t, y)`. -/
theorem isStage_autonomous_iff (hc : ∀ i, T.c i = ∑ j, T.A i j) {t' : ℝ} :
    T.IsStage (fun _ z ↦ ((1 : ℝ), uncurry f z)) t' (t, y) h (fun i ↦ ((1 : ℝ), k i)) ↔
      T.IsStage f t y h k := by
  have hz (i : Fin s) : (t, y) + h • ∑ j, T.A i j • ((1 : ℝ), k j) =
      (t + T.c i * h, y + h • ∑ j, T.A i j • k j) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, hc i, mul_comm]
  simp only [isStage_iff, hz, uncurry_apply_pair, Prod.mk.injEq, true_and]

/-- The stage vectors are the fixed points of the stage map. -/
theorem isStage_iff_isFixedPt : T.IsStage f t y h k ↔ IsFixedPt (T.stageMap f t y h) k := by
  rw [isStage_iff, IsFixedPt, funext_iff]
  exact forall_congr' fun _ ↦ eq_comm

variable (T f t y h) in
/-- The **stage vector** of the tableau for the field `f` at time `t`, point `y` and step `h`:
the solution of the stage equations if there is exactly one, and `0` otherwise. -/
noncomputable def stages : Fin s → E := by
  classical exact if hk : ∃! k, T.IsStage f t y h k then hk.choose else 0

/-- If the stage equations have exactly one solution, `stages` is a solution. -/
theorem isStage_stages (hk : ∃! k, T.IsStage f t y h k) : T.IsStage f t y h (T.stages f t y h) := by
  rw [stages, dite_eq_left hk]
  exact hk.choose_spec.1

/-- A stage vector is equal to `stages` as soon as it is the only stage vector. -/
theorem stages_eq_of_isStage (hk : T.IsStage f t y h k)
    (huniq : ∀ k', T.IsStage f t y h k' → k' = k) : T.stages f t y h = k :=
  huniq _ (isStage_stages ⟨k, hk, huniq⟩)

/-- If the stage equations do not have exactly one solution, `stages` takes the junk value `0`.
-/
theorem stages_of_not_existsUnique (hk : ¬∃! k, T.IsStage f t y h k) : T.stages f t y h = 0 := by
  rw [stages, dite_eq_right hk]

variable (T f t y h) in
/-- The **increment function** `∑ i, b i • k i` of the Runge–Kutta method of the tableau, where
`k` is the stage vector `stages`. One step of the method from `(t, y)` with step `h` leads to
`y + h • T.increment f t y h`. -/
noncomputable def increment : E := ∑ i, T.b i • T.stages f t y h i

variable (T f t y h) in
theorem increment_def : T.increment f t y h = ∑ i, T.b i • T.stages f t y h i := (rfl)

/-! ### Time reversal -/

/-- **Time reversal of the stage equations.** If `v` solves `v' = f(r, v)`, then `r ↦ v (-r)`
solves `w' = -f(-r, w)`. The stage vectors of the reversed field from `(t, y)` with step `h` are
the negatives of the stage vectors of `f` from `(-t, y)` with step `-h`. -/
theorem isStage_neg_comp_neg_iff :
    T.IsStage (fun r v ↦ -f (-r) v) t y h k ↔ T.IsStage f (-t) y (-h) (-k) := by
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, neg_smul, neg_neg,
    show -t + T.c i * -h = -(t + T.c i * h) by ring]
  exact neg_eq_iff_eq_neg.symm

/-- **Time reversal of the stage vector.** The stage vector of the reversed field
`(r, v) ↦ -f (-r) v` from `(t, y)` with step `h` is the negative of the stage vector of `f` from
`(-t, y)` with step `-h`, junk values included. -/
theorem stages_neg_comp_neg :
    T.stages (fun r v ↦ -f (-r) v) t y h = -T.stages f (-t) y (-h) := by
  by_cases hk : ∃! k, T.IsStage f (-t) y (-h) k
  · have hk' : T.IsStage f (-t) y (-h) (-(-T.stages f (-t) y (-h))) := by
      rw [neg_neg]
      exact isStage_stages hk
    refine stages_eq_of_isStage (isStage_neg_comp_neg_iff.2 hk') fun k' hk' ↦ ?_
    rw [← neg_neg k', hk.unique (isStage_neg_comp_neg_iff.1 hk') (isStage_stages hk)]
  · rw [stages_of_not_existsUnique hk, neg_zero, stages_of_not_existsUnique]
    rintro ⟨k, hk', huniq⟩
    refine hk ⟨-k, isStage_neg_comp_neg_iff.1 hk', fun k'' hk'' ↦ ?_⟩
    rw [← neg_neg k'', huniq (-k'') (isStage_neg_comp_neg_iff.2 (by rwa [neg_neg]))]

/-- **Time reversal of the increment function.** The increment of the reversed field
`(r, v) ↦ -f (-r) v` at `(t, y)` with step `h` is the negative of the increment of `f` at `(-t, y)`
with step `-h`: one step of size `h` for the reversed field is one step of size `-h` for `f`. -/
theorem increment_neg_comp_neg :
    T.increment (fun r v ↦ -f (-r) v) t y h = -T.increment f (-t) y (-h) := by
  simp only [increment_def, stages_neg_comp_neg, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

/-! ### Linear changes of variables -/

section LinearMap

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {g : ℝ → F → F}

/-- **Stage vectors under a linear map.** If the linear map `L` takes the field `f` to the field
`g`, that is `L (f r x) = g r (L x)`, then it takes the stage vectors of `f` from `y` to stage
vectors of `g` from `L y`. -/
theorem IsStage.map (hk : T.IsStage f t y h k) (L : E →ₗ[ℝ] F)
    (hL : ∀ r x, L (f r x) = g r (L x)) : T.IsStage g t (L y) h fun i ↦ L (k i) := by
  refine isStage_iff.2 fun i ↦ ?_
  conv_lhs => rw [isStage_iff.1 hk i, hL]
  simp only [map_add, map_smul, map_sum]

/-- **The stage equations in new coordinates.** If the linear equivalence `e` takes the field `f`
to the field `g`, then `k` is a stage vector of `f` from `y` exactly when `i ↦ e (k i)` is one of
`g` from `e y`. -/
theorem isStage_map_iff (e : E ≃ₗ[ℝ] F) (he : ∀ r x, e (f r x) = g r (e x)) :
    T.IsStage g t (e y) h (fun i ↦ e (k i)) ↔ T.IsStage f t y h k := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk.map e.toLinearMap he⟩
  simpa using hk.map (g := f) e.symm.toLinearMap fun r x ↦ by
    simp [e.symm_apply_eq, he]

/-- The stage vector in new coordinates, junk values included: if the linear equivalence `e` takes
the field `f` to the field `g`, it takes the stages of `f` from `y` to those of `g` from `e y`. -/
theorem stages_map (e : E ≃ₗ[ℝ] F) (he : ∀ r x, e (f r x) = g r (e x)) (i : Fin s) :
    T.stages g t (e y) h i = e (T.stages f t y h i) := by
  have hsymm (k' : Fin s → F) :
      T.IsStage g t (e y) h k' ↔ T.IsStage f t y h fun i ↦ e.symm (k' i) := by
    simpa using isStage_map_iff (T := T) (t := t) (y := y) (h := h) (k := fun i ↦ e.symm (k' i))
      e he
  by_cases hk : ∃! k, T.IsStage f t y h k
  · refine congrFun (stages_eq_of_isStage (k := fun i ↦ e (T.stages f t y h i))
      ((isStage_map_iff e he).2 (isStage_stages hk)) fun k' hk' ↦ funext fun j ↦ ?_) i
    rw [← e.symm_apply_eq]
    exact congrFun (hk.unique ((hsymm k').1 hk') (isStage_stages hk)) j
  · rw [stages_of_not_existsUnique hk, stages_of_not_existsUnique, Pi.zero_apply, Pi.zero_apply,
      map_zero]
    rintro ⟨k', hk', huniq⟩
    refine hk ⟨_, (hsymm k').1 hk', fun k hk ↦ funext fun j ↦ ?_⟩
    rw [e.eq_symm_apply, ← huniq _ ((isStage_map_iff e he).2 hk)]

/-- **Runge–Kutta methods commute with linear changes of variables.** If the linear equivalence
`e` takes the field `f` to the field `g`, that is `e (f r x) = g r (e x)`, then it takes the
increment of `f` at `y` to that of `g` at `e y`. -/
theorem increment_map (e : E ≃ₗ[ℝ] F) (he : ∀ r x, e (f r x) = g r (e x)) :
    T.increment g t (e y) h = e (T.increment f t y h) := by
  simp only [increment_def, stages_map e he, map_sum, map_smul]

end LinearMap

/-! ### Explicit tableaux -/

/-- For an explicit tableau only the earlier stages enter row `i` of the stage equations. -/
theorem IsExplicit.sum_eq_sum_Iio (hT : T.IsExplicit) (i : Fin s) (v : Fin s → E) :
    ∑ j, T.A i j • v j = ∑ j ∈ Finset.Iio i, T.A i j • v j := by
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [hT i j (not_lt.mp (by simpa using hj)), zero_smul]

/-- The matrix `A` of an explicit tableau with `s` stages is nilpotent: `A ^ s = 0`. -/
theorem IsExplicit.pow_eq_zero (hT : T.IsExplicit) : T.A ^ s = 0 := by
  simpa [Fintype.card_fin] using Matrix.pow_card_eq_zero_of_apply_eq_zero_of_le
    (b := OrderDual.toDual) fun i j hij ↦
      isExplicit_iff.mp hT i j (OrderDual.toDual_le_toDual.mp hij)

/-- For an explicit tableau `(A ^ k) i j = 0` unless stage `j` precedes stage `i` by at least `k`
places. -/
theorem IsExplicit.pow_apply_eq_zero (hT : T.IsExplicit) {k : ℕ} {i j : Fin s}
    (h : (i : ℕ) < j + k) : (T.A ^ k) i j = 0 := by
  rw [← Matrix.transpose_apply (T.A ^ k), Matrix.transpose_pow]
  exact Matrix.pow_apply_eq_zero_of_isUpperTriangular_of_diag_eq_zero
    (fun a b hba ↦ hT b a (le_of_lt hba)) (fun a ↦ hT a a le_rfl) k j i h

/-- For an explicit tableau with `s` stages the row `x A ^ k` vanishes at the last `k` stages, for
every row vector `x`. -/
theorem IsExplicit.vecMul_pow_apply_eq_zero (hT : T.IsExplicit) (x : Fin s → ℝ) {k : ℕ}
    {j : Fin s} (h : s ≤ j + k) : (x ᵥ* T.A ^ k) j = 0 := by
  rw [Matrix.vecMul_apply_eq_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hT.pow_apply_eq_zero (by omega), mul_zero]

/-- For an explicit tableau `A v` vanishes at the first `k + 1` stages if `v` vanishes at the first
`k` stages. -/
theorem IsExplicit.mulVec_apply_eq_zero (hT : T.IsExplicit) {k : ℕ} {v : Fin s → ℝ}
    (hv : ∀ j : Fin s, (j : ℕ) < k → v j = 0) {i : Fin s} (hi : (i : ℕ) < k + 1) :
    (T.A *ᵥ v) i = 0 := by
  rw [Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases le_or_gt i j with hij | hij
  · rw [isExplicit_iff.1 hT i j hij, zero_mul]
  · rw [hv j (by omega), mul_zero]

/-- For an explicit tableau the stage equations are solved stage by stage:
`k i = f (t + c i * h) (y + h • ∑ j < i, A i j • k j)`. -/
theorem isStage_iff_of_isExplicit (hT : T.IsExplicit) :
    T.IsStage f t y h k ↔
      ∀ i, k i = f (t + T.c i * h) (y + h • ∑ j ∈ Finset.Iio i, T.A i j • k j) := by
  simp only [isStage_iff, hT.sum_eq_sum_Iio]

/-- For an explicit tableau, the `m`-th iterate of the stage map from two starting vectors agrees
on the first `m` stages. -/
private theorem IsExplicit.stageMap_iterate_apply_eq (hT : T.IsExplicit) (m : ℕ)
    (k k' : Fin s → E) (j : Fin s) (hj : (j : ℕ) < m) :
    (T.stageMap f t y h)^[m] k j = (T.stageMap f t y h)^[m] k' j := by
  induction m generalizing j with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    simp only [iterate_succ_apply', stageMap_apply, hT.sum_eq_sum_Iio]
    refine congrArg (fun v ↦ f _ (y + h • v)) (Finset.sum_congr rfl fun l hl ↦ ?_)
    rw [ih l (by simp only [Finset.mem_Iio, Fin.lt_def] at hl; omega)]

/-- For an explicit tableau with `s` stages, the `s`-th iterate of the stage map does not depend
on the starting vector. -/
theorem IsExplicit.stageMap_iterate_eq (hT : T.IsExplicit) (k k' : Fin s → E) :
    (T.stageMap f t y h)^[s] k = (T.stageMap f t y h)^[s] k' :=
  funext fun j ↦ hT.stageMap_iterate_apply_eq s k k' j j.isLt

/-- For an explicit tableau with `s` stages, the `s`-th iterate of the stage map from any starting
vector solves the stage equations. -/
theorem IsExplicit.isStage_stageMap_iterate (hT : T.IsExplicit) (k₀ : Fin s → E) :
    T.IsStage f t y h ((T.stageMap f t y h)^[s] k₀) := by
  rw [isStage_iff_isFixedPt, IsFixedPt, ← iterate_succ_apply' (T.stageMap f t y h),
    iterate_succ_apply]
  exact hT.stageMap_iterate_eq _ _

/-- For an explicit tableau with `s` stages, every stage vector is the `s`-th iterate of the stage
map from any starting vector. -/
theorem IsExplicit.eq_stageMap_iterate_of_isStage (hT : T.IsExplicit) (hk : T.IsStage f t y h k)
    (k₀ : Fin s → E) : k = (T.stageMap f t y h)^[s] k₀ :=
  ((isStage_iff_isFixedPt.mp hk).iterate s).symm.trans (hT.stageMap_iterate_eq k k₀)

/-- **Explicit tableaux have unique stage vectors.** For an explicit tableau the stage equations
have exactly one solution, for every field `f`, time `t`, point `y` and step `h`. -/
theorem existsUnique_isStage_of_isExplicit (hT : T.IsExplicit) (f : ℝ → E → E) (t : ℝ) (y : E)
    (h : ℝ) : ∃! k, T.IsStage f t y h k :=
  ⟨_, hT.isStage_stageMap_iterate 0, fun _ hk ↦ hT.eq_stageMap_iterate_of_isStage hk 0⟩

/-- For an explicit tableau with `s` stages, `stages` is the `s`-th iterate of the stage map from
any starting vector. -/
theorem IsExplicit.stages_eq_stageMap_iterate (hT : T.IsExplicit) (k₀ : Fin s → E) :
    T.stages f t y h = (T.stageMap f t y h)^[s] k₀ :=
  stages_eq_of_isStage (hT.isStage_stageMap_iterate k₀) fun _ hk ↦
    hT.eq_stageMap_iterate_of_isStage hk k₀

/-- For an explicit tableau, `stages` solves the stage equations. -/
theorem IsExplicit.isStage_stages (hT : T.IsExplicit) : T.IsStage f t y h (T.stages f t y h) :=
  ButcherTableau.isStage_stages (existsUnique_isStage_of_isExplicit hT f t y h)

/-- For an explicit tableau, the stage vector is computed stage by stage:
`stages i = f (t + c i * h) (y + h • ∑ j < i, A i j • stages j)`. -/
theorem stages_apply_of_isExplicit (hT : T.IsExplicit) (i : Fin s) :
    T.stages f t y h i =
      f (t + T.c i * h) (y + h • ∑ j ∈ Finset.Iio i, T.A i j • T.stages f t y h j) :=
  (isStage_iff_of_isExplicit hT).mp hT.isStage_stages i

/-! ### The step `0` -/

/-- At step `0` the only stage vector is the constant vector `f t y`. -/
@[simp]
theorem isStage_zero_right_iff : T.IsStage f t y 0 k ↔ k = fun _ ↦ f t y := by
  simp [isStage_iff, funext_iff]

variable (T) in
/-- At step `0` every tableau has exactly one stage vector. -/
theorem existsUnique_isStage_zero_right (f : ℝ → E → E) (t : ℝ) (y : E) :
    ∃! k, T.IsStage f t y 0 k :=
  ⟨_, isStage_zero_right_iff.mpr rfl, fun _ ↦ isStage_zero_right_iff.mp⟩

variable (T) in
/-- At step `0` every stage is `f t y`, for every tableau. -/
@[simp]
theorem stages_zero_right (f : ℝ → E → E) (t : ℝ) (y : E) :
    T.stages f t y 0 = fun _ ↦ f t y :=
  stages_eq_of_isStage (isStage_zero_right_iff.mpr rfl) fun _ ↦ isStage_zero_right_iff.mp

variable (T) in
/-- At step `0` the increment function is `(∑ i, b i) • f t y`. -/
@[simp]
theorem increment_zero_right (f : ℝ → E → E) (t : ℝ) (y : E) :
    T.increment f t y 0 = (∑ i, T.b i) • f t y := by
  simp [increment_def, Finset.sum_smul]

/-- **Consistency.** The increment function of the Runge–Kutta method agrees with `f` at step `0`
exactly when the weights sum to `1` or `f = 0`. -/
theorem forall_increment_zero_right_eq_iff :
    (∀ t y, T.increment f t y 0 = f t y) ↔ ∑ i, T.b i = 1 ∨ f = 0 := by
  simp only [increment_zero_right]
  refine ⟨fun H ↦ or_iff_not_imp_left.mpr fun hb ↦ funext₂ fun t y ↦ ?_, ?_⟩
  · have : (∑ i, T.b i - 1) • f t y = 0 := by rw [sub_smul, one_smul, H, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hb)
  · rintro (hb | rfl) t y
    · rw [hb, one_smul]
    · simp

/-! ### Continuity -/

section Continuity

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

variable (T) in
/-- If `f` is jointly continuous and `K` depends continuously on `(t, y, h)`, then so does the
image of `K` under the stage map. -/
theorem continuous_stageMap (hf : Continuous (uncurry f)) {K : ℝ × E × ℝ → Fin s → E}
    (hK : Continuous K) : Continuous fun q : ℝ × E × ℝ ↦ T.stageMap f q.1 q.2.1 q.2.2 (K q) := by
  refine continuous_pi fun i ↦ ?_
  simp only [stageMap_apply]
  refine hf.comp (f := fun q : ℝ × E × ℝ ↦ (q.1 + T.c i * q.2.2,
    q.2.1 + q.2.2 • ∑ j, T.A i j • K q j)) ?_
  fun_prop

variable (T) in
/-- For an explicit tableau and a jointly continuous field the stage vector depends continuously
on time, point and step. -/
theorem continuous_stages_of_isExplicit (hT : T.IsExplicit) (hf : Continuous (uncurry f)) :
    Continuous fun q : ℝ × E × ℝ ↦ T.stages f q.1 q.2.1 q.2.2 := by
  have key : ∀ m : ℕ, Continuous fun q : ℝ × E × ℝ ↦ (T.stageMap f q.1 q.2.1 q.2.2)^[m] 0 := by
    intro m
    induction m with
    | zero => exact continuous_const
    | succ m ih =>
      simp only [iterate_succ_apply']
      exact T.continuous_stageMap hf ih
  simpa only [hT.stages_eq_stageMap_iterate 0] using key s

variable (T) in
/-- For an explicit tableau and a jointly continuous field the increment function is jointly
continuous in time, point and step. -/
theorem continuous_increment_of_isExplicit (hT : T.IsExplicit) (hf : Continuous (uncurry f)) :
    Continuous fun q : ℝ × E × ℝ ↦ T.increment f q.1 q.2.1 q.2.2 := by
  have hk := T.continuous_stages_of_isExplicit hT hf
  simp only [increment_def]
  fun_prop

end Continuity

end ButcherTableau

end TauCeti
