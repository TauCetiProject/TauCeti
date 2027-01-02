/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.Analysis.Normed.Ring.Finsupp

/-!
# Local heights of a tuple

Let `F` be a normed ring and `x : ι → F` a finite tuple. The **local heights** of `x` are

* `TauCeti.supLocalHeight x = max 1 (max_i ‖x i‖)`, used at the finite places of a number field;
* `TauCeti.euclideanLocalHeight x = max 1 (∑ i, ‖x i‖ ^ 2) ^ (1 / 2)`, used at the infinite places.

Both are at least `1`, and both are `1` for the empty tuple. They are the local factors of the
adelic height of a tuple of adeles (`TauCeti.GlobalNumberFields.adelicTupleHeight`).

If the coordinates of a tuple `y` are polynomials of total degree at most `N` in the coordinates of
`x`, then the local height of `y` is at most a constant times the `N`-th power of the local height
of `x`. For the sup height over an ultrametric ring the constant is the sup height of the family of
coefficients (`TauCeti.supLocalHeight_aeval_le`), so over a number field it is `1` at all but
finitely many finite places. For the Euclidean height it is one plus the sum of the norms of the
coefficients (`TauCeti.euclideanLocalHeight_aeval_le`).

## Main definitions

* `TauCeti.supLocalHeight`, `TauCeti.euclideanLocalHeight`: the two local heights.
* `TauCeti.coeffFamily`: the family of all coefficients of a finite family of polynomials.

## Main results

* `TauCeti.supLocalHeight_le_iff`, `TauCeti.euclideanLocalHeight_le_iff`: upper bounds for the
  local heights in terms of the coordinates.
* `TauCeti.supLocalHeight_eq_pow_of_norm_eq`: raising the norms of the coordinates to the `n`-th
  power raises the sup height to the `n`-th power.
* `TauCeti.supLocalHeight_add_of_norm_le_one`: over an ultrametric group, adding a tuple in the
  unit ball does not change the sup height.
* `TauCeti.supLocalHeight_aeval_le`, `TauCeti.euclideanLocalHeight_aeval_le`: the polynomial bounds.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §13, p. 70, for the
  height of an adelic matrix, of which these are the local factors.
-/

public section

open MvPolynomial

namespace TauCeti

section Seminormed

variable {ι κ F : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup F]

/-- The **sup local height** `max 1 (max_i ‖x i‖)` of a finite tuple; the norm on `ι → F` is the
sup norm. -/
noncomputable def supLocalHeight (x : ι → F) : ℝ := max 1 ‖x‖

/-- The **Euclidean local height** `max 1 √(∑ i, ‖x i‖ ^ 2)` of a finite tuple. -/
noncomputable def euclideanLocalHeight (x : ι → F) : ℝ := max 1 √(∑ i, ‖x i‖ ^ 2)

theorem supLocalHeight_def (x : ι → F) : supLocalHeight x = max 1 ‖x‖ := (rfl)

theorem euclideanLocalHeight_def (x : ι → F) :
    euclideanLocalHeight x = max 1 √(∑ i, ‖x i‖ ^ 2) := (rfl)

theorem one_le_supLocalHeight (x : ι → F) : 1 ≤ supLocalHeight x := le_max_left _ _

theorem one_le_euclideanLocalHeight (x : ι → F) : 1 ≤ euclideanLocalHeight x := le_max_left _ _

theorem norm_le_supLocalHeight (x : ι → F) : ‖x‖ ≤ supLocalHeight x := le_max_right _ _

theorem sqrt_sum_norm_sq_le_euclideanLocalHeight (x : ι → F) :
    √(∑ i, ‖x i‖ ^ 2) ≤ euclideanLocalHeight x := le_max_right _ _

/-- The sup local height is the sup norm as soon as the latter is at least `1`. -/
theorem supLocalHeight_eq_norm {x : ι → F} (hx : 1 ≤ ‖x‖) : supLocalHeight x = ‖x‖ :=
  max_eq_right hx

/-- The Euclidean local height is the Euclidean norm as soon as the latter is at least `1`. -/
theorem euclideanLocalHeight_eq_sqrt {x : ι → F} (hx : 1 ≤ ∑ i, ‖x i‖ ^ 2) :
    euclideanLocalHeight x = √(∑ i, ‖x i‖ ^ 2) :=
  max_eq_right (Real.one_le_sqrt.2 hx)

theorem supLocalHeight_pos (x : ι → F) : 0 < supLocalHeight x :=
  one_pos.trans_le (one_le_supLocalHeight x)

theorem euclideanLocalHeight_pos (x : ι → F) : 0 < euclideanLocalHeight x :=
  one_pos.trans_le (one_le_euclideanLocalHeight x)

/-- A number `c ≥ 1` bounds the sup local height exactly when it bounds every coordinate. -/
theorem supLocalHeight_le_iff {x : ι → F} {c : ℝ} (hc : 1 ≤ c) :
    supLocalHeight x ≤ c ↔ ∀ i, ‖x i‖ ≤ c := by
  rw [supLocalHeight, max_le_iff, pi_norm_le_iff_of_nonneg (zero_le_one.trans hc),
    and_iff_right hc]

/-- A number `c ≥ 1` bounds the Euclidean local height exactly when `c ^ 2` bounds the sum of the
squares of the coordinates. -/
theorem euclideanLocalHeight_le_iff {x : ι → F} {c : ℝ} (hc : 1 ≤ c) :
    euclideanLocalHeight x ≤ c ↔ ∑ i, ‖x i‖ ^ 2 ≤ c ^ 2 := by
  rw [euclideanLocalHeight, max_le_iff, Real.sqrt_le_left (zero_le_one.trans hc),
    and_iff_right hc]

/-- The sup local height is `1` exactly when every coordinate lies in the unit ball. -/
theorem supLocalHeight_eq_one_iff {x : ι → F} : supLocalHeight x = 1 ↔ ∀ i, ‖x i‖ ≤ 1 := by
  rw [← supLocalHeight_le_iff le_rfl, (one_le_supLocalHeight x).ge_iff_eq']

theorem norm_apply_le_supLocalHeight (x : ι → F) (i : ι) : ‖x i‖ ≤ supLocalHeight x :=
  (supLocalHeight_le_iff (one_le_supLocalHeight x)).1 le_rfl i

theorem sum_norm_sq_le_euclideanLocalHeight_sq (x : ι → F) :
    ∑ i, ‖x i‖ ^ 2 ≤ euclideanLocalHeight x ^ 2 :=
  (euclideanLocalHeight_le_iff (one_le_euclideanLocalHeight x)).1 le_rfl

/-- The sum of the squares of the norms of any finite set of coordinates is at most the square of
the Euclidean local height. -/
theorem sum_finset_norm_sq_le_euclideanLocalHeight_sq (x : ι → F) (s : Finset ι) :
    ∑ i ∈ s, ‖x i‖ ^ 2 ≤ euclideanLocalHeight x ^ 2 :=
  (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
    (sum_norm_sq_le_euclideanLocalHeight_sq x)

/-- The sum of the squares of the norms of two distinct coordinates is at most the square of the
Euclidean local height. -/
theorem norm_sq_add_norm_sq_le_euclideanLocalHeight_sq (x : ι → F) {i j : ι} (hij : i ≠ j) :
    ‖x i‖ ^ 2 + ‖x j‖ ^ 2 ≤ euclideanLocalHeight x ^ 2 := by
  classical
  rw [← Finset.sum_pair (f := fun i ↦ ‖x i‖ ^ 2) hij]
  exact sum_finset_norm_sq_le_euclideanLocalHeight_sq x _

theorem norm_apply_le_euclideanLocalHeight (x : ι → F) (i : ι) :
    ‖x i‖ ≤ euclideanLocalHeight x :=
  (sq_le_sq₀ (norm_nonneg _) (euclideanLocalHeight_pos x).le).1 <|
    (Finset.single_le_sum (f := fun i ↦ ‖x i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans (sum_norm_sq_le_euclideanLocalHeight_sq x)

/-- If the norms of the coordinates of `y` are the `n`-th powers of those of `x`, then the sup local
height of `y` is the `n`-th power of that of `x`. -/
theorem supLocalHeight_eq_pow_of_norm_eq {E : Type*} [SeminormedAddCommGroup E]
    {x : ι → F} {y : ι → E} {n : ℕ} (h : ∀ i, ‖y i‖ = ‖x i‖ ^ n) :
    supLocalHeight y = supLocalHeight x ^ n := by
  refine le_antisymm ((supLocalHeight_le_iff (one_le_pow₀ (one_le_supLocalHeight x))).2 fun i ↦
    h i ▸ pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_supLocalHeight x i) n) ?_
  obtain hx | hx := le_total ‖x‖ 1
  · rw [supLocalHeight_def x, max_eq_left hx, one_pow]
    exact one_le_supLocalHeight y
  · have : Nonempty ι := not_isEmpty_iff.1 fun _ ↦ by simp [Subsingleton.elim x 0] at hx; linarith
    obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ ‖x i‖
    rw [supLocalHeight_eq_norm hx]
    refine (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi) n).trans ?_
    exact h i ▸ norm_apply_le_supLocalHeight y i

@[simp]
theorem supLocalHeight_of_isEmpty [IsEmpty ι] (x : ι → F) : supLocalHeight x = 1 :=
  supLocalHeight_eq_one_iff.2 isEmptyElim

@[simp]
theorem euclideanLocalHeight_of_isEmpty [IsEmpty ι] (x : ι → F) : euclideanLocalHeight x = 1 := by
  simp [euclideanLocalHeight]

@[simp]
theorem supLocalHeight_zero : supLocalHeight (0 : ι → F) = 1 :=
  supLocalHeight_eq_one_iff.2 fun _ ↦ by simp

@[simp]
theorem euclideanLocalHeight_zero : euclideanLocalHeight (0 : ι → F) = 1 := by
  simp [euclideanLocalHeight]

/-- The sup local height does not depend on the order of the coordinates. -/
@[simp]
theorem supLocalHeight_comp_equiv (x : ι → F) (e : κ ≃ ι) :
    supLocalHeight (x ∘ e) = supLocalHeight x :=
  congrArg (max 1) (e.surjective.pi_norm_comp x)

/-- The Euclidean local height does not depend on the order of the coordinates. -/
@[simp]
theorem euclideanLocalHeight_comp_equiv (x : ι → F) (e : κ ≃ ι) :
    euclideanLocalHeight (x ∘ e) = euclideanLocalHeight x := by
  simp only [euclideanLocalHeight, Function.comp_apply, e.sum_comp fun i ↦ ‖x i‖ ^ 2]

@[fun_prop]
theorem continuous_supLocalHeight : Continuous (supLocalHeight : (ι → F) → ℝ) :=
  continuous_const.max continuous_norm

@[fun_prop]
theorem continuous_euclideanLocalHeight : Continuous (euclideanLocalHeight : (ι → F) → ℝ) := by
  unfold euclideanLocalHeight
  fun_prop

/-- Over an ultrametric group, adding a tuple in the unit ball does not change the sup local
height. -/
theorem supLocalHeight_add_of_norm_le_one [IsUltrametricDist F] {x u : ι → F}
    (hu : ∀ i, ‖u i‖ ≤ 1) : supLocalHeight (x + u) = supLocalHeight x := by
  have key (y z : ι → F) (hz : ∀ i, ‖z i‖ ≤ 1) : supLocalHeight (y + z) ≤ supLocalHeight y :=
    (supLocalHeight_le_iff (one_le_supLocalHeight y)).2 fun i ↦
      (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (norm_apply_le_supLocalHeight y i) ((hz i).trans (one_le_supLocalHeight y)))
  refine (key x u hu).antisymm ?_
  simpa using key (x + u) (-u) fun i ↦ by simpa using hu i

end Seminormed

section Polynomial

variable {ι κ R : Type*} [CommSemiring R]

/-- The family of all coefficients of a family `p` of polynomials, indexed by the pairs of a member
of the family and a monomial occurring in it. -/
def coeffFamily (p : κ → MvPolynomial ι R) (s : Σ j, (p j).support) : R :=
  (p s.1).coeff s.2

@[simp]
theorem coeffFamily_apply (p : κ → MvPolynomial ι R) (s : Σ j, (p j).support) :
    coeffFamily p s = (p s.1).coeff s.2 := (rfl)

variable [Fintype ι] [Fintype κ] {F : Type*} [SeminormedCommRing F] [Algebra R F]

/-- **Polynomial bound for the sup local height.** Over an ultrametric ring, if the polynomials
`p j` have total degree at most `N`, the sup local height of the tuple `(p j (x))_j` is at most the
sup local height of the family of coefficients times the `N`-th power of that of `x`. -/
theorem supLocalHeight_aeval_le [IsUltrametricDist F] {p : κ → MvPolynomial ι R} {N : ℕ}
    (hp : ∀ j, (p j).totalDegree ≤ N) (x : ι → F) :
    supLocalHeight (fun j ↦ aeval x (p j)) ≤
      supLocalHeight (algebraMap R F ∘ coeffFamily p) * supLocalHeight x ^ N := by
  have hx := one_le_supLocalHeight x
  have hc := one_le_supLocalHeight (algebraMap R F ∘ coeffFamily p)
  refine (supLocalHeight_le_iff (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hx))).2 fun j ↦ ?_
  rw [aeval_def, eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s hs ↦ ?_
  refine (Finsupp.norm_mul_prod_pow_le_mul_pow hx (norm_apply_le_supLocalHeight x)
    ((le_totalDegree hs).trans (hp j)) _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (norm_apply_le_supLocalHeight (algebraMap R F ∘ coeffFamily p) ⟨j, s, hs⟩) (by positivity)

/-- **Polynomial bound for the Euclidean local height.** If the polynomials `p j` have total degree
at most `N`, the Euclidean local height of the tuple `(p j (x))_j` is at most one plus the sum of
the norms of the coefficients, times the `N`-th power of that of `x`. -/
theorem euclideanLocalHeight_aeval_le {p : κ → MvPolynomial ι R} {N : ℕ}
    (hp : ∀ j, (p j).totalDegree ≤ N) (x : ι → F) :
    euclideanLocalHeight (fun j ↦ aeval x (p j)) ≤
      (1 + ∑ s, ‖algebraMap R F (coeffFamily p s)‖) * euclideanLocalHeight x ^ N := by
  have hx := one_le_euclideanLocalHeight x
  have hc : 0 ≤ ∑ s, ‖algebraMap R F (coeffFamily p s)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hj (j : κ) : ‖aeval x (p j)‖ ≤
      (∑ s : (p j).support, ‖algebraMap R F (coeffFamily p ⟨j, s⟩)‖) *
        euclideanLocalHeight x ^ N := by
    have hl : ((p j).map (algebraMap R F)).l1Norm =
        ∑ s : (p j).support, ‖algebraMap R F (coeffFamily p ⟨j, s⟩)‖ := by
      rw [l1Norm_eq_sum_of_support_subset _ (support_map_subset _ _), ← Finset.sum_coe_sort]
      simp only [coeff_map, coeffFamily_apply]
    have hsup : max 1 ‖x‖ ≤ euclideanLocalHeight x :=
      (supLocalHeight_le_iff hx).2 (norm_apply_le_euclideanLocalHeight x)
    rw [aeval_def, eval₂_eq_eval_map, ← hl]
    refine (norm_eval_le_l1Norm_mul_max_one_pow _ x).trans
      (mul_le_mul_of_nonneg_left ?_ (l1Norm_nonneg _))
    exact (pow_le_pow_left₀ (by positivity) hsup _).trans
      (pow_le_pow_right₀ hx ((Finset.sup_mono (support_map_subset _ _)).trans (hp j)))
  refine (euclideanLocalHeight_le_iff (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right hc) (one_le_pow₀ hx))).2 ?_
  calc ∑ j, ‖aeval x (p j)‖ ^ 2 ≤ (∑ j, ‖aeval x (p j)‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ _ := by
      refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_ 2
      refine (Finset.sum_le_sum fun j _ ↦ hj j).trans ?_
      rw [← Finset.sum_mul, ← Fintype.sum_sigma fun s ↦ ‖algebraMap R F (coeffFamily p s)‖]
      gcongr
      exact le_add_of_nonneg_left zero_le_one

end Polynomial

end TauCeti
