/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Module
import TauCeti.Analysis.Convex.Function.Basic

/-!
# Strong stability preservation of explicit Runge–Kutta methods

An explicit `s`-stage Runge–Kutta method in Shu–Osher form, `TauCeti.ShuOsherForm s`, computes
one step of size `h` from `u` for the equation `u' = F u` through the stages
`Y 0 = u` and `Y (i + 1) = ∑ j ≤ i, (α i j • Y j + (h * β i j) • F (Y j))` for `i < s`
(`TauCeti.ShuOsherForm.IsStages`); the step is `Y s`, and the stages `Y i` with `i ≤ s` are
determined by `F`, `h` and `u` (`TauCeti.ShuOsherForm.IsStages.eq`): they are the canonical stages
`TauCeti.ShuOsherForm.stages` (`TauCeti.ShuOsherForm.IsStages.eq_stages`). The form has
coefficient `r` (`TauCeti.ShuOsherForm.IsSSPWith`) when every row of `α` sums to `1` and
`0 ≤ β i j`, `r * β i j ≤ α i j`.

* `TauCeti.ShuOsherForm.convex_le_of_isSSPWith`, the Shu–Osher theorem: if a forward Euler step
  of size `τ` does not increase a convex function `φ`, then neither does any stage of a method
  with coefficient `r ≥ 0` and step `0 ≤ h ≤ r τ`. Every stage is a convex combination of the
  earlier stages and of forward Euler steps of size `h / r` from them.
* `TauCeti.ShuOsherForm.le_of_coeff_eq_inv_factorial`, the barrier on the coefficient: if the
  stability polynomial `Y s`, the last stage for `F q = X * q`, `h = 1` and `u = 1` in `ℝ[X]`,
  agrees with the exponential series up to order `p ≥ 1`, then `r ≤ s + 1 - p`. It rests on
  `TauCeti.ShuOsherForm.IsStages.coeff_nonneg` and
  `TauCeti.ShuOsherForm.IsStages.mul_coeff_succ_le`: for `r ≥ 0` the coefficients `c n` of the
  stage `Y i` are nonnegative and satisfy `r (n + 1) c (n + 1) ≤ (i - n) c n`; and on
  `TauCeti.ShuOsherForm.IsStages.natDegree_le`, the bound `i` on the degree of the stage `Y i`.

## References

* S. Gottlieb, C.-W. Shu and E. Tadmor, *Strong stability-preserving high-order time
  discretization methods*, SIAM Rev. **43** (2001), 89–112, Section 2.2, (2.9) and Lemma 2.1,
  and Proposition 3.1.
* S. Gottlieb, *On high order strong stability preserving Runge–Kutta and multi step time
  discretizations*, J. Sci. Comput. **25** (2005), 105–128, Theorem 2.1 and Section 2.3.
-/

public section

open Polynomial Set

namespace TauCeti

/-- An explicit `s`-stage Runge–Kutta method in Shu–Osher form: the coefficients `α i j` of the
earlier stages and `β i j` of the field at the earlier stages, for `j ≤ i < s`. -/
@[ext] structure ShuOsherForm (s : ℕ) where
  /-- The coefficient of the stage `Y j` in the stage `Y (i + 1)`. -/
  α : (i : Fin s) → Fin (i + 1) → ℝ
  /-- The coefficient of `h • F (Y j)` in the stage `Y (i + 1)`. -/
  β : (i : Fin s) → Fin (i + 1) → ℝ

namespace ShuOsherForm

variable {s : ℕ} (m : ShuOsherForm s)

/-- `Y` is the sequence of stages of one step of size `h` from `u` for the equation `u' = F u`:
`Y 0 = u` and `Y (i + 1) = ∑ j ≤ i, (α i j • Y j + (h * β i j) • F (Y j))` for `i < s`. The step
is `Y s`; the values `Y i` for `i > s` are unconstrained. -/
structure IsStages {V : Type*} [AddCommGroup V] [Module ℝ V] (F : V → V) (h : ℝ) (u : V)
    (Y : ℕ → V) : Prop where
  /-- The first stage is the starting value. -/
  zero : Y 0 = u
  /-- The stage equations. -/
  succ : ∀ i : Fin s, Y (i + 1) = ∑ j : Fin (i + 1), (m.α i j • Y j + (h * m.β i j) • F (Y j))

/-- The stages of one step of size `h` from `u` for the equation `u' = F u`, defined by the stage
equations (`TauCeti.ShuOsherForm.isStages_stages`); the values past `s` are `0`
(`TauCeti.ShuOsherForm.stages_eq_zero_of_lt`). Any stage
sequence agrees with it at every `i ≤ s` (`TauCeti.ShuOsherForm.IsStages.eq_stages`). -/
noncomputable def stages {V : Type*} [AddCommGroup V] [Module ℝ V] (F : V → V) (h : ℝ) (u : V) :
    ℕ → V
  | 0 => u
  | i + 1 =>
    if hi : i < s then
      ∑ j : Fin (i + 1), (m.α ⟨i, hi⟩ j • stages F h u j + (h * m.β ⟨i, hi⟩ j) • F (stages F h u j))
    else 0
decreasing_by exact j.isLt

/-- The Shu–Osher form has coefficient `r`: each row of `α` sums to `1`, and `0 ≤ β i j` and
`r * β i j ≤ α i j`. For `r ≥ 0` every coefficient is then nonnegative. -/
structure IsSSPWith (r : ℝ) : Prop where
  /-- Each row of `α` sums to `1`. -/
  sum_α_eq_one : ∀ i, ∑ j, m.α i j = 1
  /-- The coefficients of the field are nonnegative. -/
  β_nonneg : ∀ i j, 0 ≤ m.β i j
  /-- The coefficients of the field are controlled by those of the stages. -/
  mul_β_le_α : ∀ i j, r * m.β i j ≤ m.α i j

variable {m}

/-- For a coefficient `r ≥ 0`, the coefficients of the stages are nonnegative. -/
theorem IsSSPWith.α_nonneg {r : ℝ} (hm : m.IsSSPWith r) (hr : 0 ≤ r) (i : Fin s)
    (j : Fin (i + 1)) : 0 ≤ m.α i j :=
  (mul_nonneg hr (hm.β_nonneg i j)).trans (hm.mul_β_le_α i j)

section Stages

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : V → V} {h : ℝ} {u : V} {Y : ℕ → V}

/-- Induction along the stages. A property `P i` of the stage `Y i` that holds for `Y 0 = u`,
and holds for the right side of the `i`-th stage equation whenever it holds for the stages
`Y j` with `j ≤ i`, holds for every stage `Y i` with `i ≤ s`. -/
theorem IsStages.induction (hY : m.IsStages F h u Y) {P : ℕ → V → Prop} (zero : P 0 u)
    (succ : ∀ i : Fin s, (∀ j : Fin (i + 1), P j (Y j)) →
      P (i + 1) (∑ j : Fin (i + 1), (m.α i j • Y j + (h * m.β i j) • F (Y j))))
    {i : ℕ} (hi : i ≤ s) : P i (Y i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | k
    · exact hY.zero ▸ zero
    · have hk : k < s := hi
      rw [hY.succ ⟨k, hk⟩]
      refine succ ⟨k, hk⟩ fun j ↦ ?_
      have hj : (j : ℕ) < k + 1 := j.isLt
      exact ih j (by omega) (by omega)

/-- The stages are determined by `F`, `h` and `u`: two stage sequences agree at every `i ≤ s`. -/
theorem IsStages.eq {Y' : ℕ → V} (hY : m.IsStages F h u Y) (hY' : m.IsStages F h u Y') {i : ℕ}
    (hi : i ≤ s) : Y i = Y' i :=
  hY.induction (P := fun i v ↦ v = Y' i) hY'.zero.symm
    (fun i ih ↦ (hY'.succ i).symm ▸ Finset.sum_congr rfl fun j _ ↦ by rw [ih j]) hi

variable (m F h u) in
/-- The canonical stages `TauCeti.ShuOsherForm.stages` satisfy the stage equations. -/
theorem isStages_stages : m.IsStages F h u (m.stages F h u) where
  zero := by rw [stages]
  succ i := by rw [stages, dite_eq_left i.isLt]

variable (m F h u) in
/-- The first canonical stage is the starting value. -/
@[simp] theorem stages_zero : m.stages F h u 0 = u :=
  (m.isStages_stages F h u).zero

variable (m F h u) in
/-- The stage equations for the canonical stages. -/
theorem stages_succ (i : Fin s) : m.stages F h u (i + 1) =
    ∑ j : Fin (i + 1), (m.α i j • m.stages F h u j + (h * m.β i j) • F (m.stages F h u j)) :=
  (m.isStages_stages F h u).succ i

variable (m F h u) in
/-- The canonical stages vanish past `s`. -/
theorem stages_eq_zero_of_lt {i : ℕ} (hi : s < i) : m.stages F h u i = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [stages, dite_eq_right (by omega)]

/-- Every stage sequence agrees with the canonical stages at every `i ≤ s`. -/
theorem IsStages.eq_stages (hY : m.IsStages F h u Y) {i : ℕ} (hi : i ≤ s) :
    Y i = m.stages F h u i :=
  hY.eq (m.isStages_stages F h u) hi

/-- A sequence is a stage sequence exactly when it agrees with the canonical stages at every
`i ≤ s`. -/
theorem isStages_iff : m.IsStages F h u Y ↔ ∀ i ≤ s, Y i = m.stages F h u i := by
  refine ⟨fun hY _ hi ↦ hY.eq_stages hi, fun hY ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · rw [hY 0 (Nat.zero_le s), stages_zero]
  · rw [hY _ i.isLt, stages_succ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hY j (by have := j.isLt; omega)]

/-- One stage of the Shu–Osher theorem: if a forward Euler step of size `σ` with `r * σ = h` does
not increase the convex function `φ`, and `φ ≤ c` at the stages `Y j` with `j ≤ i`, then `φ ≤ c`
at the right side of the `i`-th stage equation, a convex combination of the stages `Y j` and of
the Euler steps `Y j + σ • F (Y j)`. -/
private theorem convex_stage_le {φ : V → ℝ} {r σ c : ℝ} (hφ : ConvexOn ℝ univ φ)
    (hσ : ∀ v, φ (v + σ • F v) ≤ φ v) (hm : m.IsSSPWith r) (hr : 0 ≤ r) (hrσ : r * σ = h)
    (i : Fin s) (ih : ∀ j : Fin (i + 1), φ (Y j) ≤ c) :
    φ (∑ j : Fin (i + 1), (m.α i j • Y j + (h * m.β i j) • F (Y j))) ≤ c := by
  have hsum : ∑ j : Fin (i + 1), (m.α i j • Y j + (h * m.β i j) • F (Y j)) =
      ∑ j : Fin (i + 1), ((m.α i j - r * m.β i j) • Y j +
        (r * m.β i j) • (Y j + σ • F (Y j))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hrσ]
    module
  rw [hsum]
  have hβ := hm.β_nonneg i
  have hJ := hφ.map_sum_le (t := Finset.univ)
    (w := Sum.elim (fun j ↦ m.α i j - r * m.β i j) fun j ↦ r * m.β i j)
    (p := Sum.elim (fun j : Fin (i + 1) ↦ Y j) fun j ↦ Y j + σ • F (Y j))
    (fun k _ ↦ by
      rcases k with j | j
      · simpa using hm.mul_β_le_α i j
      · simpa using mul_nonneg hr (hβ j))
    (by simp [Fintype.sum_sum_type, hm.sum_α_eq_one i])
    (fun k _ ↦ mem_univ _)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib,
    smul_eq_mul] at hJ
  refine hJ.trans ?_
  calc ∑ j : Fin (i + 1), ((m.α i j - r * m.β i j) * φ (Y j) +
        r * m.β i j * φ (Y j + σ • F (Y j)))
      ≤ ∑ j : Fin (i + 1), m.α i j * c := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := mul_le_mul_of_nonneg_left (ih j) (sub_nonneg.mpr (hm.mul_β_le_α i j))
        have h2 := mul_le_mul_of_nonneg_left ((hσ (Y j)).trans (ih j)) (mul_nonneg hr (hβ j))
        linarith
    _ = c := by rw [← Finset.sum_mul, hm.sum_α_eq_one i, one_mul]

/-- The Shu–Osher theorem. If a forward Euler step of size `τ` does not increase a convex
function `φ`, then no stage of a method with coefficient `r ≥ 0` and step `0 ≤ h ≤ r τ`
exceeds the value of `φ` at the starting value (Gottlieb, Shu and Tadmor 2001, Section 2.2;
Gottlieb 2005, Theorem 2.1). -/
theorem convex_le_of_isSSPWith {φ : V → ℝ} {r τ : ℝ} (hφ : ConvexOn ℝ univ φ)
    (hFE : ∀ v, φ (v + τ • F v) ≤ φ v) (hm : m.IsSSPWith r) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hhr : h ≤ r * τ) (hY : m.IsStages F h u Y) {i : ℕ} (hi : i ≤ s) :
    φ (Y i) ≤ φ u := by
  -- A forward Euler step of size `σ` with `r * σ = h` does not increase `φ`: for `r > 0` take
  -- `σ = h / r ≤ τ`, and for `r = 0` the step `h` vanishes and so does `σ`.
  obtain ⟨σ, hrσ, hσ⟩ : ∃ σ, r * σ = h ∧ ∀ v, φ (v + σ • F v) ≤ φ v := by
    rcases hr.eq_or_lt with rfl | hr0
    · exact ⟨0, by linarith [zero_mul τ], fun v ↦ by simp⟩
    · refine ⟨h / r, mul_div_cancel₀ h hr0.ne', fun v ↦ hφ.map_add_smul_le_of_le (mem_univ v)
        (mem_univ _) (hFE v) (div_nonneg hh hr) ?_⟩
      rw [div_le_iff₀ hr0]
      linarith [mul_comm r τ]
  exact hY.induction (P := fun _ v ↦ φ v ≤ φ u) le_rfl
    (fun i ih ↦ convex_stage_le hφ hσ hm hr hrσ i ih) hi

end Stages

/-! ### The barrier on the coefficient -/

section Barrier

variable {Y : ℕ → ℝ[X]}

/-- The stage `Y i` of a method for `F q = X * q` from `u = 1`, the polynomial by which the
stage multiplies the starting value for the linear equation `u' = λ u` at `h λ = X`, has degree
at most `i`. -/
theorem IsStages.natDegree_le {h : ℝ} (hY : m.IsStages (fun q ↦ X * q) h 1 Y) {i : ℕ}
    (hi : i ≤ s) : (Y i).natDegree ≤ i := by
  refine hY.induction (P := fun i q ↦ q.natDegree ≤ i) (by simp) (fun i ih ↦ ?_) hi
  refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_smul_le _ _).trans ((ih j).trans (by have := j.isLt; omega))
  · refine (natDegree_smul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := natDegree_X_le (R := ℝ)
    have := ih j
    have := j.isLt
    omega

/-- One term `a • P + b • (X * P)` of a stage equation, with `0 ≤ b` and `r * b ≤ a`, carries
the coefficient bounds of `P` at index `i` to index `i + 1`. -/
private theorem coeff_bounds_smul_add_smul_X_mul {r a b : ℝ} {i : ℕ} {P : ℝ[X]} (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hab : r * b ≤ a) (hP₀ : ∀ n, 0 ≤ P.coeff n)
    (hP : ∀ n : ℕ, r * (n + 1) * P.coeff (n + 1) ≤ (i - n) * P.coeff n) :
    (∀ n, 0 ≤ (a • P + b • (X * P)).coeff n) ∧
      ∀ n : ℕ, r * (n + 1) * (a • P + b • (X * P)).coeff (n + 1) ≤
        ((i + 1 : ℕ) - n) * (a • P + b • (X * P)).coeff n := by
  have ha : 0 ≤ a := (mul_nonneg hr hb).trans hab
  have hc₀ : (a • P + b • (X * P)).coeff 0 = a * P.coeff 0 := by simp
  have hc (n : ℕ) : (a • P + b • (X * P)).coeff (n + 1) = a * P.coeff (n + 1) + b * P.coeff n := by
    simp [coeff_X_mul]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rcases n with _ | n
    · exact hc₀ ▸ mul_nonneg ha (hP₀ 0)
    · exact hc n ▸ add_nonneg (mul_nonneg ha (hP₀ _)) (mul_nonneg hb (hP₀ n))
  · rcases n with _ | n
    · have h1 := mul_le_mul_of_nonneg_left (hP 0) ha
      have h2 := mul_le_mul_of_nonneg_right hab (hP₀ 0)
      rw [hc, hc₀]
      push_cast at h1 ⊢
      nlinarith
    · have h1 := mul_le_mul_of_nonneg_left (hP (n + 1)) ha
      have h2 := mul_le_mul_of_nonneg_left (hP n) hb
      have h3 := mul_le_mul_of_nonneg_right hab (hP₀ (n + 1))
      rw [hc, hc]
      push_cast at h1 h2 h3 ⊢
      nlinarith

/-- The coefficient bounds of `IsStages.coeff_nonneg` and `IsStages.mul_coeff_succ_le`,
proved together by induction along the stages. -/
private theorem IsStages.coeff_bounds {r : ℝ} (hm : m.IsSSPWith r) (hr : 0 ≤ r)
    (hY : m.IsStages (fun q ↦ X * q) 1 1 Y) {i : ℕ} (hi : i ≤ s) :
    (∀ n, 0 ≤ (Y i).coeff n) ∧
      ∀ n : ℕ, r * (n + 1) * (Y i).coeff (n + 1) ≤ (i - n) * (Y i).coeff n := by
  refine hY.induction (P := fun i q ↦ (∀ n, 0 ≤ q.coeff n) ∧
      ∀ n : ℕ, r * (n + 1) * q.coeff (n + 1) ≤ (i - n) * q.coeff n) ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    (fun i ih ↦ ?_) hi
  · rcases n with _ | n <;> simp [coeff_one]
  · rcases n with _ | n <;> simp [coeff_one]
  -- Each term of the stage equation satisfies the bounds at index `i + 1`, and so does the sum.
  have hterm (j : Fin (i + 1)) := coeff_bounds_smul_add_smul_X_mul (a := m.α i j)
    (b := 1 * m.β i j) (i := i) hr (by simpa using hm.β_nonneg i j)
    (by simpa using hm.mul_β_le_α i j) (ih j).1 fun n ↦ by
      refine (ih j).2 n |>.trans (mul_le_mul_of_nonneg_right ?_ ((ih j).1 n))
      have : (j : ℝ) ≤ i := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      linarith
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [finsetSum_coeff]
    exact Finset.sum_nonneg fun j _ ↦ (hterm j).1 n
  · simp only [finsetSum_coeff, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (hterm j).2 n

/-- For a coefficient `r ≥ 0`, the stages of a method for `F q = X * q`, `h = 1` and `u = 1`
have nonnegative coefficients. -/
theorem IsStages.coeff_nonneg {r : ℝ} (hm : m.IsSSPWith r) (hr : 0 ≤ r)
    (hY : m.IsStages (fun q ↦ X * q) 1 1 Y) {i : ℕ} (hi : i ≤ s) (n : ℕ) :
    0 ≤ (Y i).coeff n :=
  (hY.coeff_bounds hm hr hi).1 n

/-- For a coefficient `r ≥ 0`, the coefficients `c n` of the stage `Y i` of a method for
`F q = X * q`, `h = 1` and `u = 1` satisfy `r (n + 1) c (n + 1) ≤ (i - n) c n`. For `r > 0`
the polynomial `(1 + X / r) ^ i` attains the bound for every `n`. -/
theorem IsStages.mul_coeff_succ_le {r : ℝ} (hm : m.IsSSPWith r) (hr : 0 ≤ r)
    (hY : m.IsStages (fun q ↦ X * q) 1 1 Y) {i : ℕ} (hi : i ≤ s) (n : ℕ) :
    r * (n + 1) * (Y i).coeff (n + 1) ≤ (i - n) * (Y i).coeff n :=
  (hY.coeff_bounds hm hr hi).2 n

/-- The barrier on the coefficient. If the stability polynomial `Y s`, the last stage of a method
with coefficient `r` for `F q = X * q`, `h = 1` and `u = 1`, agrees with the exponential series
up to order `p ≥ 1`, then `r ≤ s + 1 - p` (Gottlieb 2005, Section 2.3; Gottlieb, Shu and Tadmor
2001, Proposition 3.1, for `p = s`). No sign of `r` is assumed. -/
theorem le_of_coeff_eq_inv_factorial {r : ℝ} (hm : m.IsSSPWith r)
    (hY : m.IsStages (fun q ↦ X * q) 1 1 Y) {p : ℕ} (hp : 1 ≤ p)
    (hcoeff : ∀ q ≤ p, (Y s).coeff q = 1 / (q.factorial : ℝ)) :
    r ≤ (s : ℝ) + 1 - p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rcases lt_or_ge r 0 with hr | hr
  · -- The stability polynomial has degree at most `s`, so its coefficient at `p` forces `p ≤ s`.
    have hps : n + 1 ≤ s := by
      by_contra hlt
      have h0 := coeff_eq_zero_of_natDegree_lt ((hY.natDegree_le le_rfl).trans_lt
        (not_le.mp hlt))
      rw [hcoeff _ le_rfl] at h0
      exact absurd h0 (by positivity)
    have : ((n + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hps
    linarith
  · have hfac : ((n : ℝ) + 1) * (1 / ((n + 1).factorial : ℝ)) = 1 / n.factorial := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have key := hY.mul_coeff_succ_le hm hr le_rfl n
    rw [hcoeff _ le_rfl, hcoeff _ (by omega), mul_assoc, hfac] at key
    have := le_of_mul_le_mul_right key (by positivity)
    push_cast
    linarith

end Barrier

end ShuOsherForm

end TauCeti
