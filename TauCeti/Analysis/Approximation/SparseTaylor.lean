/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.ParametricSolution
public import TauCeti.Topology.Algebra.InfiniteSum.Finsupp
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Finsupp.WellFounded
import TauCeti.Analysis.Approximation.Stechkin
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.Analysis.Normed.Ring.Finsupp

/-!
# Sparse Taylor approximation of affine parametric solutions

The Taylor coefficients of the solution to `(A + ∑' j, z j • Ψ j) u = f` satisfy a triangular
recurrence. Differentiating with respect to a shift of the base operator in direction `Ψ j`
increments the corresponding exponent. This permits one-variable Cauchy estimates even when
there are infinitely many parameters.

The main estimate `summable_norm_paramTaylorCoeff_rpow` separates finitely many coordinates
from a tail on which the scaled operator norms have small ℓᵖ sum. On the tail, subadditivity
of the p-th power gives a summable majorant via `Finsupp.exists_summable_eq_sum_sub_single`.
It works uniformly as the finitely many remaining parameters vary on a slightly enlarged
polydisc. Each Cauchy estimate then restores one parameter at the cost of a geometric factor.

The absolutely convergent series solves the original equation (`hasSum_paramTaylorCoeff`).
Stechkin's inequality turns the coefficient bound into the uniform truncation estimate in
`exists_taylorCoeff`.

## References

* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), (3.20)–(3.21), Theorem 3.9 (i) and Corollary 3.10.
-/

public section

noncomputable section

open Filter Metric
open scoped InnerProductSpace Topology
open Finsupp (single sub_single_one_lt)

namespace TauCeti

section Recurrence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : V →L[ℂ] V) (Ψ : ℕ → V →L[ℂ] V) (f : V)

/-- Taylor coefficient of the affine parametric solution at the origin, defined recursively
by coefficient comparison. When `A` is a unit, these coefficients uniquely solve the
coefficient equations. -/
def paramTaylorCoeff (ν : ℕ →₀ ℕ) : V :=
  Ring.inverse A ((if ν = 0 then f else 0) -
    ∑ i ∈ ν.support.attach, Ψ i.val (paramTaylorCoeff (ν - single i.val 1)))
termination_by ν
decreasing_by exact sub_single_one_lt i.property

/-- The inverse-operator recursion defining the coefficients. -/
theorem paramTaylorCoeff_def (ν : ℕ →₀ ℕ) :
    paramTaylorCoeff A Ψ f ν = Ring.inverse A ((if ν = 0 then f else 0) -
      ∑ i ∈ ν.support, Ψ i (paramTaylorCoeff A Ψ f (ν - single i 1))) := by
  rw [paramTaylorCoeff,
    Finset.sum_attach ν.support (fun i ↦ Ψ i (paramTaylorCoeff A Ψ f (ν - single i 1)))]

@[simp]
theorem paramTaylorCoeff_zero : paramTaylorCoeff A Ψ f 0 = Ring.inverse A f := by
  rw [paramTaylorCoeff_def]
  simp

/-- Coefficient comparison in the affine equation, including the constant term. -/
theorem apply_paramTaylorCoeff_add_sum (hA : IsUnit A) (ν : ℕ →₀ ℕ) :
    A (paramTaylorCoeff A Ψ f ν) + ∑ i ∈ ν.support, Ψ i (paramTaylorCoeff A Ψ f
      (ν - single i 1)) = if ν = 0 then f else 0 := by
  rw [paramTaylorCoeff_def, ContinuousLinearMap.apply_ringInverse_apply hA, sub_add_cancel]

/-- The coefficient equations determine the family uniquely. -/
theorem eq_paramTaylorCoeff_iff (hA : IsUnit A) {t : (ℕ →₀ ℕ) → V} :
    t = paramTaylorCoeff A Ψ f ↔
      ∀ ν, A (t ν) + ∑ i ∈ ν.support, Ψ i (t (ν - single i 1)) = if ν = 0 then f else 0 := by
  refine ⟨by rintro rfl; exact apply_paramTaylorCoeff_add_sum A Ψ f hA, fun ht ↦ ?_⟩
  funext ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    rw [paramTaylorCoeff_def, ← ht ν]
    simp only [Finset.sum_congr rfl (fun i hi ↦ congrArg (Ψ i) (ih _ (sub_single_one_lt hi))),
      add_sub_cancel_right, ContinuousLinearMap.ringInverse_apply_apply hA]

-- The term from differentiating the base operator supplies the extra copy in coordinate j.
private theorem paramTaylorCoeff_shift_sum (ν : ℕ →₀ ℕ) (j : ℕ) :
    Ψ j (paramTaylorCoeff A Ψ f ν) +
      ∑ i ∈ ν.support, Ψ i (((ν - single i 1 : ℕ →₀ ℕ) j + 1) •
        paramTaylorCoeff A Ψ f (ν - single i 1 + single j 1)) =
      (ν j + 1) • ∑ i ∈ (ν + single j 1).support,
        Ψ i (paramTaylorCoeff A Ψ f (ν + single j 1 - single i 1)) := by
  have he : (ν + single j 1).support = insert j (ν.support.erase j) := by
    simp [Finsupp.support_add_eq_union]
  rw [he, Finset.sum_insert (Finset.notMem_erase _ _), add_tsub_cancel_right, smul_add,
    succ_nsmul]
  have hs : ∑ i ∈ ν.support.erase j, Ψ i (((ν - single i 1 : ℕ →₀ ℕ) j + 1) •
      paramTaylorCoeff A Ψ f (ν - single i 1 + single j 1)) =
      (ν j + 1) • ∑ i ∈ ν.support.erase j,
        Ψ i (paramTaylorCoeff A Ψ f (ν + single j 1 - single i 1)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    rw [Finsupp.sub_single_one_add (Finsupp.mem_support_iff.mp hi), Finsupp.tsub_apply,
      Finsupp.single_eq_of_ne hne.symm, tsub_zero, map_nsmul]
  rw [← hs]
  by_cases hj : j ∈ ν.support
  · rw [← Finset.add_sum_erase _ _ hj, Finsupp.sub_add_single_one_cancel
      (Finsupp.mem_support_iff.mp hj), Finsupp.tsub_apply, Finsupp.single_eq_same,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)), map_nsmul]
    abel
  · simp only [Finset.erase_eq_of_notMem hj, Finsupp.notMem_support_iff.mp hj, zero_smul, zero_add]

variable [CompleteSpace V]

/-- Shifting the base operator in direction `Ψ j` differentiates the coefficients as a
power series in the `j`-th variable. -/
theorem hasDerivAt_paramTaylorCoeff (ν : ℕ →₀ ℕ) (j : ℕ) {z : ℂ} (hz : IsUnit (A + z • Ψ j)) :
    HasDerivAt (fun w : ℂ ↦ paramTaylorCoeff (A + w • Ψ j) Ψ f ν)
      ((ν j + 1) • paramTaylorCoeff (A + z • Ψ j) Ψ f (ν + single j 1)) z := by
  let B (w : ℂ) := A + w • Ψ j
  have hB : HasDerivAt B (Ψ j) z := by
    simpa [B] using ((hasDerivAt_id' z).smul_const (Ψ j)).const_add A
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    let t (w : ℂ) := paramTaylorCoeff (B w) Ψ f
    have hs := HasDerivAt.fun_sum (u := ν.support) fun i hi ↦
      (Ψ i).hasFDerivAt.comp_hasDerivAt z (ih _ (sub_single_one_lt hi))
    have ht : DifferentiableAt ℂ (fun w ↦ t w ν) z := by
      simp_rw [t, paramTaylorCoeff_def (ν := ν)]
      exact ((differentiableAt_inverse hz).comp z hB.differentiableAt).clm_apply
        ((differentiableAt_const _).sub hs.differentiableAt)
    have he := ((hB.clm_apply ht.hasDerivAt).add hs).congr_of_eventuallyEq
      (f₁ := fun _ ↦ if ν = 0 then f else 0) (by
        filter_upwards [hB.continuousAt.eventually (Units.isOpen.eventually_mem hz)] with w hw
        exact (apply_paramTaylorCoeff_add_sum (B w) Ψ f hw ν).symm)
    have hd := he.unique (hasDerivAt_const z _)
    rw [add_right_comm, paramTaylorCoeff_shift_sum] at hd
    have hn : ν + single j 1 ≠ 0 := by simp
    have h := congrArg ((ν j + 1) • ·) (apply_paramTaylorCoeff_add_sum (B z) Ψ f hz
      (ν + single j 1))
    rw [ite_eq_right hn, smul_add, smul_zero, add_comm, ← map_nsmul] at h
    exact ht.hasDerivAt.congr_deriv (by
      simpa only [ContinuousLinearMap.ringInverse_apply_apply (A := B z) hz] using
        congrArg (fun v ↦ Ring.inverse (B z) v) (add_left_cancel (hd.trans h.symm)))

/-- Successive shifts from a zero exponent give the derivatives divided by factorials. -/
theorem iteratedDeriv_paramTaylorCoeff {ν : ℕ →₀ ℕ} {j : ℕ} (hj : ν j = 0) (n : ℕ)
    {z : ℂ} (hz : IsUnit (A + z • Ψ j)) :
    iteratedDeriv n (fun w : ℂ ↦ paramTaylorCoeff (A + w • Ψ j) Ψ f ν) z =
      n.factorial • paramTaylorCoeff (A + z • Ψ j) Ψ f (ν + single j n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hU : ∀ᶠ w : ℂ in 𝓝 z, IsUnit (A + w • Ψ j) :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).eventually
        (Units.isOpen.eventually_mem hz)
    have he : iteratedDeriv n (fun w : ℂ ↦ paramTaylorCoeff (A + w • Ψ j) Ψ f ν) =ᶠ[𝓝 z]
        n.factorial • (fun w : ℂ ↦ paramTaylorCoeff (A + w • Ψ j) Ψ f (ν + single j n)) :=
      hU.mono fun _ hw ↦ ih hw
    rw [iteratedDeriv_succ, he.deriv_eq,
      ((hasDerivAt_paramTaylorCoeff A Ψ f (ν + single j n) j hz).const_smul n.factorial).deriv]
    simp [hj, ← add_assoc, Finsupp.single_add, smul_smul, Nat.factorial_succ, mul_comm]

/-- Cauchy's bound for coefficients obtained by adding powers of one coordinate. -/
theorem norm_paramTaylorCoeff_add_single_le {ν : ℕ →₀ ℕ} {j : ℕ} (hj : ν j = 0)
    {R C : ℝ} (hR : 0 < R) (hu : ∀ z : ℂ, ‖z‖ ≤ R → IsUnit (A + z • Ψ j))
    (hC : ∀ z : ℂ, ‖z‖ = R → ‖paramTaylorCoeff (A + z • Ψ j) Ψ f ν‖ ≤ C) (n : ℕ) :
    ‖paramTaylorCoeff A Ψ f (ν + single j n)‖ ≤ C / R ^ n := by
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ paramTaylorCoeff (A + w • Ψ j) Ψ f ν)
      (closedBall 0 R) := fun z hz ↦
    (hasDerivAt_paramTaylorCoeff A Ψ f ν j (hu z (mem_closedBall_zero_iff.mp hz))).differentiableAt
      |>.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (hd.diffContOnCl_ball Set.Subset.rfl) (fun z hz ↦ hC z (mem_sphere_zero_iff_norm.mp hz))
  rw [iteratedDeriv_paramTaylorCoeff A Ψ f hj n (hu 0 (by simpa using hR.le)),
    zero_smul, add_zero, ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast,
    mul_div_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity)

end Recurrence

section Summability

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {A : V →L[ℂ] V} {Ψ : ℕ → V →L[ℂ] V} {f : V} {p c R : ℝ}

private theorem paramTaylorCoeff_tail_step (B : V →L[ℂ] V) (Ψ : ℕ → V →L[ℂ] V) (f : V)
    (hc : 0 < c) (hp : 0 < p) (hp1 : p ≤ 1)
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re ⟪B v, v⟫_ℂ) (ν : ℕ →₀ ℕ)
    (b : (ℕ →₀ ℕ) → ℝ) (w : ℕ → ℝ)
    (hw : ∀ i ∈ ν.support, w i = (‖Ψ i‖ / c) ^ p)
    (hb : ∀ i ∈ ν.support, ‖paramTaylorCoeff B Ψ f (ν - single i 1)‖ ^ p ≤ b (ν - single i 1)) :
    ‖Ring.inverse B (∑ i ∈ ν.support, Ψ i (paramTaylorCoeff B Ψ f (ν - single i 1)))‖ ^ p ≤
      ∑ i ∈ ν.support, w i * b (ν - single i 1) := by
  let t i := paramTaylorCoeff B Ψ f (ν - single i 1)
  have h : ‖Ring.inverse B (∑ i ∈ ν.support, Ψ i (t i))‖ ≤
      ∑ i ∈ ν.support, ‖Ψ i‖ / c * ‖t i‖ := by
    refine (B.norm_ringInverse_apply_le_of_coercive hc hB _).trans ?_
    refine (div_le_div_of_nonneg_right (norm_sum_le _ _) hc.le).trans ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((Ψ i).le_opNorm _) hc.le
  refine (Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans
    ((Real.rpow_sum_le_sum_rpow _ (fun _ _ ↦ by positivity) hp hp1).trans ?_)
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Real.mul_rpow (by positivity) (norm_nonneg _), hw i hi]
  exact mul_le_mul_of_nonneg_left (hb i hi) (by positivity)

-- A single majorant works for every base operator of coercivity at least c.
private theorem exists_paramTaylorCoeff_tail_bound (Ψ : ℕ → V →L[ℂ] V) (f : V)
    (hc : 0 < c) (hp : 0 < p) (hp1 : p ≤ 1) (hs : Summable fun i ↦ ‖Ψ i‖ ^ p) :
    ∃ (s : Finset ℕ) (b : (ℕ →₀ ℕ) → ℝ), 0 ≤ b ∧ Summable b ∧
      ∀ B : V →L[ℂ] V, (∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re ⟪B v, v⟫_ℂ) →
      ∀ ν : ℕ →₀ ℕ, (∀ i ∈ s, ν i = 0) → ‖paramTaylorCoeff B Ψ f ν‖ ^ p ≤ b ν := by
  let a (i : ℕ) := (‖Ψ i‖ / c) ^ p
  have ha : Summable a := by
    simpa only [a, Real.div_rpow (norm_nonneg _) hc.le] using hs.div_const (c ^ p)
  obtain ⟨s, hs⟩ := ((tendsto_tsum_compl_atTop_zero a).eventually (gt_mem_nhds zero_lt_one)).exists
  let w := {i | i ∉ s}.indicator a
  have hw : 0 ≤ w := Set.indicator_nonneg fun i _ ↦ by unfold a; positivity
  have hlt : ∑' i, w i < 1 := by
    rw [← tsum_subtype {i | i ∉ s} a]
    exact hs
  obtain ⟨b, hb, hsum, hzero, hrec⟩ := Finsupp.exists_summable_eq_sum_sub_single
    hw (ha.indicator _) hlt (C := (‖f‖ / c) ^ p) (by positivity)
  refine ⟨s, b, hb, hsum, ?_⟩
  intro B hB ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    intro hν
    by_cases h : ν = 0
    · subst ν
      rw [paramTaylorCoeff_zero, hzero]
      exact Real.rpow_le_rpow (norm_nonneg _) (B.norm_ringInverse_apply_le_of_coercive
        hc hB f) hp.le
    · rw [paramTaylorCoeff_def, ite_eq_right h, zero_sub, map_neg, norm_neg, hrec ν h]
      exact paramTaylorCoeff_tail_step B Ψ f hc hp hp1 hB ν b w
        (fun i hi ↦ Set.indicator_of_mem (fun h ↦ Finsupp.mem_support_iff.mp hi (hν i h)) a)
        (fun i hi ↦ ih _ (sub_single_one_lt hi) fun k hk ↦ by
          simp [Finsupp.tsub_apply, hν k hk])

-- Restore one coordinate at a time. Its geometric factor is summable independently of
-- the other exponents, since a multi-index is determined by its erasure and that exponent.
private theorem summable_paramTaylorCoeff_of_tail_bound (hp : 0 < p) (hR : 1 < R)
    (s : Finset ℕ) (b : (ℕ →₀ ℕ) → ℝ) (hb : 0 ≤ b) (hs : Summable b)
    (hu : ∀ z : ℕ → ℂ, (∀ i, ‖z i‖ ≤ R) → IsUnit (A + ∑ i ∈ s, z i • Ψ i))
    (ht : ∀ z : ℕ → ℂ, (∀ i, ‖z i‖ ≤ R) → ∀ ν : ℕ →₀ ℕ, (∀ i ∈ s, ν i = 0) →
      ‖paramTaylorCoeff (A + ∑ i ∈ s, z i • Ψ i) Ψ f ν‖ ^ p ≤ b ν) :
    Summable fun ν ↦ ‖paramTaylorCoeff A Ψ f ν‖ ^ p := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  induction s using Finset.induction_on generalizing b with
  | empty =>
    refine hs.of_nonneg_of_le (fun _ ↦ by positivity) fun ν ↦ ?_
    simpa using ht 0 (by simpa using hR0.le) ν (by simp)
  | @insert j s hj ih =>
    let q := (R ^ p)⁻¹
    have hq : 0 ≤ q := by unfold q; positivity
    have hgeom := summable_geometric_of_lt_one hq (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hR hp))
    have he (z : ℕ → ℂ) (w : ℂ) :
        A + ∑ i ∈ insert j s, Function.update z j w i • Ψ i =
          A + (∑ i ∈ s, z i • Ψ i) + w • Ψ j := by
      rw [Finset.sum_insert hj, Function.update_self, add_comm (w • Ψ j), ← add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (by grind)]
    have hz (z : ℕ → ℂ) (h : ∀ i, ‖z i‖ ≤ R) (w : ℂ) (hw : ‖w‖ ≤ R) (i : ℕ) :
        ‖Function.update z j w i‖ ≤ R := by
      by_cases hi : i = j <;> simp [hi, hw, h]
    have hunit (z : ℕ → ℂ) (h : ∀ i, ‖z i‖ ≤ R) (w : ℂ) (hw : ‖w‖ ≤ R) :
        IsUnit (A + (∑ i ∈ s, z i • Ψ i) + w • Ψ j) := he z w ▸ hu _ (hz z h w hw)
    refine ih (fun ν ↦ b (ν.erase j) * q ^ ν j) (fun ν ↦ mul_nonneg (hb _) (pow_nonneg hq _))
      ((hs.mul_of_nonneg hgeom hb (fun n ↦ pow_nonneg hq n)).comp_injective
        (i := fun ν : ℕ →₀ ℕ ↦ (ν.erase j, ν j)) ?_) ?_ ?_
    · exact Function.LeftInverse.injective (g := fun x ↦ x.1 + single j x.2)
        (fun ν ↦ Finsupp.erase_add_single j ν)
    · exact fun z h ↦ by simpa using hunit z h 0 (by simpa using hR0.le)
    intro z h ν hν
    have hC (w : ℂ) (hw : ‖w‖ = R) :
        ‖paramTaylorCoeff (A + (∑ i ∈ s, z i • Ψ i) + w • Ψ j) Ψ f (ν.erase j)‖ ≤
          b (ν.erase j) ^ p⁻¹ := by
      rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (hb _) hp, ← he]
      refine ht _ (hz z h w hw.le) _ fun i hi ↦ ?_
      rcases Finset.mem_insert.mp hi with rfl | hi <;> simp [Finsupp.erase_apply, *]
    have hle := norm_paramTaylorCoeff_add_single_le _ Ψ f
      (ν := ν.erase j) (j := j) Finsupp.erase_same
      hR0 (hunit z h) hC (ν j)
    rw [Finsupp.erase_add_single] at hle
    refine (Real.rpow_le_rpow (norm_nonneg _) hle hp.le).trans_eq ?_
    rw [Real.div_rpow (Real.rpow_nonneg (hb _) _) (by positivity),
      Real.rpow_inv_rpow (hb _) hp.ne', ← Real.rpow_natCast_mul hR0.le, mul_comm,
      Real.rpow_mul_natCast hR0.le, div_eq_mul_inv, inv_pow]

-- Dilate a finite section of the polydisc, spending at most half the coercivity margin.
omit [CompleteSpace V] in
private theorem exists_coercive_finset_polydisc (s : Finset ℕ) {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℕ → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ∀ v, r * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, affineFamily A Ψ z v⟫_ℂ) :
    ∃ R > 1, ∀ z : ℕ → ℂ, (∀ i, ‖z i‖ ≤ R) →
      ∀ v, r / 2 * ‖v‖ ^ 2 ≤ RCLike.re ⟪(A + ∑ i ∈ s, z i • Ψ i) v, v⟫_ℂ := by
  let M := ∑ i ∈ s, ‖Ψ i‖
  have : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let δ := r / 2 / (M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  let R := 1 + δ
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R, lt_add_of_pos_right _ hδ, fun z hz v ↦ ?_⟩
  let y (i : ℕ) : ℂ := if i ∈ s then z i / R else 0
  have hy (i) : ‖y i‖ ≤ 1 := by
    by_cases hi : i ∈ s
    · simpa [y, hi, norm_div, abs_of_pos hR] using (div_le_one hR).mpr (hz i)
    · simp [y, hi]
  let D := ∑ i ∈ s, y i • Ψ i
  have hD : ‖D‖ ≤ M := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hy i))
  have he : A + ∑ i ∈ s, z i • Ψ i = affineFamily A Ψ y + (δ : ℂ) • D := by
    rw [affineFamily_def, tsum_eq_sum (s := s) (fun i hi ↦ by simp [y, hi]), add_assoc]
    congr 1
    unfold D
    conv_rhs => lhs; rw [← one_smul ℂ (∑ i ∈ s, y i • Ψ i)]
    rw [← add_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [smul_smul, ← Complex.ofReal_one, ← Complex.ofReal_add]
    unfold y
    rw [ite_eq_left hi, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]
  have hpert : ‖(δ : ℂ) • D‖ ≤ r / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (hD.trans (le_add_of_nonneg_right zero_le_one))
      hδ.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  have hb := (neg_le_abs _).trans (((δ : ℂ) • D).abs_re_inner_map_self_le_opNorm v)
  have hh := h y hy v
  rw [inner_re_symm] at hh
  rw [he, add_apply, inner_add_left, map_add]
  linarith [hb.trans (mul_le_mul_of_nonneg_right hpert (sq_nonneg ‖v‖))]

/-- **Summability of Taylor coefficients** (Cohen–DeVore, Theorem 3.9 (i)).
Uniform coercivity on the complex unit polydisc transfers ℓᵖ summability of the operator
norms to the solution coefficients for every `0 < p ≤ 1`. -/
theorem summable_norm_paramTaylorCoeff_rpow (f : V) {r : ℝ} (hr : 0 < r)
    (hp : 0 < p) (hp1 : p ≤ 1) (hs : Summable fun i ↦ ‖Ψ i‖ ^ p)
    (h : ∀ z : ℕ → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ∀ v, r * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, affineFamily A Ψ z v⟫_ℂ) :
    Summable fun ν ↦ ‖paramTaylorCoeff A Ψ f ν‖ ^ p := by
  obtain ⟨s, b, hb, hsum, ht⟩ := exists_paramTaylorCoeff_tail_bound Ψ f (half_pos hr) hp hp1 hs
  obtain ⟨R, hR, hcoer⟩ := exists_coercive_finset_polydisc s hr h
  exact summable_paramTaylorCoeff_of_tail_bound hp hR s b hb hsum
    (fun z hz ↦ ContinuousLinearMap.isUnit_of_coercive _ (half_pos hr) (hcoer z hz))
    (fun z hz ↦ ht _ (hcoer z hz))

end Summability

section Approximation

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {A : V →L[ℂ] V} {Ψ : ℕ → V →L[ℂ] V} {f : V}

/-- Wherever the affine series and the Taylor series converge absolutely and both operators
are units, the Taylor series sums to the parametric solution. -/
theorem hasSum_paramTaylorCoeff (hA : IsUnit A) {z : ℕ → ℂ} (hu : IsUnit (affineFamily A Ψ z))
    (hz : Summable fun i ↦ ‖z i • Ψ i‖)
    (ht : Summable fun ν : ℕ →₀ ℕ ↦ ‖ν.prod (z · ^ ·) • paramTaylorCoeff A Ψ f ν‖) :
    HasSum (fun ν : ℕ →₀ ℕ ↦ ν.prod (z · ^ ·) • paramTaylorCoeff A Ψ f ν)
      (paramSolution A Ψ f z) := by
  let t := paramTaylorCoeff A Ψ f
  let u (ν : ℕ →₀ ℕ) := ν.prod (z · ^ ·) • t ν
  have hs : HasSum u (∑' ν, u ν) := ht.of_norm.hasSum
  suffices paramSolution A Ψ f z = ∑' ν, u ν by rw [this]; exact hs
  rw [paramSolution_eq_iff hu, affineFamily_def, add_apply]
  -- Group the double sum for the perturbation by the resulting exponent.
  have hd : HasSum (fun ij : ℕ × (ℕ →₀ ℕ) ↦ (z ij.1 • Ψ ij.1) (u ij.2))
      ((∑' i, z i • Ψ i) (∑' ν, u ν)) := by
    have h := hasSum_bilinear_of_summable_norm (R := ℂ) (B := ContinuousLinearMap.coeLM ℂ) (C := 1)
      (fun S x ↦ by simpa only [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe,
        one_mul] using S.le_opNorm x) hz.of_norm.hasSum hs hz ht
    simpa only [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe] using h
  refine ((A.hasSum hs).add hd.sum_support_sub_single).unique ?_
  refine (hasSum_ite_eq (0 : ℕ →₀ ℕ) f).congr_fun fun ν ↦ ?_
  have he (i) (hi : i ∈ ν.support) :
      (z i • Ψ i) (u (ν - single i 1)) = ν.prod (z · ^ ·) • Ψ i (t (ν - single i 1)) := by
    have hm : ν.prod (z · ^ ·) = (ν - single i 1 : ℕ →₀ ℕ).prod (z · ^ ·) * z i := by
      conv_lhs => rw [← Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)]
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _),
        Finsupp.prod_single_index (h := (z · ^ ·)) (pow_zero _), pow_one]
    unfold u
    rw [hm, smul_apply, map_smul, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl he, ← Finset.smul_sum, map_smul, ← smul_add,
    apply_paramTaylorCoeff_add_sum A Ψ f hA]
  by_cases hν : ν = 0 <;> simp [hν]

/-- **Sparse Taylor approximation** (Cohen–DeVore, Theorem 3.9 (i) and Corollary 3.10).
For a uniformly coercive affine family with ℓᵖ operator norms, the recursively determined
coefficients are in ℓᵖ and their series sums unconditionally on the closed complex unit
polydisc. Keeping any `n` largest coefficients gives the uniform rate `(n + 1) ^ (1 - 1/p)`. -/
theorem exists_taylorCoeff (A : V →L[ℂ] V) (Ψ : ℕ → V →L[ℂ] V) (f : V) {r p : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) (hs : Summable fun i ↦ ‖Ψ i‖ ^ p)
    (h : ∀ z : ℕ → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ∀ v, r * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, affineFamily A Ψ z v⟫_ℂ) :
    ∃ t : (ℕ →₀ ℕ) → V,
      A (t 0) = f ∧
      (∀ ν ≠ 0, A (t ν) + ∑ i ∈ ν.support, Ψ i (t (ν - single i 1)) = 0) ∧
      Summable (fun ν ↦ ‖t ν‖ ^ p) ∧
      (∀ z : ℕ → ℂ, (∀ i, ‖z i‖ ≤ 1) →
        HasSum (fun ν : ℕ →₀ ℕ ↦ ν.prod (z · ^ ·) • t ν) (paramSolution A Ψ f z)) ∧
      ∀ Λ : Finset (ℕ →₀ ℕ), (∀ ν ∈ Λ, ∀ μ ∉ Λ, ‖t μ‖ ≤ ‖t ν‖) →
        ∀ z : ℕ → ℂ, (∀ i, ‖z i‖ ≤ 1) →
          ‖paramSolution A Ψ f z - ∑ ν ∈ Λ, ν.prod (z · ^ ·) • t ν‖ ≤
            (∑' ν, ‖t ν‖ ^ p) ^ (1 / p) * ((Λ.card : ℝ) + 1) ^ (-(1 / p - 1)) := by
  let t := paramTaylorCoeff A Ψ f
  have ht := summable_norm_paramTaylorCoeff_rpow f hr hp hp1 hs h
  have h1 {ι : Type} {E : Type u} [NormedAddCommGroup E] (g : ι → E)
      (hg : Summable fun i ↦ ‖g i‖ ^ p) : Summable fun i ↦ ‖g i‖ := by
    have hm : Memℓp g (ENNReal.ofReal p) := memℓp_gen (by simpa [hp.le] using hg)
    have he : ENNReal.ofReal p ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hp1
    exact (hm.of_exponent_ge he).norm.summable_of_one
  have hu (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) := (paramSolution_polydisc A Ψ f hr
    (h1 Ψ hs) h z hz).1
  have hA : IsUnit A := by simpa [affineFamily_def] using hu 0 (by simp)
  have hm (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (ν : ℕ →₀ ℕ) :
      ‖ν.prod (z · ^ ·) • t ν‖ ≤ ‖t ν‖ := by
    simpa [Finsupp.prod] using Finsupp.norm_prod_pow_smul_le hz ν (t ν)
  have ht1 := h1 t ht
  have hsum (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :=
    hasSum_paramTaylorCoeff hA (hu z hz)
      ((h1 Ψ hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hz i))
      (ht1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hm z hz))
  refine ⟨t, ?_, ?_, ht, hsum, fun Λ hΛ z hz ↦ ?_⟩
  · simpa [t] using apply_paramTaylorCoeff_add_sum A Ψ f hA 0
  · intro ν hν
    exact (apply_paramTaylorCoeff_add_sum A Ψ f hA ν).trans (ite_eq_right hν)
  have htail := (Finset.hasSum_compl_iff (f := fun ν : ℕ →₀ ℕ ↦ ν.prod (z · ^ ·) • t ν) Λ
    (a := paramSolution A Ψ f z - ∑ ν ∈ Λ, ν.prod (z · ^ ·) • t ν)).mpr
    (by rw [sub_add_cancel]; exact hsum z hz)
  refine (htail.norm_le_of_bounded (ht1.subtype _).hasSum (fun ν ↦ hm z hz ν)).trans ?_
  simpa using tsum_rpow_compl_le (fun ν ↦ ‖t ν‖) (fun _ ↦ norm_nonneg _) hp hp1 ht Λ hΛ

end Approximation

end TauCeti
