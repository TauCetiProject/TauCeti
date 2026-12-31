/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Spline.BSpline.Moments
public import TauCeti.Analysis.Spline.BSpline.Smoothness
public import TauCeti.Order.Fin.Clamp
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Data.Fin.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Natural splines via their penalized derivative

A natural spline of degree `2m - 1` has an `m`-th derivative which vanishes outside the
extreme sites. Between sites this derivative is a polynomial of degree below `m`. For
`m ≥ 2` its smoothness on the **whole line** enforces the natural boundary conditions
even when an extreme site is an endpoint of the interpolation interval.

`IsNaturalSplineDeriv` records these conditions on the derivative. B-splines of degree
`m - 1` on consecutive distinct sites satisfy them. Thus the least-energy solution of the
B-spline moment equations is a natural spline derivative. In interpolation these moments
are determined by the divided differences of the data.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., (8.24), p. 309.
* G. Wahba, *Spline Models for Observational Data*, pp. 13–14.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Chapter 5,
  Theorem 6.1, pp. 152–153.
-/

public section

open MeasureTheory Polynomial Set

namespace TauCeti

/-- For positive order `m` and increasing sites `τ`, the conditions on the `m`-th derivative
of a natural spline of degree `2m - 1`. At order one the derivative is a step function
whose values at the sites do not affect Lebesgue integration. -/
@[mk_iff]
structure IsNaturalSplineDeriv (m : ℕ) {n : ℕ} (τ : Fin n → ℝ) (v : ℝ → ℝ) : Prop where
  /-- The polynomial pieces between successive sites have degree less than the order. -/
  poly : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), ∃ P : ℝ[X], P.natDegree < m ∧
    ∀ s ∈ Ioo (τ i) (τ ⟨i + 1, hi⟩), v s = P.eval s
  /-- The polynomial tails of the spline have zero `m`-th derivative. -/
  zero_outside : ∀ s : ℝ, ((∀ i, s < τ i) ∨ ∀ i, τ i < s) → v s = 0
  /-- Global smoothness, including at the extreme sites. -/
  smooth : 2 ≤ m → ContDiff ℝ (m - 2 : ℕ) v

variable {m n k : ℕ} {τ : Fin n → ℝ} {u v : ℝ → ℝ}

namespace IsNaturalSplineDeriv

/-- The zero derivative satisfies the natural boundary conditions at every positive order. -/
@[simp] theorem zero (hm : 0 < m) (τ : Fin n → ℝ) : IsNaturalSplineDeriv m τ 0 where
  poly _ _ := ⟨0, by simpa using hm, by simp⟩
  zero_outside _ _ := Pi.zero_apply _
  smooth _ := contDiff_const

/-- Natural spline derivatives on the same sites are closed under addition. -/
theorem add (hu : IsNaturalSplineDeriv m τ u) (hv : IsNaturalSplineDeriv m τ v) :
    IsNaturalSplineDeriv m τ (u + v) where
  poly i hi := by
    obtain ⟨P, hP, he⟩ := hu.poly i hi
    obtain ⟨Q, hQ, hf⟩ := hv.poly i hi
    refine ⟨P + Q, (natDegree_add_le P Q).trans_lt (max_lt hP hQ), fun s hs ↦ ?_⟩
    rw [Pi.add_apply, he s hs, hf s hs, eval_add]
  zero_outside x hx := by rw [Pi.add_apply, hu.zero_outside x hx, hv.zero_outside x hx, add_zero]
  smooth h := (hu.smooth h).add (hv.smooth h)

/-- Scalar multiples retain the same order and sites. -/
theorem smul (hv : IsNaturalSplineDeriv m τ v) (c : ℝ) :
    IsNaturalSplineDeriv m τ (c • v) where
  poly i hi := by
    obtain ⟨P, hP, he⟩ := hv.poly i hi
    refine ⟨C c * P, (natDegree_C_mul_le c P).trans_lt hP, fun s hs ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, he s hs, eval_mul, eval_C]
  zero_outside x hx := by rw [Pi.smul_apply, hv.zero_outside x hx, smul_zero]
  smooth h := contDiff_const.smul (hv.smooth h)

/-- Finite sums of natural spline derivatives with common order and sites. -/
theorem sum (hm : 0 < m) {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsNaturalSplineDeriv m τ (f i)) :
    IsNaturalSplineDeriv m τ (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsNaturalSplineDeriv m τ) (fun _ _ ↦ add) (zero hm τ) hf

/-- A natural spline derivative on nondecreasing sites belongs to every `Lᵖ` for measures
finite on compact sets. Treating the sites separately allows atoms even at order one. -/
theorem memLp (hv : IsNaturalSplineDeriv m τ v) (hτ : Monotone τ) (p : ENNReal)
    {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] : MemLp v p μ := by
  cases n with
  | zero =>
    exact MemLp.zero.ae_eq (.of_forall fun x ↦
      (hv.zero_outside x (.inl fun i ↦ i.elim0)).symm)
  | succ n =>
    refine MemLp.of_restrict_of_support_subset
      (s := Icc (τ 0) (τ (Fin.last n))) measurableSet_Icc.nullMeasurableSet ?_ ?_
    · let pieces : Fin (n + 1) ⊕ Fin n → Set ℝ :=
        Sum.elim (fun i ↦ {τ i}) (fun i ↦ Ioo (τ i.castSucc) (τ i.succ))
      refine MemLp.restrict_of_subset_iUnion (t := pieces) ?_ ?_
      · intro x hx
        by_cases h : ∃ i, τ i = x
        · obtain ⟨i, rfl⟩ := h
          exact mem_iUnion.mpr ⟨.inl i, rfl⟩
        have hne : ∀ i, τ i ≠ x := not_exists.mp h
        obtain ⟨i, hi⟩ := Fin.exists_succ_lt_lt_castSucc (α := ℝᵒᵈ) (g := τ) (c := x)
          hne (hx.1.lt_of_ne (hne _)) (hx.2.lt_of_ne (hne _).symm)
        exact mem_iUnion.mpr ⟨.inr i, hi.2, hi.1⟩
      · rintro (i | i)
        · exact (continuousOn_singleton v (τ i)).memLp_restrict_of_subset_isCompact
            isCompact_singleton (measurableSet_singleton _) subset_rfl p
        · obtain ⟨P, _, he⟩ := hv.poly i.castSucc i.succ.isLt
          refine (P.continuous.memLp_restrict_of_isBounded (Metric.isBounded_Ioo _ _) p).ae_eq ?_
          exact (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun x hx ↦ (he x hx).symm)
    · intro x hx
      constructor
      · exact le_of_not_gt fun h ↦ hx (hv.zero_outside x
          (.inl fun i ↦ h.trans_le (hτ (Fin.zero_le i))))
      · exact le_of_not_gt fun h ↦ hx (hv.zero_outside x
          (.inr fun i ↦ (hτ i.le_last).trans_lt h))

/-- **Natural boundary conditions.** At and beyond either extreme site the derivative
and all its derivatives through order `m - 2` vanish when `m ≥ 2`. -/
theorem iteratedDeriv_eq_zero (hv : IsNaturalSplineDeriv m τ v) {j : ℕ} (hj : j + 2 ≤ m)
    {x : ℝ} (hx : (∀ i, x ≤ τ i) ∨ ∀ i, τ i ≤ x) : iteratedDeriv j v x = 0 := by
  obtain ⟨s, hs, hx', he⟩ : ∃ s : Set ℝ, IsOpen s ∧ x ∈ closure s ∧ EqOn v 0 s := by
    rcases hx with h | h
    · exact ⟨Iio x, isOpen_Iio, by simp, fun y hy ↦
        hv.zero_outside y (.inl fun i ↦ lt_of_lt_of_le hy (h i))⟩
    · exact ⟨Ioi x, isOpen_Ioi, by simp, fun y hy ↦
        hv.zero_outside y (.inr fun i ↦ lt_of_le_of_lt (h i) hy)⟩
  have hc := (hv.smooth (by omega)).continuous_iteratedDeriv j
    (by exact_mod_cast (show j ≤ m - 2 by omega))
  have hz : EqOn (iteratedDeriv j v) 0 s := fun y hy ↦
    (he.iteratedDeriv_of_isOpen hs j hy).trans iteratedDeriv_const_zero
  exact hz.closure hc continuous_const hx'

end IsNaturalSplineDeriv

variable {σ : Fin (n + 1) → ℝ}

/-- A degree-`k` B-spline whose `k + 2` knots are consecutive sites is a natural spline
derivative of order `k + 1`. The knot sequence repeats the last site after index `n`. -/
theorem _root_.StrictMono.isNaturalSplineDeriv_bSpline (hσ : StrictMono σ)
    {i : ℕ} (hi : i + k + 1 ≤ n) :
    IsNaturalSplineDeriv (k + 1) σ (bSpline (fun j ↦ σ (Fin.clamp j n)) k i) := by
  let t := fun j ↦ σ (Fin.clamp j n)
  have ht : Monotone t := hσ.monotone.comp Fin.clamp_monotone
  have he (j : Fin (n + 1)) : t j = σ j := congrArg σ (Fin.clamp_val_self j)
  constructor
  · intro j hj
    refine ⟨bSplinePoly t k i j, Nat.lt_succ_of_le (natDegree_bSplinePoly_le _ _ _ _),
      fun x hx ↦ bSpline_eq_eval_bSplinePoly ht k i j ?_⟩
    rw [← he j, ← he ⟨j + 1, hj⟩] at hx
    exact Ioo_subset_Ico_self hx
  · intro x hx
    refine bSpline_eq_zero_of_notMem ht k i fun hx' ↦ ?_
    rcases hx with h | h
    · exact (h (Fin.clamp i n)).not_ge hx'.1
    · exact (h (Fin.clamp (i + k + 1) n)).not_ge hx'.2.le
  · intro hk
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    have hcard : (Finset.filter (fun j ↦ t (i + j) = x) (Finset.range (k + 2))).card ≤ 1 := by
      refine Finset.card_le_one_iff.mpr fun {r s} hr hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hr hs
      have h := congrArg Fin.val (hσ.injective (hr.2.trans hs.2.symm))
      simp only [Fin.val_clamp] at h
      omega
    refine (contDiffAt_bSpline ht k i (hcard.trans (by omega))).of_le ?_
    exact_mod_cast (Nat.sub_le_sub_left hcard k).trans' (by omega)

/-- **Minimum energy for natural spline derivatives.** Prescribe arbitrary moments against
the `n - k` degree-`k` B-splines on `n + 1` strictly increasing sites in `[a,b]`. The unique
least-energy solution in `L²[a,b]` has a representative satisfying the natural spline
conditions of order `k + 1`, including for `k = 0` and for an empty system of moments. -/
theorem _root_.StrictMono.exists_isNaturalSplineDeriv_isLeast (hσ : StrictMono σ)
    {a b : ℝ} (hσab : ∀ i, σ i ∈ Icc a b) (k : ℕ) (y : Fin (n - k) → ℝ) :
    let t := fun j ↦ σ (Fin.clamp j n)
    ∃ u : ℝ → ℝ, IsNaturalSplineDeriv (k + 1) σ u ∧ MemLp u 2 (volume.restrict (Icc a b)) ∧
      (∀ i : Fin (n - k), ∫ x in Icc a b, u x * bSpline t k i x = y i) ∧
      ∀ v : ℝ → ℝ, MemLp v 2 (volume.restrict (Icc a b)) →
        (∀ i : Fin (n - k), ∫ x in Icc a b, v x * bSpline t k i x = y i) →
        (∫ x in a..b, u x ^ 2) ≤ ∫ x in a..b, v x ^ 2 ∧
        ((∫ x in a..b, v x ^ 2) = ∫ x in a..b, u x ^ 2 → v =ᵐ[volume.restrict (Icc a b)] u) := by
  intro t
  have ht : Monotone t := hσ.monotone.comp Fin.clamp_monotone
  have hs (i : Fin (n - k)) : Icc (t i) (t (i + k + 1)) ⊆ Icc a b :=
    Icc_subset_Icc (hσab _).1 (hσab _).2
  have hnd (i : Fin (n - k)) : t i < t (i + k + 1) := by
    apply hσ
    rw [Fin.lt_def]
    simp only [Fin.val_clamp]
    omega
  obtain ⟨c, hu, hy, hmin⟩ := ht.exists_sum_mul_bSpline_isLeast hs hnd y
  refine ⟨_, ?_, hu, hy, fun v hv hvy ↦ ?_⟩
  · have heq : (fun x ↦ ∑ i, c i * bSpline t k i x) = ∑ i, c i • bSpline t k i :=
      (Finset.sum_fn Finset.univ (fun i ↦ c i • bSpline t k i)).symm
    rw [heq]
    exact IsNaturalSplineDeriv.sum (Nat.succ_pos k) fun i _ ↦
      (hσ.isNaturalSplineDeriv_bSpline (by omega)).smul (c i)
  · have hab := (hσab 0).1.trans (hσab 0).2
    simpa only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] using
      hmin v hv hvy

end TauCeti
