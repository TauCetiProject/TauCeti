/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Pi
public import TauCeti.NumberTheory.DiophantineApproximation.SimultaneousExponent
import TauCeti.NumberTheory.DiophantineApproximation.Irrationality

/-!
# Primitive simultaneous approximation

An exact simultaneous approximation gives infinitely many denominators by scaling.
Requiring the denominator and all numerators together to have gcd one removes these
repetitions. We use `Option ι` for the coordinates of the integer vector, with the
denominator at `none` and the numerator for coordinate `i` at `some i`.

* `TauCeti.infinite_primitive_simultaneous_iff` characterizes when infinitely many
  denominators survive reduction at a given positive exponent.
* `TauCeti.simultaneous_dirichlet_primitive_iff` gives the Dirichlet exponent
  with primitive tuples precisely when some coordinate is irrational. It counts
  distinct positive denominators, so in particular the tuples are distinct.

The starting point is `TauCeti.infinite_simultaneousApproximationDenominators_inv_card`.
Reduction and uniqueness on a rational ray use `TauCeti.exists_eq_nsmul_isPrimitive`
and `TauCeti.IsPrimitive.eq_of_pos_zsmul_eq`.

## References

* J.-H. Evertse, *Diophantine Approximation* (2019), Chapter 1, Theorem 1.4(ii), p. 3,
  and Chapter 2, Corollary 2.7(i), p. 21.
-/

public section

open Filter Topology

namespace TauCeti

variable {ι : Type*} {θ : ι → ℝ} {w : ℝ}

-- Dividing out the common factor cannot increase the denominator or any linear error.
private theorem exists_primitive_le_of_abs_mul_sub_le [Finite ι] {q : ℕ} (hq : 0 < q)
    {p : ι → ℤ} {δ : ℝ} (hp : ∀ i, |(q : ℝ) * θ i - p i| ≤ δ) :
    ∃ r : ℕ, 0 < r ∧ r ≤ q ∧ ∃ a : ι → ℤ, IsPrimitive (Option.elim · (r : ℤ) a) ∧
      ∀ i, |(r : ℝ) * θ i - a i| ≤ δ := by
  have hne : (Option.elim · (q : ℤ) p) ≠ 0 := by
    intro he
    exact hq.ne' (by simpa using congrFun he none)
  obtain ⟨d, v, hd, hv, he⟩ := exists_eq_nsmul_isPrimitive hne
  have hqv : (q : ℤ) = d * v none := by simpa using congrFun he none
  have hv₀ := pos_of_mul_pos_right (hqv ▸ Int.natCast_pos.mpr hq) (Int.natCast_nonneg d)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hv₀.le
  have hr₀ : 0 < r := by exact_mod_cast hr ▸ hv₀
  have hqr : q = d * r := by rw [hr] at hqv; exact_mod_cast hqv
  refine ⟨r, hr₀, hqr.symm ▸ Nat.le_mul_of_pos_left r hd, fun i ↦ v (some i), ?_, fun i ↦ ?_⟩
  · have hv' : (Option.elim · (r : ℤ) (fun i ↦ v (some i))) = v := by
      funext i
      cases i <;> simp [hr]
    rwa [hv']
  · have hpi : p i = d * v (some i) := by simpa using congrFun he (some i)
    calc
      _ ≤ (d : ℝ) * |(r : ℝ) * θ i - v (some i)| :=
        le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hd)
      _ = |(q : ℝ) * θ i - p i| := by
        rw [hqr, hpi]
        push_cast
        rw [mul_assoc, ← mul_sub, abs_mul, Nat.abs_cast]
      _ ≤ δ := hp i

-- Two exact primitive approximations with positive denominators lie on the same ray.
private theorem eq_of_primitive_exact {q r : ℕ} {p a : ι → ℤ}
    (hq : 0 < q) (hr : 0 < r) (hp : IsPrimitive (Option.elim · (q : ℤ) p))
    (ha : IsPrimitive (Option.elim · (r : ℤ) a))
    (hqp : ∀ i, (q : ℝ) * θ i = p i) (hra : ∀ i, (r : ℝ) * θ i = a i) :
    q = r := by
  have he := hp.eq_of_pos_zsmul_eq ha (Int.natCast_pos.mpr hr) (Int.natCast_pos.mpr hq)
  suffices h : (r : ℤ) • (Option.elim · (q : ℤ) p) =
      (q : ℤ) • (Option.elim · (r : ℤ) a) by
    simpa using congrFun (he h) none
  funext i
  cases i with
  | none => simp [mul_comm]
  | some i =>
    have h : (r : ℝ) * p i = (q : ℝ) * a i := by rw [← hqp, ← hra, mul_left_comm]
    simp only [Pi.smul_apply, Option.elim_some, smul_eq_mul]
    exact_mod_cast h

/-- At every positive exponent, infinitely many simultaneous approximations can be taken
primitive exactly when there are infinitely many unrestricted denominators and at least one
coordinate is irrational. -/
theorem infinite_primitive_simultaneous_iff [Finite ι] (hw : 0 < w) :
    {q : ℕ | 0 < q ∧ ∃ p : ι → ℤ, IsPrimitive (Option.elim · (q : ℤ) p) ∧
      ∀ i, |(q : ℝ) * θ i - p i| ≤ (q : ℝ) ^ (-w)}.Infinite ↔
      (simultaneousApproximationDenominators θ w).Infinite ∧ ∃ i, Irrational (θ i) := by
  have hlim : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (-w)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hw).comp tendsto_natCast_atTop_atTop
  constructor
  · intro h
    refine ⟨Set.Infinite.mono ?_ h, ?_⟩
    · rintro q ⟨hq, p, _, hp⟩
      exact mem_simultaneousApproximationDenominators.mpr ⟨hq, p, hp⟩
    by_contra! hrat
    choose t ht using fun i ↦ exists_rat_of_not_irrational (hrat i)
    have hsmall : ∀ᶠ q : ℕ in atTop, ∀ i, (q : ℝ) ^ (-w) < ((t i).den : ℝ)⁻¹ :=
      eventually_all.mpr fun i ↦
        hlim.eventually (gt_mem_nhds (inv_pos.mpr (Nat.cast_pos.mpr (t i).den_pos)))
    have hexact : ∃ᶠ q : ℕ in atTop, 0 < q ∧ ∃ p : ι → ℤ,
        IsPrimitive (Option.elim · (q : ℤ) p) ∧ ∀ i, (q : ℝ) * θ i = p i := by
      refine ((Nat.frequently_atTop_iff_infinite.mpr h).and_eventually hsmall).mono ?_
      rintro q ⟨⟨hq, p, hpr, hp⟩, hlt⟩
      refine ⟨hq, p, hpr, fun i ↦ ?_⟩
      by_contra hn
      have hne : (p i : ℝ) ≠ t i * (q : ℤ) := by
        simpa only [Int.cast_natCast, ← ht i, mul_comm] using Ne.symm hn
      have hle := (t i).inv_den_le_abs_sub_mul hne
      rw [Int.cast_natCast, ← ht i, mul_comm, abs_sub_comm] at hle
      exact (hlt i).not_ge (hle.trans (hp i))
    obtain ⟨q, hq, p, hp, hqp⟩ := hexact.exists
    obtain ⟨r, ⟨hr, a, ha, hra⟩, hqr⟩ := (hexact.and_eventually (eventually_gt_atTop q)).exists
    exact hqr.ne (eq_of_primitive_exact hq hr hp ha hqp hra)
  · rintro ⟨h, i, hi⟩
    refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
    -- Choose a linear error below every possible error for reduced denominators up to N.
    have hsmall : ∀ᶠ q : ℕ in atTop, ∀ k ∈ Finset.Icc 1 N,
        (q : ℝ) ^ (-w) < |k * θ i - round (k * θ i)| := by
      refine (eventually_all_finset _).mpr fun k hk ↦ hlim.eventually (gt_mem_nhds ?_)
      exact abs_pos.mpr (sub_ne_zero.mpr ((hi.natCast_mul
        (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)).ne_int _))
    obtain ⟨q, hq, hsmallq⟩ :=
      ((Nat.frequently_atTop_iff_infinite.mpr h).and_eventually hsmall).exists
    obtain ⟨hq, p, hp⟩ := mem_simultaneousApproximationDenominators.mp hq
    obtain ⟨r, hr, hrq, a, ha, he⟩ := exists_primitive_le_of_abs_mul_sub_le hq hp
    refine ⟨r, ⟨hr, a, ha, fun j ↦ (he j).trans ?_⟩, ?_⟩
    · exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hrq)
        (neg_nonpos.mpr hw.le)
    · by_contra! hrN
      exact (hsmallq r (Finset.mem_Icc.mpr ⟨hr, hrN⟩)).not_ge
        ((round_le _ (a i)).trans (he i))

/-- **Primitive simultaneous Dirichlet approximation.** For a family of `n` real numbers,
infinitely many distinct positive denominators admit a primitive tuple of numerators and
denominator with every error at most `q ^ (-1 - 1/n)` if and only if some coordinate is
irrational. The gcd ranges over the whole tuple, including the denominator. -/
theorem simultaneous_dirichlet_primitive_iff [Fintype ι] (θ : ι → ℝ) :
    {q : ℕ | 0 < q ∧ ∃ p : ι → ℤ, Finset.univ.gcd (Option.elim · (q : ℤ) p) = 1 ∧
      ∀ i, |θ i - (p i : ℝ) / q| ≤ (q : ℝ) ^ (-1 - (Fintype.card ι : ℝ)⁻¹)}.Infinite ↔
      ∃ i, Irrational (θ i) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp only [IsEmpty.exists_iff, iff_false, Set.not_infinite]
    refine (Set.finite_singleton 1).subset ?_
    rintro q ⟨_, p, hp, _⟩
    have hdef : (default : Option ι) = none := Subsingleton.elim _ _
    simpa [hdef, Int.normalize_natCast] using hp
  | inr h =>
    have hw : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    refine Iff.trans ?_ ((infinite_primitive_simultaneous_iff hw).trans
      (and_iff_right (infinite_simultaneousApproximationDenominators_inv_card θ)))
    apply iff_of_eq
    congr 1
    ext q
    simp only [Set.mem_ofPred_eq, isPrimitive_pi_iff_gcd_eq_one]
    refine and_congr_right fun hq ↦ exists_congr fun p ↦ and_congr_right fun _ ↦
      forall_congr' fun i ↦ ?_
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have he (w : ℝ) : -1 - w = -w - 1 := by ring
    rw [he, Real.rpow_sub_one hq'.ne', le_div_iff₀ hq']
    suffices |θ i - (p i : ℝ) / q| * q = |(q : ℝ) * θ i - p i| by rw [this]
    calc
      _ = |(θ i - (p i : ℝ) / q) * q| := by rw [abs_mul, abs_of_pos hq']
      _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hq'.ne', mul_comm]

end TauCeti
