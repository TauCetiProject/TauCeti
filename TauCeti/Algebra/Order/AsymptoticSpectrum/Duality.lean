/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.Extension
public import TauCeti.Algebra.Order.AsymptoticSpectrum.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Zorn

/-!
# Strassen's duality theorem

The asymptotic preorder is precisely comparison at all points of the asymptotic spectrum.
In particular, a failed comparison gives a real-valued witness, even when the original
preorder is far from total.

We extend the preorder to a maximal Strassen preorder, which is necessarily total.
For a total preorder the rational lower and upper bounds on a class determine a real
value. Rounding multiples of each class between consecutive natural numbers gives
simultaneous approximations to these values that respect sums and products in the limit.
To separate two elements we first impose a strict gap, so that even a non-strictly
monotone spectral point of the extension distinguishes them.

## Main results

* `TauCeti.IsStrassenPreorder.asymptoticSpectrum_nonempty` gives a spectral point.
* `TauCeti.exists_mem_asymptoticSpectrum_lt` separates elements when comparison fails.
* `TauCeti.asympLE_iff_forall_mem_asymptoticSpectrum` characterizes the asymptotic preorder.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
* J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*, PhD thesis,
  University of Amsterdam, 2018, Lemmas 2.6–2.11 and Theorem 2.12.
-/

public section

open Filter Topology

namespace TauCeti

variable {R : Type*} [Zero R] [One R] [Add R] [Mul R] {le : R → R → Prop}

/-! ### Maximal extensions -/

namespace IsStrassenPreorder

/-- A nonempty directed union of Strassen preorders is a Strassen preorder. -/
theorem sSup_of_directedOn {s : Set (R → R → Prop)} (hs : s.Nonempty)
    (hd : DirectedOn (· ≤ ·) s) (h : ∀ r ∈ s, IsStrassenPreorder r) :
    IsStrassenPreorder (sSup s) := by
  obtain ⟨r, hr⟩ := hs
  have hr' := h r hr
  have inc := le_sSup hr
  have equiv {a b} (hab : AntisymmRel r a b) : AntisymmRel (sSup s) a b :=
    ⟨inc _ _ hab.1, inc _ _ hab.2⟩
  have mem {a b} : sSup s a b ↔ ∃ t ∈ s, t a b := by
    simp only [sSup_eq_iSup, iSup_apply, iSup_Prop_eq, exists_prop]
  refine {
    refl_le := fun a => inc _ _ (hr'.refl_le a)
    trans_le := ?_
    add_comm_le := fun a b => inc _ _ (hr'.add_comm_le a b)
    add_assoc_equiv := fun a b c => equiv (hr'.add_assoc_equiv a b c)
    zero_add_equiv := fun a => equiv (hr'.zero_add_equiv a)
    mul_comm_le := fun a b => inc _ _ (hr'.mul_comm_le a b)
    mul_assoc_equiv := fun a b c => equiv (hr'.mul_assoc_equiv a b c)
    one_mul_equiv := fun a => equiv (hr'.one_mul_equiv a)
    zero_mul_equiv := fun a => equiv (hr'.zero_mul_equiv a)
    mul_add_equiv := fun a b c => equiv (hr'.mul_add_equiv a b c)
    add_right_mono := ?_
    mul_right_mono := ?_
    unaryCast_le_iff := ?_
    exists_le_unaryCast_mul := ?_ }
  · intro a b c hab hbc
    obtain ⟨t, ht, ht'⟩ := mem.mp hab
    obtain ⟨u, hu, hu'⟩ := mem.mp hbc
    obtain ⟨v, hv, htv, huv⟩ := hd t ht u hu
    exact le_sSup hv _ _ ((h v hv).trans_le a b c (htv _ _ ht') (huv _ _ hu'))
  · intro a b c hab
    obtain ⟨t, ht, ht'⟩ := mem.mp hab
    exact le_sSup ht _ _ ((h t ht).add_right_mono a b c ht')
  · intro a b c hab
    obtain ⟨t, ht, ht'⟩ := mem.mp hab
    exact le_sSup ht _ _ ((h t ht).mul_right_mono a b c ht')
  · intro m n
    refine ⟨fun hmn => ?_, fun hmn => inc _ _ ((hr'.unaryCast_le_iff m n).2 hmn)⟩
    obtain ⟨t, ht, ht'⟩ := mem.mp hmn
    exact ((h t ht).unaryCast_le_iff m n).1 ht'
  · intro a b hb
    obtain ⟨n, hn⟩ := hr'.exists_le_unaryCast_mul a b fun h₀ => hb (inc _ _ h₀)
    exact ⟨n, inc _ _ hn⟩

/-- Every Strassen preorder is contained in a maximal one. -/
theorem exists_maximal (hP : IsStrassenPreorder le) :
    ∃ r, le ≤ r ∧ Maximal IsStrassenPreorder r := by
  refine zorn_le_nonempty₀ {r | IsStrassenPreorder r} ?_ le hP
  intro s hs hc r hr
  exact ⟨sSup s, sSup_of_directedOn ⟨r, hr⟩ hc.directedOn (fun _ ht => hs ht),
    fun _ ht => le_sSup ht⟩

/-- A maximal Strassen preorder equals its asymptotic preorder. -/
theorem asympLE_eq_of_maximal (hm : Maximal IsStrassenPreorder le) : asympLE le = le :=
  hm.eq_of_ge (isStrassenPreorder_asympLE hm.1) (fun _ _ => asympLE_of_le hm.1)

/-- A maximal Strassen preorder compares every pair of elements. -/
theorem total_of_maximal (hm : Maximal IsStrassenPreorder le) : Std.Total le := by
  constructor
  intro a b
  refine or_iff_not_imp_right.mpr fun hba => ?_
  have he := isStrassenPreorder_extendLE hm.1 (asympLE_eq_of_maximal hm).le hba
  exact hm.2 he (fun _ _ => extendLE_of_le hm.1) a b (extendLE_self hm.1)

/-! ### Rational approximation in a total preorder -/

variable (hP : IsStrassenPreorder le)

/-- An upper rational bound on a class dominates every lower rational bound. -/
private theorem div_le_div_of_bounds {x : hP.Classes} {m n p q : ℕ}
    (hn : 0 < n) (hq : 0 < q) (hl : (m : hP.Classes) ≤ n * x) (hu : q * x ≤ p) :
    (m : ℝ) / n ≤ (p : ℝ) / q := by
  have h : (m : hP.Classes) * q ≤ p * n := calc
    _ ≤ n * x * q := mul_le_mul_of_nonneg_right hl (hP.zero_le _)
    _ = q * x * n := by ring
    _ ≤ p * n := mul_le_mul_of_nonneg_right hu (hP.zero_le _)
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le] at h
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by exact_mod_cast h)

/-- Choose a real value between all lower and upper rational bounds on a class. -/
private theorem exists_between_bounds (x : hP.Classes) :
    ∃ v : ℝ, (∀ m n : ℕ, 0 < n → (m : hP.Classes) ≤ n * x → (m : ℝ) / n ≤ v) ∧
      ∀ p q : ℕ, 0 < q → q * x ≤ p → v ≤ (p : ℝ) / q := by
  let s := {r : ℝ | ∃ m n : ℕ, 0 < n ∧ (m : hP.Classes) ≤ n * x ∧ r = (m : ℝ) / n}
  have hs : s.Nonempty := ⟨_, 0, 1, one_pos, by simpa using hP.zero_le x, rfl⟩
  have upper (p q : ℕ) (hq : 0 < q) (hu : q * x ≤ p) : (p : ℝ) / q ∈ upperBounds s := by
    rintro _ ⟨m, n, hn, hl, rfl⟩
    exact hP.div_le_div_of_bounds hn hq hl hu
  obtain ⟨p, hp⟩ := hP.exists_le_natCast_mul x one_ne_zero
  have hb : BddAbove s := ⟨_, upper p 1 one_pos (by simpa using hp)⟩
  exact ⟨sSup s, fun m n hn hl => le_csSup hb ⟨m, n, hn, hl, rfl⟩,
    fun p q hq hu => csSup_le hs (upper p q hq hu)⟩

/-- Totality puts each class between consecutive natural numbers. -/
private theorem exists_nat_bounds (ht : Std.Total le) (x : hP.Classes) :
    ∃ m : ℕ, (m : hP.Classes) ≤ x ∧ x ≤ ((m + 1 : ℕ) : hP.Classes) := by
  let s := {m : ℕ | (m : hP.Classes) ≤ x}
  have hs : s.Nonempty := ⟨0, by simpa [s] using hP.zero_le x⟩
  obtain ⟨p, hp⟩ := hP.exists_le_natCast_mul x one_ne_zero
  rw [mul_one] at hp
  have hb : BddAbove s := ⟨p, fun m hm => Nat.cast_le.mp (le_trans hm hp)⟩
  have total : ∀ y z : hP.Classes, y ≤ z ∨ z ≤ y := by
    refine hP.toClasses_surjective.forall₂.2 fun a b => ?_
    simpa only [toClasses_le_toClasses] using ht.total a b
  refine ⟨sSup s, Nat.sSup_mem hs hb, (total _ _).resolve_right fun h => ?_⟩
  exact (Nat.lt_succ_self _).not_ge (le_csSup hb h)

/-- Lower and upper fractions with denominator `n` converge to the same value. -/
private theorem exists_tendsto_div (ht : Std.Total le) (x : hP.Classes) (v : ℝ)
    (hl : ∀ m n : ℕ, 0 < n → (m : hP.Classes) ≤ n * x → (m : ℝ) / n ≤ v)
    (hu : ∀ m n : ℕ, 0 < n → n * x ≤ m → v ≤ (m : ℝ) / n) :
    ∃ l u : ℕ → ℕ, (∀ n : ℕ, (l n : hP.Classes) ≤ n * x) ∧
      (∀ n : ℕ, n * x ≤ u n) ∧ Tendsto (fun n => (l n : ℝ) / n) atTop (𝓝 v) ∧
      Tendsto (fun n => (u n : ℝ) / n) atTop (𝓝 v) := by
  choose l h₁ h₂ using fun n : ℕ => hP.exists_nat_bounds ht (n * x)
  have hlim : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun n => (l n : ℝ) / n) atTop (𝓝 v) := by
    have hsub : Tendsto (fun n : ℕ => v - 1 / (n : ℝ)) atTop (𝓝 v) := by
      simpa using tendsto_const_nhds (x := v) |>.sub hlim
    refine hsub.squeeze' tendsto_const_nhds ?_ ((eventually_gt_atTop 0).mono fun n hn =>
      hl _ _ hn (h₁ n))
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sub_le_iff_le_add, ← add_div]
    simpa only [Nat.cast_add, Nat.cast_one] using hu _ _ hn (h₂ n)
  refine ⟨l, fun n => l n + 1, h₁, h₂, hlo, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hlo.add hlim

include hP in
/-- A total Strassen preorder admits a spectral point. -/
private theorem asymptoticSpectrum_nonempty_of_total (ht : Std.Total le) :
    (asymptoticSpectrum le).Nonempty := by
  choose v hl hu using hP.exists_between_bounds
  choose l u hlo hup tl tu using fun x => hP.exists_tendsto_div ht x (v x) (hl x) (hu x)
  refine ⟨fun a => v (hP.toClasses a), mem_asymptoticSpectrum_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a b
    rw [toClasses_add]
    generalize hP.toClasses a = x, hP.toClasses b = y
    refine le_antisymm (ge_of_tendsto ((tu x).add (tu y)) ?_)
      (le_of_tendsto ((tl x).add (tl y)) ?_)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [← add_div, ← Nat.cast_add]
      apply hu _ _ _ hn
      simpa only [mul_add, Nat.cast_add] using _root_.add_le_add (hup x n) (hup y n)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [← add_div, ← Nat.cast_add]
      apply hl _ _ _ hn
      simpa only [mul_add, Nat.cast_add] using _root_.add_le_add (hlo x n) (hlo y n)
  · intro a b
    rw [toClasses_mul]
    generalize hP.toClasses a = x, hP.toClasses b = y
    refine le_antisymm (ge_of_tendsto ((tu x).mul (tu y)) ?_)
      (le_of_tendsto ((tl x).mul (tl y)) ?_)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
      apply hu _ _ _ (Nat.mul_pos hn hn)
      rw [Nat.cast_mul, Nat.cast_mul, mul_mul_mul_comm]
      exact _root_.mul_le_mul (hup x n) (hup y n) (hP.zero_le _) (hP.zero_le _)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
      apply hl _ _ _ (Nat.mul_pos hn hn)
      rw [Nat.cast_mul, Nat.cast_mul, mul_mul_mul_comm]
      exact _root_.mul_le_mul (hlo x n) (hlo y n) (hP.zero_le _) (hP.zero_le _)
  · rw [toClasses_one]
    exact le_antisymm (by simpa using hu 1 1 1 one_pos (by simp))
      (by simpa using hl 1 1 1 one_pos (by simp))
  · intro a b hab
    refine le_of_tendsto (tl (hP.toClasses a)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hl _ _ _ hn ((hlo _ n).trans
      (mul_le_mul_of_nonneg_left (hP.toClasses_le_toClasses.mpr hab) (hP.zero_le _)))

include hP in
/-- Every Strassen preorder admits a spectral point. -/
theorem asymptoticSpectrum_nonempty : (asymptoticSpectrum le).Nonempty := by
  obtain ⟨r, hr, hm⟩ := hP.exists_maximal
  exact (hm.1.asymptoticSpectrum_nonempty_of_total (total_of_maximal hm)).mono
    (asymptoticSpectrum_antitone hr)

end IsStrassenPreorder

/-! ### Separation and duality -/

/-- A spectral point preserves asymptotic comparison. -/
theorem AsymptoticSpectrum.mono_asympLE {φ : R → ℝ} (hφ : φ ∈ asymptoticSpectrum le)
    (hP : IsStrassenPreorder le) {a b : R} (hab : asympLE le a b) : φ a ≤ φ b := by
  obtain ⟨f, hf, h⟩ := asympLE_iff.mp hab
  have hb : 0 ≤ φ b := AsymptoticSpectrum.nonneg hφ (hP.zero_add_equiv 0)
    (hP.toClasses_le_toClasses.mp (by rw [hP.toClasses_zero]; exact hP.zero_le _))
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((f n : ℝ) / n) * φ b)
      atTop (𝓝 (φ b)) := by
    simpa using ((Real.continuousAt_const_rpow (a := 2)).tendsto.comp hf).mul_const (φ b)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast]
  simpa only [AsymptoticSpectrum.map_npowRec hφ, AsymptoticSpectrum.map_mul hφ,
    AsymptoticSpectrum.map_unaryCast hφ (hP.zero_add_equiv 0), Nat.cast_pow, Nat.cast_ofNat]
    using AsymptoticSpectrum.mono hφ (h n)

variable (hP : IsStrassenPreorder le)
include hP

/-- If `a` is not asymptotically below `b`, some spectral point takes a strictly larger
value at `a` than at `b`. -/
theorem exists_mem_asymptoticSpectrum_lt {a b : R} (hab : ¬ asympLE le a b) :
    ∃ φ ∈ asymptoticSpectrum le, φ b < φ a := by
  -- First amplify the failure so that the extension forces a gap of at least one.
  obtain ⟨n, hn⟩ := not_forall.mp (mt (asympLE_cancel hP (a := a) (b := b) (c := 1)).2.2 hab)
  have hQ := isStrassenPreorder_asympLE hP
  have he := isStrassenPreorder_extendLE hQ (by simp [asympLE_asympLE hP]) hn
  obtain ⟨φ, hφ⟩ := he.asymptoticSpectrum_nonempty
  have hφ' : φ ∈ asymptoticSpectrum le :=
    asymptoticSpectrum_antitone (fun _ _ h => extendLE_of_le hQ (asympLE_of_le hP h)) hφ
  refine ⟨φ, hφ', ?_⟩
  have gap := AsymptoticSpectrum.mono hφ (extendLE_self hQ)
  simp only [AsymptoticSpectrum.map_add hφ', AsymptoticSpectrum.map_mul hφ',
    AsymptoticSpectrum.map_one hφ',
    AsymptoticSpectrum.map_unaryCast hφ' (hP.zero_add_equiv 0)] at gap
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le (lt_add_one _) gap) (Nat.cast_nonneg n)

/-- Strassen's duality theorem. Asymptotic comparison is equivalent to pointwise
comparison on the entire asymptotic spectrum. -/
theorem asympLE_iff_forall_mem_asymptoticSpectrum (a b : R) :
    asympLE le a b ↔ ∀ φ ∈ asymptoticSpectrum le, φ a ≤ φ b := by
  refine ⟨fun hab _ hφ => AsymptoticSpectrum.mono_asympLE hφ hP hab, fun h => ?_⟩
  by_contra hab
  obtain ⟨φ, hφ, hlt⟩ := exists_mem_asymptoticSpectrum_lt hP hab
  exact hlt.not_ge (h φ hφ)

end TauCeti
