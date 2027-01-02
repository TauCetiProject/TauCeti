/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.NumberTheory.Ostrowski
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

/-!
# Weak approximation for absolute values restricting to standard ones on `ℚ`

Mathlib's `AbsoluteValue.denseRange_algebraMap_pi` approximates finitely many targets for a family
of nontrivial, pairwise inequivalent absolute values. We give its ε-form for indexed families
and for finite sets in which equivalent absolute values are equal. We verify this last condition
for absolute values that agree on natural-number casts with the real or a `q`-adic absolute
value on `ℚ`.

## Main definitions

* `Rat.AbsoluteValue.IsStandard`: being the real or a `q`-adic absolute value on `ℚ`.

## Main results

* `AbsoluteValue.exists_forall_apply_sub_lt`: simultaneous approximation for an indexed family
  of pairwise inequivalent absolute values.
* `TauCeti.exists_forall_apply_sub_lt`: simultaneous approximation for a finite set of absolute
  values in which equivalent ones are equal.
* `AbsoluteValue.isEquiv_iff_le_one_iff`: absolute values on a field are equivalent if and only if
  they have the same closed unit ball.
* `AbsoluteValue.IsEquiv.eq_of_apply_eq`: equivalent absolute values agreeing at a nonzero element
  where they are not `1` are equal.
* `AbsoluteValue.IsEquiv.eq_of_liesOver`: equivalent absolute values on a field extension lying over
  the same nontrivial absolute value are equal.
* `AbsoluteValue.IsEquiv.eq_of_isStandard`: equivalent absolute values agreeing on natural-number
  casts with standard absolute values on `ℚ` are equal.
* `Rat.AbsoluteValue.not_isNonarchimedean_real`: the real absolute value on `ℚ` is archimedean.
* `AbsoluteValue.not_isNonarchimedean_iff_under_isEquiv_real`: in characteristic zero, an
  absolute value is archimedean exactly when its restriction to `ℚ` is equivalent to the real one.
* `AbsoluteValue.isNontrivial_of_forall_natCast_eq`: agreement on natural-number casts transfers
  nontriviality from an absolute value on `ℚ` to one on a semiring.
-/

public section

/-- **Weak approximation.** A single field element approximates arbitrary targets for a finite
family of pairwise inequivalent nontrivial absolute values. -/
theorem AbsoluteValue.exists_forall_apply_sub_lt {K ι : Type*} [Field K] [Finite ι]
    {a : ι → AbsoluteValue K ℝ}
    (ha : ∀ i, (a i).IsNontrivial) (hne : Pairwise fun i j ↦ ¬ (a i).IsEquiv (a j))
    (z : ι → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : K, ∀ i, a i (x - z i) < ε := by
  let := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := (AbsoluteValue.denseRange_algebraMap_pi ha hne).exists_dist_lt
    (fun i ↦ WithAbs.toAbs (a i) (z i)) hε
  refine ⟨x, fun i ↦ ?_⟩
  simpa [dist_eq_norm', WithAbs.norm_eq_apply_ofAbs, WithAbs.algebraMap_right_apply] using
    (dist_pi_lt_iff hε).mp hx i

namespace TauCeti

/-- **Weak approximation for a finite set of absolute values.** For a finite set `S` of nontrivial
absolute values on a field, any two of which are equal as soon as they are equivalent, every family
of targets is approximated simultaneously by one element of the field. -/
theorem exists_forall_apply_sub_lt {F : Type*} [Field F] (S : Finset (AbsoluteValue F ℝ))
    (hS : ∀ v ∈ S, v.IsNontrivial) (hS' : ∀ v ∈ S, ∀ w ∈ S, v.IsEquiv w → v = w)
    (t : AbsoluteValue F ℝ → F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : F, ∀ v ∈ S, v (x - t v) < ε := by
  obtain ⟨x, hx⟩ := AbsoluteValue.exists_forall_apply_sub_lt (a := fun v : S ↦ v.val)
    (fun v ↦ hS v.val v.property)
    (fun v w hvw h ↦ hvw (Subtype.ext (hS' v.val v.property w.val w.property h)))
    (t ∘ Subtype.val) hε
  exact ⟨x, fun v hv ↦ hx ⟨v, hv⟩⟩

/-- Two absolute values on a field are equivalent if and only if they have the same closed unit
ball. This is the `≤ 1` version of Mathlib's `AbsoluteValue.isEquiv_iff_lt_one_iff`. -/
theorem _root_.AbsoluteValue.isEquiv_iff_le_one_iff {R S : Type*} [Field R] [Semifield S]
    [LinearOrder S] [IsStrictOrderedRing S] {v w : AbsoluteValue R S} :
    v.IsEquiv w ↔ ∀ x, v x ≤ 1 ↔ w x ≤ 1 := by
  refine ⟨fun h _ ↦ h.le_one_iff, fun h ↦ AbsoluteValue.isEquiv_iff_lt_one_iff.2 fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [← one_lt_inv₀ (v.pos hx), ← one_lt_inv₀ (w.pos hx), ← map_inv₀, ← map_inv₀, ← not_le,
    ← not_le, h]

/-- Two equivalent absolute values on a field are equal as soon as they agree at a nonzero element
at which they do not take the value `1`. -/
theorem _root_.AbsoluteValue.IsEquiv.eq_of_apply_eq {F : Type*} [Field F]
    {v w : AbsoluteValue F ℝ} (h : v.IsEquiv w) {x : F} (hx : x ≠ 0) (hv : v x ≠ 1)
    (hvw : v x = w x) : v = w := by
  obtain ⟨c, _, hcw⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have h1 : v x ^ c = v x ^ (1 : ℝ) := by
    rw [Real.rpow_one, congrFun hcw x, hvw]
  have hc1 : c = 1 := (Real.rpow_right_inj (v.pos hx) hv).mp h1
  ext y
  rw [← congrFun hcw y, hc1, Real.rpow_one]

/-- Equivalent absolute values of an extension `L / K` lying over the same nontrivial absolute
value of `K` are equal. -/
theorem _root_.AbsoluteValue.IsEquiv.eq_of_liesOver {K L : Type*} [Field K] [Field L] [Algebra K L]
    {v : AbsoluteValue K ℝ} (hv : v.IsNontrivial) {u w : AbsoluteValue L ℝ} [u.LiesOver v]
    [w.LiesOver v] (h : u.IsEquiv w) : u = w := by
  obtain ⟨a, ha, ha1⟩ := hv
  exact h.eq_of_apply_eq (x := algebraMap K L a) (by simpa using ha)
    (by rwa [AbsoluteValue.LiesOver.apply_algebraMap v])
    (by rw [AbsoluteValue.LiesOver.apply_algebraMap v,
      AbsoluteValue.LiesOver.apply_algebraMap v])

/-- The standard absolute values on `ℚ`: the real one and the `q`-adic ones. -/
def _root_.Rat.AbsoluteValue.IsStandard (a : AbsoluteValue ℚ ℝ) : Prop :=
  a = Rat.AbsoluteValue.real ∨ ∃ (q : ℕ) (_ : Fact q.Prime), a = Rat.AbsoluteValue.padic q

/-- An absolute value on `ℚ` is standard if and only if it is the real or a `q`-adic one. -/
theorem _root_.Rat.AbsoluteValue.isStandard_iff {a : AbsoluteValue ℚ ℝ} :
    Rat.AbsoluteValue.IsStandard a ↔
      a = Rat.AbsoluteValue.real ∨ ∃ (q : ℕ) (_ : Fact q.Prime), a = Rat.AbsoluteValue.padic q :=
  .rfl

/-- The real absolute value on `ℚ` is standard. -/
theorem _root_.Rat.AbsoluteValue.IsStandard.real :
    Rat.AbsoluteValue.IsStandard Rat.AbsoluteValue.real :=
  .inl rfl

/-- The `q`-adic absolute value on `ℚ` is standard. -/
theorem _root_.Rat.AbsoluteValue.IsStandard.padic (q : ℕ) [Fact q.Prime] :
    Rat.AbsoluteValue.IsStandard (Rat.AbsoluteValue.padic q) :=
  .inr ⟨q, inferInstance, rfl⟩

/-- The real absolute value on `ℚ` is archimedean: it takes the value `2` at `1 + 1`. -/
theorem _root_.Rat.AbsoluteValue.not_isNonarchimedean_real :
    ¬ IsNonarchimedean Rat.AbsoluteValue.real := fun h ↦ by
  have := h 1 1
  norm_num at this

/-- An absolute value on a field of characteristic zero is archimedean if and only if its
restriction to `ℚ` is equivalent to the real absolute value. The forward direction is Mathlib's
`Rat.AbsoluteValue.under_isEquiv_real_of_not_isNonarchimedean`. -/
theorem _root_.AbsoluteValue.not_isNonarchimedean_iff_under_isEquiv_real {K : Type*} [Field K]
    [CharZero K] {v : AbsoluteValue K ℝ} :
    ¬ IsNonarchimedean v ↔ (v.under ℚ).IsEquiv Rat.AbsoluteValue.real :=
  ⟨Rat.AbsoluteValue.under_isEquiv_real_of_not_isNonarchimedean, fun h hv ↦
    Rat.AbsoluteValue.not_isNonarchimedean_real
      (h.isNonarchimedean_iff.1 (AbsoluteValue.isNonarchimedean_comp hv _))⟩

/-- A standard absolute value on `ℚ` is nontrivial. -/
theorem _root_.Rat.AbsoluteValue.IsStandard.isNontrivial {a : AbsoluteValue ℚ ℝ}
    (ha : Rat.AbsoluteValue.IsStandard a) : a.IsNontrivial := by
  rcases ha with rfl | ⟨q, hq, rfl⟩
  · exact ⟨2, two_ne_zero, by norm_num⟩
  · refine ⟨q, Nat.cast_ne_zero.mpr hq.out.ne_zero, ?_⟩
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime.ne

-- This is the Ostrowski uniqueness argument from `Rat.AbsoluteValue.IsStandard.eq_of_isEquiv`,
-- based on Mathlib's `Rat.AbsoluteValue.equiv_padic_of_bounded`.
/-- Equivalent p-adic absolute values on `ℚ` have the same prime. -/
theorem _root_.Rat.AbsoluteValue.eq_of_padic_isEquiv_padic {p q : ℕ} [Fact p.Prime]
    [Fact q.Prime] (h : (Rat.AbsoluteValue.padic p).IsEquiv (Rat.AbsoluteValue.padic q)) :
    p = q :=
  (Rat.AbsoluteValue.equiv_padic_of_bounded
    (Rat.AbsoluteValue.IsStandard.padic p).isNontrivial
    fun n ↦ by exact_mod_cast Rat.AbsoluteValue.padic_le_one p n).unique ⟨‹_›, .rfl⟩ ⟨‹_›, h⟩

/-- Two equivalent standard absolute values on `ℚ` are equal. -/
theorem _root_.Rat.AbsoluteValue.IsStandard.eq_of_isEquiv {a b : AbsoluteValue ℚ ℝ}
    (ha : Rat.AbsoluteValue.IsStandard a) (hb : Rat.AbsoluteValue.IsStandard b) (h : a.IsEquiv b) :
    a = b := by
  rcases ha with rfl | ⟨q, _, rfl⟩ <;> rcases hb with rfl | ⟨q', _, rfl⟩
  · rfl
  · exact absurd h (Rat.AbsoluteValue.not_real_isEquiv_padic q')
  · exact absurd h.symm (Rat.AbsoluteValue.not_real_isEquiv_padic q)
  · obtain rfl := Rat.AbsoluteValue.eq_of_padic_isEquiv_padic h
    rfl

/-- A nontrivial absolute value on `ℚ` takes a value other than `1` at a nonzero natural number. -/
theorem _root_.AbsoluteValue.IsNontrivial.exists_nat_ne_one {a : AbsoluteValue ℚ ℝ}
    (ha : a.IsNontrivial) : ∃ n : ℕ, n ≠ 0 ∧ a n ≠ 1 := by
  contrapose! ha
  refine (AbsoluteValue.isNontrivial_iff_ne_trivial a).not_left.mpr <|
    Rat.AbsoluteValue.eq_on_nat_iff_eq.mp fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [ha n hn, hn]

/-- **Equivalent absolute values agreeing on natural-number casts with standard absolute values
on `ℚ` are equal.** -/
theorem _root_.AbsoluteValue.IsEquiv.eq_of_isStandard {F : Type*} [Field F]
    {v w : AbsoluteValue F ℝ} (h : v.IsEquiv w) {a b : AbsoluteValue ℚ ℝ}
    (ha : Rat.AbsoluteValue.IsStandard a) (hb : Rat.AbsoluteValue.IsStandard b)
    (hva : ∀ n : ℕ, v n = a n) (hwb : ∀ n : ℕ, w n = b n) : v = w := by
  obtain ⟨c, hc, hcw⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hab : a = b := ha.eq_of_isEquiv hb <|
    Rat.AbsoluteValue.exists_nat_rpow_iff_isEquiv.mp ⟨c, hc, fun n ↦ by
      rw [← hva, ← hwb]
      exact congrFun hcw (n : F)⟩
  obtain ⟨n, hn, hn'⟩ := ha.isNontrivial.exists_nat_ne_one
  exact h.eq_of_apply_eq (x := (n : F))
    (v.ne_zero_iff.mp (by rw [hva]; exact a.ne_zero (Nat.cast_ne_zero.mpr hn))) (by rwa [hva])
    (by rw [hva, hwb, hab])

/-- An absolute value agreeing on natural-number casts with a nontrivial absolute value on `ℚ` is
nontrivial. -/
theorem _root_.AbsoluteValue.isNontrivial_of_forall_natCast_eq {F : Type*} [Semiring F]
    {v : AbsoluteValue F ℝ} {a : AbsoluteValue ℚ ℝ} (ha : a.IsNontrivial)
    (hva : ∀ n : ℕ, v n = a n) : v.IsNontrivial := by
  obtain ⟨n, hn, hn'⟩ := ha.exists_nat_ne_one
  exact ⟨n, v.ne_zero_iff.mp (by rw [hva]; exact a.ne_zero (Nat.cast_ne_zero.mpr hn)),
    by rwa [hva]⟩

end TauCeti
