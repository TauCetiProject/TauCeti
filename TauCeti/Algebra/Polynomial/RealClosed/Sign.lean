/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.FieldTheory.RealClosure.IVT
public import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.Eval.Infinity
public import Mathlib.Basic.Sign.Basic
import TauCeti.Data.Finset.Jumps

/-! # Polynomial signs between roots in a real closed field

Signs are constant on root-free intervals, so a polynomial without roots has the sign of its
leading coefficient everywhere. More generally, away from the roots, the sign is determined by
that coefficient and the parity of the number of roots strictly to the right, with multiplicity
(`Polynomial.sign_eval_of_notMem_roots_toFinset`). A polynomial without roots in `Set.Ici b`
has at `b` the sign of its leading coefficient, and one without roots in `Set.Iic b` has at `b`
the sign of `leadingCoeff * (-1) ^ natDegree`. Up to the next root on either side of a point,
a polynomial has the algebraic one-sided signs `derivSignLeft` and `derivSignRight` of that point.
Consequently a polynomial changes sign across an isolated root exactly when the root has odd
multiplicity, and at a simple root the signs on either side are determined by the sign of the
derivative. Between two nonroots, the change of sign is the sum of the jumps
`derivSignRight - derivSignLeft` of the one-sided signs at the roots in between. A polynomial has
constant sign on any set that none of its roots of odd multiplicity separates
(`Polynomial.forall_eval_nonneg_or_forall_eval_nonpos_of_forall_odd_rootMultiplicity`).

## References

S. Basu, R. Pollack, and M.-F. Roy,
*Algorithms in Real Algebraic Geometry*, second edition, Chapter 2.
-/

public section

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- A polynomial has a constant sign on a root-free interval. -/
theorem sign_eval_const (p : R[X]) {a b : R} (hab : a ≤ b)
    (hz : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
  rcases mul_pos_iff.mp (p.eval_mul_pos_of_no_roots hab hz) with h | h
  · rw [sign_pos h.1, sign_pos h.2]
  · rw [sign_neg h.1, sign_neg h.2]

/-- A polynomial has the same sign at the two endpoints of a root-free unordered interval. -/
theorem sign_eval_eq_of_forall_mem_uIcc (p : R[X]) {a b : R}
    (hz : ∀ x ∈ Set.uIcc a b, p.eval x ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
  rcases le_total a b with hab | hba
  · exact p.sign_eval_const hab fun x hx => hz x (Set.Icc_subset_uIcc hx)
  · exact (p.sign_eval_const hba fun x hx => hz x (Set.Icc_subset_uIcc' hx)).symm

/-- Up to its next root to the right of `r`, a polynomial has its right-hand sign at `r`. -/
theorem sign_eval_eq_derivSignRight (p : R[X]) {r b : R} (hrb : r < b)
    (hz : ∀ x ∈ Set.Ioc r b, p.eval x ≠ 0) :
    SignType.sign (p.eval b) = p.derivSignRight r := by
  obtain ⟨-, u, -, hu, -, hR⟩ := p.exists_derivSignLeft_derivSignRight r
  obtain ⟨y, hry, hy⟩ := exists_between (lt_min hu hrb)
  rw [← hR y ⟨hry, hy.trans_le (min_le_left _ _)⟩]
  exact (p.sign_eval_const (hy.trans_le (min_le_right _ _)).le
    fun x hx => hz x ⟨hry.trans_le hx.1, hx.2⟩).symm

/-- Up to its next root to the left of `r`, a polynomial has its left-hand sign at `r`. -/
theorem sign_eval_eq_derivSignLeft (p : R[X]) {a r : R} (har : a < r)
    (hz : ∀ x ∈ Set.Ico a r, p.eval x ≠ 0) :
    SignType.sign (p.eval a) = p.derivSignLeft r := by
  obtain ⟨l, -, hl, -, hL, -⟩ := p.exists_derivSignLeft_derivSignRight r
  obtain ⟨x, hx, hxr⟩ := exists_between (max_lt hl har)
  rw [← hL x ⟨(le_max_left _ _).trans_lt hx, hxr⟩]
  exact p.sign_eval_const ((le_max_right _ _).trans_lt hx).le
    fun y hy => hz y ⟨hy.1, hy.2.trans_lt hxr⟩

/-- A polynomial without roots in `Set.Ici b` has at `b` the sign of its leading coefficient. -/
theorem sign_eval_eq_sign_leadingCoeff_of_forall_mem_Ici (p : R[X]) {b : R}
    (hp : ∀ x ∈ Set.Ici b, p.eval x ≠ 0) :
    SignType.sign (p.eval b) = SignType.sign p.leadingCoeff := by
  obtain ⟨B, hB⟩ := p.exists_sign_atTop
  rw [p.sign_eval_const ((le_max_left b B).trans (lt_add_one _).le)
      fun x hx => hp x (Set.mem_Ici.mpr hx.1),
    hB _ ((le_max_right b B).trans_lt (lt_add_one _))]

/-- A polynomial without roots has the sign of its leading coefficient everywhere. -/
theorem sign_eval_eq_sign_leadingCoeff_of_forall_eval_ne_zero (p : R[X])
    (hp : ∀ x, p.eval x ≠ 0) (x : R) :
    SignType.sign (p.eval x) = SignType.sign p.leadingCoeff :=
  p.sign_eval_eq_sign_leadingCoeff_of_forall_mem_Ici fun y _ => hp y

/-- Away from its roots a polynomial has the sign of its leading coefficient times `-1` for
each root lying to the right of `t`, counted with multiplicity. For the zero
polynomial the root set is empty and both signs are zero. -/
theorem sign_eval_of_notMem_roots_toFinset (p : R[X]) {t : R} (ht : t ∉ p.roots.toFinset) :
    SignType.sign (p.eval t) = SignType.sign p.leadingCoeff *
      (-1 : SignType) ^ ∑ r ∈ p.roots.toFinset with t < r, p.rootMultiplicity r := by
  obtain ⟨q, hprod, -, hq⟩ := p.exists_prod_multiset_X_sub_C_mul
  have hsign : SignType.sign (q.eval t) = SignType.sign q.leadingCoeff := by
    rcases eq_or_ne q 0 with rfl | hne
    · simp
    refine q.sign_eval_eq_sign_leadingCoeff_of_forall_eval_ne_zero (fun r hr ↦ ?_) t
    simpa [hq] using (mem_roots hne).2 hr
  have hlc := congrArg leadingCoeff hprod
  rw [leadingCoeff_mul, (monic_multisetProd_X_sub_C _).leadingCoeff, one_mul] at hlc
  have heval := congrArg (eval t) hprod
  rw [prod_multiset_root_eq_finset_root, eval_mul, eval_prod] at heval
  rw [← heval, sign_mul, hsign, hlc, mul_comm]
  congr 1
  rw [← signHom_apply, map_prod, ← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [signHom_apply, eval_pow, eval_sub, eval_X, eval_C, sign_pow]
  rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hr ht) with h | h
  · simp [sign_pos (sub_pos.2 h), h.not_gt]
  · simp [sign_neg (sub_neg.2 h), h]

/-- A polynomial without roots in `Set.Iic b` has at `b` the sign of
`p.leadingCoeff * (-1) ^ p.natDegree`. -/
theorem sign_eval_eq_sign_leadingCoeff_mul_of_forall_mem_Iic (p : R[X]) {b : R}
    (hp : ∀ x ∈ Set.Iic b, p.eval x ≠ 0) :
    SignType.sign (p.eval b) = SignType.sign (p.leadingCoeff * (-1) ^ p.natDegree) := by
  obtain ⟨B, hB⟩ := p.exists_sign_atBot
  rw [← p.sign_eval_const ((sub_one_lt _).le.trans (min_le_left b B))
      fun x hx => hp x (Set.mem_Iic.mpr hx.2),
    hB _ ((sub_one_lt _).trans_le (min_le_right b B))]

/-- If a polynomial has no zeros in `[a, b]` except possibly at an interior point `r`, its
endpoint signs are its one-sided signs at `r`. Multiple roots and nonroots are allowed. -/
theorem signs_at_isolated_point (p : R[X]) {a r b : R} (har : a < r) (hrb : r < b)
    (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = p.derivSignLeft r ∧
      SignType.sign (p.eval b) = p.derivSignRight r :=
  ⟨p.sign_eval_eq_derivSignLeft har fun x hx => hz x ⟨hx.1, hx.2.le.trans hrb.le⟩ hx.2.ne,
    p.sign_eval_eq_derivSignRight hrb fun x hx => hz x ⟨har.le.trans hx.1.le, hx.2⟩ hx.1.ne'⟩

/-- A polynomial keeps its sign across an isolated point of `[a, b]` exactly when its root
multiplicity there is even. This includes a nonroot, of multiplicity zero. -/
theorem sign_eval_eq_sign_eval_iff_even_rootMultiplicity (p : R[X]) {a r b : R} (har : a < r)
    (hrb : r < b) (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) ↔ Even (p.rootMultiplicity r) := by
  obtain ⟨ha, hb⟩ := p.signs_at_isolated_point har hrb hz
  simp [ha, hb]

/-- A polynomial changes sign across an isolated root in `[a, b]` exactly when the root has odd
multiplicity. -/
theorem sign_eval_eq_neg_sign_eval_iff_odd_rootMultiplicity (p : R[X]) {a r b : R} (har : a < r)
    (hrb : r < b) (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = -SignType.sign (p.eval b) ↔ Odd (p.rootMultiplicity r) := by
  have hp : p ≠ 0 := fun h => hz b ⟨(har.trans hrb).le, le_rfl⟩ hrb.ne' (by simp [h])
  obtain ⟨ha, hb⟩ := p.signs_at_isolated_point har hrb hz
  simp [ha, hb, hp]

/-- If a polynomial has no zeros except possibly at an interior point, and does
not vanish there either, both endpoint signs agree with its sign at that point. -/
theorem signs_at_nonroot (p : R[X]) {a r b : R} (har : a < r) (hrb : r < b)
    (hr : p.eval r ≠ 0) (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval r) ∧
      SignType.sign (p.eval b) = SignType.sign (p.eval r) := by
  obtain ⟨ha, hb⟩ := p.signs_at_isolated_point har hrb hz
  exact ⟨ha.trans (p.derivSignLeft_eq_sign_eval hr), hb.trans (p.derivSignRight_eq_sign_eval hr)⟩

/-- Near an isolated simple root, a polynomial changes from the negative
of its derivative's sign to its derivative's sign. -/
theorem signs_at_root (p : R[X]) {a r b : R} (har : a < r) (hrb : r < b)
    (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
    (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = -SignType.sign (p.derivative.eval r) ∧
    SignType.sign (p.eval b) = SignType.sign (p.derivative.eval r) := by
  -- At a root the derivative has the right-hand sign of `p` and the opposite left-hand sign.
  have hL := derivSignLeft_derivative_of_isRoot (p := p) hr
  have hR := derivSignRight_derivative_of_isRoot (p := p) hr
  rw [derivSignLeft_eq_sign_eval _ hd] at hL
  rw [derivSignRight_eq_sign_eval _ hd] at hR
  obtain ⟨ha, hb⟩ := p.signs_at_isolated_point har hrb hz
  exact ⟨ha.trans (by rw [hL, neg_neg]), hb.trans hR.symm⟩

/-- Between two nonroots, the change of sign of a polynomial is the sum of the jumps of its
one-sided signs at the roots in between. Multiple roots are allowed. -/
theorem sign_eval_sub_sign_eval_eq_sum (p : R[X]) {a b : R} (hab : a < b) (ha : p.eval a ≠ 0)
    (hb : p.eval b ≠ 0) :
    (SignType.sign (p.eval b) : ℤ) - SignType.sign (p.eval a) =
      ∑ x ∈ p.roots.toFinset.filter (fun x => a < x ∧ x < b),
        ((p.derivSignRight x : ℤ) - p.derivSignLeft x) := by
  classical
  have hp : p ≠ 0 := fun h => ha (by simp [h])
  have hS (x : R) : x ∈ p.roots.toFinset ↔ p.eval x = 0 := by simp [mem_roots hp]
  -- Telescope the negated sign over the roots: it is constant on root-free intervals, and at an
  -- isolated root it changes by the jump of the one-sided signs.
  have h := Finset.sum_jumps p.roots.toFinset (fun x => -(SignType.sign (p.eval x) : ℤ))
    (fun x => (p.derivSignRight x : ℤ) - p.derivSignLeft x)
    (fun c d _ _ hcd hn => by
      rw [p.sign_eval_const hcd.le fun x hx hx0 => hn x ((hS x).2 hx0) hx])
    (fun c r d _ _ hcr hrd _ hn => by
      obtain ⟨hc, hd⟩ := p.signs_at_isolated_point hcr hrd fun x hx hxr hx0 =>
        hxr (hn x ((hS x).2 hx0) hx)
      rw [hc, hd]
      ring)
    hab (by simpa [hS] using ha) (by simpa [hS] using hb)
  rw [← h]
  ring


/-- A polynomial has constant sign on a set `S` if each of its roots of odd multiplicity lies on
one side of `S`: below every point of `S` or above every point of `S`. For `S = Set.univ` this
says that a polynomial whose roots all have even multiplicity does not change sign, and for
`S = Set.Icc a b` that the roots of odd multiplicity lie outside `Set.Ioo a b`.

Generalizes `eval_nonneg_or_nonpos` from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/OrthogonalPolynomials/General.lean`. -/
theorem forall_eval_nonneg_or_forall_eval_nonpos_of_forall_odd_rootMultiplicity
    {p : R[X]} {S : Set R}
    (hodd : ∀ r, Odd (p.rootMultiplicity r) → (∀ t ∈ S, r ≤ t) ∨ ∀ t ∈ S, t ≤ r) :
    (∀ t ∈ S, 0 ≤ p.eval t) ∨ ∀ t ∈ S, p.eval t ≤ 0 := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  by_cases hroot : ∃ r, p.IsRoot r
  · -- split off the factor `(X - r) ^ m` at a root `r` of multiplicity `m`
    obtain ⟨r, hr⟩ := hroot
    obtain ⟨q, hpq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp r
    set m := p.rootMultiplicity r
    have hm : 0 < m := (rootMultiplicity_pos hp).2 hr
    have hq0 : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hp)
    have hdeg : q.natDegree < d := by
      rw [← h, hpq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero r)) hq0, natDegree_pow,
        natDegree_X_sub_C, mul_one]
      omega
    have hqodd (s : R) (hs : Odd (q.rootMultiplicity s)) : Odd (p.rootMultiplicity s) := by
      have hsr : s ≠ r := by
        rintro rfl
        rw [rootMultiplicity_eq_zero (mt dvd_iff_isRoot.2 hndvd)] at hs
        exact Nat.not_odd_zero hs
      have h0 : ((X - C r) ^ m).rootMultiplicity s = 0 := rootMultiplicity_eq_zero fun hs0 =>
        hsr (sub_eq_zero.1 ((pow_eq_zero_iff hm.ne').1 (by simpa using hs0)))
      rwa [hpq, rootMultiplicity_mul (hpq ▸ hp), h0, zero_add]
    have hqs := ih _ hdeg (fun s hs => hodd s (hqodd s hs)) rfl
    -- the factor `(t - r) ^ m` has constant sign on `S`
    have hfs : (∀ t ∈ S, 0 ≤ (t - r) ^ m) ∨ ∀ t ∈ S, (t - r) ^ m ≤ 0 := by
      rcases Nat.even_or_odd m with he | ho
      · exact Or.inl fun t _ => he.pow_nonneg _
      · rcases hodd r ho with hS | hS
        · exact Or.inl fun t ht => pow_nonneg (sub_nonneg.2 (hS t ht)) _
        · exact Or.inr fun t ht => ho.pow_nonpos (sub_nonpos.2 (hS t ht))
    have heval (t : R) : p.eval t = (t - r) ^ m * q.eval t := by
      rw [hpq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    simp only [heval]
    rcases hfs with hf | hf <;> rcases hqs with hg | hg
    · exact Or.inl fun t ht => mul_nonneg (hf t ht) (hg t ht)
    · exact Or.inr fun t ht => mul_nonpos_of_nonneg_of_nonpos (hf t ht) (hg t ht)
    · exact Or.inr fun t ht => mul_nonpos_of_nonpos_of_nonneg (hf t ht) (hg t ht)
    · exact Or.inl fun t ht => mul_nonneg_of_nonpos_of_nonpos (hf t ht) (hg t ht)
  · -- without roots the sign is constant on all of `R`
    push Not at hroot
    by_cases hpos : ∃ t₀ ∈ S, 0 < p.eval t₀
    · obtain ⟨t₀, -, ht₀⟩ := hpos
      refine Or.inl fun t _ => (sign_eq_one_iff.1 ?_).le
      rw [p.sign_eval_eq_of_forall_mem_uIcc fun x _ => hroot x, sign_pos ht₀]
    · push Not at hpos
      exact Or.inr hpos

end Polynomial
