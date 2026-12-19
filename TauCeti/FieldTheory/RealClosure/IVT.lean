/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic

/-! # Polynomial intermediate values over an abstract real closed field

The polynomial API gives roots from strict or weak endpoint sign changes and both
orientations of closed-interval image inclusion. `Polynomial.eval_mul_pos_of_no_roots`
is the constant-sign result used by polynomial Rolle. A polynomial whose values strictly
alternate in sign at `m + 1` increasing points has a root between each consecutive pair, hence
at least `m` roots counted with multiplicity and natural degree at least `m`
(`Polynomial.le_card_roots_of_eval_mul_eval_neg`, `Polynomial.le_natDegree_of_eval_mul_eval_neg`).

Irreducible factors have degree at most two; quadratic factors have constant
nonzero sign, so a sign change forces a root of a linear factor.

Conversely, an ordered field with this intermediate value property is real closed, which gives
the characterization `TauCeti.RealClosure.isRealClosed_iff_forall_exists_isRoot_Ioo`: a positive
`c` is a square because `X ^ 2 - c` changes sign on `[0, c + 1]`, and a polynomial of odd degree
changes sign between points far to the left and far to the right
(`Polynomial.exists_lt_and_eval_mul_eval_neg_of_odd_natDegree`).

## References

Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 5](https://www.math.uni-konstanz.de/algebra/WS0910/Notes05.pdf),
Corollaries 3.1 and 3.2.

S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
2006, Theorem 2.11 (a ⇔ c), p. 34, with its proof, pp. 37–39.
-/

public section

namespace TauCeti.RealClosure

open Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section IsRealClosed

variable [IsRealClosed R]

/-- A polynomial has constant nonzero sign on any closed interval containing
none of its roots. -/
theorem _root_.Polynomial.eval_mul_pos_of_no_roots (p : R[X]) {a b : R} (hab : a ≤ b)
    (hroot : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0) : 0 < p.eval a * p.eval b := by
  revert hroot
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro hroot
    exact (hroot a ⟨le_rfl, hab⟩ (by simp)).elim
  | unit p hp =>
    intro hroot
    have heq := eq_C_of_degree_eq_zero (isUnit_iff_degree_eq_zero.mp hp)
    have hsame : p.eval b = p.eval a := by rw [heq]; simp
    rw [hsame]
    exact mul_self_pos.mpr (hroot a ⟨le_rfl, hab⟩)
  | mul p q _ hq ih =>
    intro hroot
    have hp' : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0 := by
      intro x hx hp
      apply hroot x hx
      simp [hp]
    have hq' : ∀ x ∈ Set.Icc a b, q.eval x ≠ 0 := by
      intro x hx hq
      apply hroot x hx
      simp [hq]
    have hdeg : q.natDegree = 1 ∨ q.natDegree = 2 := by
      have := q.natDegree_le_two_of_irreducible hq
      have := hq.natDegree_pos
      omega
    have hqpos : 0 < q.eval a * q.eval b := hdeg.elim
      (fun h => (eval_mul_pos_iff_of_natDegree_le_one h.le).2 (by rwa [Set.uIcc_of_le hab]))
      (fun h => irreducible_quadratic_eval_mul_pos hq h a b)
    simpa only [eval_mul, mul_mul_mul_comm] using mul_pos hqpos (ih hp')

/-- A nonpositive product of endpoint values gives a root on the closed interval. -/
theorem _root_.Polynomial.exists_root_Icc_of_mul_nonpos (p : R[X]) {a b : R} (hab : a ≤ b)
    (h : p.eval a * p.eval b ≤ 0) : ∃ c ∈ Set.Icc a b, p.eval c = 0 := by
  by_contra! hroot
  exact not_le_of_gt (eval_mul_pos_of_no_roots p hab hroot) h

/-- Weakly opposite endpoint signs give a root on the closed interval. -/
theorem _root_.Polynomial.exists_root_Icc (p : R[X]) {a b : R} (hab : a ≤ b)
    (ha : p.eval a ≤ 0) (hb : 0 ≤ p.eval b) :
    ∃ c ∈ Set.Icc a b, p.eval c = 0 :=
  exists_root_Icc_of_mul_nonpos p hab (mul_nonpos_of_nonpos_of_nonneg ha hb)

/-- Polynomial IVT over an arbitrary real closed ordered field, including
non-Archimedean fields. -/
theorem _root_.Polynomial.exists_root_Ioo (p : R[X]) {a b : R} (hab : a < b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) :
    ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
  obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_root_Icc p hab.le ha.le hb.le
  refine ⟨c, ⟨hac.lt_of_ne ?_, hcb.lt_of_ne ?_⟩, hc⟩
  · rintro rfl
    exact ha.ne hc
  · rintro rfl
    exact hb.ne' hc

/-- The symmetric sign-change form of polynomial IVT. -/
theorem _root_.Polynomial.exists_root_Ioo_of_mul_neg (p : R[X]) {a b : R} (hab : a < b)
    (h : p.eval a * p.eval b < 0) : ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
  rcases mul_neg_iff.mp h with h | h
  · obtain ⟨c, hc, he⟩ := exists_root_Ioo (-p) hab (by simpa using h.1) (by simpa using h.2)
    exact ⟨c, hc, by simpa using he⟩
  · exact exists_root_Ioo p hab h.1 h.2

/-- Polynomial intermediate value on a closed interval, for `p.eval a ≤ y ≤ p.eval b`. -/
theorem _root_.Polynomial.intermediate_value_Icc (p : R[X]) {a b : R} (hab : a ≤ b) :
    Set.Icc (p.eval a) (p.eval b) ⊆ p.eval '' Set.Icc a b := by
  rintro y ⟨hay, hyb⟩
  obtain ⟨c, hc, he⟩ := exists_root_Icc (p - C y) hab
    (by simpa using sub_nonpos.mpr hay) (by simpa using sub_nonneg.mpr hyb)
  exact ⟨c, hc, by simpa only [eval_sub, eval_C, sub_eq_zero] using he⟩

/-- Polynomial intermediate value on a closed interval, for `p.eval b ≤ y ≤ p.eval a`. -/
theorem _root_.Polynomial.intermediate_value_Icc' (p : R[X]) {a b : R} (hab : a ≤ b) :
    Set.Icc (p.eval b) (p.eval a) ⊆ p.eval '' Set.Icc a b := by
  rintro y ⟨hby, hya⟩
  obtain ⟨c, hc, he⟩ := exists_root_Icc (C y - p) hab
    (by simpa using sub_nonpos.mpr hya) (by simpa using sub_nonneg.mpr hby)
  exact ⟨c, hc, (by simpa only [eval_sub, eval_C, sub_eq_zero] using he : y = p.eval c).symm⟩

/-- A polynomial whose values strictly alternate in sign at `m + 1` strictly increasing points
has a root strictly between each consecutive pair of them, hence at least `m` roots. -/
theorem _root_.Polynomial.le_card_roots_of_eval_mul_eval_neg (p : R[X]) {m : ℕ}
    {x : Fin (m + 1) → R} (hx : StrictMono x)
    (h : ∀ i : Fin m, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    m ≤ Multiset.card p.roots := by
  classical
  choose z hz hz0 using fun i : Fin m ↦
    exists_root_Ioo_of_mul_neg p (hx Fin.castSucc_lt_succ) (h i)
  have hzmono : StrictMono z := fun i j hij ↦
    (hz i).2.trans ((hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hz j).1)
  rcases m.eq_zero_or_pos with rfl | hm
  · exact Nat.zero_le _
  have hp : p ≠ 0 := by
    rintro rfl
    simpa using h ⟨0, hm⟩
  calc m = (Finset.univ.image z).card := by
        rw [Finset.card_image_of_injective _ hzmono.injective, Finset.card_univ, Fintype.card_fin]
    _ ≤ p.roots.toFinset.card := Finset.card_le_card <| by
        simp only [Finset.subset_iff, Finset.mem_image, Finset.mem_univ, true_and,
          Multiset.mem_toFinset, mem_roots hp, IsRoot.def, forall_exists_index]
        rintro _ i rfl
        exact hz0 i
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _

/-- A polynomial whose values strictly alternate in sign at `m + 1` strictly increasing points
has natural degree at least `m`. -/
theorem _root_.Polynomial.le_natDegree_of_eval_mul_eval_neg (p : R[X]) {m : ℕ}
    {x : Fin (m + 1) → R} (hx : StrictMono x)
    (h : ∀ i : Fin m, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    m ≤ p.natDegree :=
  (p.le_card_roots_of_eval_mul_eval_neg hx h).trans (card_roots' p)

end IsRealClosed

/-- An ordered field is real closed if and only if it has the intermediate value property for
polynomials: every polynomial `f` with `f(a) f(b) < 0` for some `a < b` has a root in the open
interval `(a, b)` (Basu–Pollack–Roy, Theorem 2.11, a ⇔ c). -/
theorem isRealClosed_iff_forall_exists_isRoot_Ioo :
    IsRealClosed R ↔
      ∀ (f : R[X]) (a b : R), a < b → f.eval a * f.eval b < 0 → ∃ c ∈ Set.Ioo a b, f.IsRoot c := by
  refine ⟨fun _ f a b hab h => f.exists_root_Ioo_of_mul_neg hab h, fun h => ?_⟩
  refine IsRealClosed.of_linearOrderedField (fun {x} hx => ?_) (fun {f} hf => ?_)
  · rcases hx.eq_or_lt with rfl | hx
    · exact IsSquare.zero
    -- `X ^ 2 - x` is `-x < 0` at `0` and `x ^ 2 + x + 1 > 0` at `x + 1`.
    obtain ⟨c, -, hc⟩ := h (X ^ 2 - C x) 0 (x + 1) (by linarith) (by
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      nlinarith [mul_pos hx (by positivity : (0 : R) < x ^ 2 + x + 1)])
    exact ⟨c, by linear_combination -(by simpa using hc : c ^ 2 - x = 0)⟩
  · obtain ⟨a, b, hab, hf⟩ := exists_lt_and_eval_mul_eval_neg_of_odd_natDegree hf
    obtain ⟨c, -, hc⟩ := h f a b hab hf
    exact ⟨c, hc⟩

end TauCeti.RealClosure
