/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Gosper forms and Gosper–Petkovšek forms

For polynomials `p ≠ 0` and `q` over a field `K`, a *Gosper form* of the rational function `q / p`
is a triple `(a, b, c)` of polynomials with `c ≠ 0`,
`q / p = (a / b) · (c(X + 1) / c)`, and `gcd (a(X), b(X + h)) = 1` for every `h ∈ ℕ`
(Petkovšek–Wilf–Zeilberger, (5.2.3)–(5.2.4), p. 77). It is a *Gosper–Petkovšek form* if moreover
`b` and `c` are monic, `gcd (a, c) = 1` and `gcd (b, c(X + 1)) = 1` (Theorem 5.3.1, p. 84). These
forms are the input of Gosper's algorithm for indefinite hypergeometric summation, with `q / p` the
ratio `t(k + 1) / t(k)` of a hypergeometric term.

The conditions involve no division, so the two definitions are stated for polynomials over any
commutative semiring, with `IsCoprime` for the coprimality conditions. Over a field, this is
`gcd = 1`; over `ℤ`, for instance, it is stronger. The existence theorem is proved over a field.

## Main definitions

* `TauCeti.IsGosperForm p q a b c`: `(a, b, c)` is a Gosper form of `q / p`, with denominators
  cleared: `q b c = p a c(X + 1)`.
* `TauCeti.IsGosperPetkovsekForm p q a b c`: `(a, b, c)` is a Gosper–Petkovšek form of `q / p`.

## Main results

* `TauCeti.exists_isGosperPetkovsekForm`: over every field, `q / p` has a Gosper–Petkovšek form
  for every `p ≠ 0`.
* `Polynomial.dvd_of_mul_comp_eq`: in characteristic zero, the `c` of a triple with
  `gcd (a, c) = gcd (b, c(X + 1)) = 1` divides the `c₁` of every triple `(a₁, b₁, c₁)` with
  shift-coprime `a₁`, `b₁` giving the same rational function.
* `TauCeti.IsGosperPetkovsekForm.unique`, `TauCeti.IsGosperPetkovsekForm.dvd_of_isGosperForm`:
  in characteristic zero the Gosper–Petkovšek form is unique, and its `c` divides the `c` of every
  Gosper form, so it has the least degree.

The second coefficient of a shift, `(f(X + r)).nextCoeff = f.nextCoeff + (deg f) r lc(f)`, is
`Polynomial.nextCoeff_taylor` (with `Polynomial.taylor_apply`).

The existence proof minimizes `deg a + deg b` and then `deg c` among the triples with
`q b c = p a c(X + 1)` and `b`, `c` monic; a common factor that violates one of the coprimality
conditions can be moved between `a`, `b` and `c` so as to lower one of these degrees. No step uses
the characteristic, although Petkovšek–Wilf–Zeilberger state the theorem in characteristic zero.

The divisibility `c ∣ c₁` also follows Petkovšek–Wilf–Zeilberger. Writing `c = g d` and
`c₁ = g e` with `g = gcd (c, c₁)`, the coprimality hypotheses give `d ∣ d(X + 1) b₁` and
`d(X + 1) ∣ a₁ d`. Iterating, `d` divides `b₁(X) ⋯ b₁(X + m - 1) d(X + m)` and
`a₁(X - 1) ⋯ a₁(X - m) d(X - m)`; for large `m` the shifts `d(X ± m)` are coprime to `d`, which
needs characteristic zero, and the two products are coprime, so `d` is a unit.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, (5.2.3)–(5.2.4), p. 77,
  Step 2.1 of Gosper's algorithm, p. 82, Theorem 5.3.1 and Lemma 5.3.1, p. 84, and Corollaries 5.3.1
  and 5.3.2, p. 85.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Springer, 2011, Section 5.4, p. 101.
* The existence proof is adapted from B. Braams, `lean-COMB`,
  `COMB/Hypergeometric/Gosper.lean` (https://github.com/bjbraams/lean-COMB).
-/

public section

open Polynomial

namespace TauCeti

section Defs

variable {R : Type*} [CommSemiring R]

/-- `(a, b, c)` is a *Gosper form* of the rational function `q / p`:
`q / p = (a / b) · (c(X + 1) / c)` with `c ≠ 0`, stated with denominators cleared, and
`a(X)` and `b(X + h)` coprime, in the sense of `IsCoprime`, for all `h ∈ ℕ`. Over a field this says
`gcd (a(X), b(X + h)) = 1` (Petkovšek–Wilf–Zeilberger, (5.2.3)–(5.2.4), p. 77). -/
def IsGosperForm (p q a b c : R[X]) : Prop :=
  c ≠ 0 ∧ q * b * c = p * a * c.comp (X + 1) ∧ ∀ h : ℕ, IsCoprime a (b.comp (X + C (h : R)))

theorem isGosperForm_iff {p q a b c : R[X]} :
    IsGosperForm p q a b c ↔ c ≠ 0 ∧ q * b * c = p * a * c.comp (X + 1) ∧
      ∀ h : ℕ, IsCoprime a (b.comp (X + C (h : R))) :=
  Iff.rfl

/-- A *Gosper–Petkovšek form* of `q / p`: a Gosper form `(a, b, c)` with `b` and `c` monic
such that `a`, `c` are coprime and `b`, `c(X + 1)` are coprime, in the sense of `IsCoprime`
(Petkovšek–Wilf–Zeilberger, Theorem 5.3.1, p. 84, over a field). -/
def IsGosperPetkovsekForm (p q a b c : R[X]) : Prop :=
  IsGosperForm p q a b c ∧ b.Monic ∧ c.Monic ∧ IsCoprime a c ∧ IsCoprime b (c.comp (X + 1))

theorem isGosperPetkovsekForm_iff {p q a b c : R[X]} :
    IsGosperPetkovsekForm p q a b c ↔
      IsGosperForm p q a b c ∧ b.Monic ∧ c.Monic ∧ IsCoprime a c ∧
        IsCoprime b (c.comp (X + 1)) :=
  Iff.rfl

theorem IsGosperPetkovsekForm.isGosperForm {p q a b c : R[X]}
    (h : IsGosperPetkovsekForm p q a b c) : IsGosperForm p q a b c :=
  h.1

/-- Over a nontrivial commutative semiring, `0 / p` has the Gosper–Petkovšek form
`(0, 1, 1)`. -/
theorem isGosperPetkovsekForm_zero [Nontrivial R] (p : R[X]) : IsGosperPetkovsekForm p 0 0 1 1 := by
  simp [isGosperPetkovsekForm_iff, isGosperForm_iff, isCoprime_zero_left, isCoprime_one_left]

end Defs

variable {K : Type*} [Field K]

namespace GosperForm

/-- The relation `q / p = (a / b) · (c(X + 1) / c)` with `b`, `c` monic, with denominators
cleared: the triples among which the existence proof minimizes the degrees. Translates are
written with `Polynomial.taylor` here and in the reductions below. -/
private def IsRep (p q a b c : K[X]) : Prop :=
  b.Monic ∧ c.Monic ∧ q * b * c = p * a * taylor 1 c

/-- In a representation of a nonzero `q / p`, the polynomial `a` is nonzero. -/
private theorem IsRep.ne_zero {p q a b c : K[X]} (hq : q ≠ 0) (hR : IsRep p q a b c) :
    a ≠ 0 := by
  rintro rfl
  have := hR.2.2
  rw [mul_zero, zero_mul] at this
  exact mul_ne_zero (mul_ne_zero hq hR.1.ne_zero) hR.2.1.ne_zero this

/-- A common factor of `a(X)` and `b(X + h)` can be moved into `c`, lowering
`deg a + deg b`. -/
private theorem IsRep.reduce_shift {p q a b c u : K[X]} (hR : IsRep p q a b c) (ha : a ≠ 0)
    (h : ℕ) (hu : Irreducible u) (hum : u.Monic) (hua : u ∣ a)
    (hub : u ∣ taylor (h : K) b) :
    ∃ a' b' c', IsRep p q a' b' c' ∧ a'.natDegree + b'.natDegree < a.natDegree + b.natDegree := by
  obtain ⟨a₁, rfl⟩ := hua
  obtain ⟨w, hw⟩ := hub
  have hU : taylor (-(h : K)) u ≠ 0 := mt (taylor_eq_zero _ _).1 hu.ne_zero
  have hb : b = taylor (-(h : K)) u * taylor (-(h : K)) w := by
    rw [← taylor_mul, ← hw, taylor_neg_taylor]
  have hwm : w.Monic := hum.of_mul_monic_left (hw ▸ (leadingCoeff_taylor _ _).trans hR.1)
  refine ⟨a₁, taylor (-(h : K)) w, c * ∏ j ∈ Finset.range h, taylor (-(j : K) - 1) u,
    ⟨(leadingCoeff_taylor _ _).trans hwm, hR.2.1.mul
      (monic_prod_of_monic _ _ fun j _ ↦ (leadingCoeff_taylor _ _).trans hum), ?_⟩, ?_⟩
  · have h0 := hR.2.2
    rw [hb] at h0
    apply mul_left_cancel₀ hU
    rw [taylor_mul]
    linear_combination (∏ j ∈ Finset.range h, taylor (-(j : K) - 1) u) * h0 -
      (p * a₁ * taylor 1 c) * taylor_neg_natCast_mul_taylor_one_prod u h
  · have hw₀ : taylor (-(h : K)) w ≠ 0 := mt (taylor_eq_zero _ _).1 hwm.ne_zero
    rw [natDegree_mul hu.ne_zero (right_ne_zero_of_mul ha), hb, natDegree_mul hU hw₀,
      natDegree_taylor]
    have := hu.natDegree_pos
    omega

/-- A common factor of `a` and `c` can be removed from `c`, keeping `deg a + deg b` and lowering
`deg c`. -/
private theorem IsRep.reduce_left {p q a b c u : K[X]} (hR : IsRep p q a b c) (ha : a ≠ 0)
    (hu : Irreducible u) (hum : u.Monic) (hua : u ∣ a) (huc : u ∣ c) :
    ∃ a' c', IsRep p q a' b c' ∧ a'.natDegree = a.natDegree ∧ c'.natDegree < c.natDegree := by
  obtain ⟨a₁, rfl⟩ := hua
  obtain ⟨c₁, rfl⟩ := huc
  have ha₁ : a₁ ≠ 0 := right_ne_zero_of_mul ha
  have hc₁ : c₁.Monic := hum.of_mul_monic_left hR.2.1
  refine ⟨a₁ * taylor 1 u, c₁, ⟨hR.1, hc₁, ?_⟩, ?_, ?_⟩
  · have h0 := hR.2.2
    rw [taylor_mul] at h0
    apply mul_left_cancel₀ hu.ne_zero
    linear_combination h0
  · rw [natDegree_mul ha₁ (mt (taylor_eq_zero _ _).1 hu.ne_zero), natDegree_taylor,
      natDegree_mul hu.ne_zero ha₁, add_comm]
  · rw [natDegree_mul hu.ne_zero hc₁.ne_zero]
    have := hu.natDegree_pos
    omega

/-- A common factor of `b(X)` and `c(X + 1)` can be removed from `c`, keeping `deg a + deg b`
and lowering `deg c`. -/
private theorem IsRep.reduce_right {p q a b c u : K[X]} (hR : IsRep p q a b c)
    (hu : Irreducible u) (hum : u.Monic) (hub : u ∣ b) (huc : u ∣ taylor 1 c) :
    ∃ b' c', IsRep p q a b' c' ∧ b'.natDegree = b.natDegree ∧ c'.natDegree < c.natDegree := by
  obtain ⟨b₁, rfl⟩ := hub
  obtain ⟨w, hw⟩ := huc
  have hU : taylor (-1) u ≠ 0 := mt (taylor_eq_zero _ _).1 hu.ne_zero
  have hc : c = taylor (-1) u * taylor (-1) w := by rw [← taylor_mul, ← hw, taylor_neg_taylor]
  have hwm : w.Monic := hum.of_mul_monic_left (hw ▸ (leadingCoeff_taylor _ _).trans hR.2.1)
  have hb₁ : b₁.Monic := hum.of_mul_monic_left hR.1
  refine ⟨b₁ * taylor (-1) u, taylor (-1) w,
    ⟨hb₁.mul ((leadingCoeff_taylor _ _).trans hum), (leadingCoeff_taylor _ _).trans hwm, ?_⟩,
    ?_, ?_⟩
  · have h0 := hR.2.2
    rw [hw, hc] at h0
    rw [taylor_taylor, add_neg_cancel, taylor_zero]
    apply mul_left_cancel₀ hu.ne_zero
    linear_combination h0
  · rw [natDegree_mul hb₁.ne_zero hU, natDegree_taylor,
      natDegree_mul hu.ne_zero hb₁.ne_zero, add_comm]
  · rw [hc, natDegree_mul hU (mt (taylor_eq_zero _ _).1 hwm.ne_zero), natDegree_taylor,
      natDegree_taylor]
    have := hu.natDegree_pos
    omega

end GosperForm

open GosperForm in
/-- **Existence of the Gosper–Petkovšek form** (Petkovšek–Wilf–Zeilberger, Theorem 5.3.1, p. 84,
stated there in characteristic zero). Over every field, for `p ≠ 0` the rational function `q / p`
has a Gosper–Petkovšek form. -/
theorem exists_isGosperPetkovsekForm {p : K[X]} (hp : p ≠ 0) (q : K[X]) :
    ∃ a b c : K[X], IsGosperPetkovsekForm p q a b c := by
  classical
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, 1, 1, isGosperPetkovsekForm_zero p⟩
  have hex : ∃ n a b c, IsRep p q a b c ∧ a.natDegree + b.natDegree = n :=
    ⟨_, q * C p.leadingCoeff⁻¹, p * C p.leadingCoeff⁻¹, 1,
      ⟨monic_mul_leadingCoeff_inv hp, monic_one, by rw [taylor_one, C_1]; ring⟩, rfl⟩
  have hex₂ : ∃ m a b c, IsRep p q a b c ∧ a.natDegree + b.natDegree = Nat.find hex ∧
      c.natDegree = m := by
    obtain ⟨a, b, c, h, hn⟩ := Nat.find_spec hex
    exact ⟨_, a, b, c, h, hn, rfl⟩
  obtain ⟨a, b, c, hR, hn, hm⟩ := Nat.find_spec hex₂
  have ha := hR.ne_zero hq
  have hX1 : c.comp (X + 1) = taylor 1 c := by rw [taylor_apply, C_1]
  refine ⟨a, b, c, ⟨hR.2.1.ne_zero, by rw [hX1]; exact hR.2.2, fun h ↦ ?_⟩, hR.1, hR.2.1, ?_,
    ?_⟩ <;> by_contra hcop
  · rw [← taylor_apply] at hcop
    obtain ⟨u, hu, hum, hua, hub⟩ := exists_monic_irreducible_dvd_of_not_isCoprime hcop
    obtain ⟨a', b', c', hR', hlt⟩ := hR.reduce_shift ha h hu hum hua hub
    exact absurd (Nat.find_min' hex ⟨a', b', c', hR', rfl⟩) (by omega)
  · obtain ⟨u, hu, hum, hua, huc⟩ := exists_monic_irreducible_dvd_of_not_isCoprime hcop
    obtain ⟨a', c', hR', hdeg, hlt⟩ := hR.reduce_left ha hu hum hua huc
    exact absurd (Nat.find_min' hex₂ ⟨a', b, c', hR', by omega, rfl⟩) (by omega)
  · rw [hX1] at hcop
    obtain ⟨u, hu, hum, hub, huc⟩ := exists_monic_irreducible_dvd_of_not_isCoprime hcop
    obtain ⟨b', c', hR', hdeg, hlt⟩ := hR.reduce_right hu hum hub huc
    exact absurd (Nat.find_min' hex₂ ⟨a, b', c', hR', by omega, rfl⟩) (by omega)

/-! ### Divisibility and uniqueness -/

/-- In a Gosper form, `a` and `b` are coprime: this is the shift `h = 0`. -/
theorem IsGosperForm.isCoprime {R : Type*} [CommSemiring R] {p q a b c : R[X]}
    (h : IsGosperForm p q a b c) : IsCoprime a b := by
  simpa using h.2.2 0

namespace GosperForm

/-- If `d ∣ d(X + 1) · B`, then `d ∣ B(X) B(X + 1) ⋯ B(X + m - 1) · d(X + m)`. -/
private theorem dvd_prod_taylor_mul_of_dvd {d B : K[X]} (h : d ∣ taylor 1 d * B) (m : ℕ) :
    d ∣ (∏ i ∈ Finset.range m, taylor (i : K) B) * taylor (m : K) d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := taylor_dvd_taylor h (m : K)
    rw [taylor_mul, taylor_taylor] at hm
    refine (ih.trans (mul_dvd_mul_left _ hm)).trans (dvd_of_eq ?_)
    rw [Finset.prod_range_succ]
    push_cast
    ring

/-- If `d(X + 1) ∣ A · d`, then `d ∣ A(X - 1) A(X - 2) ⋯ A(X - m) · d(X - m)`. -/
private theorem dvd_prod_taylor_neg_mul_of_dvd {d A : K[X]} (h : taylor 1 d ∣ A * d) (m : ℕ) :
    d ∣ (∏ i ∈ Finset.range m, taylor (-((i : K) + 1)) A) * taylor (-(m : K)) d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := taylor_dvd_taylor h (-((m : K) + 1))
    rw [taylor_mul, taylor_taylor, show -((m : K) + 1) + 1 = -(m : K) by ring] at hm
    refine (ih.trans (mul_dvd_mul_left _ hm)).trans (dvd_of_eq ?_)
    rw [Finset.prod_range_succ]
    push_cast
    ring

end GosperForm

open GosperForm in
/-- Petkovšek–Wilf–Zeilberger, Lemma 5.3.1, p. 84: in characteristic zero, if
`(a / b) · (c(X + 1) / c) = (a₁ / b₁) · (c₁(X + 1) / c₁)` with denominators cleared, where `c ≠ 0`,
`gcd (a, c) = gcd (b, c(X + 1)) = 1` and `a₁` is coprime to every shift `b₁(X + h)`, `h ∈ ℕ`, then
`c ∣ c₁`. -/
theorem _root_.Polynomial.dvd_of_mul_comp_eq [CharZero K] {a b c a₁ b₁ c₁ : K[X]} (hc : c ≠ 0)
    (hac : IsCoprime a c) (hbc : IsCoprime b (c.comp (X + 1)))
    (hab₁ : ∀ h : ℕ, IsCoprime a₁ (b₁.comp (X + C (h : K))))
    (h : a * c.comp (X + 1) * b₁ * c₁ = a₁ * c₁.comp (X + 1) * b * c) : c ∣ c₁ := by
  rw [comp_X_add_one_eq_taylor] at hbc
  rw [comp_X_add_one_eq_taylor, comp_X_add_one_eq_taylor] at h
  simp only [← taylor_apply] at hab₁
  -- Write `c = g d` and `c₁ = g e` with `g = gcd (c, c₁)` and `gcd (d, e) = 1`; then `d` is a unit.
  classical
  obtain ⟨d, e, hcd, hce, hde⟩ := _root_.extract_gcd c c₁
  set g := gcd c c₁
  have hg : g ≠ 0 := fun hg ↦ hc (by rw [hcd, hg, zero_mul])
  have hd : d ≠ 0 := fun hd ↦ hc (by rw [hcd, hd, mul_zero])
  have hde' : IsCoprime d e :=
    isRelPrime_iff_isCoprime.1 (gcd_isUnit_iff_isRelPrime.1 hde)
  rw [hcd] at hac hbc
  rw [taylor_mul] at hbc
  have h' : a * taylor 1 d * b₁ * e = a₁ * taylor 1 e * b * d := by
    refine mul_left_cancel₀ (mul_ne_zero hg (fun h0 ↦ hg ((taylor_eq_zero 1 g).1 h0))) ?_
    rw [hcd, hce, taylor_mul, taylor_mul] at h
    linear_combination h
  -- `d ∣ d(X + 1) b₁` and `d(X + 1) ∣ a₁ d`.
  have h₁ : d ∣ taylor 1 d * b₁ := by
    refine hac.of_mul_right_right.symm.dvd_of_dvd_mul_left
      (hde'.dvd_of_dvd_mul_right ((dvd_mul_left d (a₁ * taylor 1 e * b)).trans (dvd_of_eq ?_)))
    linear_combination -h'
  have h₂ : taylor 1 d ∣ a₁ * d := by
    refine ((hde'.taylor 1).mul_right hbc.of_mul_right_right.symm).dvd_of_dvd_mul_right
      ((dvd_mul_left (taylor 1 d) (a * b₁ * e)).trans (dvd_of_eq ?_))
    linear_combination h'
  -- For large `m`, `d(X + m)` and `d(X - m)` are coprime to `d`.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, IsCoprime d (taylor (m : K) d) := by
    obtain ⟨m, hm⟩ := (finite_setOf_not_isCoprime_comp_X_add_C hd hd).exists_notMem
    exact ⟨m, by simpa [taylor_apply] using hm⟩
  have hm' : IsCoprime d (taylor (-(m : K)) d) := by
    have hm' := (hm.taylor (-(m : K))).symm
    rwa [taylor_neg_taylor] at hm'
  have hP := hm.dvd_of_dvd_mul_right (dvd_prod_taylor_mul_of_dvd h₁ m)
  have hQ := hm'.dvd_of_dvd_mul_right (dvd_prod_taylor_neg_mul_of_dvd h₂ m)
  -- The two products are coprime since `a₁` and `b₁` are shift-coprime.
  have hPQ : IsCoprime (∏ i ∈ Finset.range m, taylor (i : K) b₁)
      (∏ j ∈ Finset.range m, taylor (-((j : K) + 1)) a₁) := by
    refine IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦ ?_
    have hij := (hab₁ (i + j + 1)).taylor (-((j : K) + 1))
    rw [taylor_taylor, show -((j : K) + 1) + ((i + j + 1 : ℕ) : K) = i by push_cast; ring] at hij
    exact hij.symm
  rw [hcd, hce]
  exact mul_dvd_mul_left g (hPQ.isUnit_of_dvd' hP hQ).dvd

namespace GosperForm

/-- The identity of `Polynomial.dvd_of_mul_comp_eq` for two Gosper forms of the same rational
function. -/
private theorem mul_comp_eq_of_isGosperForm {p q a b c a₁ b₁ c₁ : K[X]} (hp : p ≠ 0)
    (h : IsGosperForm p q a b c) (h₁ : IsGosperForm p q a₁ b₁ c₁) :
    a * c.comp (X + 1) * b₁ * c₁ = a₁ * c₁.comp (X + 1) * b * c := by
  rcases eq_or_ne q 0 with rfl | hq
  · have ha : a = 0 := by
      simpa [hp, comp_X_add_one_eq_taylor, h.1] using h.2.1.symm
    have ha₁ : a₁ = 0 := by
      simpa [hp, comp_X_add_one_eq_taylor, h₁.1] using h₁.2.1.symm
    simp [ha, ha₁]
  refine mul_left_cancel₀ (mul_ne_zero hp hq) ?_
  linear_combination (p * a * c.comp (X + 1)) * h₁.2.1 - (p * a₁ * c₁.comp (X + 1)) * h.2.1

end GosperForm

open GosperForm in
/-- The Gosper–Petkovšek form has the least denominator: its `c` divides the `c₁` of every Gosper
form of the same rational function `q / p`, `p ≠ 0`, in characteristic zero
(Petkovšek–Wilf–Zeilberger, Corollary 5.3.2, p. 85). -/
theorem IsGosperPetkovsekForm.dvd_of_isGosperForm [CharZero K] {p q a b c a₁ b₁ c₁ : K[X]}
    (hp : p ≠ 0) (h : IsGosperPetkovsekForm p q a b c) (h' : IsGosperForm p q a₁ b₁ c₁) :
    c ∣ c₁ :=
  dvd_of_mul_comp_eq h.1.1 h.2.2.2.1 h.2.2.2.2 h'.2.2
    (mul_comp_eq_of_isGosperForm hp h.isGosperForm h')

open GosperForm in
/-- In characteristic zero the Gosper–Petkovšek form of `q / p`, `p ≠ 0`, is unique
(Petkovšek–Wilf–Zeilberger, Corollary 5.3.1, p. 85). -/
theorem IsGosperPetkovsekForm.unique [CharZero K] {p q a b c a' b' c' : K[X]} (hp : p ≠ 0)
    (h : IsGosperPetkovsekForm p q a b c) (h' : IsGosperPetkovsekForm p q a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have hc : c = c' := eq_of_monic_of_associated h.2.2.1 h'.2.2.1
    (associated_of_dvd_dvd (h.dvd_of_isGosperForm hp h'.isGosperForm)
      (h'.dvd_of_isGosperForm hp h.isGosperForm))
  subst hc
  have hcc : c * c.comp (X + 1) ≠ 0 := by
    rw [comp_X_add_one_eq_taylor]
    exact mul_ne_zero h.1.1 fun h0 ↦ h.1.1 ((taylor_eq_zero 1 c).1 h0)
  have hab : a * b' = a' * b := by
    refine mul_right_cancel₀ hcc ?_
    linear_combination mul_comp_eq_of_isGosperForm hp h.isGosperForm h'.isGosperForm
  have hbb : b = b' := eq_of_monic_of_associated h.2.1 h'.2.1
    (associated_of_dvd_dvd
      (h.isGosperForm.isCoprime.symm.dvd_of_dvd_mul_left ⟨a', by rw [hab, mul_comm]⟩)
      (h'.isGosperForm.isCoprime.symm.dvd_of_dvd_mul_left ⟨a, by rw [← hab, mul_comm]⟩))
  subst hbb
  exact ⟨mul_right_cancel₀ h.2.1.ne_zero hab, rfl, rfl⟩

end TauCeti
