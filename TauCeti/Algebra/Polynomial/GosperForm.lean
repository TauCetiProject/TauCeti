/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination

/-!
# Gosper forms and Gosper–Petkovšek forms of rational functions

Gosper's algorithm for indefinite hypergeometric summation writes the shift quotient `q / p` of a
hypergeometric term as
`q / p = (a / b) · (c(X + 1) / c)`
with `c ≠ 0` and `a(X)` coprime to every forward shift `b(X + h)`, `h ∈ ℕ`. Such a triple
`(a, b, c)` is a *Gosper form* of `q / p`; the antidifference problem for the term then reduces to
the polynomial equation `a(X) x(X + 1) - b(X - 1) x(X) = c(X)`. A Gosper form is a
*Gosper–Petkovšek form* when moreover `b` and `c` are monic, `gcd(a, c) = 1` and
`gcd(b, c(X + 1)) = 1`. Rational functions are pairs of polynomials and the defining identity is
stated with denominators cleared, as `q * b * c = p * a * c(X + 1)`.

## Main declarations

* `Polynomial.finite_setOf_not_isCoprime_comp_X_add_C`: in characteristic zero, two nonzero
  polynomials `f`, `g` have `gcd(f(X), g(X + h)) ≠ 1` for only finitely many `h ∈ ℕ`. These are
  the shifts that the first step of Gosper's algorithm has to treat.
* `Polynomial.IsGosperForm`, `Polynomial.IsGosperPetkovsekForm`: the two normal forms.
* `Polynomial.exists_isGosperPetkovsekForm`: over every field, every `q / p` with `p ≠ 0` has a
  Gosper–Petkovšek form.
* `Polynomial.dvd_of_mul_comp_eq`: in characteristic zero, the `c` of a triple with
  `gcd(a, c) = gcd(b, c(X + 1)) = 1` divides the `c₁` of every triple `(a₁, b₁, c₁)` with
  shift-coprime `a₁`, `b₁` giving the same rational function.
* `Polynomial.IsGosperPetkovsekForm.unique`, `Polynomial.IsGosperPetkovsekForm.dvd_of_isGosperForm`:
  in characteristic zero the Gosper–Petkovšek form is unique, and its `c` divides the `c` of
  every Gosper form, so it has the least degree.

The shifted subleading coefficient `(f(X + r)).nextCoeff = f.nextCoeff + deg f · lc f · r`, which
the degree bounds for Gosper's equation use, is `Polynomial.nextCoeff_taylor` in
`TauCeti.Algebra.Polynomial.Taylor`.

## Implementation notes

Shifts of polynomials appear in the statements as `f.comp (X + C r)` and `f.comp (X + 1)`. In the
proofs they are `Polynomial.taylor r f`, which is multiplicative and satisfies
`taylor r (taylor s f) = taylor (r + s) f`.

The existence proof follows Petkovšek–Wilf–Zeilberger: among the triples with
`q * b * c = p * a * c(X + 1)` and `b`, `c` monic, take one minimizing `deg a + deg b` and then
`deg c`. A common monic factor `u` of `a` and `b(X + h)` is removed by replacing `(a, b, c)` with
`(a / u, b / u(X - h), c · ∏_{j=1}^{h} u(X - j))`, which lowers `deg a + deg b`. A common factor
`u` of `a` and `c` is traded for `u(X + 1)` in `a`, and a common factor `u` of `b` and `c(X + 1)`
for `u(X - 1)` in `b`; both keep `deg a + deg b` and lower `deg c`. No step uses the
characteristic of the field.

The divisibility `c ∣ c₁` also follows Petkovšek–Wilf–Zeilberger. Writing `c = g d` and
`c₁ = g e` with `g = gcd(c, c₁)`, the coprimality hypotheses give `d ∣ d(X + 1) b₁` and
`d(X + 1) ∣ a₁ d`. Iterating, `d` divides `b₁(X) ⋯ b₁(X + m - 1) d(X + m)` and
`a₁(X - 1) ⋯ a₁(X - m) d(X - m)`; for large `m` the shifts `d(X ± m)` are coprime to `d`, which
needs characteristic zero, and the two products are coprime, so `d` is a unit.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996: (5.2.3)–(5.2.4), p. 77;
  Step 2.1, p. 82; Theorem 5.3.1 and Lemma 5.3.1, p. 84; Corollaries 5.3.1 and 5.3.2, p. 85.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Springer, 2011, Section 5.4, p. 101.
-/

public section

open Finset

namespace Polynomial

variable {K : Type*} [Field K]

/-- In characteristic zero, two nonzero polynomials have a common factor after only finitely many
shifts: the set of `h ∈ ℕ` with `gcd(f(X), g(X + h)) ≠ 1` is finite. -/
theorem finite_setOf_not_isCoprime_comp_X_add_C [CharZero K] {f g : K[X]} (hf : f ≠ 0)
    (hg : g ≠ 0) : {h : ℕ | ¬IsCoprime f (g.comp (X + C (h : K)))}.Finite := by
  classical
  -- A common factor gives roots `α` of `f` and `β` of `g` in an algebraic closure with
  -- `β = α + h`, and each of the finitely many pairs `(α, β)` determines `h`.
  let L := AlgebraicClosure K
  let T : Finset L :=
    ((g.aroots L).toFinset ×ˢ (f.aroots L).toFinset).image fun x ↦ x.1 - x.2
  have hinj : Function.Injective fun h : ℕ ↦ algebraMap K L (h : K) :=
    (algebraMap K L).injective.comp Nat.cast_injective
  refine (T.finite_toSet.preimage hinj.injOn).subset fun h hh ↦ ?_
  rw [Set.mem_ofPred_eq, isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L] at hh
  push Not at hh
  obtain ⟨α, hfα, hgα⟩ := hh
  rw [aeval_comp] at hgα
  simp only [map_add, aeval_X, aeval_C] at hgα
  simp only [Set.mem_preimage, coe_image, Set.mem_image, mem_coe, mem_product,
    Multiset.mem_toFinset, mem_aroots, T]
  exact ⟨(α + algebraMap K L h, α), ⟨⟨hg, hgα⟩, hf, hfα⟩, add_sub_cancel_left _ _⟩

/-- `(a, b, c)` is a *Gosper form* of the rational function `q / p`: with denominators cleared,
`q / p = (a / b) · (c(X + 1) / c)`, where `c ≠ 0` and `a` is coprime to every shift `b(X + h)`,
`h ∈ ℕ` (Petkovšek–Wilf–Zeilberger, (5.2.3)–(5.2.4)). -/
structure IsGosperForm (p q a b c : K[X]) : Prop where
  /-- The polynomial `c` is nonzero. -/
  c_ne_zero : c ≠ 0
  /-- The identity `q / p = (a / b) · (c(X + 1) / c)`, with denominators cleared. -/
  mul_eq_mul_comp : q * b * c = p * a * c.comp (X + 1)
  /-- `a(X)` and `b(X + h)` are coprime for every `h ∈ ℕ`. -/
  isCoprime_comp : ∀ h : ℕ, IsCoprime a (b.comp (X + C (h : K)))

/-- `(a, b, c)` is a *Gosper–Petkovšek form* of the rational function `q / p`: a Gosper form with
`b` and `c` monic, `gcd(a, c) = 1` and `gcd(b, c(X + 1)) = 1` (Petkovšek–Wilf–Zeilberger,
Theorem 5.3.1). -/
structure IsGosperPetkovsekForm (p q a b c : K[X]) : Prop extends IsGosperForm p q a b c where
  /-- The polynomial `b` is monic. -/
  b_monic : b.Monic
  /-- The polynomial `c` is monic. -/
  c_monic : c.Monic
  /-- The polynomials `a` and `c` are coprime. -/
  isCoprime_a_c : IsCoprime a c
  /-- The polynomials `b` and `c(X + 1)` are coprime. -/
  isCoprime_b_comp : IsCoprime b (c.comp (X + 1))

/-- In a Gosper form, `a` and `b` are coprime: this is the shift `h = 0`. -/
theorem IsGosperForm.isCoprime {p q a b c : K[X]} (h : IsGosperForm p q a b c) :
    IsCoprime a b := by
  simpa using h.isCoprime_comp 0

/-! ### Existence of Gosper–Petkovšek forms -/

private theorem comp_X_add_one (f : K[X]) : f.comp (X + 1) = taylor 1 f := by
  rw [taylor_apply, map_one]

private theorem monic_taylor {f : K[X]} (hf : f.Monic) (r : K) : (taylor r f).Monic := by
  rw [Monic.def, leadingCoeff_taylor, hf.leadingCoeff]

/-- A failure of coprimality is witnessed by the greatest common divisor, a monic common factor of
positive degree. -/
private theorem exists_monic_dvd_of_not_isCoprime {f g : K[X]} (hf : f ≠ 0)
    (h : ¬IsCoprime f g) : ∃ u : K[X], u.Monic ∧ 0 < u.natDegree ∧ u ∣ f ∧ u ∣ g := by
  classical
  have h0 : gcd f g ≠ 0 := fun h0 ↦ hf ((gcd_eq_zero_iff f g).1 h0).1
  have hu : (gcd f g).Monic := normalize_gcd f g ▸ monic_normalize h0
  refine ⟨gcd f g, hu, ?_, gcd_dvd_left f g, gcd_dvd_right f g⟩
  rw [hu.natDegree_pos]
  rintro h1
  exact h (isRelPrime_iff_isCoprime.1 (gcd_isUnit_iff_isRelPrime.1 (h1 ▸ isUnit_one)))

/-- The product `P = ∏_{j=1}^{n} u(X - j)` satisfies `u · P = P(X + 1) · u(X - n)`: both sides are
`∏_{j=0}^{n} u(X - j)`. -/
private theorem mul_prod_taylor_eq (u : K[X]) (n : ℕ) :
    u * ∏ j ∈ range n, taylor (-((j : K) + 1)) u =
      taylor 1 (∏ j ∈ range n, taylor (-((j : K) + 1)) u) * taylor (-(n : K)) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, taylor_mul, taylor_taylor, ← mul_assoc, ih]
    push_cast
    ring_nf

/-- The *Gosper triples* of `q / p` are the `(a, b, c)` with `q * b * c = p * a * c(X + 1)` and
`b`, `c` monic; the existence proof descends along `(deg a + deg b, deg c)` in lexicographic
order. A common factor of `a` and `b(X + n)` gives a triple with smaller `deg a + deg b`. -/
private theorem exists_lt_of_not_isCoprime_taylor {p q a b c : K[X]} (hq : q ≠ 0)
    (hb : b.Monic) (hc : c.Monic) (h : q * b * c = p * a * taylor 1 c) (n : ℕ)
    (hab : ¬IsCoprime a (taylor (n : K) b)) :
    ∃ a' b' c' : K[X], b'.Monic ∧ c'.Monic ∧ q * b' * c' = p * a' * taylor 1 c' ∧
      toLex (a'.natDegree + b'.natDegree, c'.natDegree) <
        toLex (a.natDegree + b.natDegree, c.natDegree) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [hq, hb.ne_zero, hc.ne_zero] at h
  obtain ⟨u, hu, hu0, ⟨a', rfl⟩, b'', hb''⟩ := exists_monic_dvd_of_not_isCoprime ha hab
  have hb''m : b''.Monic := hu.of_mul_monic_left (hb'' ▸ monic_taylor hb _)
  set P := ∏ j ∈ range n, taylor (-((j : K) + 1)) u
  have hP : P.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_taylor hu _
  -- `b = u(X - n) · b''(X - n)`
  have hb' : b = taylor (-(n : K)) u * taylor (-(n : K)) b'' := by
    rw [← taylor_mul, ← hb'', taylor_taylor, neg_add_cancel, taylor_zero]
  refine ⟨a', taylor (-(n : K)) b'', c * P, monic_taylor hb''m _, hc.mul hP, ?_, ?_⟩
  · refine mul_right_cancel₀ (monic_taylor hu (-(n : K))).ne_zero ?_
    rw [taylor_mul]
    linear_combination P * h - q * c * P * hb' + p * a' * taylor 1 c * mul_prod_taylor_eq u n
  · have ha' : a' ≠ 0 := right_ne_zero_of_mul ha
    rw [Prod.Lex.toLex_lt_toLex]
    left
    rw [natDegree_taylor, natDegree_mul hu.ne_zero ha', hb', natDegree_mul
      (monic_taylor hu _).ne_zero (monic_taylor hb''m _).ne_zero, natDegree_taylor,
      natDegree_taylor]
    omega

/-- A common factor `u` of `a` and `c` gives the Gosper triple `(a / u · u(X + 1), b, c / u)`, with
the same `deg a + deg b` and smaller `deg c`. -/
private theorem exists_lt_of_not_isCoprime_left {p q a b c : K[X]} (hq : q ≠ 0)
    (hb : b.Monic) (hc : c.Monic) (h : q * b * c = p * a * taylor 1 c)
    (hac : ¬IsCoprime a c) :
    ∃ a' b' c' : K[X], b'.Monic ∧ c'.Monic ∧ q * b' * c' = p * a' * taylor 1 c' ∧
      toLex (a'.natDegree + b'.natDegree, c'.natDegree) <
        toLex (a.natDegree + b.natDegree, c.natDegree) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [hq, hb.ne_zero, hc.ne_zero] at h
  obtain ⟨u, hu, hu0, ⟨a', rfl⟩, c', rfl⟩ := exists_monic_dvd_of_not_isCoprime ha hac
  have ha' : a' ≠ 0 := right_ne_zero_of_mul ha
  have hc' : c'.Monic := hu.of_mul_monic_left hc
  refine ⟨a' * taylor 1 u, b, c', hb, hc', ?_, ?_⟩
  · refine mul_left_cancel₀ hu.ne_zero ?_
    rw [taylor_mul] at h
    linear_combination h
  · rw [Prod.Lex.toLex_lt_toLex]
    right
    rw [natDegree_mul hu.ne_zero ha', natDegree_mul ha' (monic_taylor hu _).ne_zero,
      natDegree_taylor, natDegree_mul hu.ne_zero hc'.ne_zero]
    constructor <;> omega

/-- A common factor `u` of `b` and `c(X + 1)` gives the Gosper triple
`(a, b / u · u(X - 1), c / u(X - 1))`, with the same `deg a + deg b` and smaller `deg c`. -/
private theorem exists_lt_of_not_isCoprime_right {p q a b c : K[X]}
    (hb : b.Monic) (hc : c.Monic) (h : q * b * c = p * a * taylor 1 c)
    (hbc : ¬IsCoprime b (taylor 1 c)) :
    ∃ a' b' c' : K[X], b'.Monic ∧ c'.Monic ∧ q * b' * c' = p * a' * taylor 1 c' ∧
      toLex (a'.natDegree + b'.natDegree, c'.natDegree) <
        toLex (a.natDegree + b.natDegree, c.natDegree) := by
  obtain ⟨u, hu, hu0, ⟨b', rfl⟩, c'', hc''⟩ := exists_monic_dvd_of_not_isCoprime hb.ne_zero hbc
  have hb' : b'.Monic := hu.of_mul_monic_left hb
  have hc''m : c''.Monic := hu.of_mul_monic_left (hc'' ▸ monic_taylor hc _)
  -- `c = u(X - 1) · c''(X - 1)`
  have hc' : c = taylor (-1) u * taylor (-1) c'' := by
    rw [← taylor_mul, ← hc'', taylor_taylor, neg_add_cancel, taylor_zero]
  refine ⟨a, b' * taylor (-1) u, taylor (-1) c'', hb'.mul (monic_taylor hu _),
    monic_taylor hc''m _, ?_, ?_⟩
  · refine mul_left_cancel₀ hu.ne_zero ?_
    rw [taylor_taylor, add_neg_cancel, taylor_zero]
    linear_combination h - q * u * b' * hc' + p * a * hc''
  · rw [Prod.Lex.toLex_lt_toLex]
    right
    have hcdeg : c.natDegree = u.natDegree + c''.natDegree := by
      rw [← natDegree_taylor c 1, hc'', natDegree_mul hu.ne_zero hc''m.ne_zero]
    rw [natDegree_mul hu.ne_zero hb'.ne_zero, natDegree_mul hb'.ne_zero
      (monic_taylor hu _).ne_zero, natDegree_taylor, natDegree_taylor, hcdeg]
    constructor <;> omega

/-- Every Gosper triple of `q / p` with `q ≠ 0` leads to a Gosper–Petkovšek form, by descent along
`(deg a + deg b, deg c)` in lexicographic order. -/
private theorem exists_isGosperPetkovsekForm_of_mul_eq {p q : K[X]} (hq : q ≠ 0) :
    ∀ (m : ℕ ×ₗ ℕ) (a b c : K[X]), b.Monic → c.Monic → q * b * c = p * a * taylor 1 c →
      toLex (a.natDegree + b.natDegree, c.natDegree) = m →
        ∃ a b c : K[X], IsGosperPetkovsekForm p q a b c := by
  intro m
  induction m using WellFoundedLT.induction with
  | ind m ih =>
  rintro a b c hb hc h rfl
  by_cases h₁ : ∃ n : ℕ, ¬IsCoprime a (taylor (n : K) b)
  · obtain ⟨n, hn⟩ := h₁
    obtain ⟨a', b', c', hb', hc', h', hlt⟩ := exists_lt_of_not_isCoprime_taylor hq hb hc h n hn
    exact ih _ hlt a' b' c' hb' hc' h' rfl
  by_cases h₂ : IsCoprime a c
  swap
  · obtain ⟨a', b', c', hb', hc', h', hlt⟩ := exists_lt_of_not_isCoprime_left hq hb hc h h₂
    exact ih _ hlt a' b' c' hb' hc' h' rfl
  by_cases h₃ : IsCoprime b (taylor 1 c)
  swap
  · obtain ⟨a', b', c', hb', hc', h', hlt⟩ := exists_lt_of_not_isCoprime_right hb hc h h₃
    exact ih _ hlt a' b' c' hb' hc' h' rfl
  push Not at h₁
  refine ⟨a, b, c, ⟨⟨hc.ne_zero, comp_X_add_one c ▸ h, fun n ↦ ?_⟩, hb, hc, h₂,
    comp_X_add_one c ▸ h₃⟩⟩
  rw [← taylor_apply]
  exact h₁ n

/-- Every rational function `q / p` with `p ≠ 0` has a Gosper–Petkovšek form, over every field
(Petkovšek–Wilf–Zeilberger, Theorem 5.3.1, stated there in characteristic zero). For `q = 0` it is
`(0, 1, 1)`. -/
theorem exists_isGosperPetkovsekForm {p : K[X]} (hp : p ≠ 0) (q : K[X]) :
    ∃ a b c : K[X], IsGosperPetkovsekForm p q a b c := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, 1, 1, ⟨⟨one_ne_zero, by simp, fun _ ↦ by simp [isCoprime_one_right]⟩, monic_one,
      monic_one, isCoprime_one_right, isCoprime_one_left⟩⟩
  refine exists_isGosperPetkovsekForm_of_mul_eq hq _ (q * C p.leadingCoeff⁻¹)
    (p * C p.leadingCoeff⁻¹) 1 (monic_mul_leadingCoeff_inv hp) monic_one ?_ rfl
  rw [taylor_one, map_one]
  ring

/-! ### Divisibility and uniqueness -/

private theorem isCoprime_taylor {f g : K[X]} (h : IsCoprime f g) (r : K) :
    IsCoprime (taylor r f) (taylor r g) := by
  simpa using h.map (taylorAlgHom r).toRingHom

private theorem taylor_dvd_taylor {f g : K[X]} (h : f ∣ g) (r : K) : taylor r f ∣ taylor r g := by
  simpa using _root_.map_dvd (taylorAlgHom r) h

/-- If `d ∣ d(X + 1) · B`, then `d ∣ B(X) B(X + 1) ⋯ B(X + m - 1) · d(X + m)`. -/
private theorem dvd_prod_taylor_mul_of_dvd {d B : K[X]} (h : d ∣ taylor 1 d * B) (m : ℕ) :
    d ∣ (∏ i ∈ range m, taylor (i : K) B) * taylor (m : K) d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := taylor_dvd_taylor h (m : K)
    rw [taylor_mul, taylor_taylor] at hm
    refine (ih.trans (mul_dvd_mul_left _ hm)).trans (dvd_of_eq ?_)
    rw [prod_range_succ]
    push_cast
    ring

/-- If `d(X + 1) ∣ A · d`, then `d ∣ A(X - 1) A(X - 2) ⋯ A(X - m) · d(X - m)`. -/
private theorem dvd_prod_taylor_neg_mul_of_dvd {d A : K[X]} (h : taylor 1 d ∣ A * d) (m : ℕ) :
    d ∣ (∏ i ∈ range m, taylor (-((i : K) + 1)) A) * taylor (-(m : K)) d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := taylor_dvd_taylor h (-((m : K) + 1))
    rw [taylor_mul, taylor_taylor, show -((m : K) + 1) + 1 = -(m : K) by ring] at hm
    refine (ih.trans (mul_dvd_mul_left _ hm)).trans (dvd_of_eq ?_)
    rw [prod_range_succ]
    push_cast
    ring

/-- Petkovšek–Wilf–Zeilberger, Lemma 5.3.1: in characteristic zero, if
`(a / b) · (c(X + 1) / c) = (a₁ / b₁) · (c₁(X + 1) / c₁)` with denominators cleared, where `c ≠ 0`,
`gcd(a, c) = gcd(b, c(X + 1)) = 1` and `a₁` is coprime to every shift `b₁(X + h)`, `h ∈ ℕ`, then
`c ∣ c₁`. -/
theorem dvd_of_mul_comp_eq [CharZero K] {a b c a₁ b₁ c₁ : K[X]} (hc : c ≠ 0)
    (hac : IsCoprime a c) (hbc : IsCoprime b (c.comp (X + 1)))
    (hab₁ : ∀ h : ℕ, IsCoprime a₁ (b₁.comp (X + C (h : K))))
    (h : a * c.comp (X + 1) * b₁ * c₁ = a₁ * c₁.comp (X + 1) * b * c) : c ∣ c₁ := by
  rw [comp_X_add_one] at hbc
  rw [comp_X_add_one, comp_X_add_one] at h
  simp only [← taylor_apply] at hab₁
  -- Write `c = g d` and `c₁ = g e` with `g = gcd(c, c₁)` and `gcd(d, e) = 1`; then `d` is a unit.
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
    refine ((isCoprime_taylor hde' 1).mul_right hbc.of_mul_right_right.symm).dvd_of_dvd_mul_right
      ((dvd_mul_left (taylor 1 d) (a * b₁ * e)).trans (dvd_of_eq ?_))
    linear_combination h'
  -- For large `m`, `d(X + m)` and `d(X - m)` are coprime to `d`.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, IsCoprime d (taylor (m : K) d) := by
    obtain ⟨m, hm⟩ := (finite_setOf_not_isCoprime_comp_X_add_C hd hd).exists_notMem
    exact ⟨m, by simpa [taylor_apply] using hm⟩
  have hm' : IsCoprime d (taylor (-(m : K)) d) := by
    have hm' := (isCoprime_taylor hm (-(m : K))).symm
    rwa [taylor_taylor, neg_add_cancel, taylor_zero] at hm'
  have hP := hm.dvd_of_dvd_mul_right (dvd_prod_taylor_mul_of_dvd h₁ m)
  have hQ := hm'.dvd_of_dvd_mul_right (dvd_prod_taylor_neg_mul_of_dvd h₂ m)
  -- The two products are coprime since `a₁` and `b₁` are shift-coprime.
  have hPQ : IsCoprime (∏ i ∈ range m, taylor (i : K) b₁)
      (∏ j ∈ range m, taylor (-((j : K) + 1)) a₁) := by
    refine IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦ ?_
    have hij := isCoprime_taylor (hab₁ (i + j + 1)) (-((j : K) + 1))
    rw [taylor_taylor, show -((j : K) + 1) + ((i + j + 1 : ℕ) : K) = i by push_cast; ring] at hij
    exact hij.symm
  rw [hcd, hce]
  exact mul_dvd_mul_left g (hPQ.isUnit_of_dvd' hP hQ).dvd

/-- The identity of `dvd_of_mul_comp_eq` for two Gosper forms of the same rational function. -/
private theorem mul_comp_eq_of_isGosperForm {p q a b c a₁ b₁ c₁ : K[X]} (hp : p ≠ 0)
    (h : IsGosperForm p q a b c) (h₁ : IsGosperForm p q a₁ b₁ c₁) :
    a * c.comp (X + 1) * b₁ * c₁ = a₁ * c₁.comp (X + 1) * b * c := by
  rcases eq_or_ne q 0 with rfl | hq
  · have ha : a = 0 := by
      simpa [hp, comp_X_add_one, h.c_ne_zero] using h.mul_eq_mul_comp.symm
    have ha₁ : a₁ = 0 := by
      simpa [hp, comp_X_add_one, h₁.c_ne_zero] using h₁.mul_eq_mul_comp.symm
    simp [ha, ha₁]
  refine mul_left_cancel₀ (mul_ne_zero hp hq) ?_
  linear_combination (p * a * c.comp (X + 1)) * h₁.mul_eq_mul_comp -
    (p * a₁ * c₁.comp (X + 1)) * h.mul_eq_mul_comp

/-- The Gosper–Petkovšek form has the least denominator: its `c` divides the `c₁` of every Gosper
form of the same rational function `q / p`, `p ≠ 0` (Petkovšek–Wilf–Zeilberger,
Corollary 5.3.2). -/
theorem IsGosperPetkovsekForm.dvd_of_isGosperForm [CharZero K] {p q a b c a₁ b₁ c₁ : K[X]}
    (hp : p ≠ 0) (h : IsGosperPetkovsekForm p q a b c) (h' : IsGosperForm p q a₁ b₁ c₁) :
    c ∣ c₁ :=
  dvd_of_mul_comp_eq h.c_ne_zero h.isCoprime_a_c h.isCoprime_b_comp h'.isCoprime_comp
    (mul_comp_eq_of_isGosperForm hp h.toIsGosperForm h')

/-- In characteristic zero the Gosper–Petkovšek form of `q / p`, `p ≠ 0`, is unique
(Petkovšek–Wilf–Zeilberger, Corollary 5.3.1). -/
theorem IsGosperPetkovsekForm.unique [CharZero K] {p q a b c a' b' c' : K[X]} (hp : p ≠ 0)
    (h : IsGosperPetkovsekForm p q a b c) (h' : IsGosperPetkovsekForm p q a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have hc : c = c' := eq_of_monic_of_associated h.c_monic h'.c_monic
    (associated_of_dvd_dvd (h.dvd_of_isGosperForm hp h'.toIsGosperForm)
      (h'.dvd_of_isGosperForm hp h.toIsGosperForm))
  subst hc
  have hcc : c * c.comp (X + 1) ≠ 0 := by
    rw [comp_X_add_one]
    exact mul_ne_zero h.c_ne_zero fun h0 ↦ h.c_ne_zero ((taylor_eq_zero 1 c).1 h0)
  have hab : a * b' = a' * b := by
    refine mul_right_cancel₀ hcc ?_
    linear_combination mul_comp_eq_of_isGosperForm hp h.toIsGosperForm h'.toIsGosperForm
  have hbb : b = b' := eq_of_monic_of_associated h.b_monic h'.b_monic
    (associated_of_dvd_dvd (h.isCoprime.symm.dvd_of_dvd_mul_left ⟨a', by rw [hab, mul_comm]⟩)
      (h'.isCoprime.symm.dvd_of_dvd_mul_left ⟨a, by rw [← hab, mul_comm]⟩))
  subst hbb
  exact ⟨mul_right_cancel₀ h.b_monic.ne_zero hab, rfl, rfl⟩

end Polynomial
