/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.LinearCombination

/-!
# Gosper forms and Gosper–Petkovšek forms

For polynomials `p ≠ 0` and `q` over a field `K`, a *Gosper form* of the rational function `q / p`
is a triple `(a, b, c)` of polynomials with `c ≠ 0`,
`q / p = (a / b) · (c(X + 1) / c)`, and `gcd (a(X), b(X + h)) = 1` for every `h ∈ ℕ`
(Petkovšek–Wilf–Zeilberger, (5.2.3)–(5.2.4), p. 77). It is a *Gosper–Petkovšek form* if moreover
`b` and `c` are monic, `gcd (a, c) = 1` and `gcd (b, c(X + 1)) = 1` (Theorem 5.3.1, p. 84). These
forms are the input of Gosper's algorithm for indefinite hypergeometric summation, with `q / p` the
ratio `t(k + 1) / t(k)` of a hypergeometric term.

## Main definitions

* `TauCeti.IsGosperForm p q a b c`: `(a, b, c)` is a Gosper form of `q / p`, with denominators
  cleared: `q b c = p a c(X + 1)`.
* `TauCeti.IsGosperPetkovsekForm p q a b c`: `(a, b, c)` is a Gosper–Petkovšek form of `q / p`.

## Main results

* `Polynomial.finite_setOf_not_isCoprime_comp_X_add_C`: in characteristic zero, two nonzero
  polynomials `f`, `g` have a common factor `gcd (f(X), g(X + h)) ≠ 1` for only finitely many
  `h ∈ ℕ`.
* `Polynomial.exists_monic_irreducible_dvd_of_not_isCoprime`: over a field, two polynomials
  that are not coprime have a monic irreducible common factor.
* `TauCeti.exists_isGosperPetkovsekForm`: over every field, `q / p` has a Gosper–Petkovšek form
  for every `p ≠ 0`.

The second coefficient of a shift, `(f(X + r)).nextCoeff = f.nextCoeff + (deg f) r lc(f)`, is
`Polynomial.nextCoeff_taylor` (with `Polynomial.taylor_apply`).

The existence proof minimizes `deg a + deg b` and then `deg c` among the triples with
`q b c = p a c(X + 1)` and `b`, `c` monic; a common factor that violates one of the coprimality
conditions can be moved between `a`, `b` and `c` so as to lower one of these degrees. No step uses
the characteristic, although Petkovšek–Wilf–Zeilberger state the theorem in characteristic zero.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, (5.2.3)–(5.2.4), p. 77,
  Step 2.1 of Gosper's algorithm, p. 82, and Theorem 5.3.1, p. 84.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Springer, 2011, Section 5.4, p. 101.
* The existence proof is adapted from B. Braams, `lean-COMB`,
  `COMB/Hypergeometric/Gosper.lean` (https://github.com/bjbraams/lean-COMB).
-/

public section

open Polynomial

variable {K : Type*} [Field K]

namespace Polynomial

/-- In characteristic zero, two nonzero polynomials `f` and `g` have a common factor
`gcd (f(X), g(X + h)) ≠ 1` for only finitely many `h ∈ ℕ`: a common root `α` of `f` and of
`g(X + h)` in an algebraic closure makes `h` the difference of the roots `α + h` of `g` and `α`
of `f`. -/
theorem finite_setOf_not_isCoprime_comp_X_add_C [CharZero K] {f g : K[X]} (hf : f ≠ 0)
    (hg : g ≠ 0) : {h : ℕ | ¬IsCoprime f (g.comp (X + C (h : K)))}.Finite := by
  classical
  let A := AlgebraicClosure K
  let S : Finset A :=
    ((f.aroots A).toFinset ×ˢ (g.aroots A).toFinset).image fun x ↦ x.2 - x.1
  refine (S.finite_toSet.preimage (Nat.cast_injective (R := A)).injOn).subset fun h hh ↦ ?_
  obtain ⟨α, hα⟩ := not_forall.1 (mt (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K A f
    (g.comp (X + C (h : K)))).2 hh)
  simp only [not_or, not_not, aeval_comp, map_add, aeval_X, map_natCast] at hα
  obtain ⟨hf₀, hg₀⟩ := hα
  simp only [S, Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_product, Multiset.mem_toFinset, mem_aroots, Prod.exists]
  exact ⟨α, α + h, ⟨⟨hf, hf₀⟩, hg, hg₀⟩, add_sub_cancel_left α _⟩

/-- Two polynomials over a field that are not coprime have a monic irreducible common
factor. -/
theorem exists_monic_irreducible_dvd_of_not_isCoprime {x y : K[X]} (hxy : ¬IsCoprime x y) :
    ∃ u : K[X], Irreducible u ∧ u.Monic ∧ u ∣ x ∧ u ∣ y := by
  by_contra hcon
  refine hxy (isCoprime_of_irreducible_dvd (fun h ↦ hcon ⟨X, irreducible_X, monic_X,
    h.1 ▸ dvd_zero X, h.2 ▸ dvd_zero X⟩) fun z hz hzx hzy ↦ ?_)
  obtain ⟨u, hum, hu, huz⟩ := exists_monic_irreducible_factor z hz.not_isUnit
  exact hcon ⟨u, hu, hum, huz.trans hzx, huz.trans hzy⟩

end Polynomial

namespace TauCeti

/-- `(a, b, c)` is a *Gosper form* of the rational function `q / p`:
`q / p = (a / b) · (c(X + 1) / c)` with `c ≠ 0`, stated with denominators cleared, and
`gcd (a(X), b(X + h)) = 1` for all `h ∈ ℕ` (Petkovšek–Wilf–Zeilberger, (5.2.3)–(5.2.4),
p. 77). -/
def IsGosperForm (p q a b c : K[X]) : Prop :=
  c ≠ 0 ∧ q * b * c = p * a * c.comp (X + 1) ∧ ∀ h : ℕ, IsCoprime a (b.comp (X + C (h : K)))

theorem isGosperForm_iff {p q a b c : K[X]} :
    IsGosperForm p q a b c ↔ c ≠ 0 ∧ q * b * c = p * a * c.comp (X + 1) ∧
      ∀ h : ℕ, IsCoprime a (b.comp (X + C (h : K))) :=
  Iff.rfl

/-- A *Gosper–Petkovšek form* of `q / p`: a Gosper form `(a, b, c)` with `b` and `c` monic,
`gcd (a, c) = 1` and `gcd (b, c(X + 1)) = 1` (Petkovšek–Wilf–Zeilberger, Theorem 5.3.1,
p. 84). -/
def IsGosperPetkovsekForm (p q a b c : K[X]) : Prop :=
  IsGosperForm p q a b c ∧ b.Monic ∧ c.Monic ∧ IsCoprime a c ∧ IsCoprime b (c.comp (X + 1))

theorem isGosperPetkovsekForm_iff {p q a b c : K[X]} :
    IsGosperPetkovsekForm p q a b c ↔
      IsGosperForm p q a b c ∧ b.Monic ∧ c.Monic ∧ IsCoprime a c ∧
        IsCoprime b (c.comp (X + 1)) :=
  Iff.rfl

theorem IsGosperPetkovsekForm.isGosperForm {p q a b c : K[X]}
    (h : IsGosperPetkovsekForm p q a b c) : IsGosperForm p q a b c :=
  h.1

/-- The zero rational function has the Gosper–Petkovšek form `(0, 1, 1)`. -/
theorem isGosperPetkovsekForm_zero (p : K[X]) : IsGosperPetkovsekForm p 0 0 1 1 := by
  simp [isGosperPetkovsekForm_iff, isGosperForm_iff, isCoprime_zero_left, isCoprime_one_left]

namespace GosperForm

/-- The relation `q / p = (a / b) · (c(X + 1) / c)` with `b`, `c` monic, with denominators
cleared: the triples among which the existence proof minimizes the degrees. -/
private def IsRep (p q a b c : K[X]) : Prop :=
  b.Monic ∧ c.Monic ∧ q * b * c = p * a * c.comp (X + C 1)

/-- In a representation of a nonzero `q / p`, the polynomial `a` is nonzero. -/
private theorem IsRep.ne_zero {p q a b c : K[X]} (hq : q ≠ 0) (hR : IsRep p q a b c) :
    a ≠ 0 := by
  rintro rfl
  have := hR.2.2
  rw [mul_zero, zero_mul] at this
  exact mul_ne_zero (mul_ne_zero hq hR.1.ne_zero) hR.2.1.ne_zero this

/-- The telescoping product `u(X - m) ∏_{j < m} u(X - j) = u(X) ∏_{j < m} u(X - j - 1)`. -/
private theorem comp_mul_prod_comp_eq (u : K[X]) (m : ℕ) :
    u.comp (X + C (-(m : K))) *
        (∏ j ∈ Finset.range m, u.comp (X + C (-(j : K) - 1))).comp (X + C 1) =
      u * ∏ j ∈ Finset.range m, u.comp (X + C (-(j : K) - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (u.comp (X + C (-(m : K) - 1))).comp (X + C 1) = u.comp (X + C (-(m : K))) := by
      simp only [← taylor_apply, taylor_taylor]
      ring_nf
    rw [Finset.prod_range_succ, mul_comp, e,
      show -((m + 1 : ℕ) : K) = -(m : K) - 1 by push_cast; ring]
    linear_combination (u.comp (X + C (-(m : K) - 1))) * ih

/-- A common factor of `a(X)` and `b(X + h)` can be moved into `c`, lowering
`deg a + deg b`. -/
private theorem IsRep.reduce_shift {p q a b c u : K[X]} (hR : IsRep p q a b c) (ha : a ≠ 0)
    (h : ℕ) (hu : Irreducible u) (hum : u.Monic) (hua : u ∣ a)
    (hub : u ∣ b.comp (X + C (h : K))) :
    ∃ a' b' c', IsRep p q a' b' c' ∧ a'.natDegree + b'.natDegree < a.natDegree + b.natDegree := by
  obtain ⟨a₁, rfl⟩ := hua
  obtain ⟨w, hw⟩ := hub
  have hU : u.comp (X + C (-(h : K))) ≠ 0 := comp_X_add_C_ne_zero_iff.2 hu.ne_zero
  have hb : b = u.comp (X + C (-(h : K))) * w.comp (X + C (-(h : K))) := by
    have := congrArg (fun f ↦ f.comp (X + C (-(h : K)))) hw
    simpa only [mul_comp, ← taylor_apply, taylor_taylor, neg_add_cancel, taylor_zero,
      taylor_mul] using this
  have hwm : w.Monic := hum.of_mul_monic_left (hw ▸ hR.1.comp_X_add_C _)
  refine ⟨a₁, w.comp (X + C (-(h : K))),
    c * ∏ j ∈ Finset.range h, u.comp (X + C (-(j : K) - 1)),
    ⟨hwm.comp_X_add_C _, hR.2.1.mul (monic_prod_of_monic _ _ fun j _ ↦ hum.comp_X_add_C _), ?_⟩,
    ?_⟩
  · have h0 := hR.2.2
    rw [hb] at h0
    apply mul_left_cancel₀ hU
    rw [mul_comp]
    linear_combination (∏ j ∈ Finset.range h, u.comp (X + C (-(j : K) - 1))) * h0 -
      (p * a₁ * c.comp (X + C 1)) * comp_mul_prod_comp_eq u h
  · have hw₀ : w.comp (X + C (-(h : K))) ≠ 0 := comp_X_add_C_ne_zero_iff.2 hwm.ne_zero
    rw [natDegree_mul hu.ne_zero (right_ne_zero_of_mul ha), hb, natDegree_mul hU hw₀,
      ← taylor_apply, natDegree_taylor]
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hu)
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
  refine ⟨a₁ * u.comp (X + C 1), c₁, ⟨hR.1, hc₁, ?_⟩, ?_, ?_⟩
  · have h0 := hR.2.2
    rw [mul_comp] at h0
    apply mul_left_cancel₀ hu.ne_zero
    linear_combination h0
  · rw [natDegree_mul ha₁ (comp_X_add_C_ne_zero_iff.2 hu.ne_zero), ← taylor_apply,
      natDegree_taylor, natDegree_mul hu.ne_zero ha₁, add_comm]
  · rw [natDegree_mul hu.ne_zero hc₁.ne_zero]
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hu)
    omega

/-- A common factor of `b(X)` and `c(X + 1)` can be removed from `c`, keeping `deg a + deg b`
and lowering `deg c`. -/
private theorem IsRep.reduce_right {p q a b c u : K[X]} (hR : IsRep p q a b c)
    (hu : Irreducible u) (hum : u.Monic) (hub : u ∣ b) (huc : u ∣ c.comp (X + C 1)) :
    ∃ b' c', IsRep p q a b' c' ∧ b'.natDegree = b.natDegree ∧ c'.natDegree < c.natDegree := by
  obtain ⟨b₁, rfl⟩ := hub
  obtain ⟨w, hw⟩ := huc
  have hU : u.comp (X + C (-1)) ≠ 0 := comp_X_add_C_ne_zero_iff.2 hu.ne_zero
  have hc : c = u.comp (X + C (-1)) * w.comp (X + C (-1)) := by
    have := congrArg (fun f ↦ f.comp (X + C (-1))) hw
    simpa only [mul_comp, ← taylor_apply, taylor_taylor, neg_add_cancel, taylor_zero,
      taylor_mul] using this
  have hwm : w.Monic := hum.of_mul_monic_left (hw ▸ hR.2.1.comp_X_add_C 1)
  have hb₁ : b₁.Monic := hum.of_mul_monic_left hR.1
  refine ⟨b₁ * u.comp (X + C (-1)), w.comp (X + C (-1)),
    ⟨hb₁.mul (hum.comp_X_add_C _), hwm.comp_X_add_C _, ?_⟩, ?_, ?_⟩
  · have h0 := hR.2.2
    rw [hw, hc] at h0
    rw [← taylor_apply (f := w.comp _) (r := 1), ← taylor_apply (f := w), taylor_taylor,
      add_neg_cancel, taylor_zero, taylor_apply]
    apply mul_left_cancel₀ hu.ne_zero
    linear_combination h0
  · rw [natDegree_mul hb₁.ne_zero hU, ← taylor_apply, natDegree_taylor,
      natDegree_mul hu.ne_zero hb₁.ne_zero, add_comm]
  · rw [hc, natDegree_mul hU (comp_X_add_C_ne_zero_iff.2 hwm.ne_zero), ← taylor_apply,
      ← taylor_apply, natDegree_taylor, natDegree_taylor]
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hu)
    omega

end GosperForm

open GosperForm in
/-- **Existence of the Gosper–Petkovšek form** (Petkovšek–Wilf–Zeilberger, Theorem 5.3.1, p. 84,
stated there in characteristic zero). Over every field, for `p ≠ 0` the rational function `q / p`
has a Gosper–Petkovšek form. The proof minimizes `deg a + deg b` and then `deg c`. -/
theorem exists_isGosperPetkovsekForm {p : K[X]} (hp : p ≠ 0) (q : K[X]) :
    ∃ a b c : K[X], IsGosperPetkovsekForm p q a b c := by
  classical
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, 1, 1, isGosperPetkovsekForm_zero p⟩
  have hex : ∃ n a b c, IsRep p q a b c ∧ a.natDegree + b.natDegree = n :=
    ⟨_, q * C p.leadingCoeff⁻¹, p * C p.leadingCoeff⁻¹, 1,
      ⟨monic_mul_leadingCoeff_inv hp, monic_one, by simp only [one_comp, mul_one]; ring⟩, rfl⟩
  have hex₂ : ∃ m a b c, IsRep p q a b c ∧ a.natDegree + b.natDegree = Nat.find hex ∧
      c.natDegree = m := by
    obtain ⟨a, b, c, h, hn⟩ := Nat.find_spec hex
    exact ⟨_, a, b, c, h, hn, rfl⟩
  obtain ⟨a, b, c, hR, hn, hm⟩ := Nat.find_spec hex₂
  have ha := hR.ne_zero hq
  have hX1 : (X + 1 : K[X]) = X + C 1 := by rw [C_1]
  refine ⟨a, b, c, ⟨hR.2.1.ne_zero, by rw [hX1]; exact hR.2.2, fun h ↦ ?_⟩, hR.1, hR.2.1, ?_,
    ?_⟩ <;> by_contra hcop
  · obtain ⟨u, hu, hum, hua, hub⟩ := exists_monic_irreducible_dvd_of_not_isCoprime hcop
    obtain ⟨a', b', c', hR', hlt⟩ := hR.reduce_shift ha h hu hum hua hub
    exact absurd (Nat.find_min' hex ⟨a', b', c', hR', rfl⟩) (by omega)
  · obtain ⟨u, hu, hum, hua, huc⟩ := exists_monic_irreducible_dvd_of_not_isCoprime hcop
    obtain ⟨a', c', hR', hdeg, hlt⟩ := hR.reduce_left ha hu hum hua huc
    exact absurd (Nat.find_min' hex₂ ⟨a', b, c', hR', by omega, rfl⟩) (by omega)
  · rw [hX1] at hcop
    obtain ⟨u, hu, hum, hub, huc⟩ := exists_monic_irreducible_dvd_of_not_isCoprime hcop
    obtain ⟨b', c', hR', hdeg, hlt⟩ := hR.reduce_right hu hum hub huc
    exact absurd (Nat.find_min' hex₂ ⟨a, b', c', hR', by omega, rfl⟩) (by omega)

end TauCeti
