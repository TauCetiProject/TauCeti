/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.NumberTheory.GrossStark.ArtinAlgebra.CaseThree.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The normal form of the Case 3 Artin algebra

Let `W₃ = R[π, y, ε_i (i ∈ ι)] / (π^(s+1), y^(t+1), y (π − y), y^t − c π^s, ε_i², π ε_i, y ε_i,
∏_i ε_i − (-1)^(s+1) a π^s)` be the Artin algebra of Case 3 of the proof of the Gross–Stark
conjecture by Dasgupta, Kakde and Ventullo (`TauCeti.GrossStark.CaseThreeAlgebra`), with `ι` a
nonempty finite type of size `r` and `1 ≤ t ≤ s`. This file computes its normal form and the two
filtrations through which the leading-term identity is read off: the `𝔪`-adic one, `𝔪` the
augmentation ideal, in which `z^r = (π − y)^r` survives, and the `y`-adic one, whose graded pieces
are lines spanned by the powers of `y`.

## Main definitions

* `TauCeti.GrossStark.CaseThreeAlgebra.basis`: when `1 ≤ t ≤ s`, the basis `1, π, …, π^s`,
  `y, …, y^(t-1)` together with `ε_J = ∏_{i ∈ J} ε_i` for the subsets `∅ ≠ J ≠ ι`.

## Main statements

* `TauCeti.GrossStark.CaseThreeAlgebra.finrank_eq`: when `1 ≤ t ≤ s`, `W₃` is free of rank
  `2^r + s + t − 2`.
* `TauCeti.GrossStark.CaseThreeAlgebra.sub_pow_card_notMem_pow_succ`: if `1 ≤ t ≤ s` and `r < s`
  then `z^r ∉ 𝔪^(r+1)`, so `z^r` has nonzero class in `𝔪^r / 𝔪^(r+1)`. This is the case `n = r`
  of `TauCeti.GrossStark.CaseThreeAlgebra.sub_pow_notMem_pow_succ`: `z^n ∉ 𝔪^(n+1)` for `n < s`.
* The `y`-adic filtration: for `1 ≤ n < t` no nonzero multiple of `y^n` lies in `y^(n+1) W₃`
  (`TauCeti.GrossStark.CaseThreeAlgebra.smul_y_pow_mem_span_iff`), and `r y^t = 0` exactly when
  `r c = 0` (`TauCeti.GrossStark.CaseThreeAlgebra.smul_y_pow_eq_zero_iff`). Over a field with
  `c ≠ 0` and for `1 ≤ n ≤ t`, `y^n W₃ / y^(n+1) W₃` is therefore one-dimensional
  (`TauCeti.GrossStark.CaseThreeAlgebra.finrank_span_y_pow_eq_finrank_span_y_pow_succ_add_one`).

The normal form is proved by an explicit coordinate map: each monomial in `π`, `y` and the `ε_i`
is sent to its coordinate vector in the proposed basis (`π^k y^l` with `l ≠ 0` is sent to the
coordinates of `y^(k+l)`, `y^t` and `∏_i ε_i` are sent to their multiples of the coordinates of
`π^s`, and a monomial killed by the relations is sent to zero). This linear map kills the relation
ideal and inverts the map from coordinate vectors to `W₃`. The construction needs no hypothesis on
`a` or `c`.

## References

* S. Dasgupta, M. Kakde and K. Ventullo, *On the Gross–Stark conjecture*, Annals of Mathematics
  188 (2018), Theorem 3.8 and its proof, p. 856, and §5.2, pp. 867–868.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.GrossStark.CaseThreeAlgebra

variable (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] (s t : ℕ) (a c : R)

/-! ### The normal form -/

section normalForm

variable {ι s t}

omit [Fintype ι] in
/-- The exponent vector of `ε_J = ∏_{i ∈ J} ε_i`. -/
private def epsExp (J : Finset ι) : Option (Option ι) →₀ ℕ :=
  ∑ i ∈ J, Finsupp.single (some (some i)) 1

omit [Fintype ι] in
private lemma epsExp_none (J : Finset ι) : epsExp J none = 0 := by
  simp [epsExp, Finsupp.finsetSum_apply]

omit [Fintype ι] in
private lemma epsExp_some_none (J : Finset ι) : epsExp J (some none) = 0 := by
  simp [epsExp, Finsupp.finsetSum_apply]

omit [Fintype ι] in
private lemma epsExp_some_some [DecidableEq ι] (J : Finset ι) (i : ι) :
    epsExp J (some (some i)) = if i ∈ J then 1 else 0 := by
  simp [epsExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [Fintype ι] in
/-- A monomial without `ε`-factors is `π^k y^l`. -/
private lemma eq_single_add_single {m : Option (Option ι) →₀ ℕ}
    (h : ∀ i, m (some (some i)) = 0) :
    m = Finsupp.single none (m none) + Finsupp.single (some none) (m (some none)) := by
  ext (_ | _ | i) <;> simp [h]

/-- A squarefree monomial in the `ε_i` alone is `ε_J`. -/
private lemma eq_epsExp {m : Option (Option ι) →₀ ℕ} (h₁ : m none = 0)
    (h₂ : m (some none) = 0) (h₃ : ∀ i, m (some (some i)) ≤ 1) :
    m = epsExp (Finset.univ.filter fun i => m (some (some i)) ≠ 0) := by
  classical
  ext (_ | _ | i)
  · simp [h₁, epsExp_none]
  · simp [h₂, epsExp_some_none]
  · have := h₃ i
    simp only [epsExp_some_some, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega

variable (ι s t)

/-- The coordinates of `π^n`: the basis vector `π^n` for `n ≤ s`, and zero otherwise. -/
private def piCoord (n : ℕ) :
    Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ} →₀ R :=
  if h : n ≤ s then Finsupp.single (.inl ⟨n, Nat.lt_succ_of_le h⟩) 1 else 0

/-- The coordinates of `y^n` for `n ≠ 0`: the basis vector `y^n` for `n < t`, the multiple
`c π^s` for `n = t`, and zero for `n > t`. -/
private def yCoord (n : ℕ) :
    Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ} →₀ R :=
  if h : n ≠ 0 ∧ n < t then Finsupp.single (.inr (.inl ⟨n - 1, by omega⟩)) 1
  else if n = t then c • piCoord R ι s t s else 0

/-- The coordinates of `π^k y^l`: those of `π^k` when `l = 0`, and those of `y^(k+l)` otherwise. -/
private def powCoord (k l : ℕ) :
    Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ} →₀ R :=
  if l = 0 then piCoord R ι s t k else yCoord R ι s t c (k + l)

/-- The coordinates of `ε_J` for nonempty `J`: the basis vector `ε_J` for `J ≠ ι`, and the multiple
`(-1)^(s+1) a π^s` for `J = ι`. -/
private def epsCoord (J : Finset ι) :
    Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ} →₀ R := by
  classical exact
    if h : J.Nonempty ∧ J ≠ Finset.univ then Finsupp.single (.inr (.inr ⟨J, h⟩)) 1
    else ((-1) ^ (s + 1) * a) • piCoord R ι s t s

variable {ι}

/-- The coordinates in the normal-form basis of the image of a monomial. -/
private def coordOf (m : Option (Option ι) →₀ ℕ) :
    Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ} →₀ R := by
  classical exact
    if ∀ i, m (some (some i)) = 0 then powCoord R ι s t c (m none) (m (some none))
    else if m none = 0 ∧ m (some none) = 0 ∧ ∀ i, m (some (some i)) ≤ 1 then
      epsCoord R ι s t a (Finset.univ.filter fun i => m (some (some i)) ≠ 0)
    else 0

variable {s t}

private lemma piCoord_eq_zero {n : ℕ} (h : s < n) : piCoord R ι s t n = 0 :=
  dite_eq_right (by omega)

private lemma piCoord_inr (n : ℕ)
    (j : Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ}) :
    piCoord R ι s t n (.inr j) = 0 := by
  unfold piCoord
  split_ifs <;> simp

private lemma piCoord_inl_ne_zero {n : ℕ} {j : Fin (s + 1)} (h : piCoord R ι s t n (.inl j) ≠ 0) :
    (j : ℕ) = n := by
  unfold piCoord at h
  split_ifs at h with hn
  · by_contra hne
    exact h (Finsupp.single_eq_of_ne fun h' => hne (by rw [Sum.inl_injective h']))
  · exact absurd rfl h

private lemma yCoord_eq_zero {n : ℕ} (h : t < n) : yCoord R ι s t c n = 0 := by
  rw [yCoord, dite_eq_right (by omega), ite_eq_right (by omega)]

private lemma powCoord_eq_zero_of_ne_zero {k l : ℕ} (hl : l ≠ 0) (h : t < k + l) :
    powCoord R ι s t c k l = 0 := by
  rw [powCoord, ite_eq_right hl, yCoord_eq_zero R c h]

private lemma coordOf_of_forall {m : Option (Option ι) →₀ ℕ} (h : ∀ i, m (some (some i)) = 0) :
    coordOf R s t a c m = powCoord R ι s t c (m none) (m (some none)) := by
  rw [coordOf, ite_eq_left h]

private lemma coordOf_of_ne_zero {m : Option (Option ι) →₀ ℕ} {i : ι}
    (hi : m (some (some i)) ≠ 0) (h : m none ≠ 0 ∨ m (some none) ≠ 0) :
    coordOf R s t a c m = 0 := by
  rw [coordOf, ite_eq_right fun h' => hi (h' i),
    ite_eq_right fun ⟨h₁, h₂, _⟩ => h.elim (· h₁) (· h₂)]

private lemma coordOf_of_two_le {m : Option (Option ι) →₀ ℕ} {i : ι}
    (hi : 2 ≤ m (some (some i))) : coordOf R s t a c m = 0 := by
  rw [coordOf, ite_eq_right fun h' => by have := h' i; omega,
    ite_eq_right fun ⟨_, _, h⟩ => by have := h i; omega]

private lemma coordOf_epsExp {J : Finset ι} (hJ : J.Nonempty) :
    coordOf R s t a c (epsExp J) = epsCoord R ι s t a J := by
  classical
  obtain ⟨i, hi⟩ := hJ
  have hle : ∀ j, epsExp J (some (some j)) ≤ 1 := fun j => by
    rw [epsExp_some_some]
    split_ifs <;> simp
  rw [coordOf, ite_eq_right fun h => by simpa [epsExp_some_some, hi] using h i,
    ite_eq_left ⟨epsExp_none J, epsExp_some_none J, hle⟩]
  congr 1
  ext j
  simp [epsExp_some_some]

/-- Monomials containing `y` whose total degree in `π` and `y` exceeds `t` have coordinates zero. -/
private lemma coordOf_eq_zero_of_ne_zero_of_lt {m : Option (Option ι) →₀ ℕ}
    (hl : m (some none) ≠ 0) (h : t < m none + m (some none)) : coordOf R s t a c m = 0 := by
  by_cases hp : ∀ i, m (some (some i)) = 0
  · rw [coordOf_of_forall R a c hp, powCoord_eq_zero_of_ne_zero R c hl h]
  · simp only [not_forall] at hp
    obtain ⟨i, hi⟩ := hp
    exact coordOf_of_ne_zero R a c hi (Or.inr hl)

/-- When `t ≤ s`, monomials whose total degree in `π` and `y` exceeds `s` have coordinates
zero. -/
private lemma coordOf_eq_zero_of_lt (hts : t ≤ s) {m : Option (Option ι) →₀ ℕ}
    (h : s < m none + m (some none)) : coordOf R s t a c m = 0 := by
  by_cases hl : m (some none) = 0
  · by_cases hp : ∀ i, m (some (some i)) = 0
    · rw [coordOf_of_forall R a c hp, powCoord, ite_eq_left hl, piCoord_eq_zero R (by omega)]
    · simp only [not_forall] at hp
      obtain ⟨i, hi⟩ := hp
      exact coordOf_of_ne_zero R a c hi (Or.inl (by omega))
  · exact coordOf_eq_zero_of_ne_zero_of_lt R a c hl (by omega)

/-- When `1 ≤ t ≤ s`, a nonconstant monomial times `π^s` has coordinates zero. -/
private lemma coordOf_add_single_none_eq_zero (hs : s ≠ 0) (hts : t ≤ s)
    {m : Option (Option ι) →₀ ℕ} (hm : m ≠ 0) :
    coordOf R s t a c (m + Finsupp.single none s) = 0 := by
  obtain ⟨o', ho'⟩ : ∃ o', m o' ≠ 0 := by simpa [Finsupp.ext_iff] using hm
  rcases o' with _ | _ | i
  · exact coordOf_eq_zero_of_lt R a c hts (by simp; omega)
  · exact coordOf_eq_zero_of_lt R a c hts (by simp; omega)
  · exact coordOf_of_ne_zero R a c (i := i) (by simpa using ho') (Or.inl (by simp; omega))

/-- A nonconstant monomial times `y^t`, with `t ≠ 0`, has coordinates zero. -/
private lemma coordOf_add_single_some_none_eq_zero (ht : t ≠ 0)
    {m : Option (Option ι) →₀ ℕ} (hm : m ≠ 0) :
    coordOf R s t a c (m + Finsupp.single (some none) t) = 0 := by
  obtain ⟨o', ho'⟩ : ∃ o', m o' ≠ 0 := by simpa [Finsupp.ext_iff] using hm
  rcases o' with _ | _ | i
  · exact coordOf_eq_zero_of_ne_zero_of_lt R a c (by simp; omega) (by simp; omega)
  · exact coordOf_eq_zero_of_ne_zero_of_lt R a c (by simp; omega) (by simp; omega)
  · exact coordOf_of_ne_zero R a c (i := i) (by simpa using ho') (Or.inr (by simp; omega))

/-! The coordinates of every multiple of a defining relation vanish. -/

omit [Fintype ι] in
private lemma X_mul_X (o o' : Option (Option ι)) :
    X o * X o' = monomial (Finsupp.single o 1 + Finsupp.single o' 1) (1 : R) := by
  rw [X, X, monomial_mul_monomial, mul_one]

omit [Fintype ι] in
private lemma monomial_epsExp (J : Finset ι) :
    monomial (epsExp J) (1 : R) = ∏ i ∈ J, X (some (some i)) := by
  rw [epsExp, monomial_sum_one]
  simp only [X]

private lemma coordOf_y_mul_sub (m : Option (Option ι) →₀ ℕ) :
    coordOf R s t a c (m + (Finsupp.single (some none) 1 + Finsupp.single none 1)) =
      coordOf R s t a c (m + (Finsupp.single (some none) 1 + Finsupp.single (some none) 1)) := by
  by_cases hp : ∀ i, m (some (some i)) = 0
  · rw [coordOf_of_forall R a c (by simpa using hp), coordOf_of_forall R a c (by simpa using hp)]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq, reduceCtorEq,
      not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, zero_add, powCoord, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte]
    congr 1
    omega
  · simp only [not_forall] at hp
    obtain ⟨i, hi⟩ := hp
    rw [coordOf_of_ne_zero R a c (i := i) (by simpa using hi) (Or.inr (by simp)),
      coordOf_of_ne_zero R a c (i := i) (by simpa using hi) (Or.inr (by simp))]

/-- The relation `y^t = c π^s`, multiplied by a monomial, holds on coordinates. -/
private lemma coordOf_y_pow_relation (ht : t ≠ 0) (hts : t ≤ s) (m : Option (Option ι) →₀ ℕ) :
    coordOf R s t a c (m + Finsupp.single (some none) t) =
      c • coordOf R s t a c (m + Finsupp.single none s) := by
  by_cases hm : m = 0
  · subst hm
    rw [zero_add, zero_add, coordOf_of_forall R a c (by simp), coordOf_of_forall R a c (by simp)]
    simp only [Finsupp.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true,
      Finsupp.single_eq_of_ne]
    rw [powCoord, ite_eq_right ht, zero_add, yCoord, dite_eq_right fun h => lt_irrefl t h.2,
      ite_eq_left rfl, powCoord, ite_eq_left rfl]
  · rw [coordOf_add_single_some_none_eq_zero R a c ht hm,
      coordOf_add_single_none_eq_zero R a c (by omega) hts hm, smul_zero]

/-- The top relation `∏_i ε_i = (-1)^(s+1) a π^s`, multiplied by a monomial, holds on
coordinates. -/
private lemma coordOf_top_relation [Nonempty ι] (hs : s ≠ 0) (hts : t ≤ s)
    (m : Option (Option ι) →₀ ℕ) :
    coordOf R s t a c (m + epsExp Finset.univ) =
      ((-1) ^ (s + 1) * a) • coordOf R s t a c (m + Finsupp.single none s) := by
  classical
  by_cases hm : m = 0
  · subst hm
    rw [zero_add, zero_add, coordOf_epsExp R a c Finset.univ_nonempty,
      coordOf_of_forall R a c (by simp)]
    simp only [Finsupp.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true,
      Finsupp.single_eq_of_ne]
    rw [epsCoord, dite_eq_right fun h => h.2 rfl, powCoord, ite_eq_left rfl]
  · rw [coordOf_add_single_none_eq_zero R a c hs hts hm, smul_zero]
    obtain ⟨o, ho⟩ : ∃ o, m o ≠ 0 := by simpa [Finsupp.ext_iff] using hm
    obtain ⟨i⟩ := ‹Nonempty ι›
    rcases o with _ | _ | j
    · exact coordOf_of_ne_zero R a c (i := i) (by simp [epsExp_some_some])
        (Or.inl (by simpa [epsExp_none] using ho))
    · exact coordOf_of_ne_zero R a c (i := i) (by simp [epsExp_some_some])
        (Or.inr (by simpa [epsExp_some_none] using ho))
    · exact coordOf_of_two_le R a c (i := j) (by simp [epsExp_some_some]; omega)

variable (s t) in
/-- The coordinate map on polynomials, sending each monomial to the coordinates of its image. -/
private def coordMap : MvPolynomial (Option (Option ι)) R →ₗ[R]
    Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ} →₀ R :=
  (basisMonomials (Option (Option ι)) R).constr R (coordOf R s t a c)

private lemma coordMap_monomial (m : Option (Option ι) →₀ ℕ) (r : R) :
    coordMap R s t a c (monomial m r) = r • coordOf R s t a c m := by
  have h : monomial m r = r • basisMonomials (Option (Option ι)) R m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coordMap, Module.Basis.constr_basis]

/-- The coordinate map vanishes on every multiple of a defining relation. -/
private lemma coordMap_mul_relation [Nonempty ι] (ht : t ≠ 0) (hts : t ≤ s)
    (q : MvPolynomial (Option (Option ι)) R) {g : MvPolynomial (Option (Option ι)) R}
    (hg : g ∈ relations R ι s t a c) : coordMap R s t a c (q * g) = 0 := by
  rw [relations_def] at hg
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
  | monomial m r =>
    obtain ((((rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) := hg
    · rw [X_pow_eq_monomial, monomial_mul_monomial, coordMap_monomial,
        coordOf_eq_zero_of_lt R a c hts (by simp; omega), smul_zero]
    · rw [X_pow_eq_monomial, monomial_mul_monomial, coordMap_monomial,
        coordOf_eq_zero_of_ne_zero_of_lt R a c (by simp) (by simp; omega), smul_zero]
    · rw [mul_sub, X_mul_X, X_mul_X, mul_sub, monomial_mul_monomial, monomial_mul_monomial,
        map_sub, coordMap_monomial, coordMap_monomial, coordOf_y_mul_sub, sub_self]
    · rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_sub,
        monomial_mul_monomial, monomial_mul_monomial, map_sub, coordMap_monomial,
        coordMap_monomial, mul_one, mul_one, mul_smul, coordOf_y_pow_relation R a c ht hts,
        sub_self]
    · rw [← monomial_epsExp, X_pow_eq_monomial, C_mul_monomial, mul_sub, monomial_mul_monomial,
        monomial_mul_monomial, map_sub, coordMap_monomial, coordMap_monomial,
        coordOf_top_relation R a c (by omega) hts, mul_one, mul_one, smul_smul, sub_self]
    · dsimp only
      rw [X_pow_eq_monomial, monomial_mul_monomial, coordMap_monomial,
        coordOf_of_two_le R a c (i := i) (by simp), smul_zero]
    · dsimp only
      rw [X_mul_X, monomial_mul_monomial, coordMap_monomial,
        coordOf_of_ne_zero R a c (i := i) (by simp) (Or.inl (by simp)), smul_zero]
    · dsimp only
      rw [X_mul_X, monomial_mul_monomial, coordMap_monomial,
        coordOf_of_ne_zero R a c (i := i) (by simp) (Or.inr (by simp)), smul_zero]

/-- The coordinate map vanishes on the relation ideal. -/
private lemma coordMap_eq_zero_of_mem [Nonempty ι] (ht : t ≠ 0) (hts : t ≤ s)
    {p : MvPolynomial (Option (Option ι)) R} (hp : p ∈ Ideal.span (relations R ι s t a c)) :
    coordMap R s t a c p = 0 := by
  suffices h : ∀ q, coordMap R s t a c (q * p) = 0 by simpa using h 1
  induction hp using Submodule.span_induction with
  | mem g hg => exact fun q => coordMap_mul_relation R a c ht hts q hg
  | zero => simp
  | add x y _ _ hx hy => exact fun q => by rw [mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => exact fun q => by rw [smul_eq_mul, ← mul_assoc, hx]

/-! Every monomial reduces to the combination of basis vectors given by its coordinates. -/

variable (ι s t) in
/-- The proposed basis vectors: `π^j` for `j : Fin (s + 1)`, `y^(j+1)` for `j : Fin (t - 1)`, and
`ε_J` for `∅ ≠ J ≠ ι`. -/
private def basisFun : Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ} →
    CaseThreeAlgebra R ι s t a c
  | .inl j => pi R ι s t a c ^ (j : ℕ)
  | .inr (.inl j) => y R ι s t a c ^ ((j : ℕ) + 1)
  | .inr (.inr J) => ∏ i ∈ J.val, eps R ι s t a c i

private lemma linearCombination_piCoord (n : ℕ) :
    Finsupp.linearCombination R (basisFun R ι s t a c) (piCoord R ι s t n) =
      pi R ι s t a c ^ n := by
  unfold piCoord
  split_ifs with h
  · rw [Finsupp.linearCombination_single, one_smul]
    rfl
  · rw [map_zero, pi_pow_eq_zero R ι s t a c (by omega)]

private lemma linearCombination_yCoord {n : ℕ} (hn : n ≠ 0) :
    Finsupp.linearCombination R (basisFun R ι s t a c) (yCoord R ι s t c n) =
      y R ι s t a c ^ n := by
  unfold yCoord
  split_ifs with h₁ h₂
  · rw [Finsupp.linearCombination_single, one_smul]
    simp only [basisFun]
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  · subst h₂
    rw [map_smul, linearCombination_piCoord, y_pow_eq_smul_pi_pow]
  · rw [map_zero, y_pow_eq_zero R ι s t a c (by omega)]

private lemma linearCombination_powCoord (k l : ℕ) :
    Finsupp.linearCombination R (basisFun R ι s t a c) (powCoord R ι s t c k l) =
      pi R ι s t a c ^ k * y R ι s t a c ^ l := by
  unfold powCoord
  split_ifs with hl
  · rw [hl, pow_zero, mul_one, linearCombination_piCoord]
  · rw [linearCombination_yCoord R a c (by omega), pi_pow_mul_y_pow R ι s t a c k hl]

private lemma linearCombination_epsCoord {J : Finset ι} (hJ : J.Nonempty) :
    Finsupp.linearCombination R (basisFun R ι s t a c) (epsCoord R ι s t a J) =
      ∏ i ∈ J, eps R ι s t a c i := by
  unfold epsCoord
  split_ifs with h
  · rw [Finsupp.linearCombination_single, one_smul]
    rfl
  · obtain rfl : J = Finset.univ := by
      by_contra hne
      exact h ⟨hJ, hne⟩
    rw [map_smul, linearCombination_piCoord, prod_eps]

/-- A monomial divisible by a monomial killed by the relations is killed by the relations. -/
private lemma mk_monomial_eq_zero_of_le {n m : Option (Option ι) →₀ ℕ} (h : n ≤ m)
    (hn : mk R ι s t a c (monomial n 1) = 0) : mk R ι s t a c (monomial m 1) = 0 := by
  obtain ⟨d, hd⟩ := monomial_dvd_monomial.mpr ⟨Or.inr h, one_dvd (1 : R)⟩
  rw [hd, map_mul, hn, zero_mul]

private lemma mk_monomial_epsExp (J : Finset ι) :
    mk R ι s t a c (monomial (epsExp J) 1) = ∏ i ∈ J, eps R ι s t a c i := by
  simp [monomial_epsExp]

/-- A monomial containing some `ε_i` together with `π` or `y` is killed by the relations. -/
private lemma mk_monomial_eq_zero_of_ne_zero {m : Option (Option ι) →₀ ℕ} {i : ι}
    (hi : m (some (some i)) ≠ 0) (h : m none ≠ 0 ∨ m (some none) ≠ 0) :
    mk R ι s t a c (monomial m 1) = 0 := by
  rcases h with h | h
  · refine mk_monomial_eq_zero_of_le R a c
      (n := Finsupp.single none 1 + Finsupp.single (some (some i)) 1) (fun o => ?_) ?_
    · rcases o with _ | _ | j
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        simp
        omega
      · simp
      · by_cases hij : i = j
        · subst hij
          simp
          omega
        · simp [hij]
    · rw [← X_mul_X, map_mul, mk_X_none, mk_X_some_some, pi_mul_eps]
  · refine mk_monomial_eq_zero_of_le R a c
      (n := Finsupp.single (some none) 1 + Finsupp.single (some (some i)) 1) (fun o => ?_) ?_
    · rcases o with _ | _ | j
      · simp
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        simp
        omega
      · by_cases hij : i = j
        · subst hij
          simp
          omega
        · simp [hij]
    · rw [← X_mul_X, map_mul, mk_X_some_none, mk_X_some_some, y_mul_eps]

/-- Every monomial reduces to the linear combination of basis vectors given by its
coordinates. -/
private lemma mk_monomial_eq_linearCombination (m : Option (Option ι) →₀ ℕ) :
    mk R ι s t a c (monomial m 1) =
      Finsupp.linearCombination R (basisFun R ι s t a c) (coordOf R s t a c m) := by
  classical
  by_cases hp : ∀ i, m (some (some i)) = 0
  · have hm : monomial m (1 : R) = X none ^ m none * X (some none) ^ m (some none) := by
      conv_lhs => rw [eq_single_add_single hp]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    rw [coordOf_of_forall R a c hp, linearCombination_powCoord, hm, map_mul, map_pow,
      map_pow, mk_X_none, mk_X_some_none]
  simp only [not_forall] at hp
  obtain ⟨i, hi⟩ := hp
  by_cases h : m none ≠ 0 ∨ m (some none) ≠ 0
  · rw [coordOf_of_ne_zero R a c hi h, map_zero, mk_monomial_eq_zero_of_ne_zero R a c hi h]
  simp only [ne_eq, not_or, not_not] at h
  obtain ⟨h₁, h₂⟩ := h
  by_cases h₃ : ∀ j, m (some (some j)) ≤ 1
  · obtain ⟨J, hJ, rfl⟩ : ∃ J : Finset ι, J.Nonempty ∧ m = epsExp J :=
      ⟨_, ⟨i, by simpa using hi⟩, eq_epsExp h₁ h₂ h₃⟩
    rw [coordOf_epsExp R a c hJ, linearCombination_epsCoord R a c hJ, mk_monomial_epsExp]
  · simp only [not_forall, not_le] at h₃
    obtain ⟨j, hj⟩ := h₃
    rw [coordOf_of_two_le R a c (i := j) hj, map_zero]
    refine mk_monomial_eq_zero_of_le R a c (n := Finsupp.single (some (some j)) 2)
      (Finsupp.single_le_iff.mpr hj) ?_
    rw [← X_pow_eq_monomial, map_pow, mk_X_some_some, eps_sq_eq_zero]

private lemma mk_eq_linearCombination (p : MvPolynomial (Option (Option ι)) R) :
    mk R ι s t a c p =
      Finsupp.linearCombination R (basisFun R ι s t a c) (coordMap R s t a c p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial m r =>
    rw [coordMap_monomial, map_smul, ← mk_monomial_eq_linearCombination, ← map_smul,
      smul_monomial, smul_eq_mul, mul_one]

/-! The basis vectors are the images of monomials with the right coordinates. -/

/-- The exponent vectors of the basis monomials. -/
private def basisExp :
    Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ} →
      Option (Option ι) →₀ ℕ
  | .inl j => Finsupp.single none j
  | .inr (.inl j) => Finsupp.single (some none) ((j : ℕ) + 1)
  | .inr (.inr J) => epsExp J.val

private lemma coordOf_basisExp
    (k : Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ}) :
    coordOf R s t a c (basisExp k) = Finsupp.single k 1 := by
  rcases k with j | j | ⟨J, hJ⟩
  · rw [basisExp, coordOf_of_forall R a c (by simp)]
    simp only [Finsupp.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true,
      Finsupp.single_eq_of_ne]
    rw [powCoord, ite_eq_left rfl, piCoord, dite_eq_left (Nat.lt_succ_iff.mp j.isLt)]
  · rw [basisExp, coordOf_of_forall R a c (by simp)]
    simp only [Finsupp.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true,
      Finsupp.single_eq_of_ne]
    rw [powCoord, ite_eq_right (Nat.succ_ne_zero _), zero_add, yCoord,
      dite_eq_left ⟨Nat.succ_ne_zero _, by omega⟩]
    rfl
  · rw [basisExp, coordOf_epsExp R a c hJ.1, epsCoord, dite_eq_left hJ]

private lemma mk_monomial_basisExp
    (k : Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ}) :
    mk R ι s t a c (monomial (basisExp k) 1) = basisFun R ι s t a c k := by
  rcases k with j | j | J
  · rw [basisExp, ← X_pow_eq_monomial, map_pow, mk_X_none]
    rfl
  · rw [basisExp, ← X_pow_eq_monomial, map_pow, mk_X_some_none]
    rfl
  · exact mk_monomial_epsExp R a c J.val

private lemma mk_linearCombination_monomial
    (v : Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ} →₀ R) :
    mk R ι s t a c (Finsupp.linearCombination R (fun k => monomial (basisExp k) (1 : R)) v) =
      Finsupp.linearCombination R (basisFun R ι s t a c) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single k r =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul,
      mk_monomial_basisExp]

private lemma coordMap_linearCombination_monomial
    (v : Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ} →₀ R) :
    coordMap R s t a c
      (Finsupp.linearCombination R (fun k => monomial (basisExp k) (1 : R)) v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single k r =>
    rw [Finsupp.linearCombination_single, map_smul, coordMap_monomial, coordOf_basisExp, one_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma linearIndependent_basisFun [Nonempty ι] (ht : t ≠ 0) (hts : t ≤ s) :
    LinearIndependent R (basisFun R ι s t a c) := by
  rw [linearIndependent_iff]
  intro v hv
  rw [← mk_linearCombination_monomial, ← RingHom.mem_ker, ker_mk] at hv
  rw [← coordMap_linearCombination_monomial R a c v]
  exact coordMap_eq_zero_of_mem R a c ht hts hv

private lemma span_basisFun : ⊤ ≤ Submodule.span R (Set.range (basisFun R ι s t a c)) := by
  rw [← Finsupp.range_linearCombination]
  rintro x -
  obtain ⟨p, rfl⟩ := mk_surjective R ι s t a c x
  exact ⟨coordMap R s t a c p, (mk_eq_linearCombination R a c p).symm⟩

variable [Nonempty ι] [NeZero t]

variable (ι s t) in
/-- The normal-form basis of the Case 3 Artin algebra when `1 ≤ t ≤ s`: `π^j` for
`j : Fin (s + 1)` (that is, `1, π, …, π^s`), `y^(j+1)` for `j : Fin (t - 1)` (that is,
`y, …, y^(t-1)`), and `ε_J = ∏_{i ∈ J} ε_i` for every subset `J` with `∅ ≠ J ≠ ι`. -/
def basis (hts : t ≤ s) :
    Module.Basis (Fin (s + 1) ⊕ Fin (t - 1) ⊕ {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ}) R
      (CaseThreeAlgebra R ι s t a c) :=
  .mk (linearIndependent_basisFun R a c (NeZero.ne t) hts) (span_basisFun R a c)

@[simp]
lemma basis_inl (hts : t ≤ s) (j : Fin (s + 1)) :
    basis R ι s t a c hts (.inl j) = pi R ι s t a c ^ (j : ℕ) := by
  simp [basis, basisFun]

@[simp]
lemma basis_inr_inl (hts : t ≤ s) (j : Fin (t - 1)) :
    basis R ι s t a c hts (.inr (.inl j)) = y R ι s t a c ^ ((j : ℕ) + 1) := by
  simp [basis, basisFun]

@[simp]
lemma basis_inr_inr (hts : t ≤ s) (J : {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ}) :
    basis R ι s t a c hts (.inr (.inr J)) = ∏ i ∈ J.val, eps R ι s t a c i := by
  simp [basis, basisFun]

variable (ι s t) in
/-- When `1 ≤ t ≤ s`, the Case 3 Artin algebra is a free module. -/
theorem free_of_le (hts : t ≤ s) : Module.Free R (CaseThreeAlgebra R ι s t a c) :=
  .of_basis (basis R ι s t a c hts)

variable (ι s t) in
/-- When `1 ≤ t ≤ s`, the Case 3 Artin algebra is a finite module. -/
theorem finite_of_le (hts : t ≤ s) : Module.Finite R (CaseThreeAlgebra R ι s t a c) :=
  .of_basis (basis R ι s t a c hts)

variable (ι s t) in
/-- Over a nontrivial ring and when `1 ≤ t ≤ s`, the Case 3 Artin algebra is free of rank
`2^r + s + t − 2`, where `r` is the number of the `ε_i`. -/
theorem finrank_eq [Nontrivial R] (hts : t ≤ s) :
    Module.finrank R (CaseThreeAlgebra R ι s t a c) = 2 ^ Fintype.card ι + s + t - 2 := by
  classical
  have hcard : Fintype.card {J : Finset ι // J.Nonempty ∧ J ≠ Finset.univ} + 2 =
      2 ^ Fintype.card ι := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset ι)))
      (fun J : Finset ι => J.Nonempty ∧ J ≠ Finset.univ)
    have hcompl : Finset.univ.filter (fun J : Finset ι => ¬ (J.Nonempty ∧ J ≠ Finset.univ)) =
        {∅, Finset.univ} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_and_or, not_not, Finset.not_nonempty_iff_eq_empty]
    rw [hcompl, Finset.card_pair Finset.univ_nonempty.ne_empty.symm, Finset.card_univ,
      Fintype.card_finset] at h
    rw [Fintype.card_subtype, h]
  have ht := NeZero.ne t
  rw [Module.finrank_eq_card_basis (basis R ι s t a c hts), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  omega

private lemma basis_repr_mk (hts : t ≤ s) (p : MvPolynomial (Option (Option ι)) R) :
    (basis R ι s t a c hts).repr (mk R ι s t a c p) = coordMap R s t a c p := by
  rw [mk_eq_linearCombination R a c, ← Module.Basis.coe_mk
    (linearIndependent_basisFun R a c (NeZero.ne t) hts) (span_basisFun R a c)]
  exact (basis R ι s t a c hts).repr_linearCombination _

/-! ### The leading line -/

omit [Nonempty ι] [NeZero t] in
/-- Only the monomial `π^j` has a nonzero coordinate along the basis vector `π^j`, unless
`j = s`. -/
private lemma coordOf_inl_ne_zero {m : Option (Option ι) →₀ ℕ} {j : Fin (s + 1)}
    (h : coordOf R s t a c m (.inl j) ≠ 0) : m = Finsupp.single none (j : ℕ) ∨ (j : ℕ) = s := by
  by_cases hp : ∀ i, m (some (some i)) = 0
  · rw [coordOf_of_forall R a c hp] at h
    unfold powCoord at h
    split_ifs at h with hl
    · refine Or.inl ?_
      rw [eq_single_add_single hp, hl, piCoord_inl_ne_zero R h, Finsupp.single_zero, add_zero]
    · unfold yCoord at h
      split_ifs at h with h₁ h₂
      · exact absurd (Finsupp.single_eq_of_ne (by simp)) h
      · rw [Finsupp.smul_apply] at h
        exact Or.inr (piCoord_inl_ne_zero R (right_ne_zero_of_smul h))
      · exact absurd rfl h
  · rw [coordOf, ite_eq_right hp] at h
    split_ifs at h
    · unfold epsCoord at h
      split_ifs at h
      · exact absurd (Finsupp.single_eq_of_ne (by simp)) h
      · rw [Finsupp.smul_apply] at h
        exact Or.inr (piCoord_inl_ne_zero R (right_ne_zero_of_smul h))
    · exact absurd rfl h

/-- For `n < s`, the coordinate of `y^n` along the basis vector `π^n` is `0`. -/
private lemma basis_repr_y_pow_inl (hts : t ≤ s) {n : ℕ} (hn : n ≠ 0) (hns : n < s) :
    (basis R ι s t a c hts).repr (y R ι s t a c ^ n) (.inl ⟨n, by omega⟩) = 0 := by
  rw [← mk_X_some_none, ← map_pow, X_pow_eq_monomial, basis_repr_mk, coordMap_monomial, one_smul]
  by_contra h
  rcases coordOf_inl_ne_zero R a c h with h' | h'
  · have := congrArg (· none) h'
    simp only [Finsupp.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true,
      Finsupp.single_eq_of_ne] at this
    exact hn this.symm
  · exact hns.ne h'

/-- For `n < s`, the coordinate of `(π − y)^n` along the basis vector `π^n` is `1`. -/
private lemma basis_repr_sub_pow_inl (hts : t ≤ s) {n : ℕ} (hn : n < s) :
    (basis R ι s t a c hts).repr ((pi R ι s t a c - y R ι s t a c) ^ n)
      (.inl ⟨n, by omega⟩) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have h : (pi R ι s t a c - y R ι s t a c) ^ 0 = basis R ι s t a c hts (.inl ⟨0, by omega⟩) := by
      simp
    rw [h, Module.Basis.repr_self, Finsupp.single_eq_same]
  · have hπ : pi R ι s t a c ^ n = basis R ι s t a c hts (.inl ⟨n, by omega⟩) := by simp
    rw [sub_pow_eq R ι s t a c hpos.ne', map_sub, Finsupp.sub_apply, hπ, Module.Basis.repr_self,
      Finsupp.single_eq_same, basis_repr_y_pow_inl R a c hts hpos.ne' hn, sub_zero]

/-- The leading line: with `z = π − y` and `𝔪` the augmentation ideal, when `1 ≤ t ≤ s` the power
`z^n` does not lie in `𝔪^(n+1)` for `n < s`. -/
theorem sub_pow_notMem_pow_succ [Nontrivial R] [NeZero s] (hts : t ≤ s) {n : ℕ} (hn : n < s) :
    (pi R ι s t a c - y R ι s t a c) ^ n ∉ RingHom.ker (augmentation R ι s t a c) ^ (n + 1) := by
  intro hmem
  rw [ker_augmentation_eq_map, ← Ideal.map_pow,
    Ideal.mem_map_iff_of_surjective _ (mk_surjective R ι s t a c)] at hmem
  obtain ⟨p, hp, hpx⟩ := hmem
  have hdeg := (mem_pow_idealOfVars_iff _ p).mp hp
  -- The coordinate along `π^n` is `1` for `z^n` and `0` on `𝔪^(n+1)`.
  have h0 : coordMap R s t a c p (.inl ⟨n, by omega⟩) = 0 := by
    rw [p.as_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [coordMap_monomial, Finsupp.smul_apply]
    by_contra hne
    have hd := hdeg m hm
    rcases coordOf_inl_ne_zero R a c (right_ne_zero_of_smul hne) with h | h
    · rw [h, Finsupp.degree_single, Fin.val_mk] at hd
      omega
    · simp only at h
      omega
  have h1 := basis_repr_sub_pow_inl R a c (ι := ι) hts hn
  rw [← hpx, basis_repr_mk, h0] at h1
  exact zero_ne_one h1

/-- If `1 ≤ t ≤ s` and `r < s`, then `z^r = (π − y)^r` has nonzero class in `𝔪^r / 𝔪^(r+1)`: it
does not lie in `𝔪^(r+1)`, where `𝔪` is the augmentation ideal and `r` is the number of the
`ε_i`. -/
theorem sub_pow_card_notMem_pow_succ [Nontrivial R] [NeZero s] (hts : t ≤ s)
    (h : Fintype.card ι < s) :
    (pi R ι s t a c - y R ι s t a c) ^ Fintype.card ι ∉
      RingHom.ker (augmentation R ι s t a c) ^ (Fintype.card ι + 1) :=
  sub_pow_notMem_pow_succ R a c hts h

/-! ### The `y`-adic filtration -/

omit [Nonempty ι] [NeZero t] in
/-- Only monomials of total degree `j + 1` in `π` and `y` have a nonzero coordinate along the
basis vector `y^(j+1)`. -/
private lemma coordOf_inr_inl_ne_zero {m : Option (Option ι) →₀ ℕ} {j : Fin (t - 1)}
    (h : coordOf R s t a c m (.inr (.inl j)) ≠ 0) : m none + m (some none) = (j : ℕ) + 1 := by
  by_cases hp : ∀ i, m (some (some i)) = 0
  · rw [coordOf_of_forall R a c hp] at h
    unfold powCoord at h
    split_ifs at h with hl
    · exact absurd (piCoord_inr R _ _) h
    · unfold yCoord at h
      split_ifs at h with h₁ h₂
      · have hj : (⟨m none + m (some none) - 1, by omega⟩ : Fin (t - 1)) = j := by
          by_contra hne
          exact h (Finsupp.single_eq_of_ne fun h' => hne (by simpa using h'.symm))
        rw [← hj]
        simp only
        omega
      · rw [Finsupp.smul_apply, piCoord_inr, smul_zero] at h
        exact absurd rfl h
      · exact absurd rfl h
  · rw [coordOf, ite_eq_right hp] at h
    split_ifs at h
    · unfold epsCoord at h
      split_ifs at h
      · exact absurd (Finsupp.single_eq_of_ne (by simp)) h
      · rw [Finsupp.smul_apply, piCoord_inr, smul_zero] at h
        exact absurd rfl h
    · exact absurd rfl h

/-- Multiples of `y^n` have zero coordinate along the basis vectors `y^(j+1)` with `j + 1 < n`. -/
private lemma basis_repr_mul_y_pow_inr_inl (hts : t ≤ s) (x : CaseThreeAlgebra R ι s t a c)
    {n : ℕ} {j : Fin (t - 1)} (hj : (j : ℕ) + 1 < n) :
    (basis R ι s t a c hts).repr (x * y R ι s t a c ^ n) (.inr (.inl j)) = 0 := by
  obtain ⟨p, rfl⟩ := mk_surjective R ι s t a c x
  rw [← mk_X_some_none, ← map_pow, ← map_mul, basis_repr_mk]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial m r =>
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, coordMap_monomial, Finsupp.smul_apply]
    by_contra hne
    have := coordOf_inr_inl_ne_zero R a c (right_ne_zero_of_smul hne)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq, reduceCtorEq,
      not_false_eq_true, Finsupp.single_eq_of_ne, add_zero] at this
    omega

/-- For `1 ≤ n < t`, no nonzero multiple of `y^n` lies in `y^(n+1) W₃`. -/
lemma smul_y_pow_mem_span_iff (hts : t ≤ s) {n : ℕ} (hn : n ≠ 0) (hnt : n < t) (r : R) :
    r • y R ι s t a c ^ n ∈ Ideal.span {y R ι s t a c ^ (n + 1)} ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]; exact zero_mem _⟩
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp h
  have hy : y R ι s t a c ^ n = basis R ι s t a c hts (.inr (.inl ⟨n - 1, by omega⟩)) := by
    simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  have h' := congrArg (fun v => (basis R ι s t a c hts).repr v (.inr (.inl ⟨n - 1, by omega⟩))) hx
  rw [basis_repr_mul_y_pow_inr_inl R a c hts x (by simp only; omega), hy, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one] at h'
  exact h'.symm

/-- The last step of the `y`-adic filtration: `r y^t = 0` if and only if `r c = 0`. -/
lemma smul_y_pow_eq_zero_iff (hts : t ≤ s) (r : R) :
    r • y R ι s t a c ^ t = 0 ↔ r * c = 0 := by
  have hπ : pi R ι s t a c ^ s = basis R ι s t a c hts (.inl ⟨s, by omega⟩) := by simp
  rw [y_pow_eq_smul_pi_pow, smul_smul, hπ]
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h' := congrArg (fun v => (basis R ι s t a c hts).repr v (.inl ⟨s, by omega⟩)) h
  simpa [-basis_inl] using h'

/-- Over a field with `d ≠ 0` and for `1 ≤ n ≤ t ≤ s`, the power `y^n` is nonzero: for `n < t` it
is a basis vector, and `y^t = d π^s`. -/
private lemma y_pow_ne_zero_of_le {K : Type*} [Field K] (b d : K) (hd : d ≠ 0) (hts : t ≤ s)
    {n : ℕ} (hn : n ≠ 0) (hnt : n ≤ t) : y K ι s t b d ^ n ≠ 0 := by
  intro h0
  rcases hnt.lt_or_eq with hlt | rfl
  · exact one_ne_zero ((smul_y_pow_mem_span_iff K b d hts hn hlt 1).mp
      (by rw [one_smul, h0]; exact zero_mem _))
  · have h := (smul_y_pow_eq_zero_iff K (ι := ι) b d hts 1).mp (by rw [one_smul, h0])
    rw [one_mul] at h
    exact hd h

/-- Over a field `K` with `d ≠ 0` and for `1 ≤ n ≤ t ≤ s`, the graded piece
`y^n W₃ / y^(n+1) W₃` of the `y`-adic filtration is one-dimensional over `K` (it is spanned by
`y^n`): the `K`-dimension of `y^n W₃` exceeds that of `y^(n+1) W₃` by one. -/
theorem finrank_span_y_pow_eq_finrank_span_y_pow_succ_add_one {K : Type*} [Field K]
    (b d : K) (hd : d ≠ 0) (hts : t ≤ s) {n : ℕ} (hn : n ≠ 0) (hnt : n ≤ t) :
    Module.finrank K ((Ideal.span {y K ι s t b d ^ n}).restrictScalars K) =
      Module.finrank K ((Ideal.span {y K ι s t b d ^ (n + 1)}).restrictScalars K) + 1 := by
  have : NeZero s := ⟨by have := NeZero.ne t; omega⟩
  have := finite_of_le K ι s t b d hts
  set P := (Ideal.span {y K ι s t b d ^ n}).restrictScalars K
  set Q := (Ideal.span {y K ι s t b d ^ (n + 1)}).restrictScalars K
  set L := K ∙ (y K ι s t b d ^ n)
  -- `y^n W₃ = K y^n + y^(n+1) W₃`.
  have hsup : P = L ⊔ Q := by
    apply le_antisymm
    · intro x hx
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      have h := y_pow_mul_sub_smul_mem_span K ι s t b d hn w
      refine Submodule.mem_sup.mpr ⟨_, Submodule.smul_mem _ (augmentation K ι s t b d w)
        (Submodule.mem_span_singleton_self _), _, h, ?_⟩
      rw [mul_comm w]
      abel
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_span_singleton_self _
      · intro x hx
        exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ n.le_succ) hx
  -- `K y^n ∩ y^(n+1) W₃ = 0`.
  have hinf : L ⊓ Q = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxL, hxQ⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxL
    have hQ : r • y K ι s t b d ^ n ∈ Ideal.span {y K ι s t b d ^ (n + 1)} := hxQ
    rcases hnt.lt_or_eq with hlt | heq
    · rw [(smul_y_pow_mem_span_iff K b d hts hn hlt r).mp hQ, zero_smul]
      exact zero_mem _
    · rw [heq, y_pow_succ_eq_zero, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hQ
      rw [heq, hQ]
      exact zero_mem _
  have h := Submodule.finrank_sup_add_finrank_inf_eq L Q
  rw [← hsup, hinf, finrank_bot, add_zero,
    finrank_span_singleton (y_pow_ne_zero_of_le b d hd hts hn hnt), add_comm] at h
  exact h

end normalForm

end TauCeti.GrossStark.CaseThreeAlgebra
