/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.TameReciprocity.Basic
import TauCeti.FieldTheory.FunctionField.Consequences.WeierstrassGaps
import TauCeti.FieldTheory.FunctionField.Divisor.TameReciprocity.Disjoint
import TauCeti.FieldTheory.FunctionField.Place.Approximation

/-!
# Weil reciprocity for the tame symbol

Let `K / k` be an algebraic function field. This file proves **Weil reciprocity for the tame
symbol**: for all `f, g ∈ Kˣ`,

`∏_P N_{k(P)/k} (tameValue P f g) = 1`,

the product running over all places `P` of `K / k`, with `N_{k(P)/k}` the field norm of the
residue field. No hypothesis on the zeros and poles of `f` and `g` is made; the case where at each
place one of them is a unit is `TauCeti.Place.finprod_normUnits_tameValue_eq_one_of_disjoint`.

Write `R(f, g)` for the product. The general case is reduced to the disjoint one through three
observations.

* `R(f, g)` depends only on the orders of `f` at the zeros and poles of `g`: if `f / f'` is a unit
  wherever `g` is not, then `f / f'` and `g` have disjoint divisors, so `R(f / f', g) = 1`.
* By weak approximation, `f` may thus be replaced, one common zero or pole `P` at a time, by a
  function with the same order at `P` that is a unit at every other zero and pole of `g`. This
  reduces the theorem to pairs `f, g` that share at most one zero or pole `P`.
* For such a pair, choosing a function `π` with a simple zero at `P` and a unit at the other zeros
  and poles of `g`, and then `π'` with a simple zero at `P` and a unit at the other zeros and
  poles of `π`, the first observation gives `R(f, g) = R(π, π') ^ (ord_P f · ord_P g)`.
  If `x` has its only pole at `P`, of order `m`, then `x` and `1 - x` form such a pair, both of
  order `-m` at `P`, and every tame value of `x` and `1 - x` is one by the Steinberg relation;
  hence `R(π, π') ^ (m ^ 2) = 1`. Every large integer is such an `m`
  (`TauCeti.Place.eventually_isPoleNumber`), and two consecutive ones have coprime squares, so
  `R(π, π') = 1`.

## Main results

* `TauCeti.Place.finprod_normUnits_tameValue_eq_one`: Weil reciprocity for the tame symbol on an
  algebraic function field.

## References

* C. Weibel, *The K-book*, Weil Reciprocity Formula III.6.5.3 and V.6.12.1.
-/

public section

namespace TauCeti.Place

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The product of the normed tame values is a homomorphism in the first function, so it turns
integer powers of that function into powers. -/
private theorem finprod_normUnits_tameValue_zpow_left (hK : IsFunctionField k K) (f g : Kˣ)
    (n : ℤ) :
    ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue (f ^ n) g) =
      (∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f g)) ^ n :=
  map_zpow (MonoidHom.mk' (fun f ↦ ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f g))
    fun f₁ f₂ ↦ finprod_normUnits_tameValue_mul_left hK f₁ f₂ g) f n

/-- The product of the normed tame values of `f` and `g` depends only on the orders of `f` at the
zeros and poles of `g`: if `f` and `f'` have the same order wherever `g` is not a unit, then
`f / f'` and `g` have disjoint divisors. -/
private theorem finprod_normUnits_tameValue_eq_of_forall_ord_eq (hK : IsFunctionField k K)
    {f f' g : Kˣ} (h : ∀ P : Place k K, P.ord (g : K) ≠ 0 → P.ord (f : K) = P.ord (f' : K)) :
    ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f g) =
      ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f' g) := by
  have hdisj (P : Place k K) : P.ord ((f / f' : Kˣ) : K) = 0 ∨ P.ord (g : K) = 0 := by
    refine or_iff_not_imp_right.2 fun hg ↦ ?_
    rw [Units.val_div_eq_div_val, P.ord_div f.ne_zero f'.ne_zero, h P hg, sub_self]
  calc ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f g)
      = ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue (f / f' * f') g) := by
        rw [div_mul_cancel]
    _ = ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f' g) := by
        rw [finprod_normUnits_tameValue_mul_left hK,
          finprod_normUnits_tameValue_eq_one_of_disjoint hK hdisj, one_mul]

/-- If `π` has a simple zero at `P`, and `f` and `π` are units at every zero and pole of `g` other
than `P`, then the product of the normed tame values of `f` and `g` is that of `π` and `g`, raised
to the power `ord_P f`. -/
private theorem finprod_normUnits_tameValue_eq_zpow_left (hK : IsFunctionField k K)
    {P : Place k K} {π f g : Kˣ} (hπ : P.ord (π : K) = 1)
    (h : ∀ Q : Place k K, Q ≠ P → Q.ord (g : K) ≠ 0 →
      Q.ord (f : K) = 0 ∧ Q.ord (π : K) = 0) :
    ∏ᶠ Q : Place k K, Algebra.normUnits k (Q.tameValue f g) =
      (∏ᶠ Q : Place k K, Algebra.normUnits k (Q.tameValue π g)) ^ P.ord (f : K) := by
  rw [← finprod_normUnits_tameValue_zpow_left hK]
  refine finprod_normUnits_tameValue_eq_of_forall_ord_eq hK fun Q hQ ↦ ?_
  rw [Units.val_zpow_eq_zpow_val, Q.ord_zpow]
  by_cases hQP : Q = P
  · rw [hQP, hπ, mul_one]
  · rw [(h Q hQP hQ).1, (h Q hQP hQ).2, mul_zero]

/-- The right-hand version of
`TauCeti.Place.finprod_normUnits_tameValue_eq_zpow_left`, obtained by swapping the two
functions. -/
private theorem finprod_normUnits_tameValue_eq_zpow_right (hK : IsFunctionField k K)
    {P : Place k K} {π f g : Kˣ} (hπ : P.ord (π : K) = 1)
    (h : ∀ Q : Place k K, Q ≠ P → Q.ord (f : K) ≠ 0 →
      Q.ord (g : K) = 0 ∧ Q.ord (π : K) = 0) :
    ∏ᶠ Q : Place k K, Algebra.normUnits k (Q.tameValue f g) =
      (∏ᶠ Q : Place k K, Algebra.normUnits k (Q.tameValue f π)) ^ P.ord (g : K) := by
  rw [← inv_inj, ← finprod_normUnits_tameValue_swap,
    finprod_normUnits_tameValue_eq_zpow_left hK hπ h, finprod_normUnits_tameValue_swap, inv_zpow]

/-- For `f` and `g` sharing no zero or pole other than `P`, the product of their normed tame
values is `R(π, π') ^ (ord_P f · ord_P g)`, where `π` has a simple zero at `P` and is a unit at
the other zeros and poles of `g`, and `π'` has a simple zero at `P` and is a unit at the other
zeros and poles of `π`. -/
private theorem finprod_normUnits_tameValue_eq_zpow (hK : IsFunctionField k K) {P : Place k K}
    {π π' f g : Kˣ} (hπ : P.ord (π : K) = 1) (hπ' : P.ord (π' : K) = 1)
    (hfg : ∀ Q : Place k K, Q ≠ P → Q.ord (g : K) ≠ 0 → Q.ord (f : K) = 0)
    (hgπ : ∀ Q : Place k K, Q ≠ P → Q.ord (g : K) ≠ 0 → Q.ord (π : K) = 0)
    (hππ' : ∀ Q : Place k K, Q ≠ P → Q.ord (π : K) ≠ 0 → Q.ord (π' : K) = 0) :
    ∏ᶠ Q : Place k K, Algebra.normUnits k (Q.tameValue f g) =
      (∏ᶠ Q : Place k K, Algebra.normUnits k (Q.tameValue π π')) ^
        (P.ord (f : K) * P.ord (g : K)) := by
  rw [finprod_normUnits_tameValue_eq_zpow_left hK hπ fun Q hQP hQ ↦ ⟨hfg Q hQP hQ, hgπ Q hQP hQ⟩,
    finprod_normUnits_tameValue_eq_zpow_right hK hπ' fun Q hQP hQ ↦
      ⟨not_imp_comm.1 (hgπ Q hQP) hQ, hππ' Q hQP hQ⟩, ← zpow_mul, mul_comm]

/-- **The Steinberg relation at a pole number.** A positive pole number `m` at `P` gives a
function `y` such that `R(π, π') ^ (m ^ 2) = 1` whenever `π` and `π'` have simple zeros at `P`,
`π` is a unit at the zeros and poles of `y` other than `P`, and `π'` is a unit at the zeros and
poles of `π` other than `P`. Take `y = 1 - x` for a function `x` whose only pole is at `P`, of
order `m`: then `x` and `y` both have order `-m` at `P` and share no other zero or pole, and every
tame value of `x` and `y` is one. -/
private theorem exists_forall_zpow_eq_one_of_isPoleNumber (hK : IsFunctionField k K)
    {P : Place k K} {m : ℕ} (hm : 0 < m) (h : P.IsPoleNumber m) :
    ∃ y : Kˣ, ∀ π π' : Kˣ, P.ord (π : K) = 1 → P.ord (π' : K) = 1 →
      (∀ Q : Place k K, Q ≠ P → Q.ord (y : K) ≠ 0 → Q.ord (π : K) = 0) →
      (∀ Q : Place k K, Q ≠ P → Q.ord (π : K) ≠ 0 → Q.ord (π' : K) = 0) →
      (∏ᶠ Q : Place k K, Algebra.normUnits k (Q.tameValue π π')) ^ (m ^ 2) = 1 := by
  obtain ⟨x, hx0, hxP, hx⟩ := (P.isPoleNumber_iff m).1 h
  -- where `x` is not a unit, `1 - x` has order `min 0 (ord x)`
  have hord (Q : Place k K) (hQ : Q.ord x ≠ 0) : Q.ord (1 - x) = min 0 (Q.ord x) := by
    rw [sub_eq_add_neg, Q.ord_add_eq_min_of_ord_ne one_ne_zero (neg_ne_zero.2 hx0)
      (by rwa [Q.ord_one, Q.ord_neg, ne_comm]), Q.ord_one, Q.ord_neg]
  have hyP : P.ord (1 - x) = -m := by
    rw [hord P (by rw [hxP]; omega), hxP]
    omega
  have hy0 : 1 - x ≠ 0 := fun h ↦ by
    rw [h, P.ord_zero] at hyP
    omega
  refine ⟨Units.mk0 (1 - x) hy0, fun π π' hπ hπ' hyπ hππ' ↦ ?_⟩
  have hxy (Q : Place k K) (hQP : Q ≠ P) (hQ : Q.ord (1 - x) ≠ 0) : Q.ord x = 0 := by
    by_contra hxQ
    rw [hord Q hxQ, min_eq_left (hx Q hQP)] at hQ
    exact hQ rfl
  -- every tame value of `x` and `1 - x` is one, by the Steinberg relation
  have hsteinberg : ∏ᶠ Q : Place k K,
      Algebra.normUnits k (Q.tameValue (Units.mk0 x hx0) (Units.mk0 (1 - x) hy0)) = 1 :=
    finprod_eq_one_of_forall_eq_one fun Q ↦ by
      rw [Q.tameValue_of_add_eq_one (by simp), map_one]
  rw [finprod_normUnits_tameValue_eq_zpow hK hπ hπ' hxy hyπ hππ', Units.val_mk0, Units.val_mk0,
    hxP, hyP] at hsteinberg
  rw [← hsteinberg, ← zpow_natCast]
  congr 1
  push_cast
  ring

/-- **Weil reciprocity for two functions sharing at most one zero or pole** `P`: if `f` is a unit
at every zero and pole of `g` other than `P`, the product of the normed tame values of `f` and `g`
is one. -/
private theorem finprod_normUnits_tameValue_eq_one_of_forall_ne (hK : IsFunctionField k K)
    (P : Place k K) {f g : Kˣ}
    (h : ∀ Q : Place k K, Q ≠ P → Q.ord (g : K) ≠ 0 → Q.ord (f : K) = 0) :
    ∏ᶠ Q : Place k K, Algebra.normUnits k (Q.tameValue f g) = 1 := by
  classical
  -- the Steinberg relation at the consecutive pole numbers `N + 1` and `N + 2`
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (P.eventually_isPoleNumber hK)
  obtain ⟨y, hy⟩ :=
    exists_forall_zpow_eq_one_of_isPoleNumber hK (by omega) (hN (N + 1) (by omega))
  obtain ⟨y', hy'⟩ :=
    exists_forall_zpow_eq_one_of_isPoleNumber hK (by omega) (hN (N + 2) (by omega))
  -- `π` has a simple zero at `P` and is a unit at the other zeros and poles of `g`, `y` and `y'`
  obtain ⟨t, ht, hts⟩ := exists_ord_eq_one_and_forall_mem_ord_eq_zero P
    ((finite_setOf_ord_ne_zero hK (g : K)).toFinset ∪
      (finite_setOf_ord_ne_zero hK (y : K)).toFinset ∪
      (finite_setOf_ord_ne_zero hK (y' : K)).toFinset)
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  let π : Kˣ := Units.mk0 t ht0
  have hπ (u : Kˣ) (hu : u = g ∨ u = y ∨ u = y') (Q : Place k K) (hQP : Q ≠ P)
      (hQ : Q.ord (u : K) ≠ 0) : Q.ord (π : K) = 0 :=
    hts Q (by rcases hu with rfl | rfl | rfl <;> simp [hQ]) hQP
  -- `π'` has a simple zero at `P` and is a unit at the other zeros and poles of `π`
  obtain ⟨t', ht', hts'⟩ :=
    exists_ord_eq_one_and_forall_mem_ord_eq_zero P (finite_setOf_ord_ne_zero hK t).toFinset
  have ht0' : t' ≠ 0 := fun h ↦ by simp [h] at ht'
  let π' : Kˣ := Units.mk0 t' ht0'
  have hππ' (Q : Place k K) (hQP : Q ≠ P) (hQ : Q.ord (π : K) ≠ 0) : Q.ord (π' : K) = 0 :=
    hts' Q (by simpa [π] using hQ) hQP
  -- `R(f, g) = β ^ (ord_P f · ord_P g)` for `β = R(π, π')`, and `β = 1` since its powers by the
  -- coprime squares `(N + 1) ^ 2` and `(N + 2) ^ 2` are one
  have hcop : ((N + 1) ^ 2).Coprime ((N + 2) ^ 2) :=
    Nat.Coprime.pow 2 2 (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
  rw [finprod_normUnits_tameValue_eq_zpow hK ht ht' h (hπ g (Or.inl rfl)) hππ',
    (pow_eq_one_iff_of_coprime hcop).1
      ⟨hy π π' ht ht' (hπ y (Or.inr (Or.inl rfl))) hππ',
        hy' π π' ht ht' (hπ y' (Or.inr (Or.inr rfl))) hππ'⟩, one_zpow]

/-- **Weil reciprocity for the tame symbol** (Weibel, *K-book*, III.6.5.3 and V.6.12.1): on an
algebraic function field `K / k`, for all `f, g ∈ Kˣ`,
`∏_P N_{k(P)/k} (tameValue P f g) = 1`. Only finitely many factors differ from `1`
(`TauCeti.Place.finite_mulSupport_normUnits_tameValue`). -/
theorem finprod_normUnits_tameValue_eq_one (hK : IsFunctionField k K) (f g : Kˣ) :
    ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f g) = 1 := by
  classical
  -- induction on a finite set of places containing every common zero or pole of `f` and `g`
  suffices H : ∀ (s : Finset (Place k K)) (f : Kˣ),
      (∀ Q : Place k K, Q.ord (g : K) ≠ 0 → Q.ord (f : K) ≠ 0 → Q ∈ s) →
        ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f g) = 1 from
    H _ f fun Q _ hf ↦ (finite_setOf_ord_ne_zero hK (f : K)).mem_toFinset.2 hf
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun f h ↦ finprod_normUnits_tameValue_eq_one_of_disjoint hK fun Q ↦
      or_iff_not_imp_right.2 fun hg ↦ not_not.1 fun hf ↦ Finset.notMem_empty Q (h Q hg hf)
  | insert P s _ ih =>
    intro f h
    -- `u` has the order of `f` at `P` and is a unit at the other zeros and poles of `g`
    obtain ⟨u, hu0, hu⟩ := exists_ne_zero_forall_mem_ord_eq
      (insert P (finite_setOf_ord_ne_zero hK (g : K)).toFinset)
      fun Q ↦ if Q = P then P.ord (f : K) else 0
    have huP : P.ord u = P.ord (f : K) := by simpa using hu P (Finset.mem_insert_self _ _)
    have huQ (Q : Place k K) (hQP : Q ≠ P) (hQ : Q.ord (g : K) ≠ 0) : Q.ord u = 0 := by
      simpa [hQP] using hu Q (Finset.mem_insert_of_mem
        ((finite_setOf_ord_ne_zero hK (g : K)).mem_toFinset.2 hQ))
    let v : Kˣ := Units.mk0 u hu0
    -- `R(f, g) = R(f / v, g) R(v, g)`, where `f / v` shares no zero or pole with `g` at `P`
    calc ∏ᶠ Q : Place k K, Algebra.normUnits k (Q.tameValue f g)
        = ∏ᶠ Q : Place k K, Algebra.normUnits k (Q.tameValue (f / v * v) g) := by
          rw [div_mul_cancel]
      _ = 1 := by
        rw [finprod_normUnits_tameValue_mul_left hK,
          finprod_normUnits_tameValue_eq_one_of_forall_ne hK P (f := v) huQ, mul_one]
        refine ih _ fun Q hg hfv ↦ ?_
        rw [Units.val_div_eq_div_val, Units.val_mk0, Q.ord_div f.ne_zero hu0] at hfv
        have hQP : Q ≠ P := by
          rintro rfl
          exact hfv (by rw [huP, sub_self])
        rw [huQ Q hQP hg, sub_zero] at hfv
        exact (Finset.mem_insert.1 (h Q hg hfv)).resolve_left hQP

end TauCeti.Place
