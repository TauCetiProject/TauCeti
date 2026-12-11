/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.Matrix.CharP
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Commutator

/-!
# Exponents of the superdiagonal subgroups of `Uₙ(R)`

Let `R` be a ring of exponential characteristic `p` and let `U^r ≤ Uₙ(R)` be the subgroup of
upper-unitriangular `n × n` matrices whose entries strictly between the diagonal and the `r`-th
superdiagonal vanish (`TauCeti.UpperUnitriangularGroup.superdiagonalSubgroup r`). For `g ∈ U^r`
write `g = 1 + M` with `M` vanishing below the `r`-th superdiagonal. Since `1` and `M` commute,
the Frobenius identity gives `g ^ p ^ m = 1 + M ^ p ^ m`, and `M ^ p ^ m` vanishes below the
`(r * p ^ m)`-th superdiagonal, so it is zero once `n ≤ r * p ^ m`. Hence

```text
n ≤ r * p ^ m  →  g ^ p ^ m = 1 for every g ∈ U^r.
```

For the derived subgroup `U^2 = [U, U]` and `Uₙ(𝔽_p)` this is the exponent bound of Harpaz and
Wittenberg: in their indexing, with `(n + 1) × (n + 1)` matrices and `U¹ = U^2`, every element of
`U¹` has order dividing `p ^ m` once `2 p ^ m > n`. When moreover `r < n ≤ r * p` the subgroup
`U^r` is nontrivial, so its exponent is exactly `p`.

## Main declarations

* `TauCeti.UpperUnitriangularGroup.pow_eq_one_of_mem_superdiagonalSubgroup`: if `n ≤ r * p ^ m`
  then `g ^ p ^ m = 1` for every `g ∈ U^r`.
* `TauCeti.UpperUnitriangularGroup.exponent_superdiagonalSubgroup_dvd`: under the same bound the
  exponent of `U^r` divides `p ^ m`.
* `TauCeti.UpperUnitriangularGroup.exponent_superdiagonalSubgroup_eq`: if `r < n ≤ r * p` the
  exponent of `U^r` is `p`.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Lemma 4.6,
  p. 14.
-/

public section

open Matrix

namespace TauCeti.UpperUnitriangularGroup

variable {R : Type*} [Ring R] {n : ℕ}

/-- **Exponent bound for the superdiagonal subgroups.** Over a ring of exponential characteristic
`p`, every element `g` of `U^r ≤ Uₙ(R)` satisfies `g ^ p ^ m = 1` as soon as `n ≤ r * p ^ m`. -/
theorem pow_eq_one_of_mem_superdiagonalSubgroup (p : ℕ) [ExpChar R p] {r m : ℕ}
    (hnrm : n ≤ r * p ^ m) {g : upperUnitriangularGroup (Fin n) R}
    (hg : g ∈ superdiagonalSubgroup (R := R) r) : g ^ p ^ m = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let G := ((g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
  have hnil : (G - 1) ^ p ^ m = 0 :=
    ((mem_superdiagonalSubgroup_iff_vanishesBelow r g).1 hg).pow_eq_zero hnrm
  have hG : G ^ p ^ m = 1 := by
    rw [← add_sub_cancel 1 G, add_pow_expChar_pow_of_commute p m (Commute.one_left _), one_pow,
      hnil, add_zero]
  exact Subtype.ext (Units.ext (by rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]; exact hG))

/-- Over a ring of exponential characteristic `p`, the exponent of `U^r ≤ Uₙ(R)` divides `p ^ m`
as soon as `n ≤ r * p ^ m`. -/
theorem exponent_superdiagonalSubgroup_dvd (p : ℕ) [ExpChar R p] {r m : ℕ}
    (hnrm : n ≤ r * p ^ m) :
    Monoid.exponent (superdiagonalSubgroup (R := R) (n := n) r) ∣ p ^ m :=
  Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ Subtype.ext <| by
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    exact pow_eq_one_of_mem_superdiagonalSubgroup p hnrm g.property

/-- Over a ring of exponential characteristic `p`, if `r < n ≤ r * p` then the exponent of
`U^r ≤ Uₙ(R)` is exactly `p`. -/
theorem exponent_superdiagonalSubgroup_eq (p : ℕ) [ExpChar R p] {r : ℕ} (hrn : r < n)
    (hnrp : n ≤ r * p) :
    Monoid.exponent (superdiagonalSubgroup (R := R) (n := n) r) = p := by
  have hdvd : Monoid.exponent (superdiagonalSubgroup (R := R) (n := n) r) ∣ p := by
    simpa using exponent_superdiagonalSubgroup_dvd (R := R) (n := n) p (m := 1) (by simpa)
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; omega)
  -- In exponential characteristic one the hypotheses `r < n ≤ r * 1` are contradictory.
  rcases ‹ExpChar R p› with _ | ⟨hp⟩
  · omega
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one hp.one_lt.ne'
  refine (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left ?_
  -- The transvection `e_{0,r}(1)` is a nontrivial element of `U^r`.
  have h0r : (⟨0, by omega⟩ : Fin n) < ⟨r, hrn⟩ := Fin.mk_lt_mk.2 hr
  rw [Monoid.exp_eq_one_iff]
  intro h
  have := congrArg Subtype.val (h.elim ⟨transvection h0r (1 : R),
    transvection_mem_superdiagonalSubgroup h0r (by simp) 1⟩ 1)
  rw [OneMemClass.coe_one, transvection_eq_one_iff] at this
  exact one_ne_zero this

end TauCeti.UpperUnitriangularGroup
