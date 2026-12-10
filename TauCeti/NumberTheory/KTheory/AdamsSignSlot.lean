/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow

/-!
# Adams-sign slots of the Bott degrees

Let `q` be a power of an odd prime `p` and `X` a separated regular scheme of finite type over
`ℤ[1/p]`. Thomason's descent spectral sequence
`E₂^{s,t} = H^{-s}(X, ℤ/q(t/2)) ⇒ K^β_{s+t}(X; ℤ/q)` of Bott-inverted K-theory has its terms
`Hᶜ(X, ℤ/q(w))` indexed by a cohomological degree `c` and a twist `w`, and such a term contributes
to the degree `2w - c`. We call the pair `(c, w)` a *slot* (`TauCeti.BottSlot`) and `2w - c` its
total degree (`TauCeti.BottSlot.totalDegree`). When the `p`-cohomological dimension of `X` is at
most two, as for the spectrum of a ring of `S`-integers of a number field with `p` inverted, the
degree `2j` receives exactly the slots `(0, j)` and `(2, j + 1)`. The Adams operation `ψ^{-1}`,
which comes from dualization, acts on the terms of twist `w` by `(-1)^w`: by `(-1)^j` on
`H⁰(X, ℤ/q(j))` and by `(-1)^(j + 1)` on `H²(X, ℤ/q(j + 1))`.

This file records the resulting numerical convention: for every `j : ℤ` and every sign `ε : ℤˣ`,
the *Adams-sign slot* `TauCeti.adamsSignSlot j ε` is `(0, j)` if `ε = (-1)^j` and `(2, j + 1)`
otherwise. It is the slot of the degree `2j` whose twist has the sign `ε`. The sign `ε = 1` is
called positive. No K-group or cohomology group appears here; the convention only fixes which
of the two cohomology groups is meant. All degrees are integers, so negative degrees such as
`j = -1` are covered.

## Main definitions

* `TauCeti.BottSlot`: a slot, made of a cohomological degree and a twist.
* `TauCeti.BottSlot.totalDegree`: the total degree `2w - c` of a slot `(c, w)`.
* `TauCeti.adamsSignSlot j ε`: the Adams-sign slot of the degree `2j` and the sign `ε`.

## Main results

* `TauCeti.adamsSignSlot_of_eq`, `TauCeti.adamsSignSlot_of_ne`: the two branches.
* `TauCeti.totalDegree_adamsSignSlot`: the Adams-sign slot has total degree `2j`.
* `TauCeti.negOnePow_twist_adamsSignSlot`: its twist `w` satisfies `(-1)^w = ε`.
* `TauCeti.adamsSignSlot_eq_iff`: it is the only slot in cohomological degree `0` or `2` with
  these two properties.
* `TauCeti.adamsSignSlot_neg_of_eq`, `TauCeti.adamsSignSlot_neg_of_ne`: changing the sign
  exchanges the two branches.
* `TauCeti.adamsSignSlot_add_of_even`: shifting `j` by an even integer `k` keeps the
  cohomological degree and adds `k` to the twist; `TauCeti.twist_adamsSignSlot_add_two` and
  `TauCeti.cohomologicalDegree_adamsSignSlot_add_two` are the case `k = 2`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319 (arXiv:2007.15078v3): §2.6.1, the descent spectral sequence (2.6) and the
  action of the Adams operations on its rows; §2.7, Lemmas 2.11 and 2.14 and their proofs.
* R. W. Thomason, *Algebraic K-theory and étale cohomology*, Ann. Sci. École Norm. Sup. (4) 18
  (1985), 437–552, Theorem 4.1.
-/

public section

namespace TauCeti

/-- A slot of the descent spectral sequence of Bott-inverted K-theory: the cohomological degree
`c` and the twist `w` of a term `Hᶜ(X, ℤ/q(w))`. -/
@[ext]
structure BottSlot where
  /-- The cohomological degree `c` of the slot. -/
  cohomologicalDegree : ℤ
  /-- The twist `w` of the slot. -/
  twist : ℤ

namespace BottSlot

/-- The total degree `2w - c` of a slot `(c, w)`: the degree of Bott-inverted K-theory to which
the term `Hᶜ(X, ℤ/q(w))` contributes. -/
def totalDegree (s : BottSlot) : ℤ := 2 * s.twist - s.cohomologicalDegree

/-- The total degree of `s` is `2 * s.twist - s.cohomologicalDegree`. -/
theorem totalDegree_def (s : BottSlot) : s.totalDegree = 2 * s.twist - s.cohomologicalDegree := by
  simp [totalDegree]

/-- The slot `(c, w)` has total degree `2w - c`. -/
@[simp]
theorem totalDegree_mk (c w : ℤ) : (⟨c, w⟩ : BottSlot).totalDegree = 2 * w - c := by
  simp [totalDegree_def]

end BottSlot

/-- The **Adams-sign slot** of the degree `2j` and the sign `ε`: the slot `(0, j)` if
`ε = (-1)^j`, and `(2, j + 1)` otherwise. It is the only slot in cohomological degree `0` or `2`
of total degree `2j` whose twist `w` has `(-1)^w = ε` (`TauCeti.adamsSignSlot_eq_iff`). As the
Adams operation `ψ^{-1}` acts on the terms of twist `w` by `(-1)^w`, it names the one of the two
terms `H⁰(X, ℤ/q(j))` and `H²(X, ℤ/q(j + 1))` of degree `2j` on which `ψ^{-1}` acts by `ε`. -/
def adamsSignSlot (j : ℤ) (ε : ℤˣ) : BottSlot :=
  if ε = j.negOnePow then ⟨0, j⟩ else ⟨2, j + 1⟩

/-- If `ε = (-1)^j`, the Adams-sign slot of `j` and `ε` is `(0, j)`. -/
@[simp]
theorem adamsSignSlot_of_eq {j : ℤ} {ε : ℤˣ} (h : ε = j.negOnePow) :
    adamsSignSlot j ε = ⟨0, j⟩ := by
  simp [adamsSignSlot, h]

/-- If `ε ≠ (-1)^j`, that is `ε = -(-1)^j = (-1)^(j + 1)`, the Adams-sign slot of `j` and `ε` is
`(2, j + 1)`. -/
@[simp]
theorem adamsSignSlot_of_ne {j : ℤ} {ε : ℤˣ} (h : ε ≠ j.negOnePow) :
    adamsSignSlot j ε = ⟨2, j + 1⟩ := by
  simp [adamsSignSlot, h]

/-- **Total degree.** The Adams-sign slot of `j` has total degree `2j`. -/
@[simp]
theorem totalDegree_adamsSignSlot (j : ℤ) (ε : ℤˣ) : (adamsSignSlot j ε).totalDegree = 2 * j := by
  by_cases h : ε = j.negOnePow
  · simp [adamsSignSlot_of_eq h]
  · simp [adamsSignSlot_of_ne h]
    omega

/-- **Sign of the twist.** The twist `w` of the Adams-sign slot of `ε` satisfies `(-1)^w = ε`. -/
@[simp]
theorem negOnePow_twist_adamsSignSlot (j : ℤ) (ε : ℤˣ) :
    (adamsSignSlot j ε).twist.negOnePow = ε := by
  by_cases h : ε = j.negOnePow
  · rw [adamsSignSlot_of_eq h, h]
  · simp [Int.negOnePow_succ, Int.units_ne_iff_eq_neg.mp h]

/-- The Adams-sign slot of `j` and `ε` is the only slot in cohomological degree `0` or `2` that
has total degree `2j` and a twist `w` with `(-1)^w = ε`. -/
theorem adamsSignSlot_eq_iff {j : ℤ} {ε : ℤˣ} {s : BottSlot} :
    adamsSignSlot j ε = s ↔ (s.cohomologicalDegree = 0 ∨ s.cohomologicalDegree = 2) ∧
      s.totalDegree = 2 * j ∧ s.twist.negOnePow = ε := by
  constructor
  · rintro rfl
    refine ⟨?_, totalDegree_adamsSignSlot j ε, negOnePow_twist_adamsSignSlot j ε⟩
    by_cases h : ε = j.negOnePow
    · simp [adamsSignSlot_of_eq h]
    · simp [adamsSignSlot_of_ne h]
  · obtain ⟨c, w⟩ := s
    simp only [BottSlot.totalDegree_mk]
    rintro ⟨rfl | rfl, hdeg, rfl⟩
    · obtain rfl : w = j := by omega
      exact adamsSignSlot_of_eq rfl
    · obtain rfl : w = j + 1 := by omega
      refine adamsSignSlot_of_ne ?_
      rw [Int.negOnePow_succ]
      exact Int.units_ne_iff_eq_neg.mpr rfl

/-- **Sign switch.** If `ε = (-1)^j`, the Adams-sign slot of `-ε` is `(2, j + 1)`. -/
theorem adamsSignSlot_neg_of_eq {j : ℤ} {ε : ℤˣ} (h : ε = j.negOnePow) :
    adamsSignSlot j (-ε) = ⟨2, j + 1⟩ :=
  adamsSignSlot_of_ne (Int.units_ne_iff_eq_neg.mpr (by rw [h]))

/-- **Sign switch.** If `ε ≠ (-1)^j`, the Adams-sign slot of `-ε` is `(0, j)`. -/
theorem adamsSignSlot_neg_of_ne {j : ℤ} {ε : ℤˣ} (h : ε ≠ j.negOnePow) :
    adamsSignSlot j (-ε) = ⟨0, j⟩ :=
  adamsSignSlot_of_eq (by rw [Int.units_ne_iff_eq_neg.mp h, neg_neg])

/-- **Even shifts.** Shifting `j` by an even integer `k` keeps the cohomological degree of the
Adams-sign slot and adds `k` to its twist. -/
theorem adamsSignSlot_add_of_even {k : ℤ} (hk : Even k) (j : ℤ) (ε : ℤˣ) :
    adamsSignSlot (j + k) ε =
      ⟨(adamsSignSlot j ε).cohomologicalDegree, (adamsSignSlot j ε).twist + k⟩ := by
  have hsign : (j + k).negOnePow = j.negOnePow := by
    simp [Int.negOnePow_add, Int.negOnePow_even k hk]
  by_cases h : ε = j.negOnePow
  · rw [adamsSignSlot_of_eq (h.trans hsign.symm), adamsSignSlot_of_eq h]
  · have h' : ε ≠ (j + k).negOnePow := by rwa [hsign]
    simp only [adamsSignSlot_of_ne h', adamsSignSlot_of_ne h, BottSlot.mk.injEq, true_and]
    omega

/-- Adding two to `j` keeps the cohomological degree of the Adams-sign slot. -/
@[simp]
theorem cohomologicalDegree_adamsSignSlot_add_two (j : ℤ) (ε : ℤˣ) :
    (adamsSignSlot (j + 2) ε).cohomologicalDegree = (adamsSignSlot j ε).cohomologicalDegree := by
  rw [adamsSignSlot_add_of_even even_two]

/-- Adding two to `j` adds two to the twist of the Adams-sign slot. -/
@[simp]
theorem twist_adamsSignSlot_add_two (j : ℤ) (ε : ℤˣ) :
    (adamsSignSlot (j + 2) ε).twist = (adamsSignSlot j ε).twist + 2 := by
  rw [adamsSignSlot_add_of_even even_two]

end TauCeti
