/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Arf.FiniteField
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.AddCharacter.Trace
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.CharP.Two
import TauCeti.Data.ZMod.Two

/-!
# Zeros of quadratic forms over a finite field of characteristic two

Let `k` be a finite field of characteristic two with `#k = q` elements, and let `Q` be a quadratic
form on a finite-dimensional `k`-space `V`. Writing `χ (a) = (-1) ^ Tr (a)` for the additive
character given by the absolute trace `Tr = Algebra.trace (ZMod 2) k`, orthogonality of characters
gives `∑ c : k, χ (c * a) = q` for `a = 0` and `0` otherwise. Summing over `v : V` therefore counts
the zeros of `Q` through the Gauss sums `QuadraticMap.traceGaussSum (c • Q)`. Every `c ≠ 0` is a
square `d ^ 2`, and `c • Q` is `Q` composed with the scaling by `d`, so all these Gauss sums equal
`Q.traceGaussSum` (`QuadraticMap.traceGaussSum_smul`), and
`q * #{v | Q v = 0} = #V + (q - 1) * Q.traceGaussSum`
for every quadratic form, degenerate or not.

When `V` has dimension `2 * m` and the polar form of `Q` is nondegenerate, the Gauss sum is
`(-1) ^ Q.traceArf.val * q ^ m`, and for `m > 0` the form has
`q ^ (2 * m - 1) + (q - 1) * q ^ (m - 1)` zeros when `Q.traceArf = 0` and
`q ^ (2 * m - 1) - (q - 1) * q ^ (m - 1)` zeros otherwise. In particular the Arf invariant is the
outcome of a vote: it vanishes exactly when `q` times the number of zeros exceeds `#V`. Over
`ZMod 2` these are the counts of `TauCeti.LinearAlgebra.QuadraticForm.Arf.Basic`.

This vote defines `QuadraticMap.finiteArfInvariant`, a `ZMod 2`-valued invariant of any quadratic
form over any field, which needs no symplectic basis and no trace. It is an isometry invariant, and
for a nonsingular form on a finite-dimensional space over a finite field of characteristic two it
is the absolute-trace Arf invariant. In those terms, a nonsingular form on a finite-dimensional
space has a quadratic Lagrangian exactly when its invariant vanishes, and nonsingular forms on
spaces of equal finite dimension are isometric exactly when their invariants agree.

## Main definitions

* `QuadraticMap.finiteArfInvariant`: `0` when `#K` times the number of zeros of `Q` exceeds `#V`,
  and `1` otherwise.

## Main results

* `QuadraticMap.card_mul_card_subtype_apply_eq_zero_eq_card_add_mul_traceGaussSum`: the zero count
  of any quadratic form in terms of its trace Gauss sum.
* `QuadraticMap.card_mul_card_subtype_apply_eq_zero_of_finrank_eq`,
  `QuadraticMap.natCard_subtype_apply_eq_zero_of_traceArf_eq_zero`,
  `QuadraticMap.natCard_subtype_apply_eq_zero_of_traceArf_eq_one`: the zero counts of a
  nonsingular form.
* `QuadraticMap.traceArf_eq_zero_iff_card_lt_card_mul_card_subtype_apply_eq_zero`: the vote.
* `QuadraticMap.finiteArfInvariant_eq_traceArf`: the vote is the absolute-trace Arf invariant.
* `QuadraticMap.finiteArfInvariant_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq`,
  `QuadraticMap.equivalent_iff_finiteArfInvariant_eq`: the Lagrangian criterion and Arf's
  classification over a finite field of characteristic two, stated with `finiteArfInvariant`.

## References

* P. J. Cameron, *Projective and Polar Spaces*, second edition, Chapter 6, Theorem 6.13 and
  Table 6.1, for the number of singular points of a nonsingular quadratic form over a finite field.
* E. H. Brown Jr., *Generalizations of the Kervaire invariant*, Ann. of Math. (2) **95** (1972),
  368--383, for the Gauss sum of a quadratic form, which detects its Arf invariant.
-/

public section

open TauCeti

attribute [local instance] charP_two_of_algebra_zmod_two

namespace QuadraticMap

section ZeroCount

variable {k : Type*} [Field k] [Algebra (ZMod 2) k]
  {V : Type*} [AddCommGroup V] [Module k V] [Fintype V]

variable [Fintype k] [DecidableEq k]

/-- **The zeros of a quadratic form as a Gauss sum.** For every quadratic form `Q` on a finite
space `V` over a finite field `k` of characteristic two,
`#k * #{v | Q v = 0} = #V + (#k - 1) * Q.traceGaussSum`. -/
theorem card_mul_card_subtype_apply_eq_zero_eq_card_add_mul_traceGaussSum (Q : QuadraticForm k V) :
    (Fintype.card k : ℤ) * Fintype.card {v : V // Q v = 0} =
      Fintype.card V + (Fintype.card k - 1) * Q.traceGaussSum := by
  let ψ := AddChar.traceChar k (IsPrimitiveRoot.neg_one (R := ℤ) 0 (by decide))
  have hψ (x : k) : (-1 : ℤ) ^ (Algebra.trace (ZMod 2) k x).val = ψ x :=
    (AddChar.traceChar_apply _ x).symm
  -- Orthogonality of characters: summing `ψ (c * Q v)` over `c` detects `Q v = 0`.
  have hsum : ∑ c : k, (c • Q).traceGaussSum =
      (Fintype.card k : ℤ) * Fintype.card {v : V // Q v = 0} := by
    simp_rw [traceGaussSum_def, smul_apply, smul_eq_mul, hψ]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ ↦
      AddChar.sum_mulShift (ψ := ψ) (Q v) (AddChar.isPrimitive_traceChar _)]
    simp only [Nat.cast_ite, Nat.cast_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Fintype.card_subtype, mul_comm]
  -- Split off `c = 0`; every other `c` contributes `Q.traceGaussSum`.
  rw [← hsum, Fintype.sum_eq_add_sum_compl 0, Finset.sum_congr rfl fun c hc ↦
    traceGaussSum_smul (Finset.mem_compl.mp hc ∘ Finset.mem_singleton.mpr) Q]
  simp [Finset.card_compl, Nat.cast_sub Fintype.card_pos]

/-- For `Q` with nondegenerate polar form on a space of dimension `2 * m` (`m = 0` included),
`#k * #{v | Q v = 0} = #k ^ (2 * m) + (-1) ^ Q.traceArf.val * (#k - 1) * #k ^ m`. -/
theorem card_mul_card_subtype_apply_eq_zero_of_finrank_eq {Q : QuadraticForm k V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hdim : Module.finrank k V = 2 * m) :
    (Fintype.card k : ℤ) * Fintype.card {v : V // Q v = 0} =
      (Fintype.card k : ℤ) ^ (2 * m) +
        (-1 : ℤ) ^ Q.traceArf.val * (Fintype.card k - 1) * (Fintype.card k : ℤ) ^ m := by
  rw [Q.card_mul_card_subtype_apply_eq_zero_eq_card_add_mul_traceGaussSum,
    Q.traceGaussSum_eq_of_finrank_eq hQ hdim, Module.card_eq_pow_finrank (K := k), hdim,
    Nat.cast_pow]
  ring

/-- **Arf invariant by majority vote.** A quadratic form `Q` with nondegenerate polar form on a
finite space over a finite field `k` of characteristic two has `Q.traceArf = 0` if and only if
`#k` times the number of zeros of `Q` exceeds `#V`. -/
theorem traceArf_eq_zero_iff_card_lt_card_mul_card_subtype_apply_eq_zero
    {Q : QuadraticForm k V} (hQ : Q.polarBilin.Nondegenerate) :
    Q.traceArf = 0 ↔ Fintype.card V < Fintype.card k * Fintype.card {v : V // Q v = 0} := by
  have h := Q.card_mul_card_subtype_apply_eq_zero_eq_card_add_mul_traceGaussSum
  have : FiniteDimensional k V := Module.Finite.of_finite
  obtain ⟨m, hdim⟩ := (Q.even_finrank_of_nondegenerate_polarBilin hQ).two_dvd
  rw [Q.traceGaussSum_eq_of_finrank_eq hQ hdim] at h
  -- The Gauss sum is `±#k ^ m`, so `(#k - 1) * Q.traceGaussSum` is `±(#k - 1) * #k ^ m` with
  -- `#k - 1 > 0`, and its sign decides the vote.
  have hpos : (0 : ℤ) < (Fintype.card k - 1) * (Fintype.card k : ℤ) ^ m :=
    mul_pos (sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := k)))
      (pow_pos (by exact_mod_cast Fintype.card_pos) m)
  zify
  rcases ZMod.eq_zero_or_eq_one Q.traceArf with h0 | h1
  · simp only [h0, ZMod.val_zero, pow_zero, one_mul, true_iff] at h ⊢
    linarith
  · simp only [h1, ZMod.val_one, pow_one, neg_one_mul, one_ne_zero, false_iff, not_lt] at h ⊢
    linarith

omit [Fintype k] [DecidableEq k] [Fintype V] in
/-- For `Q` with nondegenerate polar form on a space of dimension `2 * m` with `0 < m`,
`#{v | Q v = 0} = #k ^ (2 * m - 1) + (-1) ^ Q.traceArf.val * (#k - 1) * #k ^ (m - 1)`. -/
theorem natCast_natCard_subtype_apply_eq_zero_of_pos_of_finrank_eq [Finite k]
    {Q : QuadraticForm k V} (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 0 < m)
    (hdim : Module.finrank k V = 2 * m) :
    (Nat.card {v : V // Q v = 0} : ℤ) =
      (Nat.card k : ℤ) ^ (2 * m - 1) +
        (-1 : ℤ) ^ Q.traceArf.val * (Nat.card k - 1) * (Nat.card k : ℤ) ^ (m - 1) := by
  classical
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  have := Fintype.ofFinite k
  have := @Fintype.ofFinite V (Module.finite_of_finite k)
  have h := Q.card_mul_card_subtype_apply_eq_zero_of_finrank_eq hQ hdim
  rw [← mul_pow_sub_one (by omega : 2 * m ≠ 0) (Fintype.card k : ℤ),
    ← mul_pow_sub_one hm.ne' (Fintype.card k : ℤ)] at h
  simp only [Nat.card_eq_fintype_card]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := k))) ?_
  linear_combination h

omit [Fintype k] [DecidableEq k] [Fintype V] in
/-- For `Q` with nondegenerate polar form on a space of dimension `2 * m`, `0 < m`, over a finite
field `k` of characteristic two, `Q.traceArf = 0` gives
`#{v | Q v = 0} = #k ^ (2 * m - 1) + (#k - 1) * #k ^ (m - 1)`. -/
theorem natCard_subtype_apply_eq_zero_of_traceArf_eq_zero [Finite k]
    {Q : QuadraticForm k V} (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 0 < m)
    (hdim : Module.finrank k V = 2 * m) (harf : Q.traceArf = 0) :
    Nat.card {v : V // Q v = 0} =
      Nat.card k ^ (2 * m - 1) + (Nat.card k - 1) * Nat.card k ^ (m - 1) := by
  have h := natCast_natCard_subtype_apply_eq_zero_of_pos_of_finrank_eq hQ hm hdim
  rw [harf, ZMod.val_zero, pow_zero, one_mul] at h
  zify [Nat.card_pos (α := k)]
  exact h

omit [Fintype k] [DecidableEq k] [Fintype V] in
/-- For `Q` with nondegenerate polar form on a space of dimension `2 * m`, `0 < m`, over a finite
field `k` of characteristic two, `Q.traceArf = 1` gives
`#{v | Q v = 0} = #k ^ (2 * m - 1) - (#k - 1) * #k ^ (m - 1)`. -/
theorem natCard_subtype_apply_eq_zero_of_traceArf_eq_one [Finite k]
    {Q : QuadraticForm k V} (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 0 < m)
    (hdim : Module.finrank k V = 2 * m) (harf : Q.traceArf = 1) :
    Nat.card {v : V // Q v = 0} =
      Nat.card k ^ (2 * m - 1) - (Nat.card k - 1) * Nat.card k ^ (m - 1) := by
  have h := natCast_natCard_subtype_apply_eq_zero_of_pos_of_finrank_eq hQ hm hdim
  rw [harf, ZMod.val_one, pow_one, neg_one_mul, neg_mul, ← sub_eq_add_neg] at h
  -- `(#k - 1) * #k ^ (m - 1) ≤ #k ^ m ≤ #k ^ (2 * m - 1)`, so the subtraction is exact.
  have hle : (Nat.card k - 1) * Nat.card k ^ (m - 1) ≤ Nat.card k ^ (2 * m - 1) :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans <| by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right Nat.card_pos (by omega)
  zify [Nat.card_pos (α := k), hle]
  exact h

end ZeroCount

/-! ### The Arf invariant as a vote -/

section FiniteArfInvariant

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The **Arf invariant by majority vote** of a quadratic form `Q` over a field `K`, in `ZMod 2`:
`0` when `Nat.card K` times the number of zeros of `Q` exceeds `Nat.card V`, and `1` otherwise.

For a nonsingular form on a finite-dimensional space over a finite field of characteristic two it
is the absolute-trace Arf invariant (`QuadraticMap.finiteArfInvariant_eq_traceArf`). Over an
infinite field it is `1`, since `Nat.card K = 0`. -/
noncomputable def finiteArfInvariant (Q : QuadraticForm K V) : ZMod 2 :=
  if Nat.card V < Nat.card K * Nat.card {v : V // Q v = 0} then 0 else 1

/-- The defining equation of `QuadraticMap.finiteArfInvariant`. -/
theorem finiteArfInvariant_def (Q : QuadraticForm K V) :
    Q.finiteArfInvariant =
      if Nat.card V < Nat.card K * Nat.card {v : V // Q v = 0} then 0 else 1 :=
  (rfl)

/-- `Q.finiteArfInvariant = 0` exactly when `Nat.card K` times the number of zeros of `Q` exceeds
`Nat.card V`. -/
theorem finiteArfInvariant_eq_zero_iff {Q : QuadraticForm K V} :
    Q.finiteArfInvariant = 0 ↔ Nat.card V < Nat.card K * Nat.card {v : V // Q v = 0} := by
  rw [finiteArfInvariant_def]
  split_ifs with h <;> simp [h]

/-- `Q.finiteArfInvariant = 1` exactly when `Nat.card K` times the number of zeros of `Q` is at
most `Nat.card V`. -/
theorem finiteArfInvariant_eq_one_iff {Q : QuadraticForm K V} :
    Q.finiteArfInvariant = 1 ↔ Nat.card K * Nat.card {v : V // Q v = 0} ≤ Nat.card V := by
  rw [← not_lt, ← finiteArfInvariant_eq_zero_iff]
  exact ZMod.ne_zero_iff_eq_one.symm

/-- Isometric quadratic forms have the same Arf invariant by majority vote. -/
theorem IsometryEquiv.finiteArfInvariant_eq {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (e : Q₁.IsometryEquiv Q₂) : Q₁.finiteArfInvariant = Q₂.finiteArfInvariant := by
  have hzero : Nat.card {v : V // Q₁ v = 0} = Nat.card {w : W // Q₂ w = 0} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun v ↦ by
      rw [LinearEquiv.coe_toEquiv, IsometryEquiv.coe_toLinearEquiv, e.map_app])
  rw [finiteArfInvariant_def, finiteArfInvariant_def, Nat.card_congr e.toEquiv, hzero]

/-- Equivalent quadratic forms have the same Arf invariant by majority vote. -/
theorem Equivalent.finiteArfInvariant_eq {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (h : Q₁.Equivalent Q₂) : Q₁.finiteArfInvariant = Q₂.finiteArfInvariant := by
  obtain ⟨e⟩ := h
  exact e.finiteArfInvariant_eq

/-- For a quadratic form with nondegenerate polar form on a finite-dimensional space over a finite
field `K` of characteristic two, the Arf invariant by majority vote is the absolute-trace Arf
invariant. -/
theorem finiteArfInvariant_eq_traceArf [Finite K] [Algebra (ZMod 2) K] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) :
    Q.finiteArfInvariant = Q.traceArf := by
  have := Fintype.ofFinite K
  have := @Fintype.ofFinite V (Module.finite_of_finite K)
  classical
  have hvote := traceArf_eq_zero_iff_card_lt_card_mul_card_subtype_apply_eq_zero hQ
  simp only [← Nat.card_eq_fintype_card] at hvote
  rcases ZMod.eq_zero_or_eq_one Q.traceArf with h | h
  · rw [h, finiteArfInvariant_eq_zero_iff, ← hvote, h]
  · rw [h, finiteArfInvariant_eq_one_iff, ← not_lt, ← hvote, h]
    exact one_ne_zero

/-- Over `ZMod 2`, the Arf invariant by majority vote of a quadratic form with nondegenerate polar
form on a finite-dimensional space is `QuadraticMap.arf`. -/
theorem finiteArfInvariant_eq_arf {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] {Q : QuadraticForm (ZMod 2) U}
    (hQ : Q.polarBilin.Nondegenerate) :
    Q.finiteArfInvariant = Q.arf := by
  rw [finiteArfInvariant_eq_traceArf hQ, traceArf_eq_arf]

/-- Additivity of the Arf invariant by majority vote on orthogonal products of nonsingular forms,
each on a finite-dimensional space, over a finite field of characteristic two. -/
@[simp]
theorem finiteArfInvariant_prod [Finite K] [CharP K 2] [FiniteDimensional K V]
    [FiniteDimensional K W] {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate) :
    (Q₁.prod Q₂).finiteArfInvariant = Q₁.finiteArfInvariant + Q₂.finiteArfInvariant := by
  let := ZMod.algebra K 2
  rw [finiteArfInvariant_eq_traceArf (nondegenerate_polarBilin_prod_iff.mpr ⟨hQ₁, hQ₂⟩),
    finiteArfInvariant_eq_traceArf hQ₁, finiteArfInvariant_eq_traceArf hQ₂, traceArf_prod hQ₁ hQ₂]

/-- **Lagrangian criterion over a finite field of characteristic two.** A quadratic form with
nondegenerate polar form on a finite-dimensional space over a finite field `K` of characteristic
two vanishes on a subspace of half the dimension exactly when its Arf invariant by majority vote
is `0`. -/
theorem finiteArfInvariant_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq [Finite K]
    [CharP K 2] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) :
    Q.finiteArfInvariant = 0 ↔
      ∃ L : Submodule K V, Q.IsTotallyIsotropic L ∧
        2 * Module.finrank K L = Module.finrank K V := by
  let := ZMod.algebra K 2
  rw [finiteArfInvariant_eq_traceArf hQ,
    traceArf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq hQ]

/-- **Arf's classification over a finite field of characteristic two.** Two quadratic forms with
nondegenerate polar forms on spaces of equal finite dimension over a finite field `K` of
characteristic two are isometric exactly when their Arf invariants by majority vote agree. -/
theorem equivalent_iff_finiteArfInvariant_eq [Finite K] [CharP K 2] [FiniteDimensional K V]
    [FiniteDimensional K W] {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate)
    (hdim : Module.finrank K V = Module.finrank K W) :
    Q₁.Equivalent Q₂ ↔ Q₁.finiteArfInvariant = Q₂.finiteArfInvariant := by
  let := ZMod.algebra K 2
  rw [equivalent_iff_finrank_eq_and_traceArf_eq hQ₁ hQ₂, finiteArfInvariant_eq_traceArf hQ₁,
    finiteArfInvariant_eq_traceArf hQ₂, and_iff_right hdim]

end FiniteArfInvariant

end QuadraticMap
