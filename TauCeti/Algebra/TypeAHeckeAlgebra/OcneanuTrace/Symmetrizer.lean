/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.UnitaryStar
public import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Ring.Units
import TauCeti.Analysis.StarAlgebra.GNS.Basic

/-!
# Markov traces of the q-symmetrizers and the necessity of Wenzl's positivity condition

Let `χ` be a character of the infinite type-A Hecke algebra `H∞(q)` sending every generator `T i`
to the same scalar `a`, a root of the quadratic relation `a ^ 2 = (q - q⁻¹) * a + 1`: the index
character (`a = q`) or the sign character (`a = -q⁻¹`). Put `Z₀ = 1` and
`Zₙ₊₁ = Zₙ * ∑ m ≤ n, a ^ (n - m) • T (n - 1) ⋯ T m`, a sum over the minimal coset representatives
of the first `n` strands in the first `n + 1`
(`TauCeti.InfiniteTypeAHeckeAlgebra.cosetRep`). This is the coset factorization of the
`a`-symmetrizer `∑ w ∈ Sₙ, a ^ ℓ(w) • T_w`, but only two of its properties are used here. First,
by the quadratic and braid relations, `Zₙ` absorbs the stage of the first `n` strands on the
right, `Zₙ * y = χ y • Zₙ`. Second, the Markov rule then evaluates a Markov trace with parameter
`z` on it as

`τ (Zₙ) = ∏ k < n, (1 + a * z * [k]_(a ^ 2))`, where `[k]_x = ∑ j < k, x ^ j`.

For a real nonzero parameter `q` over `ℂ` with the real-parameter involution, absorption and the
trace property give `τ (star Zₙ * Zₙ) = χ (Zₙ) * τ (Zₙ)` with `χ (Zₙ) > 0`. So a positive Markov
trace makes all these products nonnegative, for `a = q` and for `a = -q⁻¹`. Writing `s = q * z`
and `Q = q ^ 2`, the factors are `1 + s * [k]_Q` and, after multiplication by `Q ^ k > 0`,
`Q ^ k - s * [k]_Q`. If no factor vanishes, every factor is positive, and letting `k → ∞` confines
`s` to the closed interval between `0` and `Q - 1`. If a factor vanishes, then `s = -1 / [k]_Q`
or `s = Q ^ k / [k]_Q`, and the projection parameter `η = (1 + s) / (1 + Q)` is Wenzl's discrete
value `a_(-k)(Q)` or `a_k(Q)` (`TauCeti.wenzlParam`). This is the necessity half of Wenzl's
classification of the positive Markov traces at real parameters: the projection parameter of a
positive Ocneanu trace lies in `TauCeti.positiveMarkovSet Q`. The argument also covers `Q = 1`,
where the interval is the single point `1 / 2`.

At a parameter with `|q| = 1` and the unit-circle involution, `star q = q⁻¹` and the index character
still commutes with the involution, so the same computation for `a = q` gives
`τ (star Zₙ * Zₙ) = conj (χ (Zₙ)) * τ (Zₙ)`. The scalar `χ (Zₙ) = ∏ k < n, [k + 1]_Q` is now complex
and may vanish. If it does, `Zₙ` is a null vector for the positive trace, so `τ (Zₙ) = 0` by the
Cauchy–Schwarz inequality. These two conditions on `z` are recorded here. For necessity at
unit-circle parameters and the equivalence away from `exp (± 2 π i / l)` with `l ≥ 4`, see
`TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.UnitCircle`.

The elements `Zₙ` serve only the proofs in this file and are private.

## Main results

* `TauCeti.InfiniteTypeAHeckeAlgebra.exists_mem_positiveMarkovSet_of_ocneanuTrace_nonneg`: if the
  Ocneanu trace with parameter `z` is positive for the real-parameter involution at a real
  nonzero `q`, then its projection parameter `η = (z + q⁻¹) / (q + q⁻¹)` is a real number in
  `TauCeti.positiveMarkovSet (q ^ 2)`.
* `UnitCircle.prod_star_mul_nonneg_of_ocneanuTrace_nonneg` and
  `UnitCircle.exists_one_add_mul_eq_zero_of_ocneanuTrace_nonneg`, in the same namespace: at a
  unit-circle parameter, the consequences of positivity for the values of the trace on the index
  symmetrizers.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383, §3
  (Theorem 3.6(a)), for the classification of the positive Markov traces.
-/

public section

open Finset

namespace TauCeti

namespace InfiniteTypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ}

/-! ### Symmetrizers along the minimal coset representatives -/

section Symmetrizer

variable (q) in
/-- The weighted sum `∑ m ≤ n, a ^ (n - m) • T (n - 1) ⋯ T m` of the minimal coset
representatives. -/
private def descSum (a : R) (n : ℕ) : InfiniteTypeAHeckeAlgebra R q :=
  ∑ m ∈ range (n + 1), a ^ (n - m) • cosetRep q n m

private theorem descSum_zero (a : R) : descSum q a 0 = 1 := by
  simp [descSum]

/-- The recursion `Eₙ₊₁ = 1 + a • (T n * Eₙ)`. -/
private theorem descSum_succ (a : R) (n : ℕ) :
    descSum q a (n + 1) = 1 + a • (T q n * descSum q a n) := by
  -- The top term `m = n + 1` is `1`; every other term gains a factor `a • T n` on the left.
  have hterm (m : ℕ) (hm : m ∈ range (n + 1)) :
      a ^ (n + 1 - m) • cosetRep q (n + 1) m = a • (T q n * (a ^ (n - m) • cosetRep q n m)) := by
    have hm : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [cosetRep_succ hm, mul_smul_comm, smul_smul, Nat.sub_add_comm hm, pow_succ']
  unfold descSum
  rw [sum_range_succ _ (n + 1), sum_congr rfl hterm, Nat.sub_self, pow_zero, one_smul,
    cosetRep_self, ← smul_sum, ← mul_sum, add_comm]

variable (q) in
/-- The `a`-symmetrizer of the first `n` strands, `Zₙ₊₁ = Zₙ * Eₙ`. -/
private def symmetrizer (a : R) : ℕ → InfiniteTypeAHeckeAlgebra R q
  | 0 => 1
  | n + 1 => symmetrizer a n * descSum q a n

private theorem descSum_mem_stage (a : R) (n : ℕ) : descSum q a n ∈ stage R q (n + 1) :=
  Subalgebra.sum_mem _ fun m _ ↦ Subalgebra.smul_mem _ (cosetRep_mem_stage n m) _

private theorem symmetrizer_mem_stage (a : R) (n : ℕ) : symmetrizer q a n ∈ stage R q n := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem (stage_mono n.le_succ ih) (descSum_mem_stage a n)

variable (χ : InfiniteTypeAHeckeAlgebra R q →ₐ[R] R) {a : R}

/-- The subalgebra of the elements `y` that `x` absorbs on the right through `χ`,
`x * y = χ y • x`. -/
private def rightEigen (x : InfiniteTypeAHeckeAlgebra R q) :
    Subalgebra R (InfiniteTypeAHeckeAlgebra R q) where
  carrier := {y | x * y = χ y • x}
  mul_mem' {y y'} hy hy' := by
    rw [Set.mem_ofPred_eq] at hy hy' ⊢
    rw [map_mul, ← mul_assoc, hy, smul_mul_assoc, hy', smul_smul]
  add_mem' {y y'} hy hy' := by
    rw [Set.mem_ofPred_eq] at hy hy' ⊢
    rw [map_add, mul_add, hy, hy', add_smul]
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

private theorem mem_rightEigen {x y : InfiniteTypeAHeckeAlgebra R q} :
    y ∈ rightEigen χ x ↔ x * y = χ y • x :=
  Iff.rfl

variable {χ}

/-- An element absorbing the generators of the stage `n` on the right absorbs the whole stage. -/
private theorem mul_eq_smul_of_mem_stage (hχ : ∀ i, χ (T q i) = a)
    {x : InfiniteTypeAHeckeAlgebra R q} {n : ℕ} (hx : ∀ i, i + 1 < n → x * T q i = a • x)
    {y : InfiniteTypeAHeckeAlgebra R q} (hy : y ∈ stage R q n) : x * y = χ y • x :=
  (mem_rightEigen χ).1 <| stage_le_iff.2
    (fun i hi ↦ (mem_rightEigen χ).2 (by rw [hχ]; exact hx i hi)) hy

/-- If `x` absorbs the generators of the stage `n` on the right, then `x * Eₙ` absorbs every
`T i`, `i < n`: term by term away from `m = i, i + 1`, and by the quadratic relation on those two
terms. -/
private theorem mul_descSum_mul_T (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra R q} (hx : ∀ i, i + 1 < n → x * T q i = a • x) {i : ℕ}
    (hi : i < n) : x * descSum q a n * T q i = a • (x * descSum q a n) := by
  have hi₀ : i ∈ range (n + 1) := mem_range.2 (by omega)
  have hi₁ : i + 1 ∈ (range (n + 1)).erase i := mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩
  -- Split a sum over `range (n + 1)` into the terms `m = i`, `m = i + 1` and the rest.
  have hsplit (g : ℕ → InfiniteTypeAHeckeAlgebra R q) : ∑ m ∈ range (n + 1), g m =
      g i + g (i + 1) + ∑ m ∈ ((range (n + 1)).erase i).erase (i + 1), g m := by
    rw [add_assoc, add_sum_erase _ _ hi₁, add_sum_erase _ _ hi₀]
  have hE : x * descSum q a n = ∑ m ∈ range (n + 1), a ^ (n - m) • (x * cosetRep q n m) := by
    rw [descSum, mul_sum]
    exact sum_congr rfl fun m _ ↦ mul_smul_comm _ _ _
  -- Away from `m = i, i + 1`, the term absorbs `T i` by commutation or the braid relation.
  have hC : ∀ m ∈ ((range (n + 1)).erase i).erase (i + 1),
      a ^ (n - m) • (x * cosetRep q n m) * T q i = a • a ^ (n - m) • (x * cosetRep q n m) :=
    fun m hm ↦ by
      simp only [mem_erase, mem_range] at hm
      rw [smul_mul_assoc, smul_comm a, mul_assoc]
      rcases lt_or_gt_of_ne hm.2.1 with h | h
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [cosetRep_mul_T_succ (by omega) (by omega), ← mul_assoc, hx j (by omega),
          smul_mul_assoc]
      · rw [cosetRep_mul_T_of_add_one_lt (by omega), ← mul_assoc, hx i (by omega),
          smul_mul_assoc]
  -- The terms `m = i, i + 1` absorb `T i` together, by the quadratic relation for `a`.
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - (i + 1), by omega⟩
  have hk' : n - (i + 1) = k := by omega
  have hpair : a ^ (n - i) • (x * cosetRep q n i) * T q i +
      a ^ (n - (i + 1)) • (x * cosetRep q n (i + 1)) * T q i =
      a • (a ^ (n - i) • (x * cosetRep q n i) +
        a ^ (n - (i + 1)) • (x * cosetRep q n (i + 1))) := by
    have h₀ : x * cosetRep q n i * T q i =
        ((q : R) - ↑q⁻¹) • (x * cosetRep q n i) + x * cosetRep q n (i + 1) := by
      rw [mul_assoc, cosetRep_mul_T_self hi, mul_add, mul_smul_comm]
    have h₁ : x * cosetRep q n (i + 1) * T q i = x * cosetRep q n i := by
      rw [mul_assoc, cosetRep_succ_mul_T hi]
    rw [smul_mul_assoc, smul_mul_assoc, h₀, h₁, hk, hk', pow_succ]
    linear_combination (norm := module) a ^ k • ha.symm • (x * cosetRep q n i)
  calc x * descSum q a n * T q i
      = ∑ m ∈ range (n + 1), a ^ (n - m) • (x * cosetRep q n m) * T q i := by rw [hE, sum_mul]
    _ = a • (a ^ (n - i) • (x * cosetRep q n i) +
          a ^ (n - (i + 1)) • (x * cosetRep q n (i + 1))) +
        ∑ m ∈ ((range (n + 1)).erase i).erase (i + 1), a • a ^ (n - m) • (x * cosetRep q n m) := by
      rw [hsplit, hpair, sum_congr rfl hC]
    _ = a • (x * descSum q a n) := by rw [← smul_sum, ← smul_add, hE, hsplit]

/-- The symmetrizer absorbs the generators of its stage on the right. -/
private theorem symmetrizer_mul_T (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1) :
    ∀ n i, i + 1 < n → symmetrizer q a n * T q i = a • symmetrizer q a n
  | 0, _, hi => absurd hi (by omega)
  | n + 1, i, hi => mul_descSum_mul_T ha (symmetrizer_mul_T ha n) (by omega)

private theorem map_descSum (hχ : ∀ i, χ (T q i) = a) (n : ℕ) :
    χ (descSum q a n) = ∑ j ∈ range (n + 1), (a ^ 2) ^ j := by
  induction n with
  | zero => simp [descSum_zero]
  | succ n ih =>
    rw [descSum_succ, map_add, map_one, map_smul, map_mul, hχ, ih, geom_sum_succ (n := n + 1),
      smul_eq_mul]
    ring

private theorem map_symmetrizer (hχ : ∀ i, χ (T q i) = a) (n : ℕ) :
    χ (symmetrizer q a n) = ∏ k ∈ range n, ∑ j ∈ range (k + 1), (a ^ 2) ^ j := by
  induction n with
  | zero => simp [symmetrizer]
  | succ n ih => rw [symmetrizer, map_mul, ih, map_descSum hχ, prod_range_succ]

/-- **The Markov trace of the symmetrizer**:
`τ (Zₙ) = ∏ k < n, (1 + a * z * [k]_(a ^ 2))`. -/
private theorem IsMarkovTrace.map_symmetrizer {z : R}
    {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R} (hτ : IsMarkovTrace z τ)
    (hχ : ∀ i, χ (T q i) = a) (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1) (n : ℕ) :
    τ (symmetrizer q a n) = ∏ k ∈ range n, (1 + a * z * ∑ j ∈ range k, (a ^ 2) ^ j) := by
  induction n with
  | zero => simp [symmetrizer, hτ.map_one]
  | succ n ih =>
    rw [prod_range_succ, ← ih, symmetrizer]
    rcases n with _ | k
    · simp [symmetrizer, descSum_zero]
    · have hZ := symmetrizer_mem_stage (q := q) a (k + 1)
      have hE := descSum_mem_stage (q := q) a k
      have hT : τ (symmetrizer q a (k + 1) * T q k * descSum q a k) =
          z * χ (descSum q a k) * τ (symmetrizer q a (k + 1)) := by
        rw [hτ.map_mul_T_mul hZ hE, hτ.map_mul_comm,
          mul_eq_smul_of_mem_stage hχ (symmetrizer_mul_T ha (k + 1)) hE, map_smul, smul_eq_mul,
          mul_assoc]
      -- `Eₖ₊₁ = 1 + a • (T k * Eₖ)` splits the trace into `τ (Zₖ₊₁)` and the Markov term.
      have hsplit : τ (symmetrizer q a (k + 1) * descSum q a (k + 1)) =
          τ (symmetrizer q a (k + 1)) +
            a * τ (symmetrizer q a (k + 1) * T q k * descSum q a k) := by
        rw [descSum_succ, mul_add, mul_one, mul_smul_comm, ← mul_assoc, map_add, map_smul,
          smul_eq_mul]
      rw [hsplit, hT, map_descSum hχ]
      ring

/-- On the stage of the first `n` strands, `τ (y * Zₙ) = χ y * τ Zₙ`. -/
private theorem IsMarkovTrace.map_mul_symmetrizer {z : R}
    {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R} (hτ : IsMarkovTrace z τ)
    (hχ : ∀ i, χ (T q i) = a) (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1) {n : ℕ}
    {y : InfiniteTypeAHeckeAlgebra R q} (hy : y ∈ stage R q n) :
    τ (y * symmetrizer q a n) = χ y * τ (symmetrizer q a n) := by
  rw [hτ.map_mul_comm, mul_eq_smul_of_mem_stage hχ (symmetrizer_mul_T ha n) hy, map_smul,
    smul_eq_mul]

/-- The trace of the adjoint square of a symmetrizer is its trace times the adjoint
of its character value, when the adjoint of the symmetrizer belongs to the same stage. -/
private theorem IsMarkovTrace.map_star_symmetrizer_mul_self
    [Star (InfiniteTypeAHeckeAlgebra R q)] [Star R] {z : R}
    {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R} (hτ : IsMarkovTrace z τ)
    (hχ : ∀ i, χ (T q i) = a) (hχs : ∀ x, χ (star x) = star (χ x))
    (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1) {n : ℕ}
    (hn : star (symmetrizer q a n) ∈ stage R q n) :
    τ (star (symmetrizer q a n) * symmetrizer q a n) =
      star (χ (symmetrizer q a n)) * τ (symmetrizer q a n) := by
  rw [hτ.map_mul_symmetrizer hχ ha hn, hχs]

end Symmetrizer

/-! ### Positivity forces the products to be nonnegative -/

section Complex

open scoped ComplexOrder

variable {q : ℂˣ} [hq : Fact (IsSelfAdjoint (q : ℂ))] {z : ℂ}

/-- If the Ocneanu trace is positive, its values on the symmetrizers of a real root `a` are
nonnegative. -/
private theorem prod_nonneg_of_ocneanuTrace_nonneg
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x))
    {χ : InfiniteTypeAHeckeAlgebra ℂ q →ₐ[ℂ] ℂ} {a : ℝ} (hχ : ∀ i, χ (T q i) = a)
    (hχs : ∀ x, χ (star x) = star (χ x)) (ha : (a : ℂ) * a = ((q : ℂ) - ↑q⁻¹) * a + 1)
    (n : ℕ) :
    0 ≤ ∏ k ∈ range n, (1 + a * z * ∑ j ∈ range k, ((a : ℂ) ^ 2) ^ j) := by
  have hτ := isMarkovTrace_ocneanuTrace (q := q) z
  have hpos : 0 < ∏ k ∈ range n, ∑ j ∈ range (k + 1), (a ^ 2) ^ j :=
    prod_pos fun k _ ↦ by
      rw [geom_sum_succ]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sq_nonneg a) (sum_nonneg fun j _ ↦ pow_nonneg (sq_nonneg a) j)) one_pos
  have hχZ : χ (symmetrizer q (a : ℂ) n) =
      ((∏ k ∈ range n, ∑ j ∈ range (k + 1), (a ^ 2) ^ j : ℝ) : ℂ) := by
    rw [map_symmetrizer hχ]
    norm_cast
  have h' := h (symmetrizer q (a : ℂ) n)
  rw [hτ.map_star_symmetrizer_mul_self hχ hχs ha
      (star_mem_stage_iff.2 (symmetrizer_mem_stage _ n)),
    hτ.map_symmetrizer hχ ha, hχZ, Complex.star_def, Complex.conj_ofReal] at h'
  exact le_of_mul_le_mul_left (by rwa [mul_zero]) (Complex.zero_lt_real.2 hpos)

end Complex

/-! ### Positivity at unit-circle parameters -/

namespace UnitCircle

open scoped ComplexOrder

variable [StarRing R] [Fact ((q : R) ∈ unitary R)] {z : R}

/-- At a unit-circle parameter, `τ (star Zₙ * Zₙ)` for the index symmetrizer `Zₙ`. -/
private theorem ocneanuTrace_star_symmetrizer_mul_self (z : R) (n : ℕ) :
    ocneanuTrace R q z (star (symmetrizer q (q : R) n) * symmetrizer q (q : R) n) =
      ∏ k ∈ range n, star (∑ j ∈ range (k + 1), ((q : R) ^ 2) ^ j) *
        (1 + q * z * ∑ j ∈ range k, ((q : R) ^ 2) ^ j) := by
  have hτ := isMarkovTrace_ocneanuTrace (q := q) z
  have ha : (q : R) * q = ((q : R) - ↑q⁻¹) * q + 1 := by simp [sub_mul]
  rw [hτ.map_star_symmetrizer_mul_self indexCharacter_T indexCharacter_star ha
      (star_mem_stage_iff.2 (symmetrizer_mem_stage _ n)),
    map_symmetrizer indexCharacter_T, hτ.map_symmetrizer indexCharacter_T ha,
    star_prod, prod_mul_distrib]

/-- **Positivity on the symmetrizers at a unit-circle parameter.** Let `q` be unitary,
`Q = q ^ 2` and `[k]_Q = ∑ j < k, Q ^ j`. If the Ocneanu trace with parameter `z` is positive for
the unit-circle involution, then the products
`∏ k < n, star [k + 1]_Q * (1 + q * z * [k]_Q)` are nonnegative. These are its values on
`star x * x` for `x` the index symmetrizer on `n` strands. -/
theorem prod_star_mul_nonneg_of_ocneanuTrace_nonneg [PartialOrder R]
    (h : ∀ x : InfiniteTypeAHeckeAlgebra R q, 0 ≤ ocneanuTrace R q z (star x * x)) (n : ℕ) :
    0 ≤ ∏ k ∈ range n, star (∑ j ∈ range (k + 1), ((q : R) ^ 2) ^ j) *
      (1 + q * z * ∑ j ∈ range k, ((q : R) ^ 2) ^ j) :=
  (h _).trans_eq (ocneanuTrace_star_symmetrizer_mul_self z n)

variable {q : ℂˣ} [Fact ((q : ℂ) ∈ unitary ℂ)] {z : ℂ}

/-- **Vanishing on the symmetrizers at a root of unity.** Let `|q| = 1`, `Q = q ^ 2` and
`[k]_Q = ∑ j < k, Q ^ j`. If the Ocneanu trace with parameter `z` is positive for the unit-circle
involution and `[n]_Q = 0` for some `n > 0`, then one of the factors `1 + q * z * [k]_Q`, `k < n`,
of the trace of the index symmetrizer on `n` strands vanishes. -/
theorem exists_one_add_mul_eq_zero_of_ocneanuTrace_nonneg
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) {n : ℕ}
    (hn : n ≠ 0) (hQ : ∑ j ∈ range n, ((q : ℂ) ^ 2) ^ j = 0) :
    ∃ k < n, 1 + q * z * ∑ j ∈ range k, ((q : ℂ) ^ 2) ^ j = 0 := by
  have ha : (q : ℂ) * q = ((q : ℂ) - ↑q⁻¹) * q + 1 := by simp [sub_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  -- The symmetrizer is a null vector, so its trace vanishes by Cauchy–Schwarz against `1`.
  have h0 : ocneanuTrace ℂ q z
      (star (symmetrizer q (q : ℂ) (m + 1)) * symmetrizer q (q : ℂ) (m + 1)) = 0 := by
    rw [ocneanuTrace_star_symmetrizer_mul_self, prod_range_succ, hQ, star_zero, zero_mul,
      mul_zero]
  let τ : StarPositiveFunctional (InfiniteTypeAHeckeAlgebra ℂ q) := ⟨ocneanuTrace ℂ q z, h⟩
  have htrace : ocneanuTrace ℂ q z (symmetrizer q (q : ℂ) (m + 1)) = 0 := by
    simpa only [τ, StarPositiveFunctional.mk_apply, star_one, one_mul] using
      (τ.apply_star_mul_self_eq_zero_iff _).mp h0 1
  rw [(isMarkovTrace_ocneanuTrace z).map_symmetrizer indexCharacter_T ha] at htrace
  obtain ⟨k, hk, hk0⟩ := prod_eq_zero_iff.1 htrace
  exact ⟨k, mem_range.1 hk, hk0⟩

end UnitCircle

/-! ### From nonnegative products to Wenzl's set -/

section Real

/-- If `1 + s * [k]_Q` and `Q ^ k - s * [k]_Q` are positive for every `k`, then `s` lies between
`0` and `Q - 1`. -/
private theorem mem_uIcc_of_forall_pos {Q s : ℝ} (hQ : 0 < Q)
    (h₁ : ∀ k, 0 < 1 + s * ∑ j ∈ range k, Q ^ j)
    (h₂ : ∀ k, 0 < Q ^ k - s * ∑ j ∈ range k, Q ^ j) :
    s ∈ Set.uIcc 0 (Q - 1) := by
  have hg := geom_sum_mul Q
  -- A sequence `A + B * t ^ k` with `0 ≤ t < 1` that is positive for every `k` has `0 ≤ A`.
  have nonneg_of_forall_pos_add_mul_pow {t A B : ℝ} (ht₀ : 0 ≤ t) (ht : t < 1)
      (h : ∀ k : ℕ, 0 < A + B * t ^ k) : 0 ≤ A := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one ht₀ ht).const_mul B).const_add A
    rw [mul_zero, add_zero] at this
    exact ge_of_tendsto' this fun k ↦ (h k).le
  rcases lt_trichotomy Q 1 with hQ1 | rfl | hQ1
  · -- For `Q < 1`, multiply by `1 - Q > 0` and let `Q ^ k → 0`.
    have hlo := nonneg_of_forall_pos_add_mul_pow hQ.le hQ1 (A := 1 - Q + s) (B := -s)
      fun k ↦ by
        have := mul_pos (h₁ k) (sub_pos.2 hQ1)
        linear_combination this - s * hg k
    have hhi := nonneg_of_forall_pos_add_mul_pow hQ.le hQ1 (A := -s) (B := 1 - Q + s)
      fun k ↦ by
        have := mul_pos (h₂ k) (sub_pos.2 hQ1)
        linear_combination this + s * hg k
    rw [Set.uIcc_of_ge (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · -- For `Q = 1`, `[k]_1 = k` and both `1 + s * k` and `1 - s * k` stay positive.
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h₁ h₂
    have hs : s = 0 := by
      by_contra hs
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / |s|)
      have hk' : 1 < |s| * k := by rwa [div_lt_iff₀' (abs_pos.2 hs)] at hk
      rcases abs_cases s with ⟨habs, -⟩ | ⟨habs, -⟩ <;> rw [habs] at hk'
      · linarith [h₂ k, mul_comm s k]
      · linarith [h₁ k, mul_comm s k]
    simp [hs]
  · -- For `Q > 1`, multiply by `(Q - 1) * Q⁻¹ ^ k > 0` and let `Q⁻¹ ^ k → 0`.
    have hQ₀ : Q ≠ 0 := hQ.ne'
    have hinv : ∀ k : ℕ, Q ^ k * Q⁻¹ ^ k = 1 := fun k ↦ by
      rw [← mul_pow, mul_inv_cancel₀ hQ₀, one_pow]
    have hlo := nonneg_of_forall_pos_add_mul_pow (inv_nonneg.2 hQ.le) (inv_lt_one_of_one_lt₀ hQ1)
      (A := s) (B := Q - 1 - s) fun k ↦ by
        have := mul_pos (mul_pos (h₁ k) (sub_pos.2 hQ1)) (pow_pos (inv_pos.2 hQ) k)
        linear_combination this + s * Q⁻¹ ^ k * hg k + s * hinv k
    have hhi := nonneg_of_forall_pos_add_mul_pow (inv_nonneg.2 hQ.le) (inv_lt_one_of_one_lt₀ hQ1)
      (A := Q - 1 - s) (B := s) fun k ↦ by
        have := mul_pos (mul_pos (h₂ k) (sub_pos.2 hQ1)) (pow_pos (inv_pos.2 hQ) k)
        linear_combination this - s * Q⁻¹ ^ k * hg k + (Q - 1 - s) * hinv k
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨hlo, by linarith⟩

/-- Multiplying the `k`-th factor `1 - s * Q⁻¹ * [k]_(Q⁻¹)` of the sign symmetrizers by
`Q ^ k > 0`, where `Q = r ^ 2`, gives `Q ^ k - s * [k]_Q`. -/
private theorem prod_pow_sub_nonneg {r s : ℝ} (hr : r ≠ 0) {n : ℕ}
    (h : 0 ≤ ∏ k ∈ range n, (1 + -(s * (-r⁻¹) ^ 2) * ∑ j ∈ range k, ((-r⁻¹) ^ 2) ^ j)) :
    0 ≤ ∏ k ∈ range n, ((r ^ 2) ^ k - s * ∑ j ∈ range k, (r ^ 2) ^ j) := by
  have hPQ : (-r⁻¹) ^ 2 * r ^ 2 = 1 := by field_simp
  have hfac : ∀ k : ℕ,
      (r ^ 2) ^ k * (1 + -(s * (-r⁻¹) ^ 2) * ∑ j ∈ range k, ((-r⁻¹) ^ 2) ^ j) =
        (r ^ 2) ^ k - s * ∑ j ∈ range k, (r ^ 2) ^ j := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : ((-r⁻¹) ^ 2 * r ^ 2) ^ (k + 1) = 1 := by rw [hPQ, one_pow]
      rw [sum_range_succ, geom_sum_succ]
      linear_combination r ^ 2 * ih - s * hpow
  rw [← prod_congr rfl fun k _ ↦ hfac k, prod_mul_distrib]
  exact mul_nonneg (prod_nonneg fun k _ ↦ by positivity) h

/-- **The real step of the necessity argument.** If the partial products of `1 + s * [k]_Q` and
of `Q ^ k - s * [k]_Q` are nonnegative, then `(1 + s) / (1 + Q)` lies in Wenzl's set. -/
private theorem mem_positiveMarkovSet_of_prod_nonneg {Q s : ℝ} (hQ : 0 < Q)
    (h₁ : ∀ n, 0 ≤ ∏ k ∈ range n, (1 + s * ∑ j ∈ range k, Q ^ j))
    (h₂ : ∀ n, 0 ≤ ∏ k ∈ range n, (Q ^ k - s * ∑ j ∈ range k, Q ^ j)) :
    (1 + s) / (1 + Q) ∈ positiveMarkovSet Q := by
  have hQ₁ : (1 + Q) ≠ 0 := by positivity
  rcases forall_pos_or_exists_eq_zero_of_prod_range_nonneg h₁ with h₁ | ⟨k, hk⟩
  · rcases forall_pos_or_exists_eq_zero_of_prod_range_nonneg h₂ with h₂ | ⟨k, hk⟩
    · -- No factor vanishes: `s ∈ [[0, Q - 1]]`, whose image under the monotone map
      -- `t ↦ (1 + t) / (1 + Q)` is the closed interval.
      have hmono : Monotone fun t : ℝ ↦ (1 + t) / (1 + Q) := fun _ _ h ↦
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have hmem := hmono.mapsTo_uIcc (mem_uIcc_of_forall_pos hQ h₁ h₂)
      simp only [add_zero, add_sub_cancel] at hmem
      exact mem_positiveMarkovSet.2 (Or.inl hmem)
    · -- `Q ^ k = s * [k]_Q`: the parameter `a_k(Q)`.
      have hS : ∑ j ∈ range k, Q ^ j ≠ 0 := fun hS ↦ by
        rw [hS, mul_zero, sub_zero] at hk
        exact (pow_pos hQ k).ne' hk
      have hk0 : k ≠ 0 := by rintro rfl; simp at hS
      refine mem_positiveMarkovSet.2 (Or.inr ⟨k, by exact_mod_cast hk0, ?_⟩)
      rw [wenzlParam_natCast, sum_range_succ, div_eq_div_iff (mul_ne_zero hQ₁ hS) hQ₁]
      linear_combination (1 + Q) * hk
  · -- `1 + s * [k]_Q = 0`: the parameter `a_(-k)(Q)`.
    obtain ⟨hk₀, hη⟩ := eq_wenzlParam_neg_of_one_add_mul_sum_eq_zero hQ₁
      ((div_eq_iff hQ₁).mp rfl |>.trans (mul_comm _ _)) hk
    exact mem_positiveMarkovSet.2 (Or.inr ⟨-(k : ℤ), by omega, hη.symm⟩)

end Real

/-! ### The necessity theorem -/

open scoped ComplexOrder in
/-- **Necessity in Wenzl's classification of the positive Markov traces at real parameters**
(Wenzl, Theorem 3.6(a), for `Q ≠ 1`; the same argument covers `Q = 1`). Let `q` be a real nonzero
parameter, `Q = q ^ 2`, and give the infinite type-A Hecke algebra over `ℂ` the involution
fixing every generator and conjugating scalars. If the Ocneanu trace with parameter `z` is
positive, `0 ≤ τ (x* x)` for every `x`, then its projection parameter
`η = (z + q⁻¹) / (q + q⁻¹)` is a real number in `TauCeti.positiveMarkovSet Q`: it lies in the
closed interval between `1 / (1 + Q)` and `Q / (1 + Q)` or equals `a_d(Q)` for an integer
`d ≠ 0`. -/
theorem exists_mem_positiveMarkovSet_of_ocneanuTrace_nonneg (q : ℂˣ)
    [hq : Fact (IsSelfAdjoint (q : ℂ))] (z : ℂ)
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    ∃ η ∈ positiveMarkovSet ((q : ℂ) ^ 2).re,
      (z + ((q⁻¹ : ℂˣ) : ℂ)) / ((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)) = η := by
  set r := (q : ℂ).re
  have hr : (q : ℂ) = r := (Complex.re_eq_ofReal_of_isSelfAdjoint hq.out).1 rfl
  have hr₀ : r ≠ 0 := fun h ↦ q.ne_zero (by rw [hr, h, Complex.ofReal_zero])
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr₀
  have hqinv : ((q⁻¹ : ℂˣ) : ℂ) = (r : ℂ)⁻¹ := by rw [Units.val_inv_eq_inv_val, hr]
  -- The traces of the index symmetrizers (`a = q`) and of the sign symmetrizers (`a = -q⁻¹`).
  have hA := prod_nonneg_of_ocneanuTrace_nonneg h (a := r) (χ := indexCharacter ℂ q)
    (fun i ↦ by rw [indexCharacter_T, hr]) indexCharacter_star
    (by rw [hqinv, hr]; field_simp; ring)
  have hB := prod_nonneg_of_ocneanuTrace_nonneg h (a := -r⁻¹) (χ := signCharacter ℂ q)
    (fun i ↦ by rw [signCharacter_T, hqinv]; push_cast; ring) signCharacter_star
    (by rw [hqinv, hr]; push_cast; field_simp; ring)
  -- The first factor beyond the trivial one shows that `s = q * z` is real.
  have hs : (r : ℂ) * z = ((r : ℂ) * z).re := by
    have h2 : 0 ≤ 1 + (r : ℂ) * z := by simpa [prod_range_succ] using hA 2
    have him := (Complex.nonneg_iff.1 h2).2
    rw [Complex.add_im, Complex.one_im, zero_add] at him
    exact Complex.ext (by simp) (by simp [← him])
  set sr := ((r : ℂ) * z).re
  have h₁ : ∀ n, 0 ≤ ∏ k ∈ range n, (1 + sr * ∑ j ∈ range k, (r ^ 2) ^ j) := fun n ↦ by
    have := hA n
    simp only [hs] at this
    exact Complex.zero_le_real.1 (by push_cast; exact this)
  have hz : ((-r⁻¹ : ℝ) : ℂ) * z = ((-(sr * (-r⁻¹) ^ 2) : ℝ) : ℂ) := by
    push_cast
    rw [← hs]
    field_simp
  have h₂ : ∀ n, 0 ≤ ∏ k ∈ range n, ((r ^ 2) ^ k - sr * ∑ j ∈ range k, (r ^ 2) ^ j) :=
    fun n ↦ prod_pow_sub_nonneg hr₀ <| by
      have := hB n
      simp only [hz] at this
      exact Complex.zero_le_real.1 (by exact_mod_cast this)
  refine ⟨(1 + sr) / (1 + r ^ 2), ?_, ?_⟩
  · rw [hr, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact mem_positiveMarkovSet_of_prod_nonneg (by positivity) h₁ h₂
  · rw [q.add_val_inv_div_add_val_inv z, hr]
    push_cast
    rw [hs]

end InfiniteTypeAHeckeAlgebra

end TauCeti
