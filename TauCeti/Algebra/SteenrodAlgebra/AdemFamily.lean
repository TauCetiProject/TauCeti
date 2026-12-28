/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Binomial
public import TauCeti.Algebra.DirectSum.Internal
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Module.ZMod.Sign
import TauCeti.Algebra.Ring.Parity
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.PowerSeries.Binomial.Basic

/-!
# Families satisfying the Adem relations

Let `p` be a prime. A family `a i j` of elements of an abelian group, indexed by pairs of natural
numbers, is an *Adem family* for `p` if

`a i j = ∑_{c ≤ i / p} (-1)^(i + c) ((p - 1) (j - c) - 1 choose i - p c) a (i + j - c) c`

for `i < p j`. These are the relations satisfied by the products `P^i P^j` of two Steenrod reduced
powers and, for `p = 2`, by the products `Sq^i Sq^j` of two Steenrod squares. At an odd prime the
other Adem relations, which express `P^i β P^j`, say that the family
`P^(i + 1) β P^j - β P^(i + 1) P^j` is an Adem family as well
(`TauCeti.IsAdemFamily.succ_sub_succ_iff`).

This file proves five facts about Adem families in an `𝔽_p`-vector space. The two identities and the
two statements on the Cartan formula are used to construct modules over the Steenrod algebra. The
statement on the coefficients of polynomials gives the Adem relations for the reduced powers in the
dual of the Milnor Hopf algebra.

* In each degree `n` an Adem family satisfies, for every integer `r` and every natural number `s`,
  the identity
  `∑_{k + l = n} (-1)^l (r - (p - 1) l choose s - k) a k l =
    ∑_{k + l = n} (-1)^k (r - (p - 1) l choose s - p l) a k l`
  (`TauCeti.IsAdemFamily.sum_antidiagonal_choose_smul_eq`). The binomial coefficients have integral
  upper argument, and vanish for negative lower argument. The Adem relation for `i < p j` is the
  case `n = i + j`, `s = i`, `r = (p - 1) j - 1`.
* The analogous identity for the other Adem relations: if `a` and `b` are families in the place of
  `β P^k P^l` and `P^k β P^l`, then in each degree `n`, for every integer `r` and every natural
  number `s`,
  `∑_{k + l = n} (-1)^k (r - (p - 1) l choose s - p l) b k l +
      ∑_{k + l = n} (-1)^l (r - (p - 1) l choose s + 1 - k) b k l =
    ∑_{k + l = n} (-1)^l (r + 1 - (p - 1) l choose s + 1 - k) a k l`
  (`TauCeti.IsAdemFamily.sum_antidiagonal_choose_smul_add_eq`).
* The coefficients of a polynomial in `x + y` and `x ^ p * y` form an Adem family
  (`TauCeti.isAdemFamily_coeff_coeff_of_mem_adjoin`).
* Bilinear maps, with the Cartan formula, combine two Adem families to an Adem family
  (`TauCeti.isAdemFamily_sum_antidiagonal_map₂`).
* The families obtained from Adem families by the Cartan formula, with the operations
  `P^i y^q = (q choose i) y^(q + (p - 1) i)` on the powers of a class `y` in the other factor, are
  Adem families (`TauCeti.isAdemFamily_sum_antidiagonal_choose_mul_choose_smul`). Negative `q` are
  allowed. For `p = 2` the class `y` has degree one, and for odd `p` it has degree two.

## The proof

The second identity follows from the first one, applied to `a` and to `b - a`, by Pascal's rule. By
linear functionals the first identity and the statement on bilinear maps `M × N → L` reduce to
families with values in `𝔽_p`; for the latter, the functionals are the coordinates of `M ⊗ N` in a
basis. The proof characterizes the Adem families `a` among these by a symmetry of the polynomials
`∑_{k + l = n} a k l x ^ k y ^ l`: their value depends only on `x + y` and `x ^ p * y`. This is a
form of the description of the Adem relations by Bullett and Macdonald, and contains the statement
on the coefficients of polynomials. The first identity compares the values of the polynomial at
`(X, -(1 + X) ^ (1 - p))` and `(-1, X ^ p * (1 + X) ^ (1 - p))`, and the statement on bilinear maps
holds because the symmetry is inherited by products. The statement on powers of a class is the case
of the scalar multiplication `𝔽_p × M → M`, with the families of the binomial coefficients in the
first factor.

## References

* S. R. Bullett and I. G. Macdonald, *On the Adem relations*, Topology 21 (1982), 329–332.
-/

public section

namespace TauCeti

open Finset PowerSeries
open scoped TensorProduct

/-- A family `a i j` is an *Adem family* for `p` if it satisfies the Adem relations of the reduced
powers modulo `p`, with `a i j` in the place of `P^i P^j`. -/
def IsAdemFamily (p : ℕ) {M : Type*} [AddCommGroup M] (a : ℕ → ℕ → M) : Prop :=
  ∀ i j, i < p * j →
    a i j = ∑ c ∈ range (i / p + 1),
      ((-1 : ℤ) ^ (i + c) * ((p - 1) * (j - c) - 1).choose (i - p * c)) • a (i + j - c) c

/-- The defining relations of an Adem family. -/
theorem isAdemFamily_iff {p : ℕ} {M : Type*} [AddCommGroup M] {a : ℕ → ℕ → M} :
    IsAdemFamily p a ↔ ∀ i j, i < p * j →
      a i j = ∑ c ∈ range (i / p + 1),
        ((-1 : ℤ) ^ (i + c) * ((p - 1) * (j - c) - 1).choose (i - p * c)) • a (i + j - c) c :=
  Iff.rfl

/-- In a group killed by `2` the signs in the Adem relations for `p = 2` can be omitted. -/
theorem isAdemFamily_two_iff {M : Type*} [AddCommGroup M] (hM : ∀ x : M, 2 • x = 0)
    {a : ℕ → ℕ → M} :
    IsAdemFamily 2 a ↔ ∀ i j, i < 2 * j →
      a i j = ∑ c ∈ range (i / 2 + 1), (j - c - 1).choose (i - 2 * c) • a (i + j - c) c := by
  let _ : Module (ZMod 2) M := AddCommGroup.zmodModule hM
  simp only [isAdemFamily_iff, mul_smul, ZModModule.neg_one_pow_zsmul, natCast_zsmul,
    Nat.reduceSub, one_mul]

namespace IsAdemFamily

variable {p : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N] {a b : ℕ → ℕ → M}

/-- Additive maps preserve Adem families. -/
theorem map (ha : IsAdemFamily p a) (f : M →+ N) : IsAdemFamily p fun i j ↦ f (a i j) :=
  fun i j hij ↦ by simp only [ha i j hij, map_sum, map_zsmul]

/-- The sum of two Adem families is an Adem family. -/
theorem add (ha : IsAdemFamily p a) (hb : IsAdemFamily p b) :
    IsAdemFamily p fun i j ↦ a i j + b i j := fun i j hij ↦ by
  simp only [ha i j hij, hb i j hij, smul_add, sum_add_distrib]

/-- The difference of two Adem families is an Adem family. -/
theorem sub (ha : IsAdemFamily p a) (hb : IsAdemFamily p b) :
    IsAdemFamily p fun i j ↦ a i j - b i j := fun i j hij ↦ by
  simp only [ha i j hij, hb i j hij, smul_sub, sum_sub_distrib]

/-- A family of linear maps is an Adem family if its values at every point form one. -/
theorem of_forall_apply {R : Type*} [Semiring R] [Module R M] [Module R N]
    {f : ℕ → ℕ → M →ₗ[R] N} (hf : ∀ x, IsAdemFamily p fun i j ↦ f i j x) : IsAdemFamily p f :=
  fun i j hij ↦ LinearMap.ext fun x ↦ by
    simp only [hf x i j hij, LinearMap.sum_apply, LinearMap.smul_apply]

/-- A family is an Adem family if its image under an injective additive map is one. -/
theorem of_map_injective {a : ℕ → ℕ → M} {f : M →+ N} (hf : Function.Injective f)
    (h : IsAdemFamily p fun i j ↦ f (a i j)) : IsAdemFamily p a :=
  fun i j hij ↦ hf <| by simpa only [map_sum, map_zsmul] using h i j hij

/-- **Homogeneous Adem relations.** Let `a i j` be elements of an external direct sum `⨁ d, ℳ d` of
submodules of `M`, homogeneous of a degree which only depends on `i + j`. Then `a` is an Adem family
if its image in `M` is one, although `⨁ d, ℳ d → M` need not be injective. -/
theorem of_mem_summand {R ι : Type*} [Ring R] [Module R M] [DecidableEq ι] {ℳ : ι → Submodule R M}
    {deg : ℕ → ι} {a : ℕ → ℕ → DirectSum ι fun d ↦ ℳ d}
    (hmem : ∀ i j, a i j ∈ DirectSum.summand R (fun d ↦ ℳ d) (deg (i + j)))
    (ha : IsAdemFamily p fun i j ↦ DirectSum.coeLinearMap ℳ (a i j)) : IsAdemFamily p a :=
  fun i j hij ↦ by
    -- Both sides of the relation are homogeneous of the same degree.
    obtain ⟨x, hx⟩ := DirectSum.mem_summand.1 <| sum_mem (t := range (i / p + 1))
      (f := fun c ↦ ((-1 : ℤ) ^ (i + c) * ((p - 1) * (j - c) - 1).choose (i - p * c)) •
        a (i + j - c) c)
      fun c hc ↦ zsmul_mem (by
        have := Nat.div_le_self i p
        rw [mem_range] at hc
        simpa only [show i + j - c + c = i + j by lia] using hmem (i + j - c) c) _
    rw [← hx]
    refine DirectSum.eq_of_mem_summand_of_coeLinearMap_eq ℳ (hmem i j) ?_
    rw [← DirectSum.coeLinearMap_of ℳ, hx]
    simpa only [map_sum, map_zsmul] using ha i j hij

/-- A family of functions is an Adem family if its values at every point form one. -/
theorem pi {ι : Type*} {f : ℕ → ℕ → ι → M} (hf : ∀ x, IsAdemFamily p fun i j ↦ f i j x) :
    IsAdemFamily p f :=
  fun i j hij ↦ funext fun x ↦ by simp only [hf x i j hij, Finset.sum_apply, Pi.smul_apply]

end IsAdemFamily

/-- The family with the value `1` at `(0, 0)` and `0` elsewhere is an Adem family. It is the family
of products of the values of the augmentation of a Steenrod algebra. -/
theorem isAdemFamily_ite_mul_ite (p : ℕ) (R : Type*) [NonAssocRing R] :
    IsAdemFamily p fun i j ↦ (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0 : R) :=
  fun i j h ↦ by
    have hj : j ≠ 0 := by rintro rfl; simp at h
    simp only [hj, ite_false, mul_zero]
    refine (sum_eq_zero fun c hc ↦ ?_).symm
    have := Nat.div_le_self i p
    rw [mem_range] at hc
    simp [show i + j - c ≠ 0 by lia]

variable {p : ℕ}

/-- Pascal's rule for the coefficients of the Adem relations, summed over the relation: the
difference of the coefficients `((p - 1) (j - c) choose i + 1 - p c)` and
`((p - 1) (j - c) - 1 choose i - p c)` gives back the element `a (i + 1) j`. -/
private theorem IsAdemFamily.eq_sum_add_sum {p : ℕ} [hp : Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] {a : ℕ → ℕ → M} (ha : IsAdemFamily p a) {i j : ℕ}
    (hij : i < p * j) :
    a (i + 1) j = ∑ c ∈ range ((i + 1) / p + 1), ((-1 : ℤ) ^ (i + 1 + c) *
        ((p - 1) * (j - c)).choose (i + 1 - p * c)) • a (i + 1 + j - c) c +
      ∑ c ∈ range (i / p + 1), ((-1 : ℤ) ^ (i + c) *
        ((p - 1) * (j - c) - 1).choose (i - p * c)) • a (i + 1 + j - c) c := by
  have hp0 := hp.out.pos
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; lia
  have hle (n c : ℕ) : c ∈ range (n / p + 1) ↔ p * c ≤ n := by
    rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp0, mul_comm]
  have hsub : range (i / p + 1) ⊆ range ((i + 1) / p + 1) := fun c hc ↦
    (hle _ _).2 (((hle _ _).1 hc).trans i.le_succ)
  rw [sum_subset_zero_on_sdiff (g := fun c ↦ if p * c ≤ i then ((-1 : ℤ) ^ (i + c) *
      ((p - 1) * (j - c) - 1).choose (i - p * c)) • a (i + 1 + j - c) c else 0) hsub
    (fun c hc ↦ ite_eq_right fun h ↦ (mem_sdiff.1 hc).2 ((hle _ _).2 h))
    (fun c hc ↦ (ite_eq_left ((hle _ _).1 hc)).symm), ← sum_add_distrib]
  have hterm (c : ℕ) (hc : c < j) (hci : p * c ≤ i + 1) : ((-1 : ℤ) ^ (i + 1 + c) *
      ((p - 1) * (j - c)).choose (i + 1 - p * c)) • a (i + 1 + j - c) c +
        (if p * c ≤ i then ((-1 : ℤ) ^ (i + c) *
          ((p - 1) * (j - c) - 1).choose (i - p * c)) • a (i + 1 + j - c) c else 0) =
      ((-1 : ℤ) ^ (i + 1 + c) *
        ((p - 1) * (j - c) - 1).choose (i + 1 - p * c)) • a (i + 1 + j - c) c := by
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hp1 (Nat.sub_pos_of_lt hc)).ne'
    rw [hN, Nat.succ_sub_one]
    split_ifs with h
    · rw [Nat.succ_sub h, Nat.succ_eq_add_one, Nat.choose_succ_succ', ← add_smul]
      congr 1
      push_cast
      ring
    · simp [show i + 1 - p * c = 0 by lia]
  obtain hlt | heq := Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hij)
  · rw [ha (i + 1) j hlt]
    refine sum_congr rfl fun c hc ↦ (hterm c ?_ ((hle _ _).1 hc)).symm
    exact Nat.lt_of_mul_lt_mul_left (((hle _ _).1 hc).trans_lt hlt)
  · rw [Nat.succ_eq_add_one] at heq
    rw [sum_eq_single j]
    · rw [ite_eq_right (by lia), heq, ← Int.cast_smul_eq_zsmul (ZMod p)]
      simp [pow_add, pow_mul, ← mul_pow, neg_one_pow_char]
    · intro c hc hcj
      have hc' : c < j := lt_of_le_of_ne (Nat.le_of_mul_le_mul_left
        (heq ▸ (hle _ _).1 hc) hp0) hcj
      rw [hterm c hc' ((hle _ _).1 hc), heq, ← Nat.mul_sub, Nat.choose_eq_zero_of_lt]
      · simp
      · have := Nat.mul_le_mul_right (j - c) (Nat.sub_le p 1)
        have := Nat.mul_pos hp1 (Nat.sub_pos_of_lt hc')
        lia
    · exact fun h ↦ absurd ((hle _ _).2 heq.ge) h

/-- **The Adem relations for `P^i β P^j`.** Let `a` be an Adem family in an `𝔽_p`-vector space and
let `b` be any family, in the place of `β P^i P^j` and `P^i β P^j`. The differences
`b (i + 1) j - a (i + 1) j` form an Adem family if and only if `b` satisfies the usual form of the
second Adem relation, which expresses `P^(i + 1) β P^j` for `i + 1 ≤ p j`. -/
theorem IsAdemFamily.succ_sub_succ_iff {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] {a : ℕ → ℕ → M} (ha : IsAdemFamily p a) (b : ℕ → ℕ → M) :
    IsAdemFamily p (fun i j ↦ b (i + 1) j - a (i + 1) j) ↔ ∀ i j, i < p * j →
      b (i + 1) j = ∑ c ∈ range ((i + 1) / p + 1), ((-1 : ℤ) ^ (i + 1 + c) *
          ((p - 1) * (j - c)).choose (i + 1 - p * c)) • a (i + 1 + j - c) c +
        ∑ c ∈ range (i / p + 1), ((-1 : ℤ) ^ (i + c) *
          ((p - 1) * (j - c) - 1).choose (i - p * c)) • b (i + 1 + j - c) c := by
  refine forall₃_congr fun i j hij ↦ ?_
  have hsum : ∑ c ∈ range (i / p + 1), ((-1 : ℤ) ^ (i + c) *
      ((p - 1) * (j - c) - 1).choose (i - p * c)) • (b (i + j - c + 1) c - a (i + j - c + 1) c) =
      ∑ c ∈ range (i / p + 1), ((-1 : ℤ) ^ (i + c) *
        ((p - 1) * (j - c) - 1).choose (i - p * c)) • b (i + 1 + j - c) c -
      ∑ c ∈ range (i / p + 1), ((-1 : ℤ) ^ (i + c) *
        ((p - 1) * (j - c) - 1).choose (i - p * c)) • a (i + 1 + j - c) c := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c hc ↦ ?_
    have := Nat.div_le_self i p
    rw [mem_range] at hc
    rw [show i + j - c + 1 = i + 1 + j - c by lia, smul_sub]
  rw [hsum, sub_eq_iff_eq_add, ha.eq_sum_add_sum hij]
  exact Eq.congr_right (by abel)

/-- The value at `(x, y)` of the homogeneous part of degree `n` of `∑ a k l x ^ k y ^ l`. -/
private noncomputable def degreeEval (a : ℕ → ℕ → ZMod p) (n : ℕ) (x y : (ZMod p)⟦X⟧) :
    (ZMod p)⟦X⟧ :=
  ∑ kl ∈ antidiagonal n, a kl.1 kl.2 • (x ^ kl.1 * y ^ kl.2)

/-- The homogeneous part of degree `n` of `∑ a k l x ^ k y ^ l` depends only on `x + y` and
`x ^ p * y`. It is enough to test this on power series over `𝔽_p`. -/
private def IsDicksonInvariant (a : ℕ → ℕ → ZMod p) (n : ℕ) : Prop :=
  ∀ x y x' y' : (ZMod p)⟦X⟧, x + y = x' + y' → x ^ p * y = x' ^ p * y' →
    degreeEval a n x y = degreeEval a n x' y'

private theorem degreeEval_eq_zero {a : ℕ → ℕ → ZMod p} {n : ℕ}
    (h : ∀ k l, k + l = n → a k l = 0) (x y : (ZMod p)⟦X⟧) : degreeEval a n x y = 0 :=
  sum_eq_zero fun kl hkl ↦ by rw [h _ _ (mem_antidiagonal.1 hkl), zero_smul]

private theorem degreeEval_add (a b : ℕ → ℕ → ZMod p) (n : ℕ) (x y : (ZMod p)⟦X⟧) :
    degreeEval (fun i j ↦ a i j + b i j) n x y = degreeEval a n x y + degreeEval b n x y := by
  simp only [degreeEval, add_smul, sum_add_distrib]

private theorem degreeEval_sub (a b : ℕ → ℕ → ZMod p) (n : ℕ) (x y : (ZMod p)⟦X⟧) :
    degreeEval (fun i j ↦ a i j - b i j) n x y = degreeEval a n x y - degreeEval b n x y := by
  simp only [degreeEval, sub_smul, sum_sub_distrib]

/-- The coefficients of `x ^ c * y ^ d * ∑ a k l x ^ k y ^ l`. -/
private def shift (c d : ℕ) (a : ℕ → ℕ → ZMod p) (k l : ℕ) : ZMod p :=
  if c ≤ k ∧ d ≤ l then a (k - c) (l - d) else 0

private theorem degreeEval_shift (c d : ℕ) (a : ℕ → ℕ → ZMod p) (n : ℕ) (x y : (ZMod p)⟦X⟧) :
    degreeEval (shift c d a) (n + (c + d)) x y = x ^ c * y ^ d * degreeEval a n x y := by
  rw [degreeEval, degreeEval, mul_sum]
  symm
  refine sum_of_injOn (fun kl ↦ (kl.1 + c, kl.2 + d)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    simpa using h
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_antidiagonal] at h ⊢
    lia
  · rintro ⟨k, l⟩ h h'
    rw [mem_antidiagonal] at h
    dsimp only at h ⊢
    rw [shift, ite_eq_right, zero_smul]
    rintro ⟨h₁, h₂⟩
    exact h' ⟨(k - c, l - d), by simp only [mem_coe, mem_antidiagonal]; lia,
      by simp only [Prod.mk.injEq]; lia⟩
  · rintro ⟨k, l⟩ -
    simp only [shift, Nat.le_add_left, and_self, ite_true, Nat.add_sub_cancel, mul_smul_comm]
    ring_nf

private theorem degreeEval_shift_of_lt {c d n : ℕ} (h : n < c + d) (a : ℕ → ℕ → ZMod p)
    (x y : (ZMod p)⟦X⟧) : degreeEval (shift c d a) n x y = 0 :=
  degreeEval_eq_zero (fun k l hkl ↦ ite_eq_right (by lia)) x y

/-- The coefficient of `x ^ k * y ^ l` in `(x + y) ^ m * (x ^ p * y) ^ q`. -/
private def dickson (p m q : ℕ) : ℕ → ℕ → ZMod p :=
  shift (p * q) q fun k l ↦ if k + l = m then (m.choose k : ZMod p) else 0

private theorem isDicksonInvariant_dickson (m q n : ℕ) :
    IsDicksonInvariant (dickson p m q) n := by
  intro x y x' y' h₁ h₂
  obtain hn | ⟨n, rfl⟩ : n < p * q + q ∨ ∃ n', n = n' + (p * q + q) :=
    (lt_or_ge n (p * q + q)).imp_right fun h ↦ ⟨n - (p * q + q), by lia⟩
  · rw [dickson, degreeEval_shift_of_lt hn, degreeEval_shift_of_lt hn]
  by_cases hm : n = m
  · subst hm
    have h (x y : (ZMod p)⟦X⟧) : degreeEval (fun k l ↦ if k + l = n then (n.choose k : ZMod p)
        else 0) n x y = (x + y) ^ n := by
      rw [(Commute.all x y).add_pow', degreeEval]
      refine sum_congr rfl fun kl hkl ↦ ?_
      rw [ite_eq_left (mem_antidiagonal.1 hkl), Nat.cast_smul_eq_nsmul]
    rw [dickson, degreeEval_shift, degreeEval_shift, h, h, h₁, pow_mul, pow_mul, ← mul_pow,
      ← mul_pow, h₂]
  · rw [dickson, degreeEval_shift, degreeEval_shift,
      degreeEval_eq_zero fun k l hkl ↦ ite_eq_right (by lia),
      degreeEval_eq_zero fun k l hkl ↦ ite_eq_right (by lia), mul_zero, mul_zero]

/-- The value at `(x, y)` of the homogeneous part of degree `n` of a polynomial `g` is the
coefficient of `T ^ n` in `g(x T, y T)`. -/
private theorem degreeEval_coeff_coeff (x y : (ZMod p)⟦X⟧) (n : ℕ)
    (g : Polynomial (Polynomial (ZMod p))) :
    degreeEval (fun k l ↦ (g.coeff k).coeff l) n x y =
      (Polynomial.aevalAeval (Polynomial.C y * Polynomial.X) (Polynomial.C x * Polynomial.X)
        g).coeff n := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ =>
    simp only [Polynomial.coeff_add, degreeEval_add, map_add, h₁, h₂]
  | monomial k g =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, Polynomial.coeff_add, degreeEval_add, h₁, h₂]
    | monomial l a =>
      have h : Polynomial.aevalAeval (Polynomial.C y * Polynomial.X)
          (Polynomial.C x * Polynomial.X) (Polynomial.monomial k (Polynomial.monomial l a)) =
          Polynomial.C (a • (x ^ k * y ^ l)) * Polynomial.X ^ (k + l) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalAeval_C,
          Polynomial.aevalAeval_Y, Polynomial.aeval_monomial]
        simp only [mul_pow, Algebra.smul_def, map_mul, map_pow, Polynomial.algebraMap_apply]
        ring
      rw [h, Polynomial.coeff_C_mul_X_pow, degreeEval]
      simp only [Polynomial.coeff_monomial]
      split_ifs with hn
      · rw [sum_eq_single (k, l)]
        · simp
        · rintro ⟨k', l'⟩ _ hne
          by_cases hk : k = k'
          · have hl : l ≠ l' := fun hl ↦ hne (by rw [hk, hl])
            simp [hk, Polynomial.coeff_monomial, hl]
          · simp [hk]
        · simp [hn]
      · refine sum_eq_zero fun kl hkl ↦ ?_
        rw [mem_antidiagonal] at hkl
        by_cases hk : k = kl.1
        · have hl : l ≠ kl.2 := by lia
          simp [hk, Polynomial.coeff_monomial, hl]
        · simp [hk]

variable [hp : Fact p.Prime]

/-- The binomial identity satisfied by an invariant family: compare the coefficients of `X ^ s` in
`(1 + X) ^ r` times the values at `(X, -(1 + X) ^ (1 - p))` and
`(-1, X ^ p * (1 + X) ^ (1 - p))`. -/
private theorem IsDicksonInvariant.sum_antidiagonal_choose_smul_eq {a : ℕ → ℕ → ZMod p} {n : ℕ}
    (ha : IsDicksonInvariant a n) (r : ℤ) (s : ℕ) :
    ∑ kl ∈ antidiagonal n, (if kl.1 ≤ s then
        (-1) ^ kl.2 * Ring.choose (r - (p - 1) * kl.2) (s - kl.1) else 0) • a kl.1 kl.2 =
      ∑ kl ∈ antidiagonal n, (if p * kl.2 ≤ s then
        (-1) ^ kl.1 * Ring.choose (r - (p - 1) * kl.2) (s - p * kl.2) else 0) • a kl.1 kl.2 := by
  have : CharP (ZMod p)⟦X⟧ p := charP_of_injective_ringHom C_injective p
  set u : (ZMod p)⟦X⟧ := binomialSeries (ZMod p) (1 - p : ℤ) with hu
  have hu1 : u * (1 + X ^ p) = 1 + X := by
    have h := binomialSeries_nat (A := ZMod p) (R := ℤ) p
    rw [add_pow_char, one_pow] at h
    rw [← h, hu, ← binomialSeries_add, sub_add_cancel, binomialSeries_one]
  have hpow (l : ℕ) : binomialSeries (ZMod p) r * u ^ l =
      binomialSeries (ZMod p) (r - (p - 1) * l : ℤ) := by
    rw [hu, ← binomialPow_one_add_X (1 - p : ℤ), pow_binomialPow (by simp), binomialPow_one_add_X,
      ← binomialSeries_add, nsmul_eq_mul]
    congr 1
    ring
  have key := congrArg (fun f ↦ coeff s (binomialSeries (ZMod p) r * f))
    (ha X (-u) (-1) (X ^ p * u) (by linear_combination -hu1)
      (by rw [neg_one_pow_char]; ring))
  have hterm (e l m : ℕ) (b : ZMod p) : coeff s (binomialSeries (ZMod p) r *
      (b • ((-1) ^ e * (X ^ m * u ^ l)))) = (if m ≤ s then
        (-1) ^ e * Ring.choose (r - (p - 1) * l) (s - m) else 0 : ℤ) • b := by
    have he : ((-1) ^ e : (ZMod p)⟦X⟧) = C ((-1) ^ e) := by simp
    rw [mul_smul_comm, coeff_smul, mul_left_comm, he, coeff_C_mul, mul_left_comm, hpow, mul_comm,
      coeff_X_pow_mul']
    split_ifs <;> simp [mul_comm]
  simp only [degreeEval, mul_sum, map_sum] at key
  convert key using 2 with kl _ kl _
  · rw [neg_pow u, mul_left_comm, hterm]
  · rw [mul_pow, ← pow_mul, hterm]

/-- The coefficients of the Adem relations as binomial coefficients with integral upper argument. -/
private theorem neg_one_pow_mul_ringChoose {q c j : ℕ} (hq : 0 < q) (hcj : c < j) (i m : ℕ) :
    (-1 : ℤ) ^ j * ((-1) ^ (i + j - c) * Ring.choose (q * j - 1 - q * c : ℤ) m) =
      (-1) ^ (i + c) * (q * (j - c) - 1).choose m := by
  have hr : (q * j - 1 - q * c : ℤ) = (q * (j - c) - 1 : ℕ) := by
    rw [Nat.cast_sub (Nat.mul_pos hq (Nat.sub_pos_of_lt hcj)), Nat.cast_mul, Nat.cast_sub hcj.le]
    push_cast
    ring
  rw [hr, Ring.choose_natCast, ← mul_assoc, ← pow_add,
    show j + (i + j - c) = i + c + 2 * (j - c) by lia, pow_add _ (i + c), pow_mul]
  simp

/-- Invariant families are Adem families: this is the case `s = i`, `r = (p - 1) * j - 1` of
`IsDicksonInvariant.sum_antidiagonal_choose_smul_eq`. -/
private theorem isAdemFamily_of_isDicksonInvariant {a : ℕ → ℕ → ZMod p}
    (ha : ∀ n, IsDicksonInvariant a n) : IsAdemFamily p a := by
  intro i j hij
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; lia⟩
  have hq' : (p - 1 : ℤ) = q := by simp [hq]
  have hq0 : 0 < q := by have := hp.out.two_le; lia
  have key := (ha (i + j)).sum_antidiagonal_choose_smul_eq (q * j - 1) i
  rw [hq', sum_eq_single (i, j)] at key
  · simp only [le_refl, ite_true, Nat.sub_self, Ring.choose_zero_right, mul_one] at key
    rw [show a i j = ((-1 : ℤ) ^ j * (-1) ^ j) • a i j by
      rw [neg_one_pow_mul_neg_one_pow, one_smul], mul_smul, key, smul_sum]
    symm
    refine sum_of_injOn (fun c ↦ (i + j - c, c)) ?_ ?_ ?_ ?_
    · rintro c - d - h
      exact congrArg Prod.snd h
    · intro c hc
      have := Nat.div_le_self i p
      simp only [mem_coe, mem_range, mem_antidiagonal] at hc ⊢
      lia
    · rintro ⟨k, l⟩ h h'
      rw [mem_antidiagonal] at h
      rw [ite_eq_right, zero_smul, smul_zero]
      intro hl
      have hl' : l ≤ i / p := (Nat.le_div_iff_mul_le hp.out.pos).2 (by rwa [mul_comm])
      exact h' ⟨l, mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le hl')),
        by simp only [Prod.mk.injEq]; lia⟩
    · intro c hc
      have hc' : p * c ≤ i := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hp.out.pos).1 (Nat.lt_succ_iff.1 (mem_range.1 hc))
      have hcj : c < j := Nat.lt_of_mul_lt_mul_left (hc'.trans_lt hij)
      rw [ite_eq_left hc', smul_smul, neg_one_pow_mul_ringChoose hq0 hcj,
        show p - 1 = q by lia]
  · rintro ⟨k, l⟩ h hne
    rw [mem_antidiagonal] at h
    dsimp only at h ⊢
    split_ifs with hk
    · have hk' : i - k ≠ 0 := fun h0 ↦ hne (by simp only [Prod.mk.injEq]; lia)
      have hl : (l : ℤ) = j + (i - k : ℕ) := by lia
      have hd := (Ring.natCast_dvd_choose_neg_natCast_sub_one (R := ℤ) q hk').mul_left ((-1) ^ l)
      rw [show (q * j - 1 - q * l : ℤ) = -((q * (i - k) : ℕ) : ℤ) - 1 by rw [hl]; push_cast; ring,
        ← Int.cast_smul_eq_zsmul (ZMod p), (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2
          (by rwa [hq]), zero_smul]
    · exact zero_smul _ _
  · intro h
    exact (h (by simp)).elim

/-- **Dickson invariants give Adem families**: the coefficients of a polynomial in `x + y` and
`x ^ p * y` form an Adem family, where `a k l` is the coefficient of `x ^ k * y ^ l`. Polynomials in
`x` and `y` are regarded as polynomials in `x` whose coefficients are polynomials in `y`. -/
theorem isAdemFamily_coeff_coeff_of_mem_adjoin {f : Polynomial (Polynomial (ZMod p))}
    (hf : f ∈ Algebra.adjoin (ZMod p)
      {Polynomial.X + Polynomial.C Polynomial.X, Polynomial.X ^ p * Polynomial.C Polynomial.X}) :
    IsAdemFamily p fun k l ↦ (f.coeff k).coeff l := by
  refine isAdemFamily_of_isDicksonInvariant fun n x y x' y' h₁ h₂ ↦ ?_
  rw [degreeEval_coeff_coeff, degreeEval_coeff_coeff]
  refine congrArg (fun g ↦ g.coeff n)
    (AlgHom.adjoin_le_equalizer
      (Polynomial.aevalAeval (Polynomial.C y * Polynomial.X) (Polynomial.C x * Polynomial.X))
      (Polynomial.aevalAeval (Polynomial.C y' * Polynomial.X) (Polynomial.C x' * Polynomial.X))
      ?_ hf)
  rintro _ (rfl | rfl)
  · rw [map_add, map_add, Polynomial.aevalAeval_X, Polynomial.aevalAeval_Y,
      Polynomial.aevalAeval_X, Polynomial.aevalAeval_Y, ← add_mul, ← add_mul, ← map_add,
      ← map_add, h₁]
  · have h := congrArg (fun z ↦ Polynomial.C z * Polynomial.X ^ (p + 1)) h₂
    simp only [map_mul, map_pow] at h
    simp only [map_mul, map_pow, Polynomial.aevalAeval_X, Polynomial.aevalAeval_Y]
    linear_combination h

private theorem isAdemFamily_dickson (m q : ℕ) : IsAdemFamily p (dickson p m q) :=
  isAdemFamily_of_isDicksonInvariant (isDicksonInvariant_dickson m q)

/-- Adem families are invariant. The induction is on a bound `K` for the first indices `k` in degree
`n` with `a k (n - k) ≠ 0`. If `K < p * (n - K)`, the Adem relation for `a K (n - K)` shows that it
vanishes. Otherwise a multiple of a family `dickson`, whose last nonzero entry is at `K`, is
subtracted from `a`. -/
private theorem isDicksonInvariant_of_isAdemFamily {n : ℕ} (K : ℕ) :
    ∀ {a : ℕ → ℕ → ZMod p}, IsAdemFamily p a → (∀ k l, k + l = n → K ≤ k → a k l = 0) →
      IsDicksonInvariant a n := by
  induction K with
  | zero =>
    intro a _ h x y x' y' _ _
    rw [degreeEval_eq_zero fun k l hkl ↦ h k l hkl (Nat.zero_le k),
      degreeEval_eq_zero fun k l hkl ↦ h k l hkl (Nat.zero_le k)]
  | succ K ih =>
    intro a ha h
    obtain hKn | ⟨L, rfl⟩ : n < K ∨ ∃ L, n = K + L :=
      (lt_or_ge n K).imp_right Nat.exists_eq_add_of_le
    · exact ih ha fun k l hkl hk ↦ by lia
    obtain hK | ⟨m, hm⟩ : K < p * L ∨ ∃ m, K = p * L + m :=
      (lt_or_ge K (p * L)).imp_right Nat.exists_eq_add_of_le
    · refine ih ha fun k l hkl hk ↦ ?_
      obtain rfl | hk := hk.eq_or_lt
      · obtain rfl : l = L := by lia
        rw [ha K l hK]
        refine sum_eq_zero fun c hc ↦ ?_
        have hc' : c < l := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.1 (mem_range.1 hc))
          (Nat.div_lt_of_lt_mul hK)
        rw [h (K + l - c) c (by lia) (by lia), smul_zero]
      · exact h k l hkl hk
    · have hd : IsAdemFamily p fun k l ↦ a K L * dickson p m L k l :=
        (isAdemFamily_dickson m L).map (AddMonoidHom.mulLeft (a K L))
      have hsub := ih (ha.sub hd) fun k l hkl hk ↦ by
        rcases hk.eq_or_lt with rfl | hk
        · obtain rfl : l = L := by lia
          simp [dickson, shift, hm]
        · rw [h k l hkl hk, dickson, shift, ite_eq_right (by lia), mul_zero, sub_zero]
      intro x y x' y' h₁ h₂
      have h₃ (x y : (ZMod p)⟦X⟧) : degreeEval (fun k l ↦ a K L * dickson p m L k l) (K + L) x y =
          a K L • degreeEval (dickson p m L) (K + L) x y := by
        simp only [degreeEval, smul_sum, mul_smul]
      have h₄ := hsub x y x' y' h₁ h₂
      rw [degreeEval_sub, degreeEval_sub, h₃, h₃,
        isDicksonInvariant_dickson _ _ _ x y x' y' h₁ h₂] at h₄
      exact sub_left_inj.1 h₄

private theorem isAdemFamily_iff_isDicksonInvariant {a : ℕ → ℕ → ZMod p} :
    IsAdemFamily p a ↔ ∀ n, IsDicksonInvariant a n :=
  ⟨fun ha n ↦ isDicksonInvariant_of_isAdemFamily (n + 1) ha fun k l hkl hk ↦ by lia,
    isAdemFamily_of_isDicksonInvariant⟩

/-- The coefficient of `P^i P^j y^q` for a class `y` with `P^1 y = y^p` and `P^i y = 0` for
`i > 1`. -/
private def laurent (p : ℕ) (q : ℤ) (i j : ℕ) : ZMod p :=
  ((Ring.choose (q + (p - 1) * j) i * Ring.choose q j : ℤ) : ZMod p)

/-- The Cartan formula for `y^(q+1) = y^q * y`. -/
private theorem laurent_add_one (q : ℤ) (i j : ℕ) :
    laurent p (q + 1) i j = laurent p q i j + (shift 1 0 (laurent p q) i j +
      shift 0 1 (laurent p q) i j) + shift p 1 (laurent p q) i j := by
  have pascal (t : ℤ) (k : ℕ) : ((Ring.choose (t + 1) k : ℤ) : ZMod p) =
      (Ring.choose t k : ℤ) + if 1 ≤ k then ((Ring.choose t (k - 1) : ℤ) : ZMod p) else 0 := by
    rcases k with - | k
    · simp
    · rw [Ring.choose_succ_succ, Int.cast_add, add_comm]
      simp
  have frobenius (t : ℤ) (k : ℕ) : ((Ring.choose (t + p) k : ℤ) : ZMod p) =
      (Ring.choose t k : ℤ) + if p ≤ k then ((Ring.choose t (k - p) : ℤ) : ZMod p) else 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2
      (Ring.natCast_dvd_choose_add_natCast_sub hp.out t k)
    rw [Int.cast_sub, sub_eq_zero] at h
    rw [h]
    split_ifs <;> simp
  rcases j with - | j
  · simp only [laurent, shift, Nat.cast_zero, mul_zero, add_zero, Ring.choose_zero_right, mul_one,
      pascal]
    simp
  · have e₁ : q + 1 + (p - 1) * (j + 1 : ℕ) = q + (p - 1) * j + p := by push_cast; ring
    have e₂ : q + (p - 1) * (j + 1 : ℕ) + 1 = q + (p - 1) * j + p := by push_cast; ring
    have h := pascal (q + (p - 1) * (j + 1 : ℕ)) i
    rw [e₂, frobenius] at h
    simp only [laurent, shift, Int.cast_mul, e₁, frobenius, pascal q, Nat.le_add_left, ite_true,
      and_true, zero_le, Nat.sub_zero, Nat.add_sub_cancel]
    split_ifs at h ⊢ <;> linear_combination ((Ring.choose q (j + 1) : ℤ) : ZMod p) * h

/-- If the families `laurent p q` are invariant in degrees less than `n`, the change of the value of
`laurent p q` in degree `n` from `q` to `q + 1` is invariant. -/
private theorem degreeEval_laurent_add_one_sub {n : ℕ}
    (ih : ∀ m < n, ∀ q, IsDicksonInvariant (laurent p q) m) (q : ℤ) {x y x' y' : (ZMod p)⟦X⟧}
    (h₁ : x + y = x' + y') (h₂ : x ^ p * y = x' ^ p * y') :
    degreeEval (laurent p (q + 1)) n x y - degreeEval (laurent p q) n x y =
      degreeEval (laurent p (q + 1)) n x' y' - degreeEval (laurent p q) n x' y' := by
  have hstep (x y : (ZMod p)⟦X⟧) : degreeEval (laurent p (q + 1)) n x y -
      degreeEval (laurent p q) n x y = degreeEval (shift 1 0 (laurent p q)) n x y +
        degreeEval (shift 0 1 (laurent p q)) n x y +
          degreeEval (shift p 1 (laurent p q)) n x y := by
    rw [funext₂ (laurent_add_one q), degreeEval_add, degreeEval_add, degreeEval_add]
    ring
  rw [hstep, hstep]
  congr 1
  · rcases n with - | n
    · simp only [degreeEval_shift_of_lt (show 0 < 1 + 0 by lia),
        degreeEval_shift_of_lt (show 0 < 0 + 1 by lia)]
    · have h (x y : (ZMod p)⟦X⟧) : degreeEval (shift 1 0 (laurent p q)) (n + 1) x y +
          degreeEval (shift 0 1 (laurent p q)) (n + 1) x y =
            (x + y) * degreeEval (laurent p q) n x y := by
        rw [degreeEval_shift 1 0, degreeEval_shift 0 1]
        ring
      rw [h, h, h₁, ih n n.lt_succ_self q x y x' y' h₁ h₂]
  · obtain hn | ⟨m, rfl⟩ : n < p + 1 ∨ ∃ m, n = m + (p + 1) :=
      (lt_or_ge n (p + 1)).imp_right Nat.exists_eq_add_of_le'
    · rw [degreeEval_shift_of_lt hn, degreeEval_shift_of_lt hn]
    · rw [degreeEval_shift, degreeEval_shift, pow_one, pow_one, h₂,
        ih m (by lia) q x y x' y' h₁ h₂]

private theorem isDicksonInvariant_laurent (n : ℕ) : ∀ q, IsDicksonInvariant (laurent p q) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q
    induction q using Int.induction_on with
    | zero =>
      intro x y x' y' _ _
      rcases n with - | n
      · simp [degreeEval]
      · have h (k l : ℕ) (hkl : k + l = n + 1) : laurent p 0 k l = 0 := by
          rcases l with - | l
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by lia)
            simp [laurent]
          · simp [laurent]
        rw [degreeEval_eq_zero h, degreeEval_eq_zero h]
    | succ q hq =>
      intro x y x' y' h₁ h₂
      have := degreeEval_laurent_add_one_sub ih q h₁ h₂
      rwa [hq x y x' y' h₁ h₂, sub_left_inj] at this
    | pred q hq =>
      intro x y x' y' h₁ h₂
      have := degreeEval_laurent_add_one_sub ih (-q - 1) h₁ h₂
      rwa [sub_add_cancel, hq x y x' y' h₁ h₂, sub_right_inj] at this

/-- The polynomials of a family given by the Cartan formula are sums of products. -/
private theorem degreeEval_convolution (a b : ℕ → ℕ → ℕ → ZMod p) (n : ℕ)
    (x y : (ZMod p)⟦X⟧) :
    degreeEval (fun k l ↦ ∑ ii ∈ antidiagonal k, ∑ jj ∈ antidiagonal l,
        a (ii.1 + jj.1) ii.1 jj.1 * b (ii.1 + jj.1) ii.2 jj.2) n x y =
      ∑ ee ∈ antidiagonal n, degreeEval (a ee.1) ee.1 x y * degreeEval (b ee.1) ee.2 x y := by
  simp only [degreeEval, sum_smul, sum_mul_sum, sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨(p.2.1.1 + p.2.2.1, p.2.1.2 + p.2.2.2),
      ⟨(p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2)⟩⟩)
    (fun p _ ↦ ⟨(p.2.1.1 + p.2.2.1, p.2.1.2 + p.2.2.2),
      ⟨(p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2)⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨k, l⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    lia
  · rintro ⟨⟨k, l⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    lia
  · rintro ⟨⟨k, l⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp [h.2.1, h.2.2]
  · rintro ⟨⟨k, l⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp [h.2.1, h.2.2]
  · rintro ⟨⟨k, l⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp only [← h.2.1, ← h.2.2, smul_mul_smul_comm, pow_add]
    congr 1
    ring

/-- Adem families in an `𝔽_p`-vector space are detected by linear functionals. -/
private theorem isAdemFamily_iff_dual {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    {a : ℕ → ℕ → M} :
    IsAdemFamily p a ↔ ∀ φ : M →ₗ[ZMod p] ZMod p, IsAdemFamily p fun i j ↦ φ (a i j) := by
  refine ⟨fun ha φ ↦ ha.map φ.toAddMonoidHom, fun ha i j hij ↦ ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (ZMod p)]
  intro φ
  have h := ha φ i j hij
  dsimp only at h
  simp only [map_sub, map_sum, map_zsmul, h, sub_self]

/-- **The Cartan formula preserves the Adem relations.** Let `a` and `b` be Adem families, in the
place of `P^k P^l x` and `P^k P^l y`, and let `B` be a bilinear map. The family of the elements
`P^k P^l (B x y)`, computed by the Cartan formula, is an Adem family. More generally, `a` and `b`
may depend on the sum `e` of the exponents of the two operations on the first factor. -/
theorem isAdemFamily_sum_antidiagonal_map₂ {M N L : Type*} [AddCommGroup M] [Module (ZMod p) M]
    [AddCommGroup N] [Module (ZMod p) N] [AddCommGroup L] [Module (ZMod p) L] {a : ℕ → ℕ → ℕ → M}
    {b : ℕ → ℕ → ℕ → N} (ha : ∀ e, IsAdemFamily p (a e)) (hb : ∀ e, IsAdemFamily p (b e))
    (B : M →ₗ[ZMod p] N →ₗ[ZMod p] L) :
    IsAdemFamily p fun k l ↦ ∑ ii ∈ antidiagonal k, ∑ jj ∈ antidiagonal l,
      B (a (ii.1 + jj.1) ii.1 jj.1) (b (ii.1 + jj.1) ii.2 jj.2) := by
  -- It is enough to consider the coordinates of the universal bilinear map in a basis.
  let bM := Module.Basis.ofVectorSpace (ZMod p) M
  let bN := Module.Basis.ofVectorSpace (ZMod p) N
  have h : IsAdemFamily p fun k l ↦ ∑ ii ∈ antidiagonal k, ∑ jj ∈ antidiagonal l,
      a (ii.1 + jj.1) ii.1 jj.1 ⊗ₜ[ZMod p] b (ii.1 + jj.1) ii.2 jj.2 := by
    let φ := (FunLike.coeAddMonoidHom (_ →₀ ZMod p)).comp
      (bM.tensorProduct bN).repr.toLinearMap.toAddMonoidHom
    refine .of_map_injective (f := φ) (DFunLike.coe_injective.comp
      (bM.tensorProduct bN).repr.injective) (.pi fun ⟨u, v⟩ ↦ ?_)
    refine isAdemFamily_of_isDicksonInvariant fun n x₁ y₁ x₂ y₂ h₁ h₂ ↦ ?_
    have hφ (k l : ℕ) : φ (∑ ii ∈ antidiagonal k, ∑ jj ∈ antidiagonal l,
        a (ii.1 + jj.1) ii.1 jj.1 ⊗ₜ[ZMod p] b (ii.1 + jj.1) ii.2 jj.2) (u, v) =
          ∑ ii ∈ antidiagonal k, ∑ jj ∈ antidiagonal l,
            bM.coord u (a (ii.1 + jj.1) ii.1 jj.1) * bN.coord v (b (ii.1 + jj.1) ii.2 jj.2) := by
      simp [φ, mul_comm]
    simp only [hφ]
    rw [degreeEval_convolution (fun e k l ↦ bM.coord u (a e k l))
      (fun e k l ↦ bN.coord v (b e k l)), degreeEval_convolution
        (fun e k l ↦ bM.coord u (a e k l)) (fun e k l ↦ bN.coord v (b e k l))]
    refine sum_congr rfl fun ee _ ↦ ?_
    rw [isAdemFamily_iff_isDicksonInvariant.1 (isAdemFamily_iff_dual.1 (ha _) _) _ x₁ y₁ x₂ y₂
      h₁ h₂, isAdemFamily_iff_isDicksonInvariant.1 (isAdemFamily_iff_dual.1 (hb _) _) _ x₁ y₁ x₂ y₂
      h₁ h₂]
  simpa using h.map (TensorProduct.lift B).toAddMonoidHom

/-- **The Adem relations with arbitrary parameters.** For an Adem family `a` in an `𝔽_p`-vector
space, a degree `n`, an integer `r` and a natural number `s`,
`∑_{k + l = n} (-1)^l (r - (p - 1) l choose s - k) a k l =
  ∑_{k + l = n} (-1)^k (r - (p - 1) l choose s - p l) a k l`,
where binomial coefficients with a negative lower argument are zero. -/
theorem IsAdemFamily.sum_antidiagonal_choose_smul_eq {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] {a : ℕ → ℕ → M} (ha : IsAdemFamily p a) (n s : ℕ) (r : ℤ) :
    ∑ kl ∈ antidiagonal n, (if kl.1 ≤ s then
        (-1) ^ kl.2 * Ring.choose (r - (p - 1) * kl.2) (s - kl.1) else 0) • a kl.1 kl.2 =
      ∑ kl ∈ antidiagonal n, (if p * kl.2 ≤ s then
        (-1) ^ kl.1 * Ring.choose (r - (p - 1) * kl.2) (s - p * kl.2) else 0) • a kl.1 kl.2 := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (ZMod p)]
  intro φ
  have h := (isAdemFamily_iff_isDicksonInvariant.1
    (isAdemFamily_iff_dual.1 ha φ) n).sum_antidiagonal_choose_smul_eq r s
  simp only [map_sub, map_sum, map_zsmul, h, sub_self]

/-- **The second Adem relation with arbitrary parameters.** Let `a` and `b` be families in an
`𝔽_p`-vector space, in the place of `β P^k P^l` and `P^k β P^l`, which satisfy the two Adem
relations: `a` and `b (i + 1) j - a (i + 1) j` are Adem families, and `b 0 j = a 0 j`. Then, for a
degree `n`, an integer `r` and a natural number `s`,
`∑_{k + l = n} (-1)^k (r - (p - 1) l choose s - p l) b k l +
    ∑_{k + l = n} (-1)^l (r - (p - 1) l choose s + 1 - k) b k l =
  ∑_{k + l = n} (-1)^l (r + 1 - (p - 1) l choose s + 1 - k) a k l`,
where binomial coefficients with a negative lower argument are zero. -/
theorem IsAdemFamily.sum_antidiagonal_choose_smul_add_eq {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] {a b : ℕ → ℕ → M} (ha : IsAdemFamily p a)
    (hb : IsAdemFamily p fun i j ↦ b (i + 1) j - a (i + 1) j) (h₀ : ∀ j, b 0 j = a 0 j)
    (n s : ℕ) (r : ℤ) :
    ∑ kl ∈ antidiagonal n, (if p * kl.2 ≤ s then
        (-1) ^ kl.1 * Ring.choose (r - (p - 1) * kl.2) (s - p * kl.2) else 0) • b kl.1 kl.2 +
      ∑ kl ∈ antidiagonal n, (if kl.1 ≤ s + 1 then
        (-1) ^ kl.2 * Ring.choose (r - (p - 1) * kl.2) (s + 1 - kl.1) else 0) • b kl.1 kl.2 =
      ∑ kl ∈ antidiagonal n, (if kl.1 ≤ s + 1 then
        (-1) ^ kl.2 * Ring.choose (r + 1 - (p - 1) * kl.2) (s + 1 - kl.1) else 0) •
          a kl.1 kl.2 := by
  -- The difference `b - a` satisfies the relation with right hand side zero.
  have hd : ∑ kl ∈ antidiagonal n, (if p * kl.2 ≤ s then
        (-1) ^ kl.1 * Ring.choose (r - (p - 1) * kl.2) (s - p * kl.2) else 0) •
          (b kl.1 kl.2 - a kl.1 kl.2) +
      ∑ kl ∈ antidiagonal n, (if kl.1 ≤ s + 1 then
        (-1) ^ kl.2 * Ring.choose (r - (p - 1) * kl.2) (s + 1 - kl.1) else 0) •
          (b kl.1 kl.2 - a kl.1 kl.2) = 0 := by
    rcases n with - | n
    · simp [h₀]
    · -- The terms with `k = 0` vanish. After the shift of `k` by one, the first relation for `hb`
      -- says that the two sums are the same up to the sign `(-1) ^ (k + 1)`.
      have h := hb.sum_antidiagonal_choose_smul_eq n s r
      beta_reduce at h
      simp only [Nat.sum_antidiagonal_succ, h₀, sub_self, smul_zero, zero_add,
        Nat.add_le_add_iff_right, Nat.add_sub_add_right]
      rw [h, ← sum_add_distrib]
      refine sum_eq_zero fun kl _ ↦ ?_
      rw [← add_smul]
      split_ifs <;> simp [pow_succ]
  -- Pascal's rule gives the part with `a`.
  have hc : ∑ kl ∈ antidiagonal n, (if kl.1 ≤ s + 1 then
        (-1) ^ kl.2 * Ring.choose (r + 1 - (p - 1) * kl.2) (s + 1 - kl.1) else 0) • a kl.1 kl.2 =
      ∑ kl ∈ antidiagonal n, (if kl.1 ≤ s then
        (-1) ^ kl.2 * Ring.choose (r - (p - 1) * kl.2) (s - kl.1) else 0) • a kl.1 kl.2 +
      ∑ kl ∈ antidiagonal n, (if kl.1 ≤ s + 1 then
        (-1) ^ kl.2 * Ring.choose (r - (p - 1) * kl.2) (s + 1 - kl.1) else 0) • a kl.1 kl.2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun kl _ ↦ ?_
    rw [← add_smul]
    congr 1
    rw [add_sub_right_comm]
    obtain h | h | h := lt_trichotomy kl.1 (s + 1)
    · rw [ite_eq_left h.le, ite_eq_left (Nat.lt_succ_iff.1 h), ite_eq_left h.le,
        Nat.succ_sub (Nat.lt_succ_iff.1 h), Nat.succ_eq_add_one, Ring.choose_succ_succ, mul_add]
    · simp [h]
    · rw [ite_eq_right h.not_ge, ite_eq_right (by lia), ite_eq_right h.not_ge, add_zero]
  rw [hc, ha.sum_antidiagonal_choose_smul_eq n s r]
  simpa only [smul_sub, sum_sub_distrib, sub_add_sub_comm, sub_eq_zero] using hd

/-- **The Cartan formula preserves the Adem relations**, for products with powers of a class. Let
`b e` be an Adem family for every `e`, in the place of `P^k P^l z_e`, and let `y` be a class with
`P^i y^q = (q choose i) y^(q + (p - 1) i)` for every integer `q`. The coefficient of `y^m` in
`P^k P^l (∑_e y^(m - (p - 1) e) ⊗ z_e)`, computed by the Cartan formula, is an Adem family. -/
theorem isAdemFamily_sum_antidiagonal_choose_mul_choose_smul {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] {b : ℕ → ℕ → ℕ → M} (hb : ∀ e, IsAdemFamily p (b e)) (m : ℤ) :
    IsAdemFamily p fun k l ↦ ∑ ii ∈ antidiagonal k, ∑ jj ∈ antidiagonal l,
      (Ring.choose (m - (p - 1) * (ii.1 : ℕ)) ii.1 *
        Ring.choose (m - (p - 1) * (ii.1 : ℕ) - (p - 1) * (jj.1 : ℕ)) jj.1) •
          b (ii.1 + jj.1) ii.2 jj.2 := by
  convert isAdemFamily_sum_antidiagonal_map₂ (fun e ↦ isAdemFamily_of_isDicksonInvariant fun n ↦
    isDicksonInvariant_laurent (p := p) n (m - (p - 1) * e)) hb (LinearMap.lsmul (ZMod p) M)
    using 7 with k l ii _ jj _
  rw [LinearMap.lsmul_apply, laurent, Int.cast_smul_eq_zsmul]
  congr 3 <;> push_cast <;> ring

end TauCeti
