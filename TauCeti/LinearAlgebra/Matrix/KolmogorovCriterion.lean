/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Communication
public import TauCeti.LinearAlgebra.Matrix.DetailedBalance

import TauCeti.LinearAlgebra.Matrix.StationaryLaw
import TauCeti.Logic.Relation

/-!
# Kolmogorov's criterion for detailed balance

Read the off-diagonal entry `B i j` of a square matrix as the rate of jumps from `i` to `j`. A
**closed walk** is a sequence of states `c 0, c 1, …, c m` with `c m = c 0`. Kolmogorov's
criterion says when a Metzler matrix `B` (nonnegative off-diagonal entries) that is an irreducible
generator (every state leads to every state through positive off-diagonal entries) admits weights
`π` with every `π i > 0` and `π i * B i j = π j * B j i` for all `i, j`: exactly when, along every
closed walk, the product of the entries equals the product of the entries along the reversed walk
(`Matrix.IsMetzler.exists_hasDetailedBalance_iff_cycle`). The index type is arbitrary, possibly
infinite or empty, and the entries lie in any linearly ordered commutative group with zero in which
multiplication by a positive element is strictly monotone, such as a linearly ordered semifield.

Multiplying the detailed balance equations along a closed walk gives the condition
(`Matrix.HasDetailedBalance.prod_range_eq_of_closed`). Conversely, fix a state `j₀` and, for each
state `j`, a walk from `j₀` to `j` through positive entries. The weight of `j` is the product of
the entries along that walk divided by the product along the reversed walk. Closing the walk up
by a walk of positive entries back to `j₀` shows that the reversed product is positive, and the
cycle condition makes the quotient independent of the walk chosen and gives detailed balance.

For an irreducible Q-matrix on finitely many states, the nonzero stationary vectors are the
multiples of the positive weights, so a nonzero stationary vector, such as the stationary law on a
finite nonempty state space, satisfies detailed balance exactly when the cycle condition holds
(`Matrix.IsQMatrix.hasDetailedBalance_iff_cycle`).

## Main results

* `Matrix.IsMetzler.exists_hasDetailedBalance_iff_cycle`: **Kolmogorov's criterion** for an
  irreducible Metzler matrix.
* `Matrix.IsQMatrix.hasDetailedBalance_iff_cycle`: a nonzero stationary vector of an irreducible
  Q-matrix, such as its stationary law, satisfies detailed balance if and only if the cycle
  condition holds.

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, Theorem 1.8 and equation
  (1.22), p. 23; the proof follows that of Theorem 1.7, pp. 21–22.
-/

public section

open Finset Relation

namespace Matrix

variable {n R : Type*}

section Walk

/-! ### Walks as sequences of states

A walk of length `m` is the restriction of a sequence `c : ℕ → n` to `0, …, m`. -/

/-- The concatenation of a walk `c` of length `m` with a sequence `d`: it follows `c` up to
time `m`, then `d`. When `c m = d 0` it is a walk through the steps of `c` and then of `d`. -/
private def walkAppend (c d : ℕ → n) (m : ℕ) : ℕ → n :=
  fun k ↦ if k ≤ m then c k else d (k - m)

private theorem walkAppend_apply_of_le {c d : ℕ → n} {m k : ℕ} (hk : k ≤ m) :
    walkAppend c d m k = c k := by
  simp only [walkAppend, hk, ite_true]

private theorem walkAppend_apply_add {c d : ℕ → n} {m : ℕ} (h : c m = d 0) (k : ℕ) :
    walkAppend c d m (m + k) = d k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (walkAppend_apply_of_le (Nat.add_zero m).le).trans h
  · simp only [walkAppend, show ¬m + k ≤ m by omega, ite_false, Nat.add_sub_cancel_left]

/-- The product of `f` along the steps of a concatenated walk splits into the two products. -/
private theorem prod_range_walkAppend {M : Type*} [CommMonoid M] (f : n → n → M) {c d : ℕ → n}
    {m : ℕ} (h : c m = d 0) (l : ℕ) :
    ∏ k ∈ range (m + l), f (walkAppend c d m k) (walkAppend c d m (k + 1)) =
      (∏ k ∈ range m, f (c k) (c (k + 1))) * ∏ k ∈ range l, f (d k) (d (k + 1)) := by
  rw [prod_range_add]
  congr 1
  · refine prod_congr rfl fun k hk ↦ ?_
    have hk := mem_range.mp hk
    rw [walkAppend_apply_of_le hk.le, walkAppend_apply_of_le hk]
  · refine prod_congr rfl fun k _ ↦ ?_
    rw [walkAppend_apply_add h, add_assoc, walkAppend_apply_add h]

/-- The product of `f` along the steps of the reversed walk `k ↦ d (l - k)` is the product of
`f` with swapped arguments along the steps of `d`. -/
private theorem prod_range_reverse {M : Type*} [CommMonoid M] (f : n → n → M) (d : ℕ → n)
    (l : ℕ) :
    ∏ k ∈ range l, f (d (l - k)) (d (l - (k + 1))) = ∏ k ∈ range l, f (d (k + 1)) (d k) := by
  rw [← prod_range_reflect (fun k ↦ f (d (k + 1)) (d k))]
  refine prod_congr rfl fun k hk ↦ ?_
  have hk := mem_range.mp hk
  rw [show l - 1 - k + 1 = l - k by omega, show l - 1 - k = l - (k + 1) by omega]

end Walk

section PosWalk

variable [Zero R] [LT R] {B : Matrix n n R}

/-- The first `m` steps of `c` are steps of `Matrix.LeadsTo`: between distinct states, through
positive entries of `B`. -/
private def IsPosWalk (B : Matrix n n R) (c : ℕ → n) (m : ℕ) : Prop :=
  ∀ k < m, c k ≠ c (k + 1) ∧ 0 < B (c k) (c (k + 1))

/-- A single step through a positive off-diagonal entry. -/
private theorem isPosWalk_step {a b : n} (hab : a ≠ b) (h : 0 < B a b) :
    IsPosWalk B (fun k ↦ if k = 0 then a else b) 1 := by
  intro k hk
  obtain rfl : k = 0 := by omega
  simpa using ⟨hab, h⟩

private theorem IsPosWalk.append {c d : ℕ → n} {m l : ℕ} (hc : IsPosWalk B c m)
    (hd : IsPosWalk B d l) (h : c m = d 0) : IsPosWalk B (walkAppend c d m) (m + l) := by
  intro k hk
  rcases lt_or_ge k m with hkm | hkm
  · rw [walkAppend_apply_of_le hkm.le, walkAppend_apply_of_le hkm]
    exact hc k hkm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [walkAppend_apply_add h, add_assoc, walkAppend_apply_add h]
    exact hd k (by omega)

/-- Every chain of `Matrix.LeadsTo` is a walk through positive off-diagonal entries. -/
private theorem exists_isPosWalk_of_leadsTo {a b : n} (h : B.LeadsTo a b) :
    ∃ (m : ℕ) (c : ℕ → n), c 0 = a ∧ c m = b ∧ IsPosWalk B c m :=
  (leadsTo_iff.mp h).exists_seq

end PosWalk

section Cycle

variable [CommMonoid R] {B : Matrix n n R}

/-- Under the cycle condition, a walk `c` from `a` to `b` followed by a walk `d` back from `b` to
`a` has the same forward and reversed products. -/
private theorem prod_mul_prod_eq_of_cycle
    (hcyc : ∀ (m : ℕ) (c : ℕ → n), c m = c 0 →
      ∏ k ∈ range m, B (c k) (c (k + 1)) = ∏ k ∈ range m, B (c (k + 1)) (c k))
    {c d : ℕ → n} {m l : ℕ} (hm : c m = d 0) (hl : d l = c 0) :
    (∏ k ∈ range m, B (c k) (c (k + 1))) * ∏ k ∈ range l, B (d k) (d (k + 1)) =
      (∏ k ∈ range m, B (c (k + 1)) (c k)) * ∏ k ∈ range l, B (d (k + 1)) (d k) := by
  have h := hcyc (m + l) (walkAppend c d m)
    (by rw [walkAppend_apply_add hm, walkAppend_apply_of_le (Nat.zero_le m), hl])
  have hswap := prod_range_walkAppend (fun a b ↦ B b a) hm l
  beta_reduce at hswap
  rwa [prod_range_walkAppend B hm, hswap] at h

/-- Under the cycle condition, two walks `c` and `d` with common start and common end have
proportional forward and reversed products. -/
private theorem prod_mul_prod_swap_eq_of_cycle
    (hcyc : ∀ (m : ℕ) (c : ℕ → n), c m = c 0 →
      ∏ k ∈ range m, B (c k) (c (k + 1)) = ∏ k ∈ range m, B (c (k + 1)) (c k))
    {c d : ℕ → n} {m l : ℕ} (h0 : c 0 = d 0) (hend : c m = d l) :
    (∏ k ∈ range m, B (c k) (c (k + 1))) * ∏ k ∈ range l, B (d (k + 1)) (d k) =
      (∏ k ∈ range m, B (c (k + 1)) (c k)) * ∏ k ∈ range l, B (d k) (d (k + 1)) := by
  have h := prod_mul_prod_eq_of_cycle hcyc (d := fun k ↦ d (l - k)) (l := l)
    (by simpa using hend) (by simpa using h0.symm)
  have hswap := prod_range_reverse (fun a b ↦ B b a) d l
  beta_reduce at hswap
  rwa [prod_range_reverse B, hswap] at h

end Cycle

section PosWalkProd

variable [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R] {B : Matrix n n R}

/-- The product of the entries along a walk of positive entries is positive. -/
private theorem IsPosWalk.prod_pos [PosMulStrictMono R] [Nontrivial R] {c : ℕ → n} {m : ℕ}
    (hc : IsPosWalk B c m) : 0 < ∏ k ∈ range m, B (c k) (c (k + 1)) :=
  Finset.prod_pos fun k hk ↦ (hc k (mem_range.mp hk)).2

/-- Along a walk through positive off-diagonal entries of a Metzler matrix, the reversed steps
are off-diagonal too, so their product is nonnegative. -/
private theorem IsPosWalk.prod_swap_nonneg [PosMulMono R] (hB : B.IsMetzler) {c : ℕ → n} {m : ℕ}
    (hc : IsPosWalk B c m) : 0 ≤ ∏ k ∈ range m, B (c (k + 1)) (c k) :=
  Finset.prod_nonneg fun k hk ↦ hB.apply_nonneg (hc k (mem_range.mp hk)).1.symm

/-- Under the cycle condition, the reversed product along a walk of positive entries of an
irreducible Metzler matrix is positive: closing the walk up by a walk of positive entries back
to its start gives a positive forward product, hence a nonzero reversed product. -/
private theorem IsPosWalk.prod_swap_pos [PosMulStrictMono R] [Nontrivial R] (hB : B.IsMetzler)
    (hirr : B.IsIrreducibleGenerator)
    (hcyc : ∀ (m : ℕ) (c : ℕ → n), c m = c 0 →
      ∏ k ∈ range m, B (c k) (c (k + 1)) = ∏ k ∈ range m, B (c (k + 1)) (c k))
    {c : ℕ → n} {m : ℕ} (hc : IsPosWalk B c m) : 0 < ∏ k ∈ range m, B (c (k + 1)) (c k) := by
  obtain ⟨l, d, hd0, hdl, hd⟩ :=
    exists_isPosWalk_of_leadsTo (isIrreducibleGenerator_iff.mp hirr (c m) (c 0))
  refine (hc.prod_swap_nonneg hB).lt_of_ne fun h0 ↦ ?_
  have h := prod_mul_prod_eq_of_cycle hcyc hd0.symm hdl
  rw [← h0, zero_mul] at h
  exact (mul_pos hc.prod_pos hd.prod_pos).ne' h

end PosWalkProd

section Criterion

variable [CommGroupWithZero R] [LinearOrder R] [ZeroLEOneClass R] [PosMulStrictMono R]
  {B : Matrix n n R}

/-- Under the cycle condition, two walks of positive entries of an irreducible Metzler matrix with
common start and common end have the same ratio of forward and reversed products. -/
private theorem IsPosWalk.prod_div_prod_eq (hB : B.IsMetzler) (hirr : B.IsIrreducibleGenerator)
    (hcyc : ∀ (m : ℕ) (c : ℕ → n), c m = c 0 →
      ∏ k ∈ range m, B (c k) (c (k + 1)) = ∏ k ∈ range m, B (c (k + 1)) (c k))
    {c d : ℕ → n} {m l : ℕ} (hc : IsPosWalk B c m) (hd : IsPosWalk B d l) (h0 : c 0 = d 0)
    (hend : c m = d l) :
    (∏ k ∈ range m, B (c k) (c (k + 1))) / ∏ k ∈ range m, B (c (k + 1)) (c k) =
      (∏ k ∈ range l, B (d k) (d (k + 1))) / ∏ k ∈ range l, B (d (k + 1)) (d k) := by
  rw [div_eq_div_iff (hc.prod_swap_pos hB hirr hcyc).ne' (hd.prod_swap_pos hB hirr hcyc).ne']
  exact (prod_mul_prod_swap_eq_of_cycle hcyc h0 hend).trans (mul_comm _ _)

/-- Extending a walk of positive entries that ends at `i` by a step through a positive entry
`B i j` multiplies the ratio of its forward and reversed products by `B i j / B j i`. -/
private theorem IsPosWalk.exists_prod_div_prod_mul_eq (hB : B.IsMetzler)
    (hirr : B.IsIrreducibleGenerator)
    (hcyc : ∀ (m : ℕ) (c : ℕ → n), c m = c 0 →
      ∏ k ∈ range m, B (c k) (c (k + 1)) = ∏ k ∈ range m, B (c (k + 1)) (c k))
    {c : ℕ → n} {m : ℕ} (hc : IsPosWalk B c m) {i j : n} (hcm : c m = i) (hij : i ≠ j)
    (hpos : 0 < B i j) :
    ∃ (l : ℕ) (d : ℕ → n), d 0 = c 0 ∧ d l = j ∧ IsPosWalk B d l ∧
      (∏ k ∈ range m, B (c k) (c (k + 1))) / (∏ k ∈ range m, B (c (k + 1)) (c k)) * B i j =
        (∏ k ∈ range l, B (d k) (d (k + 1))) / (∏ k ∈ range l, B (d (k + 1)) (d k)) * B j i := by
  set s : ℕ → n := fun k ↦ if k = 0 then i else j
  have hend : c m = s 0 := by simpa [s] using hcm
  have hd := hc.append (isPosWalk_step hij hpos) hend
  refine ⟨m + 1, walkAppend c s m, walkAppend_apply_of_le (Nat.zero_le m), ?_, hd, ?_⟩
  · simp [walkAppend_apply_add hend, s]
  have hF := prod_range_walkAppend B hend 1
  have hR := prod_range_walkAppend (fun a b ↦ B b a) hend 1
  beta_reduce at hR
  simp only [prod_range_one, zero_add, s, one_ne_zero, ite_true, ite_false] at hF hR
  have hRd := hd.prod_swap_pos hB hirr hcyc
  rw [hR] at hRd
  have hji : B j i ≠ 0 := right_ne_zero_of_mul hRd.ne'
  have hRc : (∏ k ∈ range m, B (c (k + 1)) (c k)) ≠ 0 := left_ne_zero_of_mul hRd.ne'
  rw [hF, hR]
  field_simp

/-- The converse direction of Kolmogorov's criterion: the weight of a state is the ratio of the
forward and reversed products along a walk of positive entries from a fixed base state. -/
private theorem exists_hasDetailedBalance_of_cycle (hB : B.IsMetzler)
    (hirr : B.IsIrreducibleGenerator)
    (hcyc : ∀ (m : ℕ) (c : ℕ → n), c m = c 0 →
      ∏ k ∈ range m, B (c k) (c (k + 1)) = ∏ k ∈ range m, B (c (k + 1)) (c k)) :
    ∃ π : n → R, (∀ i, 0 < π i) ∧ B.HasDetailedBalance π := by
  classical
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ one_pos, hasDetailedBalance_iff.mpr fun i ↦ isEmptyElim i⟩
  choose m c hc0 hcm hc using
    fun j ↦ exists_isPosWalk_of_leadsTo (isIrreducibleGenerator_iff.mp hirr j₀ j)
  refine ⟨fun j ↦ (∏ k ∈ range (m j), B (c j k) (c j (k + 1))) /
      ∏ k ∈ range (m j), B (c j (k + 1)) (c j k),
    fun j ↦ div_pos (hc j).prod_pos ((hc j).prod_swap_pos hB hirr hcyc),
    hasDetailedBalance_iff.mpr ?_⟩
  -- Detailed balance for a positive entry `B i j`: extend the walk to `i` by the step to `j`.
  have key : ∀ i j, i ≠ j → 0 < B i j →
      (∏ k ∈ range (m i), B (c i k) (c i (k + 1))) /
        (∏ k ∈ range (m i), B (c i (k + 1)) (c i k)) * B i j =
      (∏ k ∈ range (m j), B (c j k) (c j (k + 1))) /
        (∏ k ∈ range (m j), B (c j (k + 1)) (c j k)) * B j i := by
    intro i j hij hpos
    obtain ⟨l, d, hd0, hdl, hd, h⟩ :=
      (hc i).exists_prod_div_prod_mul_eq hB hirr hcyc (hcm i) hij hpos
    rw [h, (hc j).prod_div_prod_eq hB hirr hcyc hd ((hc0 j).trans (hd0.trans (hc0 i)).symm)
      ((hcm j).trans hdl.symm)]
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · rfl
  rcases (hB.apply_nonneg hij).lt_or_eq with h | h
  · exact key i j hij h
  rcases (hB.apply_nonneg hij.symm).lt_or_eq with h' | h'
  · exact (key j i hij.symm h').symm
  · rw [← h, ← h', mul_zero, mul_zero]

/-- **Kolmogorov's criterion.** A Metzler matrix that is an irreducible generator admits positive
weights `π` in detailed balance, `π i * B i j = π j * B j i` for all `i, j`, if and only if,
along every closed walk `c 0, c 1, …, c m = c 0`, the product of the entries equals the product
of the entries along the reversed walk. -/
theorem IsMetzler.exists_hasDetailedBalance_iff_cycle (hB : B.IsMetzler)
    (hirr : B.IsIrreducibleGenerator) :
    (∃ π : n → R, (∀ i, 0 < π i) ∧ B.HasDetailedBalance π) ↔
      ∀ (m : ℕ) (c : ℕ → n), c m = c 0 →
        ∏ k ∈ range m, B (c k) (c (k + 1)) = ∏ k ∈ range m, B (c (k + 1)) (c k) :=
  ⟨fun ⟨_, hπ, h⟩ _ _ hc ↦ h.prod_range_eq_of_closed hc (hπ _).ne',
    exists_hasDetailedBalance_of_cycle hB hirr⟩

end Criterion

section QMatrix

variable [Fintype n] [Field R] [LinearOrder R] [IsStrictOrderedRing R] {Q : Matrix n n R}

/-- For an irreducible Q-matrix, a nonzero stationary vector `π` (a row vector with
`π ᵥ* Q = 0`), such as the stationary law, satisfies detailed balance if and only if Kolmogorov's
cycle condition holds: positive weights in detailed balance, when they exist, are stationary, and
the stationary vectors are their multiples. -/
theorem IsQMatrix.hasDetailedBalance_iff_cycle (hQ : Q.IsQMatrix)
    (hirr : Q.IsIrreducibleGenerator) {π : n → R} (hπ : π ≠ 0) (hπQ : π ᵥ* Q = 0) :
    Q.HasDetailedBalance π ↔
      ∀ (m : ℕ) (c : ℕ → n), c m = c 0 →
        ∏ k ∈ range m, Q (c k) (c (k + 1)) = ∏ k ∈ range m, Q (c (k + 1)) (c k) := by
  rw [← hQ.isMetzler.exists_hasDetailedBalance_iff_cycle hirr]
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hπ
  have : Nonempty n := ⟨i₀⟩
  -- Detailed balance is preserved by scaling the weights.
  have hsmul {ρ : n → R} (h : Q.HasDetailedBalance ρ) (a : R) : Q.HasDetailedBalance (a • ρ) :=
    hasDetailedBalance_iff.mpr fun i j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hasDetailedBalance_iff.mp h i j]
  constructor
  · -- The stationary law is a multiple of `π`.
    intro h
    obtain ⟨ν, hν, -, hνQ⟩ := hQ.exists_stationary hirr
    obtain ⟨a, rfl⟩ := hQ.exists_eq_smul_of_vecMul_eq_zero hirr hπ hπQ hνQ
    exact ⟨_, hν, hsmul h a⟩
  · -- Positive weights in detailed balance are stationary, and `π` is a multiple of them.
    rintro ⟨ρ, hρ, hρQ⟩
    obtain ⟨a, rfl⟩ := hQ.exists_eq_smul_of_vecMul_eq_zero hirr
      (fun h ↦ (hρ i₀).ne' (congrFun h i₀))
      (hρQ.vecMul_eq_zero_of_mulVec_one_eq_zero hQ.mulVec_one_eq_zero) hπQ
    exact hsmul hρQ a

end QMatrix

end Matrix
