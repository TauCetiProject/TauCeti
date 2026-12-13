/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Fin.InsertNth
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.RingTheory.Nilpotent.BinomialPow

/-!
# The zeta polynomial of a finite poset

For elements `a, b` of a finite poset `P`, a chain of length `k` from `a` to `b` is
`a = t₀ < t₁ < ... < t_k = b`, counted as its set of elements, and an `m`-step multichain from `a`
to `b` is `a = t₀ ≤ t₁ ≤ ... ≤ t_m = b`. The zeta polynomial of the pair is
`Z(a, b; x) = ∑_{k < #P} c_k(a, b) (x choose k)`, where `c_k(a, b)` is the number of chains of
length `k` from `a` to `b`. For `a = ⊥` and `b = ⊤` it is the zeta polynomial `Z(P, x)` of `P`.

## Main definitions

* `TauCeti.numChains P k a b`: the number `c_k(a, b)` of chains of length `k` from `a`
  to `b`.
* `TauCeti.numMultichains P m a b`: the number of `m`-step multichains from `a` to `b`.
* `TauCeti.zetaPoly P a b`: the zeta polynomial `Z(a, b; x)` in `ℚ[X]`.
* `TauCeti.IsEulerian P`: a poset graded by `ℕ` is Eulerian when
  `μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`.

## Main statements

* `TauCeti.numChains_succ`, `TauCeti.numMultichains_succ`: the recursions
  `c_(k + 1)(a, b) = ∑_{a ≤ x < b} c_k(a, x)` and the same over `a ≤ x ≤ b` for multichains.
* `TauCeti.zeta_sub_one_pow_apply`: `(ζ - 1) ^ k (a, b) = c_k(a, b)`.
* `TauCeti.zeta_pow_apply`: `ζ ^ m (a, b)` is the number of `m`-step multichains.
* `TauCeti.eval_zetaPoly`: for every natural number `m`, `Z(a, b; m)` is the number of
  `m`-step multichains from `a` to `b` and equals `ζ ^ m (a, b)`, and
  `Z(a, b; -m) = μ ^ m (a, b)`. The case `m = 1` of the last identity is P. Hall's theorem
  `μ(a, b) = c_0 - c_1 + c_2 - ...`.
* `TauCeti.zetaPoly_comp_neg`: if `P` is a finite bounded Eulerian poset of rank `n`,
  then `Z(P, -x) = (-1) ^ n Z(P, x)`.

## Implementation notes

Put `η = ζ - 1` and `N = #P`. Then `η ^ k (a, b) = c_k(a, b)`, so `η ^ N = 0` and `ζ` is
unipotent. Its binomial power `ζ ^ r = ∑_{k < N} (r choose k) η ^ k`
(`TauCeti.binomialPow`) has the value `Z(a, b; r)` at `(a, b)`. It is `ζ ^ m` at a natural
number `m`, and `ζ ^ (-m) ζ ^ m = 1`, so `ζ ^ (-m) = μ ^ m`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University
  Press, 2012: Prop. 3.8.5, Prop. 3.12.1 and Prop. 3.16.1.
-/

public section

open Finset Polynomial IncidenceAlgebra

namespace TauCeti

variable (P : Type*) [PartialOrder P]

/-- The number `c_k(a, b)` of chains `a = t₀ < t₁ < ... < t_k = b` of length `k` from `a` to `b`,
each counted as its set of elements: a chain of `P` with `k + 1` elements that contains `a` and
`b` and lies in the interval `[a, b]`. -/
noncomputable def numChains [LocallyFiniteOrder P] (k : ℕ) (a b : P) : ℕ :=
  Nat.card {C : Finset P //
    IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ Icc a b ∧ #C = k + 1}

/-- The number of multichains `a = t₀ ≤ t₁ ≤ ... ≤ t_m = b` with `m` steps from `a` to `b`. Each
element of such a multichain lies in the interval `[a, b]`. -/
noncomputable def numMultichains [LocallyFiniteOrder P] (m : ℕ) (a b : P) : ℕ :=
  Nat.card {f : Fin (m + 1) → Icc a b // Monotone f ∧ (f 0 : P) = a ∧ (f (Fin.last m) : P) = b}

/-- The zeta polynomial `Z(a, b; x)` of the pair `a, b`: the sum over `k < #P` of `c_k(a, b)`
times the binomial polynomial `(x choose k) = x (x - 1) ... (x - k + 1) / k!`, where `c_k(a, b)`
counts the chains of length `k` from `a` to `b`. For `a = ⊥` and `b = ⊤` it is the zeta
polynomial of `P`. -/
noncomputable def zetaPoly [Fintype P] [LocallyFiniteOrder P] (a b : P) : ℚ[X] :=
  ∑ k ∈ range (Fintype.card P), (numChains P k a b : ℚ[X]) * Ring.choose (X : ℚ[X]) k

variable {P}

theorem numChains_def [LocallyFiniteOrder P] (k : ℕ) (a b : P) :
    numChains P k a b = Nat.card {C : Finset P //
      IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ Icc a b ∧ #C = k + 1} :=
  (rfl)

theorem numMultichains_def [LocallyFiniteOrder P] (m : ℕ) (a b : P) :
    numMultichains P m a b = Nat.card
      {f : Fin (m + 1) → Icc a b // Monotone f ∧ (f 0 : P) = a ∧ (f (Fin.last m) : P) = b} :=
  (rfl)

theorem zetaPoly_def [Fintype P] [LocallyFiniteOrder P] (a b : P) :
    zetaPoly P a b =
      ∑ k ∈ range (Fintype.card P), (numChains P k a b : ℚ[X]) * Ring.choose (X : ℚ[X]) k :=
  (rfl)

section Chains

variable [DecidableEq P] [LocallyFiniteOrder P]

open scoped Classical in
/-- The chains of length `k` from `a` to `b`, as a finset of finsets. -/
private noncomputable def chainFinset (k : ℕ) (a b : P) : Finset (Finset P) :=
  {C ∈ (Icc a b).powerset | IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C ∧ #C = k + 1}

private lemma mem_chainFinset {k : ℕ} {a b : P} {C : Finset P} :
    C ∈ chainFinset k a b ↔
      IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ Icc a b ∧ #C = k + 1 := by
  classical
  simp only [chainFinset, mem_filter, mem_powerset]
  tauto

private lemma numChains_eq_card (k : ℕ) (a b : P) : numChains P k a b = #(chainFinset k a b) := by
  rw [numChains, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ mem_chainFinset.symm)

/-- A chain from `a` to `x` does not contain an element `b` with `x < b`. -/
private lemma notMem_of_mem_chainFinset {k : ℕ} {a x b : P} {D : Finset P}
    (hD : D ∈ chainFinset k a x) (hxb : x < b) : b ∉ D := fun hb ↦ by
  obtain ⟨-, -, -, hDs, -⟩ := mem_chainFinset.1 hD
  exact lt_irrefl x (hxb.trans_le (mem_Icc.1 (hDs hb)).2)

/-- Two chains from `a` with the same set of elements have the same top element. -/
private lemma eq_of_mem_chainFinset {k l : ℕ} {a x y : P} {D : Finset P}
    (hx : D ∈ chainFinset k a x) (hy : D ∈ chainFinset l a y) : x = y := by
  obtain ⟨-, -, hxD, hxs, -⟩ := mem_chainFinset.1 hx
  obtain ⟨-, -, hyD, hys, -⟩ := mem_chainFinset.1 hy
  exact le_antisymm (mem_Icc.1 (hys hxD)).2 (mem_Icc.1 (hxs hyD)).2

/-- There is one chain of length `0` from `a` to `b` if `a = b`, and none otherwise. -/
@[simp]
theorem numChains_zero (a b : P) : numChains P 0 a b = if a = b then 1 else 0 := by
  rw [numChains_eq_card]
  split_ifs with h
  · subst h
    refine card_eq_one.2 ⟨{a}, eq_singleton_iff_unique_mem.2 ⟨?_, fun C hC ↦ ?_⟩⟩
    · rw [mem_chainFinset, coe_singleton, Icc_self]
      exact ⟨IsChain.singleton, mem_singleton_self a, mem_singleton_self a, subset_rfl,
        card_singleton a⟩
    · obtain ⟨-, ha, -, -, hc⟩ := mem_chainFinset.1 hC
      obtain ⟨c, rfl⟩ := card_eq_one.1 hc
      rw [mem_singleton.1 ha]
  · refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun C hC ↦ h ?_)
    obtain ⟨-, ha, hb, -, hc⟩ := mem_chainFinset.1 hC
    obtain ⟨c, rfl⟩ := card_eq_one.1 hc
    exact (mem_singleton.1 ha).trans (mem_singleton.1 hb).symm

/-- Erasing the top element `b` of a chain of length `k + 1` from `a` to `b` leaves a chain of
length `k` from `a` to some `x` with `a ≤ x < b`. -/
private lemma exists_erase_mem_chainFinset {k : ℕ} {a b : P} {C : Finset P}
    (hC : C ∈ chainFinset (k + 1) a b) : ∃ x ∈ Ico a b, C.erase b ∈ chainFinset k a x := by
  obtain ⟨hC, haC, hbC, hCs, hcard⟩ := mem_chainFinset.1 hC
  have hab : a ≠ b := by
    rintro rfl
    have := card_le_card hCs
    rw [Icc_self, card_singleton, hcard] at this
    omega
  obtain ⟨x, hx⟩ := (C.erase b).exists_maximal ⟨a, mem_erase.2 ⟨hab, haC⟩⟩
  obtain ⟨hxb, hxC⟩ := mem_erase.1 hx.prop
  have hDx : C.erase b ⊆ Icc a x := fun y hy ↦ by
    have hyC := mem_of_mem_erase hy
    refine mem_Icc.2 ⟨(mem_Icc.1 (hCs hyC)).1, ?_⟩
    rcases eq_or_ne y x with rfl | hyx
    · exact le_rfl
    exact (hC hyC hxC hyx).elim id (hx.2 hy)
  refine ⟨x, mem_Ico.2 ⟨(mem_Icc.1 (hCs hxC)).1, lt_of_le_of_ne (mem_Icc.1 (hCs hxC)).2 hxb⟩,
    mem_chainFinset.2 ⟨hC.mono (coe_subset.2 (erase_subset b C)), mem_erase.2 ⟨hab, haC⟩,
      hx.prop, hDx, by rw [card_erase_of_mem hbC, hcard, Nat.add_sub_cancel]⟩⟩

omit [DecidableEq P] in
/-- The chain recursion `c_(k + 1)(a, b) = ∑_{a ≤ x < b} c_k(a, x)`: removing the top element
`b` of a chain of length `k + 1` from `a` to `b` leaves a chain of length `k` from `a` to some
`x` with `a ≤ x < b`. -/
theorem numChains_succ (k : ℕ) (a b : P) :
    numChains P (k + 1) a b = ∑ x ∈ Ico a b, numChains P k a x := by
  classical
  simp only [numChains_eq_card]
  rw [← card_sigma]
  refine (card_bij (fun p _ ↦ insert b p.2) (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_)
    fun C hC ↦ ?_).symm
  · obtain ⟨hxab, hp⟩ := mem_sigma.1 hp
    obtain ⟨hax, hxb⟩ := mem_Ico.1 hxab
    obtain ⟨hD, haD, -, hDs, hcard⟩ := mem_chainFinset.1 hp
    rw [mem_chainFinset, coe_insert, card_insert_of_notMem (notMem_of_mem_chainFinset hp hxb),
      hcard]
    exact ⟨hD.insert fun d hd _ ↦ Or.inr ((mem_Icc.1 (hDs hd)).2.trans hxb.le),
      mem_insert_of_mem haD, mem_insert_self b _,
      insert_subset (right_mem_Icc.2 (hax.trans hxb.le))
        (hDs.trans (Icc_subset_Icc_right hxb.le)), rfl⟩
  · obtain ⟨hp₁, hp₂⟩ := mem_sigma.1 hp
    obtain ⟨hq₁, hq₂⟩ := mem_sigma.1 hq
    have h₂ : p.2 = q.2 := by
      rw [← erase_insert (notMem_of_mem_chainFinset hp₂ (mem_Ico.1 hp₁).2), hpq,
        erase_insert (notMem_of_mem_chainFinset hq₂ (mem_Ico.1 hq₁).2)]
    rw [h₂] at hp₂
    exact Sigma.ext (eq_of_mem_chainFinset hp₂ hq₂) (heq_of_eq h₂)
  · obtain ⟨x, hx, hD⟩ := exists_erase_mem_chainFinset hC
    obtain ⟨-, -, hbC, -, -⟩ := mem_chainFinset.1 hC
    exact ⟨⟨x, C.erase b⟩, mem_sigma.2 ⟨hx, hD⟩, insert_erase hbC⟩

/-- `(ζ - 1) ^ k (a, b)` is the number `c_k(a, b)` of chains of length `k` from `a` to `b`. -/
theorem zeta_sub_one_pow_apply {𝕜 : Type*} [Ring 𝕜] [DecidableLE P] (k : ℕ) (a b : P) :
    ((zeta 𝕜 - 1) ^ k : IncidenceAlgebra 𝕜 P) a b = numChains P k a b := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero, IncidenceAlgebra.one_apply, numChains_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [numChains_succ, Nat.cast_sum, pow_succ,
      IncidenceAlgebra.mul_apply, ← sum_subset Ico_subset_Icc_self fun x hx hx' ↦ ?_]
    · refine sum_congr rfl fun x hx ↦ ?_
      have hxb := (mem_Ico.1 hx).2
      simp [ih, hxb.le, hxb.ne]
    · obtain ⟨hax, hxb⟩ := mem_Icc.1 hx
      obtain rfl := hxb.eq_of_not_lt fun h ↦ hx' (mem_Ico.2 ⟨hax, h⟩)
      simp

/-- The element `ζ - 1` of the incidence algebra of a finite poset `P` has `(ζ - 1) ^ #P = 0`,
since a chain has at most `#P` elements. -/
theorem zeta_sub_one_pow_card {𝕜 : Type*} [Ring 𝕜] [Fintype P] [DecidableLE P] :
    ((zeta 𝕜 - 1) ^ Fintype.card P : IncidenceAlgebra 𝕜 P) = 0 := by
  refine ext fun a b _ ↦ ?_
  have h : numChains P (Fintype.card P) a b = 0 := by
    rw [numChains_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
    intro C hC
    obtain ⟨-, -, -, -, hcard⟩ := mem_chainFinset.1 hC
    have := card_le_univ C
    rw [hcard] at this
    omega
  rw [zeta_sub_one_pow_apply, IncidenceAlgebra.zero_apply, h, Nat.cast_zero]

end Chains

section Multichains

/-- Appending the top element `b` to an `m`-step multichain from `a` to some `x ∈ [a, b]` gives
the `(m + 1)`-step multichains from `a` to `b`. -/
private def multichainSuccEquiv [LocallyFiniteOrder P] (m : ℕ) (a b : P) :
    {f : Fin (m + 1 + 1) → P // Monotone f ∧ f 0 = a ∧ f (Fin.last (m + 1)) = b} ≃
      Σ x : Icc a b, {g : Fin (m + 1) → P // Monotone g ∧ g 0 = a ∧ g (Fin.last m) = x} where
  toFun
    | ⟨f, hf, h0, hl⟩ => ⟨⟨f (Fin.last m).castSucc, mem_Icc.2
        ⟨h0.ge.trans (hf (Fin.zero_le _)), (hf (Fin.le_last _)).trans hl.le⟩⟩,
      ⟨Fin.init f, fun _ _ h ↦ hf (Fin.castSucc_le_castSucc_iff.2 h),
        by rw [Fin.init, Fin.castSucc_zero, h0], rfl⟩⟩
  invFun
    | ⟨⟨x, hx⟩, ⟨g, hg, h0, hl⟩⟩ => ⟨Fin.snoc g b, by
        rw [← Fin.insertNth_last']
        exact Fin.insertNth_last_monotone hg b (hl.le.trans (mem_Icc.1 hx).2),
      by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0], Fin.snoc_last _ _⟩
  left_inv
    | ⟨f, hf, h0, hl⟩ => Subtype.ext <| (congrArg _ hl.symm).trans (Fin.snoc_init_self f)
  right_inv
    | ⟨⟨x, hx⟩, ⟨g, hg, h0, hl⟩⟩ => Sigma.subtype_ext
      (Subtype.ext ((Fin.snoc_castSucc (α := fun _ ↦ P) _ _ _).trans hl))
      (Fin.init_snoc (α := fun _ ↦ P) _ _)

/-- An `m`-step multichain from `a` to `b` takes its values in `[a, b]`, so it is the same as an
`m`-step multichain of maps into `[a, b]`. -/
private def multichainIccEquiv [LocallyFiniteOrder P] (m : ℕ) (a b : P) :
    {f : Fin (m + 1) → Icc a b // Monotone f ∧ (f 0 : P) = a ∧ (f (Fin.last m) : P) = b} ≃
      {f : Fin (m + 1) → P // Monotone f ∧ f 0 = a ∧ f (Fin.last m) = b} where
  toFun f := ⟨fun i ↦ f.val i, fun _ _ h ↦ f.property.1 h, f.property.2⟩
  invFun f := ⟨fun i ↦ ⟨f.val i, mem_Icc.2
      ⟨f.property.2.1.ge.trans (f.property.1 (Fin.zero_le i)),
        (f.property.1 (Fin.le_last i)).trans f.property.2.2.le⟩⟩,
    fun _ _ h ↦ f.property.1 h, f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are finitely many `m`-step multichains from `a` to `b`. -/
instance instFiniteMonotoneFinEndpoints [LocallyFiniteOrder P] {m : ℕ} {a b : P} :
    Finite {f : Fin (m + 1) → P // Monotone f ∧ f 0 = a ∧ f (Fin.last m) = b} :=
  Finite.of_equiv _ (multichainIccEquiv m a b)

/-- `numMultichains P m a b` is the number of monotone maps `f : Fin (m + 1) → P` with
`f 0 = a` and `f (Fin.last m) = b`. -/
theorem numMultichains_eq_natCard [LocallyFiniteOrder P] (m : ℕ) (a b : P) :
    numMultichains P m a b =
      Nat.card {f : Fin (m + 1) → P // Monotone f ∧ f 0 = a ∧ f (Fin.last m) = b} :=
  Nat.card_congr (multichainIccEquiv m a b)

/-- There is one `0`-step multichain from `a` to `b` if `a = b`, and none otherwise. -/
@[simp]
theorem numMultichains_zero [DecidableEq P] [LocallyFiniteOrder P] (a b : P) :
    numMultichains P 0 a b = if a = b then 1 else 0 := by
  rw [numMultichains_eq_natCard]
  split_ifs with h
  · subst h
    exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g ↦ Subtype.ext <| _root_.funext fun i ↦ by
      rw [Fin.fin_one_eq_zero i, f.property.2.1, g.property.2.1]⟩,
      ⟨⟨fun _ ↦ a, monotone_const, rfl, rfl⟩⟩⟩
  · exact Nat.card_eq_zero.2 (.inl ⟨fun f ↦ h (f.property.2.1.symm.trans f.property.2.2)⟩)

/-- The multichain recursion: an `(m + 1)`-step multichain from `a` to `b` is an `m`-step
multichain from `a` to some `x ∈ [a, b]` followed by `b`. -/
theorem numMultichains_succ [LocallyFiniteOrder P] (m : ℕ) (a b : P) :
    numMultichains P (m + 1) a b = ∑ x ∈ Icc a b, numMultichains P m a x := by
  simp only [numMultichains_eq_natCard]
  rw [Nat.card_congr (multichainSuccEquiv m a b), Nat.card_sigma,
    ← sum_coe_sort (Icc a b)]

/-- `ζ ^ m (a, b)` is the number of `m`-step multichains from `a` to `b`. -/
theorem zeta_pow_apply {𝕜 : Type*} [Semiring 𝕜] [DecidableEq P] [LocallyFiniteOrder P]
    [DecidableLE P] (m : ℕ) (a b : P) :
    (zeta 𝕜 ^ m : IncidenceAlgebra 𝕜 P) a b = numMultichains P m a b := by
  induction m generalizing b with
  | zero =>
    rw [pow_zero, IncidenceAlgebra.one_apply, numMultichains_zero]
    split_ifs <;> simp
  | succ m ih =>
    rw [numMultichains_succ, Nat.cast_sum, pow_succ, IncidenceAlgebra.mul_apply]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [zeta_of_le (mem_Icc.1 hx).2, mul_one, ih]

end Multichains

section ZetaPoly

variable [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [DecidableLE P]

/-- The value at `(a, b)` of the binomial power `ζ ^ r` is `Z(a, b; r)`. -/
private lemma binomialPow_zeta_apply (r : ℚ) (a b : P) :
    binomialPow (zeta ℚ : IncidenceAlgebra ℚ P) r a b = (zetaPoly P a b).eval r := by
  have hchoose (k : ℕ) : (Ring.choose (X : ℚ[X]) k).eval r = Ring.choose r k := by
    simpa using Ring.map_choose (evalRingHom r) X k
  rw [binomialPow_eq_sum zeta_sub_one_pow_card, IncidenceAlgebra.sum_apply, zetaPoly,
    eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [constSMul_apply, zeta_sub_one_pow_apply]
  simp [hchoose, mul_comm]

/-- The zeta polynomial evaluates at `m` to the number of `m`-step multichains and to
`ζ ^ m (a, b)`, and at `-m` to `μ ^ m (a, b)`. The case `m = 1` of the last identity is
P. Hall's theorem. -/
theorem eval_zetaPoly (a b : P) (m : ℕ) :
    (zetaPoly P a b).eval (m : ℚ) = numMultichains P m a b ∧
      (zetaPoly P a b).eval (m : ℚ) = (zeta ℚ ^ m : IncidenceAlgebra ℚ P) a b ∧
      (zetaPoly P a b).eval (-(m : ℚ)) = (mu ℚ ^ m : IncidenceAlgebra ℚ P) a b := by
  have hu : IsNilpotent ((zeta ℚ : IncidenceAlgebra ℚ P) - 1) := ⟨_, zeta_sub_one_pow_card⟩
  have hnat : binomialPow (zeta ℚ : IncidenceAlgebra ℚ P) (m : ℚ) = zeta ℚ ^ m :=
    binomialPow_natCast hu m
  have h : binomialPow (zeta ℚ : IncidenceAlgebra ℚ P) (-(m : ℚ)) * zeta ℚ ^ m = 1 := by
    rw [← hnat, binomialPow_neg_mul hu]
  have hneg : binomialPow (zeta ℚ : IncidenceAlgebra ℚ P) (-(m : ℚ)) = mu ℚ ^ m :=
    left_inv_eq_right_inv h (pow_mul_pow_eq_one m zeta_mul_mu)
  rw [← binomialPow_zeta_apply, ← binomialPow_zeta_apply, hnat, hneg]
  exact ⟨zeta_pow_apply m a b, rfl, rfl⟩

end ZetaPoly

section Eulerian

variable (P) in
/-- A poset graded by `ℕ` is Eulerian when its Möbius function is
`μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`, where `ρ` is the grade. -/
def IsEulerian [LocallyFiniteOrder P] [DecidableEq P] [GradeOrder ℕ P] : Prop :=
  ∀ s t : P, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s)

variable [LocallyFiniteOrder P] [DecidableEq P]

theorem isEulerian_iff [GradeOrder ℕ P] :
    IsEulerian P ↔ ∀ s t : P, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s) :=
  Iff.rfl

/-- In an Eulerian poset, `μ ^ m (s, t) = (-1) ^ ρ(s) ζ ^ m (s, t) (-1) ^ ρ(t)`. -/
theorem IsEulerian.mu_pow_apply {𝕜 : Type*} [Ring 𝕜] [GradeOrder ℕ P] [DecidableLE P]
    (hP : IsEulerian P)
    (m : ℕ) (s t : P) :
    (mu 𝕜 ^ m : IncidenceAlgebra 𝕜 P) s t =
      (-1) ^ grade ℕ s * (zeta 𝕜 ^ m : IncidenceAlgebra 𝕜 P) s t * (-1) ^ grade ℕ t := by
  have hsq (x : P) : ((-1 : 𝕜) ^ grade ℕ x) * (-1) ^ grade ℕ x = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  induction m generalizing t with
  | zero =>
    rw [pow_zero, pow_zero, IncidenceAlgebra.one_apply]
    split_ifs with h
    · rw [h, mul_one, hsq]
    · rw [mul_zero, zero_mul]
  | succ m ih =>
    rw [pow_succ, pow_succ, IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply, mul_sum,
      sum_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    have hxt := (mem_Icc.1 hx).2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (grade_mono hxt : grade ℕ x ≤ grade ℕ t)
    have hμ : mu 𝕜 x t = (-1) ^ d := by
      rw [← map_mu (Int.castRingHom 𝕜) (map_one _), hP x t hxt, hd, Nat.add_sub_cancel_left]
      simp
    rw [ih, hμ, zeta_of_le hxt, hd]
    simp [pow_add, mul_assoc]

/-- Reciprocity of the zeta polynomial: if `P` is a finite bounded Eulerian poset of rank `n`,
then `Z(P, -x) = (-1) ^ n Z(P, x)`. -/
theorem zetaPoly_comp_neg [Fintype P] [BoundedOrder P] [GradeMinOrder ℕ P] (hP : IsEulerian P) :
    (zetaPoly P ⊥ ⊤).comp (-X) = (-1) ^ grade ℕ (⊤ : P) * zetaPoly P ⊥ ⊤ := by
  classical
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := (Nat.cast : ℕ → ℚ)) Nat.cast_injective fun m ↦ ?_)
  simp [eval_comp, (eval_zetaPoly ⊥ ⊤ m).2.2, (eval_zetaPoly ⊥ ⊤ m).2.1, hP.mu_pow_apply,
    mul_comm]

end Eulerian

end TauCeti
