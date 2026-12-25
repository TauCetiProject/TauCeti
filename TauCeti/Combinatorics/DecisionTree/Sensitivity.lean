/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Combinatorics.DecisionTree.Basic
public import TauCeti.Logic.Equiv.BitFlip
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Pairwise
import TauCeti.Data.Finset.PairwiseDisjoint

/-!
# Certificates, sensitivity and block sensitivity

Let `f : (Fin n → Bool) → Bool` be a Boolean function on `n` variables. A set `S` of variables
is a certificate for `f` at the input `x` when every input that agrees with `x` on `S` has the
value `f x`. The certificate complexity `C(f)` is the largest, over all inputs, of the least size
of a certificate. The sensitivity `s(f)` is the largest, over all inputs `x`, of the number of
variables whose flip changes the value of `f` at `x`; the block sensitivity `bs(f)` is the same
with pairwise disjoint blocks of variables in place of single variables.

This file defines these measures and proves the chain `s(f) ≤ bs(f) ≤ C(f) ≤ D(f)`, where `D(f)`
is the decision-tree complexity. The sensitive single variables at `x` form disjoint sensitive
blocks, and a certificate at `x` meets every sensitive block at `x`, in distinct variables for
disjoint blocks. For a decision tree computing `f`, the variables queried on the path of `x` form
a certificate at `x` with at most as many elements as the depth of the tree.

Two facts about sensitive blocks enter the Nisan–Smolensky bound. A maximal disjoint
family of small sensitive blocks gives a set meeting all small sensitive blocks at the
same input. Disjoint sensitive blocks of a restriction can be taken outside
the fixed set by removing the fixed variables from each block.

## Main definitions

* `TauCeti.flipBlock x B`: the input `x` with the variables of `B` negated.
* `TauCeti.IsCertificate f x S`: every input that agrees with `x` on `S` has the value `f x`.
* `TauCeti.certComplexityAt f x`: the least size of a certificate for `f` at `x`.
* `TauCeti.certComplexity f`: the certificate complexity `C(f)`.
* `TauCeti.certComplexityOn f b`: the largest certificate complexity at an input where `f` takes
  the value `b`.
* `TauCeti.sensitivityAt f x` and `TauCeti.sensitivity f`: the sensitivity at `x` and `s(f)`.
* `TauCeti.blockSensitivityAt f x` and `TauCeti.blockSensitivity f`: the block sensitivity at
  `x` and `bs(f)`.

## Main results

* `TauCeti.certComplexityAt_le_iff`: the certificate complexity at `x` is at most `k` exactly
  when some certificate at `x` has at most `k` variables.
* `TauCeti.certComplexity_eq_max`: `C(f)` is the larger of the certificate complexities on the
  inputs with value `false` and on the inputs with value `true`.
* `TauCeti.certComplexity_eq_zero_iff`: `C(f) = 0` exactly when `f` is constant.
* `TauCeti.certComplexityOn_piecewise_le`: fixing a set of variables does not raise `C^(b)(f)`.
* `TauCeti.sensitivity_extend_le`: fixing all variables outside the range of an embedding does
  not raise `s(f)`.
* `TauCeti.blockSensitivityAt_eq_zero_iff`: the block sensitivity at `x` is `0` exactly when `f`
  is constant.
* `Finset.flipBlock_piecewise_sdiff`: a flip before fixing variables has the same effect
  as flipping only the remaining variables afterwards.
* `TauCeti.exists_card_eq_blockSensitivityAt_piecewise`: the block sensitivity of a
  restriction is witnessed by blocks of the original function outside the fixed set.
* `TauCeti.blockSensitivityAt_piecewise_le`: fixing variables does not raise block
  sensitivity at the corresponding input.
* `TauCeti.blockSensitivity_piecewise_le`: fixing variables cannot raise block sensitivity.
* `TauCeti.exists_card_le_mul_blockSensitivityAt`: a set of at most
  `k * blockSensitivityAt f x` variables meets every sensitive block at `x` of size at most `k`.
* `TauCeti.sensitivity_le_blockSensitivity`: `s(f) ≤ bs(f)`.
* `TauCeti.blockSensitivity_le_certComplexity`: `bs(f) ≤ C(f)`.
* `TauCeti.DecisionTree.isCertificate_queriedVars`: the variables that a decision tree queries on
  the path of `x` form a certificate at `x` for the function it computes.
* `TauCeti.certComplexity_le_decisionTreeDepth`: `C(f) ≤ D(f)`.

## References

* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Definitions 1 and 2 and
  Proposition 1; their Theorem 9 states the weaker bound `bs(f) ≤ D(f)`.
* Noam Nisan and Roman Smolensky, depth bound in Buhrman and de Wolf's preprint,
  Lemmas 5 and 6 and Theorem 12, p. 16. Here the packing argument uses small sensitive
  blocks directly.
-/

public section

open Finset
open scoped symmDiff

namespace TauCeti

variable {n : ℕ}

/-! ### Flipping a block of variables -/

/-- The input `x` with the variables of the block `B` negated. -/
def flipBlock (x : Fin n → Bool) (B : Finset (Fin n)) : Fin n → Bool :=
  B.piecewise (fun i => !x i) x

/-- Flipping a block is the piecewise function that negates `x` on the block and keeps `x`
outside it. -/
theorem flipBlock_eq_piecewise (x : Fin n → Bool) (B : Finset (Fin n)) :
    flipBlock x B = B.piecewise (fun i => !x i) x :=
  (rfl)

/-- The value of `flipBlock x B` at a variable `i`. -/
theorem flipBlock_apply (x : Fin n → Bool) (B : Finset (Fin n)) (i : Fin n) :
    flipBlock x B i = if i ∈ B then !x i else x i :=
  (rfl)

/-- Flipping a block negates the variables of the block. -/
@[simp]
theorem flipBlock_apply_of_mem {x : Fin n → Bool} {B : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ B) : flipBlock x B i = !x i :=
  piecewise_eq_of_mem _ _ _ hi

/-- Flipping a block does not change the variables outside the block. -/
@[simp]
theorem flipBlock_apply_of_notMem {x : Fin n → Bool} {B : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ B) : flipBlock x B i = x i :=
  piecewise_eq_of_notMem _ _ _ hi

/-- Flipping the empty block does not change the input. -/
@[simp]
theorem flipBlock_empty (x : Fin n → Bool) : flipBlock x ∅ = x :=
  piecewise_empty _ _

/-- Flipping the singleton block `{i}` is the bit flip `bitFlip i`. -/
@[simp]
theorem flipBlock_singleton (x : Fin n → Bool) (i : Fin n) : flipBlock x {i} = bitFlip i x := by
  ext j
  by_cases h : j = i <;> simp [h]

/-- Flipping the block `B` and then the block `C` flips the symmetric difference `B ∆ C`. -/
@[simp]
theorem flipBlock_flipBlock_symmDiff (x : Fin n → Bool) (B C : Finset (Fin n)) :
    flipBlock (flipBlock x B) C = flipBlock x (B ∆ C) := by
  ext i
  by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;> simp [hB, hC, mem_symmDiff]

/-- Flipping the same block twice gives back the input. -/
theorem flipBlock_flipBlock (x : Fin n → Bool) (B : Finset (Fin n)) :
    flipBlock (flipBlock x B) B = x := by
  simp

/-- Every input `y` is obtained from `x` by flipping the block of variables where they differ. -/
theorem flipBlock_filter_ne (x y : Fin n → Bool) : flipBlock x {i | x i ≠ y i} = y := by
  ext i
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

/-- Fixing variables in `S` after flipping `B` gives the same input as fixing them first
and then flipping only the variables of `B` outside `S`. -/
theorem _root_.Finset.flipBlock_piecewise_sdiff (S B : Finset (Fin n)) (a x : Fin n → Bool) :
    flipBlock (S.piecewise a x) (B \ S) = S.piecewise a (flipBlock x B) := by
  ext i
  by_cases hi : i ∈ S <;> simp [flipBlock_apply, hi]

/-! ### Certificates and certificate complexity -/

/-- A set `S` of variables is a certificate for `f` at `x` when every input that agrees with `x`
on `S` has the value `f x`. -/
def IsCertificate (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ y : Fin n → Bool, (∀ i ∈ S, y i = x i) → f y = f x

/-- The defining property of a certificate. -/
theorem isCertificate_iff {f : (Fin n → Bool) → Bool} {x : Fin n → Bool} {S : Finset (Fin n)} :
    IsCertificate f x S ↔ ∀ y : Fin n → Bool, (∀ i ∈ S, y i = x i) → f y = f x := by
  rw [IsCertificate]

variable {f : (Fin n → Bool) → Bool} {x : Fin n → Bool} {S T : Finset (Fin n)}

/-- An input that agrees on a certificate at `x` with `x` has the value `f x`. -/
theorem IsCertificate.apply_eq (hS : IsCertificate f x S) {y : Fin n → Bool}
    (hy : ∀ i ∈ S, y i = x i) : f y = f x :=
  isCertificate_iff.1 hS y hy

/-- A set of variables that contains a certificate is a certificate. -/
theorem IsCertificate.mono (hS : IsCertificate f x S) (hST : S ⊆ T) : IsCertificate f x T :=
  isCertificate_iff.2 fun _ hy => hS.apply_eq fun i hi => hy i (hST hi)

/-- The set of all variables is a certificate at every input. -/
@[simp]
theorem isCertificate_univ (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    IsCertificate f x univ :=
  isCertificate_iff.2 fun y hy => by rw [show y = x from funext fun i => hy i (mem_univ i)]

/-- The empty set is a certificate at `x` exactly when every input has the value `f x`. -/
theorem isCertificate_empty_iff : IsCertificate f x ∅ ↔ ∀ y, f y = f x := by
  simp [isCertificate_iff]

/-- A certificate at `x` meets every block whose flip changes the value of `f` at `x`. -/
theorem IsCertificate.inter_nonempty (hS : IsCertificate f x S) {B : Finset (Fin n)}
    (hB : f (flipBlock x B) ≠ f x) : (S ∩ B).Nonempty := by
  rw [← not_disjoint_iff_nonempty_inter]
  exact fun hSB => hB (hS.apply_eq fun i hi => flipBlock_apply_of_notMem (disjoint_left.1 hSB hi))

variable (f x) in
/-- The certificate complexity of `f` at `x`: the least size of a certificate for `f` at `x`. -/
noncomputable def certComplexityAt : ℕ :=
  sInf (card '' {S | IsCertificate f x S})

variable (f x) in
/-- Some certificate at `x` has exactly `certComplexityAt f x` variables. -/
theorem exists_isCertificate_card_eq :
    ∃ S, IsCertificate f x S ∧ #S = certComplexityAt f x := by
  rw [certComplexityAt]
  exact Nat.sInf_mem (s := card '' {S | IsCertificate f x S}) ⟨_, univ, isCertificate_univ f x, rfl⟩

/-- The certificate complexity at `x` is at most the size of each certificate at `x`. -/
theorem IsCertificate.certComplexityAt_le (hS : IsCertificate f x S) :
    certComplexityAt f x ≤ #S := by
  rw [certComplexityAt]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- The certificate complexity at `x` is at most `k` exactly when some certificate at `x` has at
most `k` variables. -/
theorem certComplexityAt_le_iff {k : ℕ} :
    certComplexityAt f x ≤ k ↔ ∃ S, IsCertificate f x S ∧ #S ≤ k := by
  refine ⟨fun h => ?_, fun ⟨S, hS, hk⟩ => hS.certComplexityAt_le.trans hk⟩
  obtain ⟨S, hS, hcard⟩ := exists_isCertificate_card_eq f x
  exact ⟨S, hS, hcard.trans_le h⟩

variable (f x) in
/-- The certificate complexity at an input is at most the number `n` of variables. -/
theorem certComplexityAt_le : certComplexityAt f x ≤ n :=
  (isCertificate_univ f x).certComplexityAt_le.trans_eq (card_fin n)

/-- The certificate complexity at `x` is `0` exactly when every input has the value `f x`. -/
theorem certComplexityAt_eq_zero_iff : certComplexityAt f x = 0 ↔ ∀ y, f y = f x := by
  rw [← Nat.le_zero, certComplexityAt_le_iff]
  simp [isCertificate_empty_iff]

/-- A constant Boolean function has certificate complexity `0` at every input. -/
@[simp]
theorem certComplexityAt_const (b : Bool) : certComplexityAt (fun _ : Fin n → Bool => b) x = 0 :=
  certComplexityAt_eq_zero_iff.2 fun _ => rfl

variable (f) in
/-- The certificate complexity `C(f)`: the largest certificate complexity at an input. -/
noncomputable def certComplexity : ℕ :=
  univ.sup (certComplexityAt f)

variable (f x) in
/-- The certificate complexity at an input is at most `C(f)`. -/
theorem certComplexityAt_le_certComplexity : certComplexityAt f x ≤ certComplexity f := by
  rw [certComplexity]
  exact le_sup (mem_univ x)

/-- `C(f) ≤ k` exactly when the certificate complexity at every input is at most `k`. -/
theorem certComplexity_le_iff {k : ℕ} :
    certComplexity f ≤ k ↔ ∀ x, certComplexityAt f x ≤ k := by
  simp [certComplexity]

variable (f) in
/-- Some input has certificate complexity exactly `C(f)`. -/
theorem exists_certComplexityAt_eq_certComplexity :
    ∃ x, certComplexityAt f x = certComplexity f := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (certComplexityAt f)
  exact ⟨x, hx.symm⟩

variable (f) in
/-- The certificate complexity of a Boolean function on `n` variables is at most `n`. -/
theorem certComplexity_le : certComplexity f ≤ n :=
  certComplexity_le_iff.2 (certComplexityAt_le f)

/-- The certificate complexity of a Boolean function is `0` exactly when the function is
constant. -/
theorem certComplexity_eq_zero_iff : certComplexity f = 0 ↔ ∃ b, f = fun _ => b := by
  rw [← Nat.le_zero, certComplexity_le_iff]
  simp only [Nat.le_zero, certComplexityAt_eq_zero_iff]
  refine ⟨fun h => ⟨f fun _ => false, funext fun y => h _ y⟩, ?_⟩
  rintro ⟨b, rfl⟩ _ _
  rfl

/-- A constant Boolean function has certificate complexity `0`. -/
@[simp]
theorem certComplexity_const (b : Bool) : certComplexity (fun _ : Fin n → Bool => b) = 0 :=
  certComplexity_eq_zero_iff.2 ⟨b, rfl⟩

variable (f) in
/-- The `b`-certificate complexity `C^(b)(f)`: the largest certificate complexity at an input
where `f` takes the value `b`, and `0` when there is no such input. -/
noncomputable def certComplexityOn (b : Bool) : ℕ :=
  ({x | f x = b} : Finset (Fin n → Bool)).sup (certComplexityAt f)

/-- The certificate complexity at an input where `f` takes the value `b` is at most
`C^(b)(f)`. -/
theorem certComplexityAt_le_certComplexityOn {b : Bool} (hx : f x = b) :
    certComplexityAt f x ≤ certComplexityOn f b := by
  rw [certComplexityOn]
  exact le_sup (mem_filter.2 ⟨mem_univ x, hx⟩)

/-- `C^(b)(f) ≤ k` exactly when the certificate complexity at every input where `f` takes the
value `b` is at most `k`. -/
theorem certComplexityOn_le_iff {b : Bool} {k : ℕ} :
    certComplexityOn f b ≤ k ↔ ∀ x, f x = b → certComplexityAt f x ≤ k := by
  simp [certComplexityOn]

variable (f) in
/-- `C^(b)(f)` is at most `C(f)`. -/
theorem certComplexityOn_le_certComplexity (b : Bool) :
    certComplexityOn f b ≤ certComplexity f :=
  certComplexityOn_le_iff.2 fun x _ => certComplexityAt_le_certComplexity f x

variable (f) in
/-- `C^(b)(f)` of a Boolean function on `n` variables is at most `n`. -/
theorem certComplexityOn_le (b : Bool) : certComplexityOn f b ≤ n :=
  (certComplexityOn_le_certComplexity f b).trans (certComplexity_le f)

/-- A constant Boolean function has `C^(c)` equal to `0` for each value `c`. -/
@[simp]
theorem certComplexityOn_const (b c : Bool) :
    certComplexityOn (fun _ : Fin n → Bool => b) c = 0 :=
  Nat.le_zero.1 (certComplexityOn_le_iff.2 fun x _ => (certComplexityAt_const (x := x) b).le)

variable (f) in
/-- `C(f)` is the larger of `C^(0)(f)` and `C^(1)(f)`, since every input has one of the two
values. -/
theorem certComplexity_eq_max :
    certComplexity f = max (certComplexityOn f false) (certComplexityOn f true) := by
  refine le_antisymm (certComplexity_le_iff.2 fun x => ?_) (max_le ?_ ?_)
  · cases hx : f x
    · exact (certComplexityAt_le_certComplexityOn hx).trans (le_max_left _ _)
    · exact (certComplexityAt_le_certComplexityOn hx).trans (le_max_right _ _)
  all_goals exact certComplexityOn_le_certComplexity f _

/-- Fixing the variables of `S` to the values of `a` does not raise the certificate complexity:
at `y`, the function `fun z => f (S.piecewise a z)` has certificate complexity at most that of `f`
at `S.piecewise a y`, the input that agrees with `a` on `S` and with `y` elsewhere. -/
theorem certComplexityAt_piecewise_le {a y : Fin n → Bool} :
    certComplexityAt (fun z => f (S.piecewise a z)) y ≤ certComplexityAt f (S.piecewise a y) := by
  -- A certificate for `f` at `S.piecewise a y`, with the variables of `S` removed.
  obtain ⟨T, hT, hcard⟩ := exists_isCertificate_card_eq f (S.piecewise a y)
  refine certComplexityAt_le_iff.2 ⟨T \ S, isCertificate_iff.2 fun z hz => ?_,
    hcard ▸ card_le_card sdiff_subset⟩
  refine hT.apply_eq fun i hi => ?_
  by_cases hiS : i ∈ S
  · simp [hiS]
  · simp [hiS, hz i (mem_sdiff.2 ⟨hi, hiS⟩)]

/-- Fixing the variables of `S` to the values of `a` does not raise `C^(b)`. -/
theorem certComplexityOn_piecewise_le {a : Fin n → Bool} {b : Bool} :
    certComplexityOn (fun z => f (S.piecewise a z)) b ≤ certComplexityOn f b :=
  certComplexityOn_le_iff.2 fun _ hy =>
    certComplexityAt_piecewise_le.trans (certComplexityAt_le_certComplexityOn hy)

/-! ### Sensitivity and block sensitivity -/

variable (f x) in
/-- The sensitivity of `f` at `x`: the number of variables whose flip changes the value of `f`
at `x`. -/
def sensitivityAt : ℕ :=
  #{i | f (flipBlock x {i}) ≠ f x}

/-- The sensitivity at `x` is the number of variables whose flip changes the value of `f` at
`x`. -/
theorem sensitivityAt_eq_card : sensitivityAt f x = #{i | f (flipBlock x {i}) ≠ f x} := by
  rw [sensitivityAt]

/-- The sensitivity of `f` at `x` is `n` if and only if each bit flip at `x` changes the value
of `f`. -/
theorem sensitivityAt_eq_iff_forall_bitFlip_ne :
    sensitivityAt f x = n ↔ ∀ i, f (bitFlip i x) ≠ f x := by
  simpa [sensitivityAt_eq_card] using
    card_filter_eq_iff (s := univ) (p := fun i => f (flipBlock x {i}) ≠ f x)

variable (f) in
/-- The sensitivity `s(f)`: the largest sensitivity at an input. -/
def sensitivity : ℕ :=
  univ.sup (sensitivityAt f)

variable (f x) in
/-- The sensitivity at an input is at most `s(f)`. -/
theorem sensitivityAt_le_sensitivity : sensitivityAt f x ≤ sensitivity f := by
  rw [sensitivity]
  exact le_sup (mem_univ x)

/-- `s(f) ≤ k` exactly when the sensitivity at every input is at most `k`. -/
theorem sensitivity_le_iff {k : ℕ} : sensitivity f ≤ k ↔ ∀ x, sensitivityAt f x ≤ k := by
  simp [sensitivity]

variable (f) in
/-- Some input has sensitivity exactly `s(f)`. -/
theorem exists_sensitivityAt_eq_sensitivity : ∃ x, sensitivityAt f x = sensitivity f := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (sensitivityAt f)
  exact ⟨x, hx.symm⟩

/-- A constant Boolean function has sensitivity `0` at every input. -/
@[simp]
theorem sensitivityAt_const (b : Bool) : sensitivityAt (fun _ : Fin n → Bool => b) x = 0 := by
  simp [sensitivityAt_eq_card]

/-- If the variables outside the range of an embedding `e` are fixed to the values of `a`, then the
sensitivity of the resulting function at `z` is at most that of `f` at `Function.extend e z a`. -/
theorem sensitivityAt_extend_le {m : ℕ} {e : Fin m ↪ Fin n} {a : Fin n → Bool} {z : Fin m → Bool} :
    sensitivityAt (fun y => f (Function.extend e y a)) z ≤
      sensitivityAt f (Function.extend e z a) := by
  rw [sensitivityAt_eq_card, sensitivityAt_eq_card]
  refine card_le_card_of_injOn e (fun i hi => ?_) e.injective.injOn
  simpa [bitFlip_apply, e.injective.extend_update, e.injective.extend_apply] using hi

/-- Fixing all variables outside the range of an embedding `e` does not raise `s(f)`. -/
theorem sensitivity_extend_le {m : ℕ} {e : Fin m ↪ Fin n} {a : Fin n → Bool} :
    sensitivity (fun y => f (Function.extend e y a)) ≤ sensitivity f :=
  sensitivity_le_iff.2 fun _ => sensitivityAt_extend_le.trans (sensitivityAt_le_sensitivity f _)

open Classical in
variable (f x) in
/-- The block sensitivity of `f` at `x`: the largest number of pairwise disjoint blocks of
variables whose flip changes the value of `f` at `x`. -/
noncomputable def blockSensitivityAt : ℕ :=
  ({𝓑 | (𝓑 : Set (Finset (Fin n))).PairwiseDisjoint id ∧ ∀ B ∈ 𝓑, f (flipBlock x B) ≠ f x} :
    Finset (Finset (Finset (Fin n)))).sup card

/-- A family of pairwise disjoint blocks whose flips change the value of `f` at `x` has at most
`blockSensitivityAt f x` members. -/
theorem card_le_blockSensitivityAt {𝓑 : Finset (Finset (Fin n))}
    (h𝓑 : (𝓑 : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hf : ∀ B ∈ 𝓑, f (flipBlock x B) ≠ f x) : #𝓑 ≤ blockSensitivityAt f x := by
  rw [blockSensitivityAt]
  refine le_sup (f := card) ?_
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨h𝓑, hf⟩

/-- A block whose flip changes the value of `f` at `x` is nonempty. -/
theorem nonempty_of_flipBlock_ne {B : Finset (Fin n)} (hB : f (flipBlock x B) ≠ f x) :
    B.Nonempty :=
  ne_empty_iff_nonempty.1 fun h => hB (by rw [h, flipBlock_empty])

/-- A family of pairwise disjoint blocks whose flips change the value of `f` at `x` has fewer
than `blockSensitivityAt f x` members when one more such block is disjoint from all of them. -/
theorem card_lt_blockSensitivityAt {𝓑 : Finset (Finset (Fin n))}
    (h𝓑 : (𝓑 : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hf : ∀ B ∈ 𝓑, f (flipBlock x B) ≠ f x) {D : Finset (Fin n)} (hD : f (flipBlock x D) ≠ f x)
    (hD𝓑 : ∀ B ∈ 𝓑, Disjoint D B) : #𝓑 < blockSensitivityAt f x := by
  classical
  have hD𝓑' : D ∉ 𝓑 := fun h => (nonempty_of_flipBlock_ne hD).ne_empty
    (disjoint_self.1 (hD𝓑 D h))
  rw [Nat.lt_iff_add_one_le, ← card_insert_of_notMem hD𝓑']
  refine card_le_blockSensitivityAt ?_ ?_
  · rw [coe_insert]
    exact h𝓑.insert fun B hB _ => hD𝓑 B hB
  · simp only [mem_insert, forall_eq_or_imp]
    exact ⟨hD, hf⟩

/-- The block sensitivity at `x` is at most `k` exactly when every family of pairwise disjoint
blocks whose flips change the value of `f` at `x` has at most `k` members. -/
theorem blockSensitivityAt_le_iff {k : ℕ} :
    blockSensitivityAt f x ≤ k ↔ ∀ 𝓑 : Finset (Finset (Fin n)),
      (𝓑 : Set (Finset (Fin n))).PairwiseDisjoint id →
        (∀ B ∈ 𝓑, f (flipBlock x B) ≠ f x) → #𝓑 ≤ k := by
  simp [blockSensitivityAt]

variable (f x) in
/-- At most `k * blockSensitivityAt f x` variables suffice to meet every sensitive block
at `x` of size at most `k`. The bound is local to `x` and includes `k = 0`. -/
theorem exists_card_le_mul_blockSensitivityAt (k : ℕ) :
    ∃ S : Finset (Fin n), #S ≤ k * blockSensitivityAt f x ∧
      ∀ B : Finset (Fin n), #B ≤ k → f (flipBlock x B) ≠ f x → ¬Disjoint B S := by
  let F : Finset (Finset (Fin n)) := {B | #B ≤ k ∧ f (flipBlock x B) ≠ f x}
  obtain ⟨𝓑, hsub, hd, hmax⟩ := F.exists_subset_pairwiseDisjoint_forall_disjoint_biUnion_mem
  have hs (B) (hB : B ∈ 𝓑) : #B ≤ k ∧ f (flipBlock x B) ≠ f x :=
    (mem_filter.1 (hsub hB)).2
  refine ⟨𝓑.biUnion id, ?_, fun B hBk hB => ?_⟩
  · rw [mul_comm]
    exact (card_biUnion_le_card_mul 𝓑 id k fun B hB => (hs B hB).1).trans
      (Nat.mul_le_mul_right k (card_le_blockSensitivityAt hd fun B hB => (hs B hB).2))
  · exact not_disjoint_biUnion_of_forall_disjoint_biUnion_mem hmax
      (mem_filter.2 ⟨mem_univ B, hBk, hB⟩) (nonempty_of_flipBlock_ne hB)

variable (f x) in
/-- Some family of pairwise disjoint blocks whose flips change the value of `f` at `x` has
exactly `blockSensitivityAt f x` members. -/
theorem exists_card_eq_blockSensitivityAt :
    ∃ 𝓑 : Finset (Finset (Fin n)), (𝓑 : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ B ∈ 𝓑, f (flipBlock x B) ≠ f x) ∧ #𝓑 = blockSensitivityAt f x := by
  classical
  rw [blockSensitivityAt]
  obtain ⟨𝓑, h𝓑, hcard⟩ := exists_mem_eq_sup
    ({𝓑 | (𝓑 : Set (Finset (Fin n))).PairwiseDisjoint id ∧ ∀ B ∈ 𝓑, f (flipBlock x B) ≠ f x} :
      Finset (Finset (Finset (Fin n)))) ⟨∅, by simp⟩ card
  obtain ⟨-, h𝓑, hf⟩ := mem_filter.1 h𝓑
  exact ⟨𝓑, h𝓑, hf, hcard.symm⟩

variable (f S) in
/-- At the input obtained by fixing `S` to `a`, the original function has a disjoint
family of sensitive blocks outside `S` as large as the block sensitivity of the
restriction at `y`. -/
theorem exists_card_eq_blockSensitivityAt_piecewise (a y : Fin n → Bool) :
    ∃ 𝓑 : Finset (Finset (Fin n)), (𝓑 : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ B ∈ 𝓑, f (flipBlock (S.piecewise a y) B) ≠ f (S.piecewise a y)) ∧
      (∀ B ∈ 𝓑, Disjoint S B) ∧
      #𝓑 = blockSensitivityAt (fun z => f (S.piecewise a z)) y := by
  obtain ⟨𝓑, hd, hs, hcard⟩ :=
    exists_card_eq_blockSensitivityAt (fun z => f (S.piecewise a z)) y
  have h (B) (hB : B ∈ 𝓑) : f (flipBlock (S.piecewise a y) (B \ S)) ≠ f (S.piecewise a y) := by
    rw [S.flipBlock_piecewise_sdiff]
    exact hs B hB
  -- Distinct disjoint blocks stay distinct since their remainders are nonempty.
  have hinj : Set.InjOn (· \ S) (𝓑 : Set (Finset (Fin n))) := by
    intro B hB C hC heq
    obtain ⟨i, hi⟩ := nonempty_of_flipBlock_ne (h B hB)
    have hi' : i ∈ C \ S := (congrArg (i ∈ ·) heq).mp hi
    exact hd.elim_finset hB hC i (sdiff_subset hi) (sdiff_subset hi')
  refine ⟨𝓑.image (· \ S), hd.image_finset_of_le (fun _ => sdiff_subset), ?_, ?_, ?_⟩
  · simpa using h
  · exact forall_mem_image.2 fun _ _ => disjoint_sdiff
  · rw [card_image_of_injOn hinj, hcard]

/-- Fixing the variables of `S` to the values of `a` does not raise the block sensitivity
at the corresponding input. -/
theorem blockSensitivityAt_piecewise_le {a y : Fin n → Bool} :
    blockSensitivityAt (fun z => f (S.piecewise a z)) y ≤
      blockSensitivityAt f (S.piecewise a y) := by
  obtain ⟨𝓑, hd, hs, -, hcard⟩ := exists_card_eq_blockSensitivityAt_piecewise f S a y
  exact hcard.ge.trans (card_le_blockSensitivityAt hd hs)

variable (f) in
/-- The block sensitivity `bs(f)`: the largest block sensitivity at an input. -/
noncomputable def blockSensitivity : ℕ :=
  univ.sup (blockSensitivityAt f)

variable (f x) in
/-- The block sensitivity at an input is at most `bs(f)`. -/
theorem blockSensitivityAt_le_blockSensitivity :
    blockSensitivityAt f x ≤ blockSensitivity f := by
  rw [blockSensitivity]
  exact le_sup (mem_univ x)

/-- `bs(f) ≤ k` exactly when the block sensitivity at every input is at most `k`. -/
theorem blockSensitivity_le_iff {k : ℕ} :
    blockSensitivity f ≤ k ↔ ∀ x, blockSensitivityAt f x ≤ k := by
  simp [blockSensitivity]

/-- Fixing variables cannot increase the block sensitivity of a Boolean function. -/
theorem blockSensitivity_piecewise_le {a : Fin n → Bool} :
    blockSensitivity (fun z => f (S.piecewise a z)) ≤ blockSensitivity f :=
  blockSensitivity_le_iff.2 fun _ =>
    blockSensitivityAt_piecewise_le.trans (blockSensitivityAt_le_blockSensitivity f _)

variable (f) in
/-- Some input has block sensitivity exactly `bs(f)`. -/
theorem exists_blockSensitivityAt_eq_blockSensitivity :
    ∃ x, blockSensitivityAt f x = blockSensitivity f := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
  exact ⟨x, hx.symm⟩

/-- The block sensitivity at `x` is `0` exactly when every input has the value `f x`. -/
theorem blockSensitivityAt_eq_zero_iff : blockSensitivityAt f x = 0 ↔ ∀ y, f y = f x := by
  refine ⟨fun h y => ?_, fun h => Nat.le_zero.1 <| blockSensitivityAt_le_iff.2 fun 𝓑 _ hf => ?_⟩
  · -- Otherwise the variables where `y` differs from `x` form a sensitive block.
    by_contra hy
    have := card_lt_blockSensitivityAt (𝓑 := ∅) (by simp) (by simp) (D := {i | x i ≠ y i})
      (by rwa [flipBlock_filter_ne]) (by simp)
    rw [h, card_empty] at this
    exact this.false
  · rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun B hB => hf B hB (h _)

/-- A constant Boolean function has block sensitivity `0` at every input. -/
@[simp]
theorem blockSensitivityAt_const (b : Bool) :
    blockSensitivityAt (fun _ : Fin n → Bool => b) x = 0 :=
  blockSensitivityAt_eq_zero_iff.2 fun _ => rfl

/-! ### The chain `s(f) ≤ bs(f) ≤ C(f) ≤ D(f)` -/

variable (f x) in
/-- The sensitivity at `x` is at most the block sensitivity at `x`. -/
theorem sensitivityAt_le_blockSensitivityAt : sensitivityAt f x ≤ blockSensitivityAt f x := by
  rw [sensitivityAt_eq_card, ← card_map ⟨singleton, singleton_injective⟩]
  refine card_le_blockSensitivityAt ?_ ?_
  · rw [coe_map]
    exact pairwiseDisjoint_range_singleton.subset (Set.image_subset_range _ _)
  · simp

variable (f x) in
/-- The block sensitivity at `x` is at most the certificate complexity at `x`. -/
theorem blockSensitivityAt_le_certComplexityAt :
    blockSensitivityAt f x ≤ certComplexityAt f x := by
  obtain ⟨S, hS, hcard⟩ := exists_isCertificate_card_eq f x
  refine blockSensitivityAt_le_iff.2 fun 𝓑 h𝓑 hf => hcard ▸ ?_
  refine card_le_card_of_forall_subsingleton (fun B i => i ∈ B)
    (fun B hB => (hS.inter_nonempty (hf B hB)).imp fun i hi => mem_inter.1 hi) ?_
  exact fun i _ B hB C hC => h𝓑.elim_finset hB.1 hC.1 i hB.2 hC.2

variable (f) in
/-- Sensitivity is at most block sensitivity: `s(f) ≤ bs(f)`. -/
theorem sensitivity_le_blockSensitivity : sensitivity f ≤ blockSensitivity f :=
  sensitivity_le_iff.2 fun x =>
    (sensitivityAt_le_blockSensitivityAt f x).trans (blockSensitivityAt_le_blockSensitivity f x)

variable (f) in
/-- Block sensitivity is at most certificate complexity: `bs(f) ≤ C(f)`. -/
theorem blockSensitivity_le_certComplexity : blockSensitivity f ≤ certComplexity f :=
  blockSensitivity_le_iff.2 fun x =>
    (blockSensitivityAt_le_certComplexityAt f x).trans (certComplexityAt_le_certComplexity f x)

variable (f) in
/-- The block sensitivity of a Boolean function on `n` variables is at most `n`: at most `n`
pairwise disjoint blocks are sensitive at an input. -/
theorem blockSensitivity_le : blockSensitivity f ≤ n :=
  (blockSensitivity_le_certComplexity f).trans (certComplexity_le f)

variable (f) in
/-- The sensitivity of a Boolean function on `n` variables is at most `n`. -/
theorem sensitivity_le : sensitivity f ≤ n :=
  (sensitivity_le_blockSensitivity f).trans (blockSensitivity_le f)

/-- The variables that a decision tree queries on the path of `x` form a certificate at `x` for
the function that the tree computes. -/
theorem DecisionTree.isCertificate_queriedVars (T : DecisionTree n) (x : Fin n → Bool) :
    IsCertificate T.eval x (T.queriedVars x) :=
  isCertificate_iff.2 fun _ => T.eval_eq_of_forall_mem_queriedVars

variable (f x) in
/-- The certificate complexity at an input is at most the decision-tree complexity. -/
theorem certComplexityAt_le_decisionTreeDepth : certComplexityAt f x ≤ decisionTreeDepth f := by
  obtain ⟨T, rfl, hT⟩ := DecisionTree.exists_eval_eq_and_depth_eq_decisionTreeDepth f
  exact (T.isCertificate_queriedVars x).certComplexityAt_le.trans
    ((T.card_queriedVars_le_depth x).trans_eq hT)

variable (f) in
/-- Certificate complexity is at most decision-tree complexity: `C(f) ≤ D(f)`. -/
theorem certComplexity_le_decisionTreeDepth : certComplexity f ≤ decisionTreeDepth f :=
  certComplexity_le_iff.2 (certComplexityAt_le_decisionTreeDepth f)

/-- A constant Boolean function has block sensitivity `0`. -/
@[simp]
theorem blockSensitivity_const (b : Bool) : blockSensitivity (fun _ : Fin n → Bool => b) = 0 :=
  Nat.le_zero.1 (blockSensitivity_le_iff.2 fun _ => (blockSensitivityAt_const b).le)

/-- A constant Boolean function has sensitivity `0`. -/
@[simp]
theorem sensitivity_const (b : Bool) : sensitivity (fun _ : Fin n → Bool => b) = 0 :=
  Nat.le_zero.1 (sensitivity_le_iff.2 fun _ => (sensitivityAt_const b).le)

end TauCeti
