/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.List.Perm.Basic
public import TauCeti.Data.List.Shuffle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Quantum shuffle algebras

Let `χ : I → I → R` assign a scalar to every ordered pair of letters. The *quantum shuffle
product* of two words `u` and `v` over `I` is the sum over all shuffles of `u` and `v`. The
shuffle is weighted by the product of `χ c d` over the pairs of a letter `c` of `u` and a
letter `d` of `v` such that `c` is placed after `d`. Comparing the first letters gives the
recursion

```text
[] ∘ v = v,    u ∘ [] = u,
(a :: u) ∘ (b :: v) = a :: (u ∘ (b :: v)) + (∏_{c ∈ a :: u} χ c b) • b :: ((a :: u) ∘ v),
```

which is the definition used here (`TauCeti.QuantumShuffle.shuffleWord`). When the letter `b`
is placed first, it precedes every letter of `a :: u`, and this produces the twist. This is the
recursion of `List.shuffles` with a weight attached to each shuffle, so the words occurring in
`u ∘ v` are among `List.shuffles u v` (`TauCeti.QuantumShuffle.support_shuffleWord_subset`).

The product extends bilinearly to `List I →₀ R`. It is associative for every `χ`: on both
sides of `(u ∘ v) ∘ w = u ∘ (v ∘ w)`, a term carries the weight `χ c d` for each pair of
letters coming from different words in which the letter from the earlier word is placed
later. No bicharacter or symmetry condition on `χ` is needed. The empty word is the unit,
so this gives an `R`-algebra `TauCeti.QuantumShuffleAlgebra χ` with a basis indexed by words.
Each shuffle of `u` and `v` is a rearrangement of `u ++ v`, so the product of two words only
involves words with the combined content of both.

For `χ = 1` this is the classical shuffle algebra. For `χ i j = q^{-(αᵢ, αⱼ)}` it is the
quantum shuffle algebra that receives the characters of modules over quiver Hecke algebras.

## Main definitions

* `TauCeti.QuantumShuffle.shuffleWord χ u v`: the quantum shuffle product of two words.
* `TauCeti.QuantumShuffle.shuffle χ`: its bilinear extension to formal combinations of words.
* `TauCeti.QuantumShuffleAlgebra χ`: the resulting associative unital `R`-algebra, with
  `TauCeti.QuantumShuffleAlgebra.basis` indexed by words.

## Main statements

* `TauCeti.QuantumShuffle.shuffle_assoc`: associativity of the quantum shuffle product.
* `TauCeti.QuantumShuffle.support_shuffleWord_subset`: every word occurring in `u ∘ v` is a
  shuffle of `u` and `v`, hence (`perm_of_mem_support_shuffleWord`) a rearrangement of `u ++ v`.
* `TauCeti.QuantumShuffleAlgebra.word_singleton_mul_word_singleton`: `i ∘ j = ij + χ i j • ji`.

## References

* B. Leclerc, *Dual canonical bases, quantum shuffles and q-characters*, Math. Z. 246 (2004),
  691–732.
* M. Rosso, *Quantum groups and quantum shuffles*, Invent. Math. 133 (1998), 399–416.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Lemma 2.20, for the quantum shuffle product of characters.
-/

public section

noncomputable section

namespace TauCeti

open Finsupp

variable {R I : Type*} [CommSemiring R] (χ : I → I → R)

namespace QuantumShuffle

/-- The twist acquired when a letter `b` of the second word is placed before all letters of a
word `u` of the first: the product of `χ c b` over the letters `c` of `u`. -/
def twistFactor (u : List I) (b : I) : R :=
  (u.map (χ · b)).prod

@[simp]
theorem twistFactor_nil (b : I) : twistFactor χ [] b = 1 := (rfl)

@[simp]
theorem twistFactor_cons (a b : I) (u : List I) :
    twistFactor χ (a :: u) b = χ a b * twistFactor χ u b := by
  simp [twistFactor]

/-- The twist factor is multiplicative under concatenation. -/
theorem twistFactor_append (u v : List I) (b : I) :
    twistFactor χ (u ++ v) b = twistFactor χ u b * twistFactor χ v b := by
  simp [twistFactor]

/-- The quantum shuffle product of two words, a formal combination of words. It is defined by
comparing first letters; a letter of the second word placed before a word `u` of the first
contributes `twistFactor χ u b`. -/
def shuffleWord : List I → List I → (List I →₀ R)
  | [], v => single v 1
  | a :: u, [] => single (a :: u) 1
  | a :: u, b :: v =>
      mapDomain (List.cons a) (shuffleWord u (b :: v)) +
        twistFactor χ (a :: u) b • mapDomain (List.cons b) (shuffleWord (a :: u) v)
termination_by u v => u.length + v.length

@[simp]
theorem shuffleWord_nil_left (v : List I) : shuffleWord χ [] v = single v 1 := by
  simp [shuffleWord]

@[simp]
theorem shuffleWord_nil_right (u : List I) : shuffleWord χ u [] = single u 1 := by
  cases u <;> simp [shuffleWord]

@[simp]
theorem shuffleWord_cons_cons (a b : I) (u v : List I) :
    shuffleWord χ (a :: u) (b :: v) =
      mapDomain (List.cons a) (shuffleWord χ u (b :: v)) +
        twistFactor χ (a :: u) b • mapDomain (List.cons b) (shuffleWord χ (a :: u) v) := by
  rw [shuffleWord]

/-- Every word occurring in a quantum shuffle of `u` and `v` is a shuffle of `u` and `v`. -/
theorem support_shuffleWord_subset [DecidableEq I] (u v : List I) :
    (shuffleWord χ u v).support ⊆ (List.shuffles u v).toFinset := by
  induction u, v using shuffleWord.induct with
  | case1 v => simpa using support_single_subset
  | case2 a u => simpa using support_single_subset
  | case3 a u b v ih₁ ih₂ =>
    rw [shuffleWord_cons_cons, List.shuffles_cons_cons, List.toFinset_append, List.toFinset_map,
      List.toFinset_map]
    refine support_add.trans (Finset.union_subset_union ?_ ?_)
    · exact mapDomain_support.trans (Finset.image_subset_image ih₁)
    · exact (support_smul.trans mapDomain_support).trans (Finset.image_subset_image ih₂)

/-- Every word occurring in a quantum shuffle of `u` and `v` is a rearrangement of `u ++ v`. -/
theorem perm_of_mem_support_shuffleWord {u v w : List I}
    (hw : w ∈ (shuffleWord χ u v).support) : w.Perm (u ++ v) := by
  classical
  exact List.perm_append_of_mem_shuffles (List.mem_toFinset.1 (support_shuffleWord_subset χ u v hw))

/-- The quantum shuffle product, extended bilinearly to formal combinations of words. -/
def shuffle : (List I →₀ R) →ₗ[R] (List I →₀ R) →ₗ[R] (List I →₀ R) :=
  linearCombination R fun u => linearCombination R (shuffleWord χ u)

@[simp]
theorem shuffle_single_single (u v : List I) (r s : R) :
    shuffle χ (single u r) (single v s) = (r * s) • shuffleWord χ u v := by
  simp [shuffle, mul_smul, smul_comm r s]

/-- The empty word is a left unit for the quantum shuffle product. -/
theorem shuffle_single_nil_left (r : R) (Y : List I →₀ R) :
    shuffle χ (single [] r) Y = r • Y := by
  induction Y using Finsupp.induction_linear with
  | zero => simp
  | add Y Z hY hZ => simp [hY, hZ]
  | single v s => simp [smul_single]

/-- The empty word is a right unit for the quantum shuffle product. -/
theorem shuffle_single_nil_right (s : R) (X : List I →₀ R) :
    shuffle χ X (single [] s) = s • X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y hX hY => simp [hX, hY]
  | single u r => simp [smul_single, mul_comm]

/-! ### Prepending letters and twisting -/

/-- Prepend a letter to every word of a combination. -/
private def consMap (a : I) : (List I →₀ R) →ₗ[R] (List I →₀ R) :=
  lmapDomain R R (List.cons a)

/-- Multiply the coefficient of each word `u` by `twistFactor χ u b`. -/
private def twist (b : I) : (List I →₀ R) →ₗ[R] (List I →₀ R) :=
  linearCombination R fun u => single u (twistFactor χ u b)

@[simp]
private theorem consMap_single (a : I) (u : List I) (r : R) :
    consMap (R := R) a (single u r) = single (a :: u) r := by
  simp [consMap]

@[simp]
private theorem twist_single (b : I) (u : List I) (r : R) :
    twist χ b (single u r) = single u (twistFactor χ u b * r) := by
  simp [twist, smul_single, mul_comm]

private theorem twist_consMap (a b : I) (X : List I →₀ R) :
    twist χ b (consMap a X) = χ a b • consMap a (twist χ b X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y hX hY => simp [hX, hY]
  | single u r => simp [smul_single, mul_assoc]

private theorem consMap_mapDomain (a : I) (X : List I →₀ R) :
    consMap a X = mapDomain (List.cons a) X := (rfl)

/-- The twist by `c` acts on a quantum shuffle of words by the product of the twists. -/
private theorem twist_shuffleWord (c : I) (u v : List I) :
    twist χ c (shuffleWord χ u v) =
      (twistFactor χ u c * twistFactor χ v c) • shuffleWord χ u v := by
  induction u, v using shuffleWord.induct with
  | case1 v => simp [smul_single]
  | case2 a u => simp [smul_single]
  | case3 a u b v h₁ h₂ =>
    simp only [shuffleWord_cons_cons, map_add, map_smul, ← consMap_mapDomain, twist_consMap,
      h₁, h₂, smul_add, smul_smul, twistFactor_cons]
    congr 2 <;> ring

/-- Twisting is multiplicative for the quantum shuffle product. -/
private theorem twist_shuffle (c : I) (X Y : List I →₀ R) :
    twist χ c (shuffle χ X Y) = shuffle χ (twist χ c X) (twist χ c Y) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp [hX, hX']
  | single u r =>
    induction Y using Finsupp.induction_linear with
    | zero => simp
    | add Y Y' hY hY' => simp [hY, hY']
    | single v s =>
      simp only [shuffle_single_single, map_smul, twist_single, twist_shuffleWord, smul_smul]
      congr 1
      ring

/-- The first-letter recursion of the quantum shuffle product, for combinations of words. -/
private theorem shuffle_consMap_consMap (a b : I) (X Y : List I →₀ R) :
    shuffle χ (consMap a X) (consMap b Y) =
      consMap a (shuffle χ X (consMap b Y)) +
        consMap b (shuffle χ (twist χ b (consMap a X)) Y) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']; abel
  | single u r =>
    induction Y using Finsupp.induction_linear with
    | zero => simp
    | add Y Y' hY hY' => simp only [map_add, hY, hY']; abel
    | single v s =>
      simp only [consMap_single, twist_single, shuffle_single_single]
      rw [shuffleWord_cons_cons]
      simp only [smul_add, map_smul, consMap_mapDomain, smul_smul, twistFactor_cons]
      congr 2
      ring

/-- Expanding `((a X) ∘ (b Y)) ∘ (c Z)` by first letters. -/
private theorem shuffle_shuffle_consMap (a b c : I) (X Y Z : List I →₀ R) :
    shuffle χ (shuffle χ (consMap a X) (consMap b Y)) (consMap c Z) =
      consMap a (shuffle χ (shuffle χ X (consMap b Y)) (consMap c Z)) +
        consMap b (shuffle χ (shuffle χ (twist χ b (consMap a X)) Y) (consMap c Z)) +
          consMap c (shuffle χ (shuffle χ (twist χ c (consMap a X))
            (twist χ c (consMap b Y))) Z) := by
  -- `twist_shuffle` moves the twist by `c` inside the inner product, so the term in which `c`
  -- comes first has the same shape as in `shuffle_consMap_shuffle`.
  rw [← twist_shuffle, shuffle_consMap_consMap χ a b X Y, map_add, LinearMap.add_apply,
    shuffle_consMap_consMap χ a c, shuffle_consMap_consMap χ b c]
  simp only [map_add, LinearMap.add_apply]
  abel

/-- Expanding `(a X) ∘ ((b Y) ∘ (c Z))` by first letters. -/
private theorem shuffle_consMap_shuffle (a b c : I) (X Y Z : List I →₀ R) :
    shuffle χ (consMap a X) (shuffle χ (consMap b Y) (consMap c Z)) =
      consMap a (shuffle χ X (shuffle χ (consMap b Y) (consMap c Z))) +
        consMap b (shuffle χ (twist χ b (consMap a X)) (shuffle χ Y (consMap c Z))) +
          consMap c (shuffle χ (twist χ c (consMap a X))
            (shuffle χ (twist χ c (consMap b Y)) Z)) := by
  conv_rhs => rw [shuffle_consMap_consMap χ b c Y Z]
  rw [shuffle_consMap_consMap, map_add, map_add, shuffle_consMap_consMap,
    shuffle_consMap_consMap]
  simp only [map_add]
  abel

/-- Associativity of the quantum shuffle product on single words, by recursion on the total
length of the three words. -/
private theorem shuffle_assoc_single : (u v w : List I) → (r s t : R) →
    shuffle χ (shuffle χ (single u r) (single v s)) (single w t) =
      shuffle χ (single u r) (shuffle χ (single v s) (single w t))
  | [], v, w, r, s, t => by simp [shuffle_single_nil_left, smul_smul, mul_comm, mul_left_comm]
  | u, [], w, r, s, t => by simp [shuffle_single_nil_right, mul_comm, mul_left_comm]
  | u, v, [], r, s, t => by simp [shuffle_single_nil_right, smul_smul, mul_comm, mul_left_comm]
  | a :: u, b :: v, c :: w, r, s, t => by
    simp only [← consMap_single (R := R)]
    rw [shuffle_shuffle_consMap, shuffle_consMap_shuffle]
    simp only [consMap_single, twist_single]
    rw [shuffle_assoc_single u (b :: v) (c :: w), shuffle_assoc_single (a :: u) v (c :: w),
      shuffle_assoc_single (a :: u) (b :: v) w]
termination_by u v w => u.length + v.length + w.length

/-- The quantum shuffle product is associative. -/
theorem shuffle_assoc (X Y Z : List I →₀ R) :
    shuffle χ (shuffle χ X Y) Z = shuffle χ X (shuffle χ Y Z) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']
  | single u r =>
    induction Y using Finsupp.induction_linear with
    | zero => simp
    | add Y Y' hY hY' => simp only [map_add, LinearMap.add_apply, hY, hY']
    | single v s =>
      induction Z using Finsupp.induction_linear with
      | zero => simp
      | add Z Z' hZ hZ' => simp only [map_add, hZ, hZ']
      | single w t => exact shuffle_assoc_single χ u v w r s t

end QuantumShuffle

open QuantumShuffle

/-- The quantum shuffle algebra of the letter-pair twist `χ`: formal `R`-linear combinations of
words over `I`, multiplied by the quantum shuffle product, with the empty word as unit. -/
def QuantumShuffleAlgebra (_χ : I → I → R) : Type _ :=
  List I →₀ R

namespace QuantumShuffleAlgebra

instance : AddCommMonoid (QuantumShuffleAlgebra χ) :=
  inferInstanceAs (AddCommMonoid (List I →₀ R))

instance : Module R (QuantumShuffleAlgebra χ) :=
  inferInstanceAs (Module R (List I →₀ R))

/-- The coefficients of an element of the quantum shuffle algebra on the words. -/
def equivFinsupp : QuantumShuffleAlgebra χ ≃ₗ[R] (List I →₀ R) :=
  LinearEquiv.refl R (List I →₀ R)

instance : Mul (QuantumShuffleAlgebra χ) where
  mul x y := (equivFinsupp χ).symm (shuffle χ (equivFinsupp χ x) (equivFinsupp χ y))

instance : One (QuantumShuffleAlgebra χ) where
  one := (equivFinsupp χ).symm (single [] 1)

@[simp]
theorem equivFinsupp_mul (x y : QuantumShuffleAlgebra χ) :
    equivFinsupp χ (x * y) = shuffle χ (equivFinsupp χ x) (equivFinsupp χ y) := (rfl)

@[simp]
theorem equivFinsupp_one : equivFinsupp χ (1 : QuantumShuffleAlgebra χ) = single [] 1 := (rfl)

/-- Elements of the quantum shuffle algebra are determined by their coefficients. -/
theorem ext_equivFinsupp {x y : QuantumShuffleAlgebra χ}
    (h : equivFinsupp χ x = equivFinsupp χ y) : x = y :=
  (equivFinsupp χ).injective h

instance : Semiring (QuantumShuffleAlgebra χ) where
  left_distrib x y z := ext_equivFinsupp χ <| by simp
  right_distrib x y z := ext_equivFinsupp χ <| by simp
  zero_mul x := ext_equivFinsupp χ <| by simp
  mul_zero x := ext_equivFinsupp χ <| by simp
  mul_assoc x y z := ext_equivFinsupp χ <| by simp [shuffle_assoc]
  one_mul x := ext_equivFinsupp χ <| by simp [shuffle_single_nil_left]
  mul_one x := ext_equivFinsupp χ <| by simp [shuffle_single_nil_right]

instance : Algebra R (QuantumShuffleAlgebra χ) :=
  Algebra.ofModule (fun r x y => ext_equivFinsupp χ <| by simp)
    (fun r x y => ext_equivFinsupp χ <| by simp)

instance {R : Type*} [CommRing R] (χ : I → I → R) :
    AddCommGroup (QuantumShuffleAlgebra χ) :=
  inferInstanceAs (AddCommGroup (List I →₀ R))

instance {R : Type*} [CommRing R] (χ : I → I → R) : Ring (QuantumShuffleAlgebra χ) where
  __ := (inferInstance : Semiring (QuantumShuffleAlgebra χ))
  __ := (inferInstance : AddCommGroup (QuantumShuffleAlgebra χ))

/-- The basis of the quantum shuffle algebra indexed by words. -/
def basis : Module.Basis (List I) R (QuantumShuffleAlgebra χ) :=
  .ofRepr (equivFinsupp χ)

@[simp]
theorem basis_repr : (basis χ).repr = equivFinsupp χ := (rfl)

/-- A word, as an element of the quantum shuffle algebra. -/
def word (u : List I) : QuantumShuffleAlgebra χ :=
  basis χ u

@[simp]
theorem equivFinsupp_word (u : List I) : equivFinsupp χ (word χ u) = single u 1 := by
  simp [word, ← basis_repr]

@[simp]
theorem basis_apply (u : List I) : basis χ u = word χ u := (rfl)

@[simp]
theorem word_nil : word χ ([] : List I) = 1 :=
  ext_equivFinsupp χ (by simp)

@[simp]
theorem equivFinsupp_symm_single (u : List I) (r : R) :
    (equivFinsupp χ).symm (single u r) = r • word χ u :=
  ext_equivFinsupp χ (by simp [smul_single])

/-- The scalars of the quantum shuffle algebra are the multiples of the empty word. -/
theorem algebraMap_eq (r : R) : algebraMap R (QuantumShuffleAlgebra χ) r = r • word χ [] := by
  rw [Algebra.algebraMap_eq_smul_one, word_nil]

/-- The product of two words is their quantum shuffle, expanded in the words. -/
theorem word_mul_word (u v : List I) :
    word χ u * word χ v = (shuffleWord χ u v).sum fun w r => r • word χ w := by
  refine ext_equivFinsupp χ ?_
  rw [map_finsuppSum]
  simp

/-- The product of two words is their quantum shuffle. -/
theorem equivFinsupp_word_mul_word (u v : List I) :
    equivFinsupp χ (word χ u * word χ v) = shuffleWord χ u v := by
  simp

/-- **Check.** `i ∘ j = ij + χ i j • ji`: the letter `j` placed first passes `i`. -/
theorem word_singleton_mul_word_singleton (i j : I) :
    word χ [i] * word χ [j] = word χ [i, j] + χ i j • word χ [j, i] := by
  refine ext_equivFinsupp χ ?_
  simp [smul_single]

end QuantumShuffleAlgebra

end TauCeti
