/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Stream.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Algebra.BigOperators.Finset.Range
public import TauCeti.LinearAlgebra.DirectSum.TensorProduct
public import TauCeti.LinearAlgebra.TensorPower.Basic

/-!
# Reduced tensor words and deconcatenation

For an `R`-module `M`, reduced tensor words are the direct sum of its positive tensor powers.  This
file constructs that module, `TauCeti.ReducedTensorWords`, and its reduced deconcatenation map,
which cuts a positive word at every nontrivial position.  It also defines blocks of consecutive
letters in a tensor word, used to express iterated cuts.  The tensor words that also carry the
empty word are the separate type `TauCeti.TensorWords`, built in
`TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Basic`.

The construction uses Mathlib's `TensorPower` and direct-sum/tensor-product equivalences, together
with `TensorPower.splitAt`.  It is the coalgebra-side input for the suspended bar construction of
`A∞` algebras (`TauCeti.AInfinityAlgebra`).

## Main definitions

* `TauCeti.ReducedTensorWords`: the direct sum of positive tensor powers.
* `TauCeti.ReducedTensorWords.deconcatenation`: sum over every nontrivial cut of a tensor word.
* `TauCeti.ReducedTensorWords.subword`: a block of consecutive letters in a tensor word.
* `TauCeti.ReducedTensorWords.prepend`: prepend a letter to a reduced tensor word.

## Main results

* `TauCeti.ReducedTensorWords.of_tprod_congr`: a pure tensor word depends only on its letters,
  even when the two sides present its length by different arithmetic expressions.
* `TauCeti.ReducedTensorWords.linearMap_ext_component`,
  `TauCeti.ReducedTensorWords.tensor_ext_component`: maps into reduced tensor words, and elements
  of their tensor square, are determined by their length components.
* `TauCeti.ReducedTensorWords.subword_congr`: equal-length blocks in different ambient tuples or
  at different offsets agree when their letters agree.
* `TauCeti.ReducedTensorWords.subword_tail`: blocks of the tail of a tuple.
* `TauCeti.ReducedTensorWords.subword_shift_zero_eq`,
  `TauCeti.ReducedTensorWords.subword_shift_right_eq`: complementary cut blocks of a cyclically
  shifted tuple.
* `TauCeti.ReducedTensorWords.prepend_subword`: prepending the preceding letter extends a block.
* `TauCeti.ReducedTensorWords.map_subword`: mapping a block applies the map to each of its letters.
* `TauCeti.ReducedTensorWords.deconcatenation_subword`: deconcatenation of a block.

## References

* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Sections 1--2.
* B. Keller, *Introduction to A-infinity algebras and modules*, Sections 3.1 and 3.6.
-/

public section

open scoped BigOperators DirectSum TensorProduct

universe uR uM uN uP

namespace TauCeti

variable (R : Type uR) (M : Type uM) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The module of nonempty tensor words. -/
abbrev ReducedTensorWords : Type _ := ⨁ n : {n : ℕ // 0 < n}, TensorPower R n.val M

namespace ReducedTensorWords

/-- Include a positive tensor power into reduced tensor words. -/
noncomputable def of (n : {n : ℕ // 0 < n}) :
    TensorPower R n.val M →ₗ[R] ReducedTensorWords R M :=
  DirectSum.lof R {n : ℕ // 0 < n} (fun n ↦ TensorPower R n.val M) n

/-- Inclusion into reduced tensor words is the direct-sum inclusion. -/
theorem of_def (n : {n : ℕ // 0 < n}) :
    of R M n = DirectSum.lof R {n : ℕ // 0 < n} (fun n ↦ TensorPower R n.val M) n := (rfl)

/-- The positive tensor-power inclusions generate all reduced tensor words. -/
theorem iSup_range_of : ⨆ n : {n : ℕ // 0 < n}, LinearMap.range (of R M n) = ⊤ := by
  simpa only [of, DirectSum.lof] using
    (DFinsupp.iSup_range_lsingle (R := R)
      (M := fun n : {n : ℕ // 0 < n} ↦ TensorPower R n.val M))

/-- Two linear maps out of reduced tensor words agree if they agree on pure tensor words. -/
theorem linearMap_ext {N : Type uN} [AddCommMonoid N] [Module R N]
    {f g : ReducedTensorWords R M →ₗ[R] N}
    (h : ∀ n (x : Fin n.val → M),
      f (of R M n (PiTensorProduct.tprod R x)) =
        g (of R M n (PiTensorProduct.tprod R x))) : f = g := by
  apply DirectSum.linearMap_ext R
  intro n
  apply PiTensorProduct.ext
  ext x
  exact h n x

/-- Two pure tensor words of the same length with the same letters are equal.  The two lengths
are separate arguments, so that this closes goals whose two sides were assembled from different
arithmetic expressions for one length. -/
theorem of_tprod_congr {k l : ℕ} (hk : 0 < k) (hkl : k = l) {u : Fin k → M}
    {v : Fin l → M} (h : ∀ i : Fin k, u i = v (Fin.cast hkl i)) :
    of R M ⟨k, hk⟩ (PiTensorProduct.tprod R u) =
      of R M ⟨l, hkl ▸ hk⟩ (PiTensorProduct.tprod R v) := by
  subst hkl
  exact congrArg _ (congrArg _ (funext h))

/-- A pure tensor word of length two equals the two-letter word on its two entries. -/
theorem of_two_tprod {hn : 0 < 2} (x : Fin 2 → M) :
    of R M ⟨2, hn⟩ (PiTensorProduct.tprod R x) =
      of R M (2 : ℕ+) (PiTensorProduct.tprod R ![x 0, x 1]) :=
  of_tprod_congr R M hn rfl <| Fin.forall_fin_two.2
    ⟨(Matrix.cons_val_zero _ _).symm, by simp⟩

/-- Two linear maps out of reduced tensor words agree if they agree on two-letter pure words and
on pure tensor words of length other than two. -/
theorem linearMap_ext_two_ne_two {N : Type uN} [AddCommMonoid N] [Module R N]
    {f g : ReducedTensorWords R M →ₗ[R] N}
    (h2 : ∀ a b : M,
      f (of R M (2 : ℕ+) (PiTensorProduct.tprod R ![a, b])) =
        g (of R M (2 : ℕ+) (PiTensorProduct.tprod R ![a, b])))
    (hne : ∀ (n : {n : ℕ // 0 < n}), n.val ≠ 2 → ∀ x : Fin n.val → M,
      f (of R M n (PiTensorProduct.tprod R x)) =
        g (of R M n (PiTensorProduct.tprod R x))) : f = g := by
  refine linearMap_ext R M fun n x ↦ ?_
  by_cases hn : n.val = 2
  · obtain ⟨k, hk⟩ := n
    simp only at hn
    subst k
    rw [of_two_tprod R M x]
    exact h2 (x 0) (x 1)
  · exact hne n hn x

/-- Project reduced tensor words to a fixed positive tensor length. -/
noncomputable def component (n : {n : ℕ // 0 < n}) :
    ReducedTensorWords R M →ₗ[R] TensorPower R n.val M :=
  DirectSum.component R {n : ℕ // 0 < n} (fun n ↦ TensorPower R n.val M) n

/-- The length-`n` projection is the direct-sum component projection. -/
theorem component_def (n : {n : ℕ // 0 < n}) :
    component R M n = DirectSum.component R {n : ℕ // 0 < n} (fun n ↦ TensorPower R n.val M) n :=
  (rfl)

/-- Evaluating a reduced tensor word at a length agrees with its named component projection. -/
@[simp]
theorem apply_eq_component (x : ReducedTensorWords R M) (n : {n : ℕ // 0 < n}) :
    x n = component R M n x :=
  DirectSum.apply_eq_component R x n

@[simp]
theorem component_of (n : {n : ℕ // 0 < n}) (x : TensorPower R n.val M) :
    component R M n (of R M n x) = x := by
  simp [component, of]

/-- Reading off the component of a tensor word at its own length, presented by a second
arithmetic expression for that length. -/
theorem component_of_eq {m n : {k : ℕ // 0 < k}} (h : m = n) (z : TensorPower R m.val M) :
    component R M n (of R M m z) = TensorPower.cast R M (congrArg Subtype.val h) z := by
  subst h
  rw [component_of, TensorPower.cast_refl, LinearEquiv.refl_apply]

/-- Projecting an included tensor power vanishes when the two lengths differ. -/
@[simp]
theorem component_of_of_ne {m n : {n : ℕ // 0 < n}} (h : m ≠ n) (x : TensorPower R m.val M) :
    component R M n (of R M m x) = 0 := by
  simp [component, of, DirectSum.component.of, h]

/-- Two linear maps into reduced tensor words agree when all their length components agree. -/
theorem linearMap_ext_component {X : Type*} [AddCommMonoid X] [Module R X]
    {F G : X →ₗ[R] ReducedTensorWords R M}
    (h : ∀ n : ℕ, component R M ⟨n + 1, n.succ_pos⟩ ∘ₗ F =
      component R M ⟨n + 1, n.succ_pos⟩ ∘ₗ G) : F = G := by
  refine LinearMap.ext fun c ↦ DFinsupp.ext fun ⟨k, hk⟩ ↦ ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  rw [apply_eq_component, apply_eq_component]
  exact LinearMap.congr_fun (h n) c

/-- A submodule containing every length component of a reduced tensor word contains the word. -/
theorem mem_of_forall_of_component_mem {S : Submodule R (ReducedTensorWords R M)}
    {w : ReducedTensorWords R M}
    (h : ∀ n : ℕ, of R M ⟨n + 1, n.succ_pos⟩ (component R M ⟨n + 1, n.succ_pos⟩ w) ∈ S) :
    w ∈ S := by
  classical
  rw [← DirectSum.sum_support_of w]
  refine Submodule.sum_mem _ fun ⟨k, hk⟩ _ ↦ ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  simpa only [← DirectSum.lof_eq_of R, ← of_def, apply_eq_component] using h n

/-- An element of `Tᶜ(M) ⊗ Tᶜ(M)` is determined by its bihomogeneous components. -/
theorem tensor_ext_component {z w : ReducedTensorWords R M ⊗[R] ReducedTensorWords R M}
    (h : ∀ p q : {n : ℕ // 0 < n}, TensorProduct.map (component R M p) (component R M q) z =
      TensorProduct.map (component R M p) (component R M q) w) : z = w :=
  TensorProduct.ext_map_component fun p q ↦ by
    simpa only [component_def] using h p q


/-- A linear map assembled from its length components is that component on a tensor word of that
length. -/
@[simp]
theorem toModule_of {N : Type uN} [AddCommMonoid N] [Module R N]
    (φ : ∀ n : {n : ℕ // 0 < n}, TensorPower R n.val M →ₗ[R] N) (n : {n : ℕ // 0 < n})
    (z : TensorPower R n.val M) :
    DirectSum.toModule R {n : ℕ // 0 < n} N φ (of R M n z) = φ n z := by
  simp [of]

/-- Deconcatenation on words of one fixed length, summed over all nontrivial cuts. -/
noncomputable def deconcatenationComponent (n : {n : ℕ // 0 < n}) :
    TensorPower R n.val M →ₗ[R] ReducedTensorWords R M ⊗[R] ReducedTensorWords R M :=
  ∑ i : Fin (n.val - 1),
    TensorProduct.map
        (of R M ⟨i.val + 1, by omega⟩)
        (of R M ⟨n.val - (i.val + 1), by omega⟩) ∘ₗ
      TensorPower.splitAt R M n.val (i.val + 1) (by omega)

/-- On a pure tensor, deconcatenation is the sum of its prefix--suffix cuts. -/
@[simp]
theorem deconcatenationComponent_tprod (n : {n : ℕ // 0 < n}) (x : Fin n.val → M) :
    deconcatenationComponent R M n (PiTensorProduct.tprod R x) =
      ∑ i : Fin (n.val - 1),
        of R M ⟨i.val + 1, by omega⟩
            (PiTensorProduct.tprod R
              (fun j : Fin (i.val + 1) ↦ x (Fin.castLE (by omega) j))) ⊗ₜ[R]
          of R M ⟨n.val - (i.val + 1), by omega⟩
            (PiTensorProduct.tprod R
              (fun j : Fin (n.val - (i.val + 1)) ↦ x ⟨i.val + 1 + j.val, by omega⟩)) := by
  simp only [deconcatenationComponent, LinearMap.sum_apply, LinearMap.comp_apply,
    TensorPower.splitAt_tprod, TensorProduct.map_tmul]

/-- Reduced deconcatenation cuts a nonempty tensor word at every nontrivial position.

Words of lengths zero and one have no nontrivial cuts; only positive lengths occur in the source,
so length one is sent to zero. -/
noncomputable def deconcatenation :
    ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M ⊗[R] ReducedTensorWords R M :=
  DirectSum.toModule R {n : ℕ // 0 < n} _ (deconcatenationComponent R M)

@[simp]
theorem deconcatenation_of (n : {n : ℕ // 0 < n}) (x : TensorPower R n.val M) :
    deconcatenation R M (of R M n x) = deconcatenationComponent R M n x := by
  simp [deconcatenation, of]

/-- On tensor words of length one, reduced deconcatenation is zero. -/
theorem deconcatenation_of_length_one (x : TensorPower R 1 M) :
    deconcatenation R M (of R M ⟨1, by omega⟩ x) = 0 := by
  rw [deconcatenation_of]
  unfold deconcatenationComponent
  have hempty : (Finset.univ : Finset (Fin (1 - 1))) = ∅ := by
    ext i
    exact Fin.elim0 i
  rw [hempty, Finset.sum_empty, LinearMap.zero_apply]

section Subword

variable {M : Type uM} [AddCommMonoid M] [Module R M]

/-- The tensor word `x a ⊗ ⋯ ⊗ x (a + b - 1)`, of length `b` and starting at position `a`.

It is zero when the requested block is empty or runs past the end of `x`; the intended range of
the definition is `0 < b` and `a + b ≤ n`. -/
noncomputable def subword {n : ℕ} (x : Fin n → M) (a b : ℕ) : ReducedTensorWords R M :=
  if h : 0 < b ∧ a + b ≤ n then
    of R M ⟨b, h.1⟩ (PiTensorProduct.tprod R fun j : Fin b ↦ x ⟨a + j.val,
        by have := j.isLt; omega⟩)
  else 0

/-- On its intended range, a subword is the pure tensor of the selected block of letters. -/
theorem subword_eq_of_tprod {n : ℕ} (x : Fin n → M) {a b : ℕ} (hb : 0 < b) (hab : a + b ≤ n) :
    subword R x a b =
      of R M ⟨b, hb⟩
        (PiTensorProduct.tprod R fun j : Fin b ↦ x ⟨a + j.val, by have := j.isLt; omega⟩) := by
  rw [subword, dite_eq_left ⟨hb, hab⟩]

@[simp]
theorem subword_length_zero {n : ℕ} (x : Fin n → M) (a : ℕ) : subword R x a 0 = 0 := by
  simp [subword]

/-- A block running past the end of the tuple is zero. -/
@[simp]
theorem subword_eq_zero_of_lt_add {n : ℕ} (x : Fin n → M) {a b : ℕ} (hab : n < a + b) :
    subword R x a b = 0 := by
  rw [subword, dite_eq_right (by omega)]

/-- A whole tuple is the subword of full length starting at its beginning. -/
theorem of_tprod_eq_subword {n : ℕ} (hn : 0 < n) (x : Fin n → M) :
    of R M ⟨n, hn⟩ (PiTensorProduct.tprod R x) = subword R x 0 n := by
  rw [subword_eq_of_tprod R x hn (by omega)]
  congr 1
  exact congrArg _ (funext fun j ↦ (congrArg x (Fin.ext (Nat.zero_add j.val))).symm)

/-- A block of length two is a two-letter word. -/
theorem subword_two_eq {n : ℕ} (x : Fin n → M) {p : ℕ} (hp : p + 2 ≤ n) :
    subword R x p 2 =
      of R M (2 : ℕ+) (PiTensorProduct.tprod R ![x ⟨p, by omega⟩, x ⟨p + 1, by omega⟩]) := by
  rw [subword_eq_of_tprod R x two_pos hp]
  exact of_tprod_congr R M _ rfl fun i ↦ by
    match i with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp

/-- A block of a tensor word depends only on its letters, not on the tuple carrying them nor on
where the block sits inside it. -/
theorem subword_congr {n m : ℕ} (x : Fin n → M) (y : Fin m → M) {a a' b : ℕ} (hab : a + b ≤ n)
    (hab' : a' + b ≤ m)
    (h : ∀ (j : ℕ) (hj : j < b), x ⟨a + j, by omega⟩ = y ⟨a' + j, by omega⟩) :
    subword R x a b = subword R y a' b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [subword_length_zero, subword_length_zero]
  · rw [subword_eq_of_tprod R x hb hab, subword_eq_of_tprod R y hb hab']
    exact of_tprod_congr R M _ rfl fun j ↦ h j.val j.isLt

/-- **Evaluation on blocks from evaluation on whole words.**  Let `F b S` be an expression in the
blocks `S c d` of a word of length `b` that only uses the blocks inside the word (`c + d ≤ b`) and
vanishes when every block `S c (b - c)` reaching the end of the word vanishes.  If a linear map
`Φ` sends every nonempty word `x` to `F n (subword R x)`, then it sends the block of `x` of length
`b` starting at `a` to the same expression in the blocks of that block. -/
theorem map_subword_eq_of_map_subword_zero {W : Type*} [AddCommMonoid W] [Module R W]
    (Φ : ReducedTensorWords R M →ₗ[R] W) (F : ℕ → (ℕ → ℕ → ReducedTensorWords R M) → W)
    (hF : ∀ b S S', (∀ c d, c + d ≤ b → S c d = S' c d) → F b S = F b S')
    (hF0 : ∀ b S, (∀ c ≤ b, S c (b - c) = 0) → F b S = 0)
    (hΦ : ∀ {n : ℕ} (x : Fin n → M), 0 < n → Φ (subword R x 0 n) = F n (subword R x))
    {n : ℕ} (x : Fin n → M) (a b : ℕ) :
    Φ (subword R x a b) = F b fun c d ↦ subword R x (a + c) d := by
  by_cases hab : 0 < b ∧ a + b ≤ n
  · obtain ⟨hb, hab⟩ := hab
    rw [subword_eq_of_tprod R x hb hab, of_tprod_eq_subword R hb, hΦ _ hb]
    exact hF b _ _ fun c d hcd ↦
      subword_congr R _ x hcd (by omega) fun j hj ↦ congrArg x (Fin.ext (by simp only; omega))
  · have hzero : ∀ c ≤ b, subword R x (a + c) (b - c) = 0 := fun c hc ↦ by
      rcases not_and_or.1 hab with hb | hab
      · rw [show b - c = 0 by omega, subword_length_zero]
      · exact subword_eq_zero_of_lt_add R x (by omega)
    have h0 := hzero 0 (Nat.zero_le b)
    rw [Nat.add_zero, Nat.sub_zero] at h0
    rw [h0, map_zero, hF0 b _ hzero]

/-- A block of the tail of a tuple is the block one position further along the tuple. -/
theorem subword_tail {n : ℕ} (z : Fin (n + 1) → M) (a b : ℕ) :
    subword R (Fin.tail z) a b = subword R z (a + 1) b :=
  if hab : a + b ≤ n then
    subword_congr R _ z hab (by omega) fun j _ ↦ congrArg z (Fin.ext (by simp; omega))
  else by
    rw [subword_eq_zero_of_lt_add R _ (by omega), subword_eq_zero_of_lt_add R z (by omega)]

/-- In a tuple cyclically shifted by `d` steps, the initial block of length `n - d` is the trailing
block of `x` starting at `d`. -/
theorem subword_shift_zero_eq {n : ℕ} (x : Fin n → M) (d : Fin n) :
    subword R (fun i : Fin n ↦ x (i + d)) 0 (n - d) = subword R x d (n - d) :=
  subword_congr R _ x (by omega) (by omega) fun j hj ↦ congrArg x <| Fin.ext <| by
    rw [Fin.val_add]
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- In a tuple cyclically shifted by `d` steps, the trailing block of length `d` starting at `n - d`
is the initial block of `x` of length `d`. -/
theorem subword_shift_right_eq {n : ℕ} (x : Fin n → M) (d : Fin n) :
    subword R (fun i : Fin n ↦ x (i + d)) (n - d) d = subword R x 0 d :=
  subword_congr R _ x (by omega) (by omega) fun j hj ↦ congrArg x <| Fin.ext <| by
    have hsum : n - (d : ℕ) + j + d = j + n := by omega
    rw [Fin.val_add]
    dsimp only
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.zero_add]

/-- Deconcatenating a block cuts it at each of its nontrivial internal positions. -/
theorem deconcatenation_subword {n : ℕ} (x : Fin n → M) {a b : ℕ} :
    deconcatenation R M (subword R x a b) =
      ∑ c ∈ Finset.Ioo 0 b, subword R x a c ⊗ₜ[R] subword R x (a + c) (b - c) := by
  by_cases hab : a + b ≤ n
  · rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      simp
    rw [subword_eq_of_tprod R x hb hab, deconcatenation_of, deconcatenationComponent_tprod]
    dsimp only [Subtype.val]
    let g := fun c ↦ subword R x a c ⊗ₜ[R] subword R x (a + c) (b - c)
    calc
      _ = ∑ i : Fin (b - 1), g (i.val + 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := i.isLt
        dsimp only [g]
        rw [subword_eq_of_tprod R x (a := a) (b := i.val + 1) (by omega) (by omega),
          subword_eq_of_tprod R x (a := a + (i.val + 1)) (b := b - (i.val + 1))
            (by omega) (by omega)]
        congr 1
        refine congrArg _ (congrArg _ (funext fun j ↦ congrArg x (Fin.ext ?_)))
        dsimp only [Subtype.val]
        omega
      _ = ∑ i ∈ Finset.range (b - 1), g (i + 1) :=
        Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1)) (b - 1)
      _ = ∑ i ∈ Finset.Ico 0 (b - 1), g (1 + i) := by
        rw [Nat.Ico_zero_eq_range]
        simp only [Nat.add_comm]
      _ = ∑ c ∈ Finset.Ico (0 + 1) (b - 1 + 1), g c :=
        Finset.sum_Ico_add g 0 (b - 1) 1
      _ = ∑ c ∈ Finset.Ioo 0 b, g c := by
        rw [Nat.sub_add_cancel (by omega), ← Order.succ_eq_add_one (0 : ℕ),
          Finset.Ico_succ_left_eq_Ioo]
  · rw [subword_eq_zero_of_lt_add R x (by omega), map_zero]
    symm
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    simp only [Finset.mem_Ioo] at hc
    by_cases hac : a + c ≤ n
    · rw [subword_eq_zero_of_lt_add R x (a := a + c) (b := b - c) (by omega),
        TensorProduct.tmul_zero]
    · rw [subword_eq_zero_of_lt_add R x (a := a) (b := c) (by omega),
        TensorProduct.zero_tmul]

/-- Mapping both halves of the cuts of a block, written as one sum over the cut position. -/
theorem map_deconcatenation_subword {P Q : Type*} [AddCommMonoid P] [Module R P]
    [AddCommMonoid Q] [Module R Q] (F : ReducedTensorWords R M →ₗ[R] P)
    (G : ReducedTensorWords R M →ₗ[R] Q) {n : ℕ} (x : Fin n → M) (a b : ℕ) :
    TensorProduct.map F G (deconcatenation R M (subword R x a b)) =
      ∑ c ∈ Finset.range b, F (subword R x a c) ⊗ₜ[R] G (subword R x (a + c) (b - c)) := by
  rw [deconcatenation_subword, map_sum,
    sum_Ioo_eq_sum_range _ _ (by rw [subword_length_zero, TensorProduct.zero_tmul, map_zero])]
  simp only [TensorProduct.map_tmul]

end Subword

section Prepend

variable (R : Type uR) (N : Type uN) [CommSemiring R] [AddCommMonoid N] [Module R N]

/-- Prepend a letter to a reduced tensor word: `a` and `y₁ ⋯ y_k` give `a y₁ ⋯ y_k`. -/
noncomputable def prepend : N →ₗ[R] ReducedTensorWords R N →ₗ[R] ReducedTensorWords R N :=
  (DirectSum.toModule R {n : ℕ // 0 < n} (N →ₗ[R] ReducedTensorWords R N) fun k ↦
    ((TensorProduct.mk R (TensorPower R 1 N) (TensorPower R k.val N)).compr₂
        (of R N ⟨1 + k.val, by omega⟩ ∘ₗ (TensorPower.mulEquiv (R := R) (M := N)).toLinearMap) ∘ₗ
      (TauCeti.TensorPower.oneEquiv R N).symm.toLinearMap).flip).flip

variable {R N}

/-- Prepending a letter to a pure tensor word conses it onto the letters. -/
theorem prepend_of_tprod (a : N) (k : {n : ℕ // 0 < n}) (y : Fin k.val → N) :
    prepend R N a (of R N k (PiTensorProduct.tprod R y)) =
      of R N ⟨k.val + 1, by omega⟩ (PiTensorProduct.tprod R (Fin.cons a y)) := by
  simp only [prepend, LinearMap.flip_apply, toModule_of, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
    TauCeti.TensorPower.oneEquiv_symm_apply, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod,
    Fin.append_left_eq_cons]
  exact of_tprod_congr R N _ (Nat.add_comm 1 k.val) fun _ ↦ rfl

/-- Prepending a letter to a word of length `k` is the tensor-power product with that letter,
read as a word of length `1 + k`. -/
theorem prepend_of (a : N) (k : {n : ℕ // 0 < n}) (t : TensorPower R k.val N) :
    prepend R N a (of R N k t) = of R N ⟨1 + k.val, by omega⟩
      (TensorPower.mulEquiv ((TauCeti.TensorPower.oneEquiv R N).symm a ⊗ₜ t)) := by
  simp only [prepend, LinearMap.flip_apply, toModule_of, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap]

/-- Prepending a letter to a pure word of a natural-indexed string conses it onto the string. -/
theorem prepend_of_tprod_cons (u : N) {n : ℕ} (hn : 0 < n) (z : ℕ → N) :
    prepend R N u (of R N ⟨n, hn⟩ (PiTensorProduct.tprod R fun i : Fin n ↦ z i)) =
      of R N ⟨n + 1, by omega⟩
        (PiTensorProduct.tprod R fun i : Fin (n + 1) ↦ Stream'.cons u z i) := by
  rw [prepend_of_tprod]
  congr 2
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- Prepending the letter at position `a` to the block that starts right after it extends the
block by that letter. -/
theorem prepend_subword {n : ℕ} (z : Fin n → N) {a b : ℕ} (ha : a < n) (hb : 0 < b) :
    prepend R N (z ⟨a, ha⟩) (subword R z (a + 1) b) = subword R z a (b + 1) := by
  by_cases hab : a + 1 + b ≤ n
  · rw [subword_eq_of_tprod R z hb hab, prepend_of_tprod,
      subword_eq_of_tprod R z (Nat.succ_pos b) (by omega)]
    refine of_tprod_congr R N _ rfl fun i ↦ ?_
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
        simp only [Fin.cons_succ, Fin.cast_eq_self, Fin.val_succ]
        exact congrArg z (Fin.ext (by simp only; omega))
  · rw [subword_eq_zero_of_lt_add R z (by omega), map_zero,
      subword_eq_zero_of_lt_add R z (by omega)]

end Prepend

section Map

variable {M : Type uM} {N : Type uN} {P : Type uP} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Apply a linear map to every letter of a reduced tensor word. -/
noncomputable def map (f : M →ₗ[R] N) : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N :=
  DirectSum.lmap fun _ ↦ PiTensorProduct.map fun _ ↦ f

/-- Mapping a homogeneous tensor word applies the tensor power of the map in the same length. -/
@[simp]
theorem map_of (f : M →ₗ[R] N) (n : {n : ℕ // 0 < n}) (x : TensorPower R n.val M) :
    ReducedTensorWords.map (R := R) f (of R M n x) =
      of R N n (PiTensorProduct.map (fun _ ↦ f) x) := by
  simp [map, of]

/-- Each length component of a mapped tensor word is the tensor power of the map applied to that
component. -/
@[simp]
theorem component_map (f : M →ₗ[R] N) (n : {n : ℕ // 0 < n}) (x : ReducedTensorWords R M) :
    component R N n (ReducedTensorWords.map (R := R) f x) =
      PiTensorProduct.map (fun _ ↦ f) (component R M n x) := by
  simp only [component, map, ← DirectSum.apply_eq_component, DirectSum.lmap_apply]

/-- Mapping a pure tensor applies the map to each of its letters. -/
theorem map_of_tprod (f : M →ₗ[R] N) (n : {n : ℕ // 0 < n}) (x : Fin n.val → M) :
    ReducedTensorWords.map (R := R) f (of R M n (PiTensorProduct.tprod R x)) =
      of R N n (PiTensorProduct.tprod R fun i ↦ f (x i)) := by
  simp

/-- Mapping a block of a tensor word applies the map to each letter in the block. -/
theorem map_subword (f : M →ₗ[R] N) {n : ℕ} (x : Fin n → M) (a b : ℕ) :
    ReducedTensorWords.map (R := R) f (subword R x a b) =
      subword R (fun i ↦ f (x i)) a b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [subword_length_zero, map_zero]
  · by_cases hab : a + b ≤ n
    · rw [subword_eq_of_tprod R x hb hab,
        subword_eq_of_tprod R (fun i ↦ f (x i)) hb hab, map_of_tprod]
    · have hlt : n < a + b := by omega
      rw [subword_eq_zero_of_lt_add R x hlt,
        subword_eq_zero_of_lt_add R (fun i ↦ f (x i)) hlt, map_zero]

/-- Mapping the identity map over the letters is the identity. -/
@[simp]
theorem map_id : ReducedTensorWords.map (R := R) (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  simp only [map, PiTensorProduct.map_id, DirectSum.lmap_id]

/-- Mapping a composite over the letters composes the two letterwise maps. -/
@[simp]
theorem map_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    ReducedTensorWords.map (R := R) (g ∘ₗ f) =
      ReducedTensorWords.map (R := R) g ∘ₗ ReducedTensorWords.map (R := R) f := by
  simp only [map, PiTensorProduct.map_comp, DirectSum.lmap_comp]

/-- Applying a linear equivalence and then its inverse to every letter is the identity. -/
@[simp]
theorem map_symm_map (e : M ≃ₗ[R] N) (z : ReducedTensorWords R M) :
    ReducedTensorWords.map (R := R) e.symm.toLinearMap
      (ReducedTensorWords.map (R := R) e.toLinearMap z) = z := by
  rw [← LinearMap.comp_apply, ← map_comp, LinearEquiv.symm_comp, map_id, LinearMap.id_apply]

/-- Applying the inverse of a linear equivalence and then the equivalence to every letter is the
identity. -/
@[simp]
theorem map_map_symm (e : M ≃ₗ[R] N) (z : ReducedTensorWords R N) :
    ReducedTensorWords.map (R := R) e.toLinearMap
      (ReducedTensorWords.map (R := R) e.symm.toLinearMap z) = z := by
  rw [← LinearMap.comp_apply, ← map_comp, LinearEquiv.comp_symm, map_id, LinearMap.id_apply]

/-- Applying a linear equivalence to every letter is a bijection of reduced tensor words, with
inverse the letterwise inverse equivalence. -/
theorem map_bijective (e : M ≃ₗ[R] N) :
    Function.Bijective (ReducedTensorWords.map (R := R) e.toLinearMap) :=
  Function.bijective_iff_has_inverse.2
    ⟨ReducedTensorWords.map (R := R) e.symm.toLinearMap, map_symm_map R e, map_map_symm R e⟩

/-- Mapping a word with a letter prepended prepends the image of the letter to the mapped word. -/
theorem map_prepend (f : M →ₗ[R] N) (a : M) (w : ReducedTensorWords R M) :
    ReducedTensorWords.map (R := R) f (prepend R M a w) =
      prepend R N (f a) (ReducedTensorWords.map (R := R) f w) := by
  suffices h : ReducedTensorWords.map (R := R) f ∘ₗ prepend R M a =
      prepend R N (f a) ∘ₗ ReducedTensorWords.map (R := R) f from LinearMap.congr_fun h w
  refine linearMap_ext R M fun n x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, prepend_of_tprod, map_of_tprod, map_of_tprod,
    prepend_of_tprod]
  refine of_tprod_congr R N _ rfl fun i ↦ ?_
  induction i using Fin.cases <;> simp

/-- Reduced deconcatenation is natural with respect to linear maps of the letters. -/
theorem deconcatenation_natural (f : M →ₗ[R] N) :
    deconcatenation R N ∘ₗ ReducedTensorWords.map (R := R) f =
      TensorProduct.map (ReducedTensorWords.map (R := R) f)
          (ReducedTensorWords.map (R := R) f) ∘ₗ deconcatenation R M := by
  apply linearMap_ext R M
  intro n x
  simp only [LinearMap.comp_apply]
  rw [map_of_tprod]
  simp only [deconcatenation_of, deconcatenationComponent_tprod]
  simp only [map_sum, TensorProduct.map_tmul, map, of, DirectSum.lmap_lof,
    PiTensorProduct.map_tprod]

end Map

end ReducedTensorWords

end TauCeti
